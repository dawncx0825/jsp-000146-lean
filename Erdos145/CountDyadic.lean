/-
SPDX-License-Identifier: Apache-2.0
See NOTICE for third-party code this file builds on.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import Erdos145.Proof
public import Erdos145.Comb

@[expose] public section

/-!
# Counting long gaps in one dyadic range

`count_dyadic`: double counting of `J`-subsets of (position, prime) pairs, together with the
Chinese remainder theorem, bounds the number of gaps with length in `[T, 2T)` that contain at
least `T/4` positions divisible by `p^2` for a prime `K/16 < p ≤ Z`.
-/

open Filter Finset Real
open scoped Classical

namespace Erdos145Tail

open Erdos145 Erdos145Proof

lemma sum_inv_sq_Ioc_le' (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hab
    have htel : ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hba : b ≤ a
        · have heq : b = a := by omega
          subst heq
          have hIoc : Finset.Ioc b (b + 1) = {b + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [hIoc, Finset.sum_singleton]
          simp
        · push Not at hba
          have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem : b + 1 ∉ Finset.Ioc a b := by simp
          rw [hIoc, Finset.sum_insert hnotmem, ih hba]
          simp only [Nat.add_sub_cancel]
          ring
    have hstep : ∀ k ∈ Finset.Ioc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk1 : a < k := (Finset.mem_Ioc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 0 < k - 1 := by omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [div_sub_div _ _ hkm1_pos.ne' hk_pos.ne', hcast]
      have hnum : 1 * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (mul_pos (by linarith) hk_pos)
      nlinarith
    calc
      ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel
      _ ≤ 1 / (a : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
            linarith


lemma sq_dvd_two_false (m u v p T : ℕ) (huv : u < v) (hv : v ≤ 2 * T) (hT : 2048 ≤ T)
    (hp : T < 16 * p) (hu : p ^ 2 ∣ m + u) (hv' : p ^ 2 ∣ m + v) : False := by
  have hd : p ^ 2 ∣ (m + v) - (m + u) := Nat.dvd_sub hv' hu
  have he : (m + v) - (m + u) = v - u := by omega
  rw [he] at hd
  have hpos : 0 < v - u := by omega
  have hle := Nat.le_of_dvd hpos hd
  have h128 : 128 < p := by omega
  have : 8 * T < p ^ 2 := by nlinarith
  omega

theorem count_dyadic (x Z : ℝ) (hx : 1 ≤ x) (hZ : 1 ≤ Z) (T J : ℕ) (hT : 2048 ≤ T)
    (hTJ : 8 * J ≤ T) (X : Finset ℕ)
    (hX : ∀ n ∈ X, (s n : ℝ) ≤ x ∧ T ≤ s (n + 1) - s n - 1 ∧ s (n + 1) - s n - 1 < 2 * T ∧
      (T : ℝ) / 4 ≤ ((Finset.Icc 1 (s (n + 1) - s n - 1)).filter (fun h => ∃ p : ℕ, p.Prime ∧
        (s (n + 1) - s n - 1) / 16 < p ∧ (p : ℝ) ≤ Z ∧ p ^ 2 ∣ s n + h)).card) :
    (X.card : ℝ) ≤ (J.factorial : ℝ) * (8 / (T : ℝ)) ^ J * (x * 64 ^ J + (2 * T * Z) ^ J) := by
  set P : Finset ℕ := (Ioc (T / 16) ⌊Z⌋₊).filter Nat.Prime with hP
  set U : Finset (ℕ × ℕ) := (Icc 1 (2 * T)) ×ˢ P with hU
  set G : ℕ → Finset (ℕ × ℕ) := fun n => U.filter (fun a => a.2 ^ 2 ∣ s n + a.1) with hG
  set M := T / 4 with hMdef
  have hGU : ∀ n ∈ X, G n ⊆ U := fun n _ => filter_subset _ _
  have hMle : ∀ n ∈ X, M ≤ (G n).card := by
    intro n hn
    obtain ⟨_, hK1, hK2, hK3⟩ := hX n hn
    set K := s (n + 1) - s n - 1 with hK
    have hsub : (Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧
        K / 16 < p ∧ (p : ℝ) ≤ Z ∧ p ^ 2 ∣ s n + h) ⊆ (G n).image Prod.fst := by
      intro h hh
      rw [mem_filter, mem_Icc] at hh
      obtain ⟨⟨h1, h2⟩, p, hp, hp1, hp2, hp3⟩ := hh
      rw [mem_image]
      refine ⟨(h, p), ?_, rfl⟩
      rw [hG, mem_filter, hU, mem_product, hP, mem_filter, mem_Icc, mem_Ioc]
      refine ⟨⟨⟨h1, by omega⟩, ⟨?_, Nat.le_floor hp2⟩, hp⟩, hp3⟩
      exact lt_of_le_of_lt (Nat.div_le_div_right hK1) hp1
    have hc1 := card_le_card hsub
    have hc2 : ((G n).image Prod.fst).card ≤ (G n).card := card_image_le
    have hc3 : ((M : ℕ) : ℝ) ≤ (T : ℝ) / 4 := by
      rw [hMdef]; exact Nat.cast_div_le
    have : (M : ℝ) ≤ (((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧
        K / 16 < p ∧ (p : ℝ) ≤ Z ∧ p ^ 2 ∣ s n + h)).card : ℝ) := hc3.trans hK3
    have : M ≤ ((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧
        K / 16 < p ∧ (p : ℝ) ≤ Z ∧ p ^ 2 ∣ s n + h)).card := by exact_mod_cast this
    omega
  have h1 := card_mul_choose_le X U G hGU M J hMle
  -- per-S bound
  have hprodnn : ∀ S : Finset (ℕ × ℕ), 0 ≤ ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) :=
    fun S => prod_nonneg fun a _ => by positivity
  have h2 : ∀ S ∈ U.powersetCard J, ((X.filter (fun n => S ⊆ G n)).card : ℝ) ≤
      x * ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) + 1 := by
    intro S hS
    have hSU : S ⊆ U := (mem_powersetCard.1 hS).1
    by_cases hdist : ∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a = b
    · have hSp : ∀ a ∈ S, a.2.Prime := by
        intro a ha
        have := hSU ha
        rw [hU, mem_product, hP, mem_filter] at this
        exact this.2.2
      have hc := card_filter_sq_dvd_le ⌊x⌋₊ S hSp hdist
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hfl (hprodnn S)
      refine le_trans ?_ (hc.trans (by linarith))
      refine Nat.cast_le.2 (card_le_card_of_injOn s ?_ ?_)
      · intro n hn
        rw [mem_coe, mem_filter] at hn
        rw [mem_coe, mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (Nat.le_floor (hX n hn.1).1), ?_⟩
        intro a ha
        have := hn.2 ha
        rw [hG, mem_filter] at this
        exact this.2
      · intro n _ m _ hnm
        exact Nat.nth_injective Nat.squarefree_infinite hnm
    · push Not at hdist
      obtain ⟨a, ha, b, hb, hab, hne⟩ := hdist
      have hempty : X.filter (fun n => S ⊆ G n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _ hsub
        have ha' := hsub ha
        have hb' := hsub hb
        rw [hG, mem_filter, hU, mem_product, mem_Icc, hP, mem_filter, mem_Ioc] at ha' hb'
        have h16 : T < 16 * a.2 := by
          have := ha'.1.2.1.1
          omega
        have h1ne : a.1 ≠ b.1 := fun h => hne (Prod.ext h hab)
        rcases lt_or_gt_of_ne h1ne with hlt | hlt
        · exact sq_dvd_two_false (s n) a.1 b.1 a.2 T hlt hb'.1.1.2 hT h16 ha'.2 (hab ▸ hb'.2)
        · exact sq_dvd_two_false (s n) b.1 a.1 a.2 T hlt ha'.1.1.2 hT h16 (hab ▸ hb'.2) ha'.2
      rw [hempty, card_empty, Nat.cast_zero]
      have := hprodnn S
      have : 0 ≤ x * ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) := mul_nonneg (by linarith) this
      linarith
  have h3 : ∑ S ∈ U.powersetCard J, ((X.filter (fun n => S ⊆ G n)).card : ℝ) ≤
      x * (∑ a ∈ U, (1 / (a.2 : ℝ) ^ 2)) ^ J + ((U.powersetCard J).card : ℝ) := by
    calc _ ≤ ∑ S ∈ U.powersetCard J, (x * ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) + 1) := sum_le_sum h2
      _ = x * ∑ S ∈ U.powersetCard J, ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) +
          ((U.powersetCard J).card : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          have := sum_powersetCard_prod_le U (fun a => 1 / (a.2 : ℝ) ^ 2)
            (fun a _ => by positivity) J
          have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ x)
          linarith
  -- the weight sum
  have hT16 : 1 ≤ T / 16 := by omega
  have hw : ∑ a ∈ U, (1 / (a.2 : ℝ) ^ 2) ≤ 64 := by
    rw [hU, sum_product]
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hPs : ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ≤ 1 / ((T / 16 : ℕ) : ℝ) := by
      calc ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ≤ ∑ p ∈ Ioc (T / 16) ⌊Z⌋₊, (1 / (p : ℝ) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ _ := sum_inv_sq_Ioc_le' _ _ hT16
    have hpos : (0 : ℝ) < ((T / 16 : ℕ) : ℝ) := by exact_mod_cast hT16
    have h32 : (T : ℝ) ≤ 32 * ((T / 16 : ℕ) : ℝ) := by
      have : T ≤ 32 * (T / 16) := by omega
      exact_mod_cast this
    have hc : ((2 * T + 1 - 1 : ℕ) : ℝ) = 2 * (T : ℝ) := by
      rw [Nat.add_sub_cancel]; push_cast; ring
    rw [hc]
    calc 2 * (T : ℝ) * ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ≤ 2 * (T : ℝ) * (1 / ((T / 16 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hPs (by positivity)
      _ = 2 * (T : ℝ) / ((T / 16 : ℕ) : ℝ) := by ring
      _ ≤ 64 := by rw [div_le_iff₀ hpos]; linarith
  have hUc : ((U.powersetCard J).card : ℝ) ≤ (2 * T * Z) ^ J := by
    rw [card_powersetCard]
    have hPc : P.card ≤ ⌊Z⌋₊ := by
      calc P.card ≤ (Ioc (T / 16) ⌊Z⌋₊).card := card_filter_le _ _
        _ = ⌊Z⌋₊ - T / 16 := Nat.card_Ioc _ _
        _ ≤ ⌊Z⌋₊ := Nat.sub_le _ _
    have hUcard : (U.card : ℝ) ≤ 2 * T * Z := by
      rw [hU, card_product, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      have : (P.card : ℝ) ≤ Z := le_trans (by exact_mod_cast hPc) (Nat.floor_le (by linarith))
      have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
      nlinarith
    calc ((U.card.choose J : ℕ) : ℝ) ≤ ((U.card ^ J : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_pow _ _
      _ = (U.card : ℝ) ^ J := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hUcard J
  -- lower bound on choose
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hchoose : ((T : ℝ) / 8) ^ J / (J.factorial : ℝ) ≤ (M.choose J : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) J M
    have hnat : T ≤ 8 * (M + 1 - J) := by rw [hMdef]; omega
    have hreal : (T : ℝ) / 8 ≤ ((M + 1 - J : ℕ) : ℝ) := by
      have : (T : ℝ) ≤ 8 * ((M + 1 - J : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hfac : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
    calc ((T : ℝ) / 8) ^ J / (J.factorial : ℝ) ≤ ((M + 1 - J : ℕ) : ℝ) ^ J / (J.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hfac.le
          exact pow_le_pow_left₀ (by positivity) hreal J
      _ ≤ _ := h
  -- combine
  set R := x * 64 ^ J + (2 * T * Z) ^ J with hR
  have hW0 : 0 ≤ ∑ a ∈ U, (1 / (a.2 : ℝ) ^ 2) := sum_nonneg fun a _ => by positivity
  have hkey : (X.card : ℝ) * (((T : ℝ) / 8) ^ J / (J.factorial : ℝ)) ≤ R := by
    have hpw := pow_le_pow_left₀ hW0 hw J
    have := mul_le_mul_of_nonneg_left hpw (by linarith : (0 : ℝ) ≤ x)
    calc (X.card : ℝ) * (((T : ℝ) / 8) ^ J / (J.factorial : ℝ)) ≤ X.card * (M.choose J : ℝ) :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ ≤ _ := h1
      _ ≤ _ := h3
      _ ≤ R := by rw [hR]; linarith
  have hfac : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hid : ((T : ℝ) / 8) ^ J / (J.factorial : ℝ) * ((J.factorial : ℝ) * (8 / (T : ℝ)) ^ J) = 1 := by
    rw [div_pow, div_pow]
    field_simp
  have hR0 : 0 ≤ (J.factorial : ℝ) * (8 / (T : ℝ)) ^ J := by positivity
  calc (X.card : ℝ) = (X.card : ℝ) * (((T : ℝ) / 8) ^ J / (J.factorial : ℝ)) *
        ((J.factorial : ℝ) * (8 / (T : ℝ)) ^ J) := by rw [mul_assoc, hid, mul_one]
    _ ≤ R * ((J.factorial : ℝ) * (8 / (T : ℝ)) ^ J) := mul_le_mul_of_nonneg_right hkey hR0
    _ = _ := by ring

end Erdos145Tail

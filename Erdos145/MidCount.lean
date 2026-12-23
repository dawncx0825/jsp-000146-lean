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
# Higher-moment tail for gaps between squarefree numbers

Two counting steps for the tail of `∑ (s (n+1) - s n)^k`:

* `mid_count`: inside a long gap of length `K + 1`, at least `K/4` of the `K` non-squarefree
  integers are divisible by `p^2` for a prime `p` with `K/16 < p ≤ x^δ`.  Small primes are
  handled by a union bound, large primes by the block hypothesis (which comes from abc).
* `count_dyadic`: double counting of `J`-subsets of such (position, prime) pairs, together
  with the Chinese remainder theorem, bounds the number of gaps with length in `[T, 2T)`.
-/

open Filter Finset Real
open scoped Classical

namespace Erdos145Tail

open Erdos145 Erdos145Proof

lemma mc_sum_inv_sq_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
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


lemma mc_card_Ico_dvd_le (a K q : ℕ) (hq : 0 < q) :
    ((Finset.Ico a (a + K)).filter (fun m => q ∣ m)).card ≤ K / q + 1 := by
  let S := (Finset.Ico a (a + K)).filter (fun m => q ∣ m)
  by_cases hS : S.Nonempty
  · let m₀ := S.min' hS
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS
    have hm₀_a : a ≤ m₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₀_mem).1).1
    have hm₀_dvd : q ∣ m₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hsub : S ⊆ (Finset.Icc 0 (K / q)).image (fun j => m₀ + q * j) := by
      intro m hm
      have hge : m₀ ≤ m := Finset.min'_le S m hm
      have hlt : m < a + K := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have hdvd : q ∣ m := (Finset.mem_filter.mp hm).2
      have hsub_dvd : q ∣ m - m₀ := Nat.dvd_sub hdvd hm₀_dvd
      obtain ⟨j, hj⟩ := hsub_dvd
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, ?_⟩, by omega⟩
      have hqj : q * j ≤ K := by omega
      exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hqj)
    calc
      S.card ≤ ((Finset.Icc 0 (K / q)).image (fun j => m₀ + q * j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 0 (K / q)).card := Finset.card_image_le
      _ = K / q + 1 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change S.card ≤ K / q + 1
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

lemma mc_squarefree_iff_forall_prime_sq (m : ℕ) :
    Squarefree m ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp [sq]

lemma mc_s_strictMono : StrictMono s :=
  Nat.nth_strictMono Nat.squarefree_infinite

lemma mc_not_squarefree_of_between {n m : ℕ} (h1 : s n < m) (h2 : m < s (n + 1)) :
    ¬ Squarefree m := by
  intro hsf
  let k := Nat.count Squarefree m
  have hk_eq : s k = m := Nat.nth_count hsf
  have hk1 : n < k := by
    by_contra hle; push Not at hle
    have := mc_s_strictMono.monotone hle
    omega
  have hk2 : k < n + 1 := by
    by_contra hle; push Not at hle
    have := mc_s_strictMono.monotone hle
    omega
  omega

lemma card_Icc_filter_dvd_add_le (a K q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 K).filter (fun h => q ∣ a + h)).card ≤ K / q + 1 := by
  have hmap : ((Finset.Icc 1 K).filter (fun h => q ∣ a + h)).card ≤
      ((Finset.Ico (a + 1) (a + 1 + K)).filter (fun m => q ∣ m)).card := by
    refine Finset.card_le_card_of_injOn (fun h => a + h) ?_ ?_
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
    · intro h₁ _ h₂ _ he
      simp only at he
      omega
  exact hmap.trans (mc_card_Ico_dvd_le (a + 1) K q hq)

lemma sum_inv_sq_primes_le (M : ℕ) :
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 11 / 18 := by
  have hsub : (Finset.Icc 1 M).filter Nat.Prime ⊆ {2, 3} ∪ Finset.Ioc 4 M := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hpM⟩, hpr⟩ := hp
    rcases hpr.eq_two_or_odd' with rfl | hodd
    · simp
    · by_cases hp3 : p = 3
      · simp [hp3]
      · have hp5 : 5 ≤ p := by
          have := hpr.two_le
          obtain ⟨t, ht⟩ := hodd
          omega
        exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hpM⟩)
  have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Ioc 4 M) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
  calc
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ ({2, 3} : Finset ℕ) ∪ Finset.Ioc 4 M, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2) +
        (∑ p ∈ Finset.Ioc 4 M, (1 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_union hdisj
    _ ≤ ((1 : ℝ) / 4 + 1 / 9) + 1 / 4 := by
          have h23 : ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 = 1 / 4 + 1 / 9 := by
            norm_num
          rw [h23]
          have h4 := mc_sum_inv_sq_Ioc_le 4 M (by omega)
          linarith
    _ = 11 / 18 := by norm_num

lemma small_count (a K : ℕ) :
    (((Finset.Icc 1 K).filter (fun h => ∃ p ∈ (Finset.Icc 1 (K / 16)).filter Nat.Prime,
      p ^ 2 ∣ a + h)).card : ℝ) ≤ (11 / 18 : ℝ) * K + K / 16 := by
  set P := (Finset.Icc 1 (K / 16)).filter Nat.Prime with hP
  have hsub : (Finset.Icc 1 K).filter (fun h => ∃ p ∈ P, p ^ 2 ∣ a + h) ⊆
      P.biUnion (fun p => (Finset.Icc 1 K).filter (fun h => p ^ 2 ∣ a + h)) := by
    intro h hh
    rw [Finset.mem_filter] at hh
    obtain ⟨hhI, p, hp, hdvd⟩ := hh
    rw [Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.mpr ⟨hhI, hdvd⟩⟩
  have hnat : ((Finset.Icc 1 K).filter (fun h => ∃ p ∈ P, p ^ 2 ∣ a + h)).card ≤
      ∑ p ∈ P, (K / p ^ 2 + 1) := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, ((Finset.Icc 1 K).filter (fun h => p ^ 2 ∣ a + h)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (K / p ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro p hp
          exact card_Icc_filter_dvd_add_le a K (p ^ 2)
            (pow_pos (Finset.mem_filter.mp hp).2.pos 2)
  have hcast : (((Finset.Icc 1 K).filter (fun h => ∃ p ∈ P, p ^ 2 ∣ a + h)).card : ℝ) ≤
      (∑ p ∈ P, (K : ℝ) * (1 / (p : ℝ) ^ 2)) + (P.card : ℝ) := by
    have h1 : (((Finset.Icc 1 K).filter (fun h => ∃ p ∈ P, p ^ 2 ∣ a + h)).card : ℝ) ≤
        ∑ p ∈ P, (((K / p ^ 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (add_le_add (Finset.sum_le_sum fun p _ => ?_) le_rfl)
    calc
      ((K / p ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (K : ℝ) * (1 / (p : ℝ) ^ 2) := by push_cast; ring
  have hPcard : (P.card : ℝ) ≤ (K : ℝ) / 16 := by
    have h1 : P.card ≤ K / 16 := by
      calc P.card ≤ (Finset.Icc 1 (K / 16)).card := Finset.card_filter_le _ _
        _ = K / 16 := by simp
    have h2 : ((K / 16 : ℕ) : ℝ) ≤ (K : ℝ) / 16 := by
      have := (Nat.cast_div_le (m := K) (n := 16) (α := ℝ))
      simpa using this
    exact (by exact_mod_cast h1 : (P.card : ℝ) ≤ ((K / 16 : ℕ) : ℝ)).trans h2
  have hinv := sum_inv_sq_primes_le (K / 16)
  rw [← Finset.mul_sum] at hcast
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
  nlinarith

lemma big_count (x δ : ℝ) (R L : ℕ) (hLR : 64 * R ≤ L) (hL : 1 ≤ L)
    (hblock : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * x →
      ((Finset.range L).filter
        (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ m + j)).card ≤ R)
    (a K : ℕ) (hKL : L ≤ K) (haK : (a : ℝ) + K ≤ 3 * x) :
    (((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ a + h)).card : ℝ) ≤ (K : ℝ) / 32 := by
  have hsub : (Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ a + h) ⊆ (Finset.range ((K - 1) / L + 1)).biUnion (fun t =>
        ((Finset.range L).filter (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
          p ^ 2 ∣ (a + 1 + L * t) + j)).image (fun j => 1 + L * t + j)) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    obtain ⟨⟨h1, hK⟩, hQ⟩ := hh
    have hdm := Nat.div_add_mod (h - 1) L
    have hjL : (h - 1) % L < L := Nat.mod_lt _ (by omega)
    have ht : (h - 1) / L ≤ (K - 1) / L := Nat.div_le_div_right (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨(h - 1) / L, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨(h - 1) % L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjL, ?_⟩, by omega⟩
    have heq : a + 1 + L * ((h - 1) / L) + (h - 1) % L = a + h := by omega
    rw [heq]; exact hQ
  have hnat : ((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ a + h)).card ≤ ((K - 1) / L + 1) * R := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Finset.range ((K - 1) / L + 1), (((Finset.range L).filter
            (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
              p ^ 2 ∣ (a + 1 + L * t) + j)).image (fun j => 1 + L * t + j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.range ((K - 1) / L + 1), R := by
          apply Finset.sum_le_sum
          intro t ht
          refine Finset.card_image_le.trans (hblock _ (by omega) ?_)
          have ht' : t ≤ (K - 1) / L := by have := Finset.mem_range.mp ht; omega
          have h1 : L * t ≤ L * ((K - 1) / L) := Nat.mul_le_mul_left L ht'
          have h2 : L * ((K - 1) / L) ≤ K - 1 := Nat.mul_div_le (K - 1) L
          have h3 : a + 1 + L * t ≤ a + K := by omega
          have h4 : ((a + 1 + L * t : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by exact_mod_cast h3
          push_cast at h4 ⊢
          linarith
      _ = ((K - 1) / L + 1) * R := by simp
  have hu : (L : ℝ) * (((K - 1) / L : ℕ) : ℝ) ≤ (K : ℝ) := by
    have h2 : L * ((K - 1) / L) ≤ K := (Nat.mul_div_le (K - 1) L).trans (Nat.sub_le _ _)
    exact_mod_cast h2
  have hLK : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKL
  have hLR' : 64 * (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLR
  have hc : (((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ a + h)).card : ℝ) ≤ ((((K - 1) / L : ℕ) : ℝ) + 1) * (R : ℝ) := by
    exact_mod_cast hnat
  have hu0 : (0 : ℝ) ≤ (((K - 1) / L : ℕ) : ℝ) + 1 := by positivity
  have hprod := mul_le_mul_of_nonneg_left hLR' hu0
  nlinarith

theorem mid_count (x δ : ℝ) (R L : ℕ) (hLR : 64 * R ≤ L) (hL : 1 ≤ L)
    (hblock : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * x →
      ((Finset.range L).filter
        (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ m + j)).card ≤ R)
    (n K : ℕ) (hK : K = s (n + 1) - s n - 1) (hKL : L ≤ K) (hK64 : 64 ≤ K)
    (hK3x : (s n : ℝ) + K ≤ 3 * x) :
    (K : ℝ) / 4 ≤ ((Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ K / 16 < p ∧
      (p : ℝ) ≤ x ^ δ ∧ p ^ 2 ∣ s n + h)).card := by
  have hlt : s n < s (n + 1) := mc_s_strictMono (Nat.lt_succ_self n)
  have hgap : s n + K + 1 = s (n + 1) := by omega
  set Small := (Finset.Icc 1 K).filter (fun h => ∃ p ∈ (Finset.Icc 1 (K / 16)).filter Nat.Prime,
      p ^ 2 ∣ s n + h) with hSmall
  set Big := (Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ s n + h) with hBig
  set Mid := (Finset.Icc 1 K).filter (fun h => ∃ p : ℕ, p.Prime ∧ K / 16 < p ∧
      (p : ℝ) ≤ x ^ δ ∧ p ^ 2 ∣ s n + h) with hMid
  have hcov : Finset.Icc 1 K ⊆ Small ∪ Big ∪ Mid := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    have hnsf : ¬ Squarefree (s n + h) :=
      mc_not_squarefree_of_between (n := n) (by omega) (by omega)
    rw [mc_squarefree_iff_forall_prime_sq] at hnsf
    push Not at hnsf
    obtain ⟨p, hpr, hdvd⟩ := hnsf
    by_cases hpK : p ≤ K / 16
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_filter.mpr ⟨hh, p,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpK⟩, hpr⟩, hdvd⟩
    · rcases le_or_gt (p : ℝ) (x ^ δ) with hle | hgt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, p, hpr, by omega, hle, hdvd⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hh, p, hpr, hgt, hdvd⟩))
  have hcard : K ≤ Small.card + Big.card + Mid.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := h1.trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le Small Big
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h2
    omega
  have hcardR : (K : ℝ) ≤ (Small.card : ℝ) + (Big.card : ℝ) + (Mid.card : ℝ) := by
    exact_mod_cast hcard
  have hS := small_count (s n) K
  have hB := big_count x δ R L hLR hL hblock (s n) K hKL hK3x
  rw [← hSmall] at hS
  rw [← hBig] at hB
  have hK0 : (0 : ℝ) ≤ K := by positivity
  linarith

end Erdos145Tail

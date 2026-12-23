/-
SPDX-License-Identifier: Apache-2.0
See NOTICE for third-party code this file builds on.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import Mathlib

@[expose] public section

/-!
# Combinatorial helpers for the higher-moment tail (Erdős 145)

* `sum_powersetCard_prod_le`: elementary symmetric sums are bounded by the power of the sum.
* `card_filter_sq_dvd_le`: Chinese-remainder counting of `m ≤ N` with `p^2 ∣ m + h` for a
  family of pairs `(h, p)` with distinct primes.
* `card_mul_choose_le`: double counting of `J`-subsets.
-/

open Finset

namespace Erdos145Tail

theorem sum_powersetCard_prod_le {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ U, 0 ≤ w i) (J : ℕ) :
    ∑ S ∈ U.powersetCard J, ∏ i ∈ S, w i ≤ (∑ i ∈ U, w i) ^ J := by
  induction U using Finset.induction_on generalizing J with
  | empty =>
    cases J with
    | zero => simp
    | succ n =>
      rw [powersetCard_eq_empty.2 (by simp)]
      simp
  | insert a s has ih =>
    have hs : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    have ha : 0 ≤ w a := hw a (mem_insert_self a s)
    have hsum : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hs
    cases J with
    | zero => simp
    | succ n =>
      have hdisj : Disjoint (powersetCard (n + 1) s) ((powersetCard n s).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨x, _, rfl⟩ := mem_image.1 hT2
        exact has ((mem_powersetCard.1 hT1).1 (mem_insert_self a x))
      have hinj : Set.InjOn (insert a) (↑(powersetCard n s) : Set (Finset ι)) := by
        intro x hx y hy hxy
        have ax : a ∉ x := fun h => has ((mem_powersetCard.1 (mem_coe.1 hx)).1 h)
        have ay : a ∉ y := fun h => has ((mem_powersetCard.1 (mem_coe.1 hy)).1 h)
        rw [← erase_insert ax, hxy, erase_insert ay]
      rw [powersetCard_succ_insert has, sum_union hdisj, sum_image hinj, sum_insert has]
      have h1 := ih hs (n + 1)
      have h2 := ih hs n
      have hins : ∑ x ∈ powersetCard n s, ∏ i ∈ insert a x, w i =
          w a * ∑ x ∈ powersetCard n s, ∏ i ∈ x, w i := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have : a ∉ x := fun h => has ((mem_powersetCard.1 hx).1 h)
        rw [prod_insert this]
      rw [hins]
      calc _ ≤ (∑ i ∈ s, w i) ^ (n + 1) + w a * (∑ i ∈ s, w i) ^ n :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha)
        _ = (w a + ∑ i ∈ s, w i) * (∑ i ∈ s, w i) ^ n := by ring
        _ ≤ (w a + ∑ i ∈ s, w i) * (w a + ∑ i ∈ s, w i) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum (by linarith) n) (by linarith)
        _ = _ := by ring

lemma prod_dvd_of_pairwise_coprime_nat {κ : Type*} [DecidableEq κ] (t : Finset κ) (f : κ → ℕ)
    (z : ℕ) (hcop : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Nat.Coprime (f a) (f b))
    (hd : ∀ a ∈ t, f a ∣ z) : (∏ a ∈ t, f a) ∣ z := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [prod_insert har]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd a (mem_insert_self a r)) ?_
    · refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop a (mem_insert_self a r) i (mem_insert_of_mem hi)
        (fun h => har (h ▸ hi))
    · exact ih (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
        (fun x hx => hd x (mem_insert_of_mem hx))

theorem card_filter_sq_dvd_le (N : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ a ∈ S, a.2.Prime)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a = b) :
    (((Finset.range (N + 1)).filter (fun m => ∀ a ∈ S, a.2 ^ 2 ∣ m + a.1)).card : ℝ) ≤
      (N : ℝ) * ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) + 1 := by
  set T := (Finset.range (N + 1)).filter (fun m => ∀ a ∈ S, a.2 ^ 2 ∣ m + a.1) with hT
  set Q : ℕ := ∏ a ∈ S, a.2 ^ 2 with hQ
  have hQpos : 0 < Q := by
    rw [hQ]
    exact prod_pos fun a ha => pow_pos (hS a ha).pos 2
  have hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (a.2 ^ 2) (b.2 ^ 2) := by
    intro a ha b hb hab
    refine Nat.Coprime.pow 2 2 ?_
    exact (Nat.coprime_primes (hS a ha) (hS b hb)).2 (fun h => hab (hinj a ha b hb h))
  -- two solutions m ≤ m' differ by a multiple of Q
  have hdiff : ∀ m ∈ T, ∀ m' ∈ T, m ≤ m' → Q ∣ m' - m := by
    intro m hm m' hm' hle
    rw [hT, mem_filter] at hm hm'
    refine prod_dvd_of_pairwise_coprime_nat S (fun a => a.2 ^ 2) (m' - m) hcop ?_
    intro a ha
    have h1 : m + a.1 ≡ 0 [MOD a.2 ^ 2] := Nat.modEq_zero_iff_dvd.2 (hm.2 a ha)
    have h2 : m' + a.1 ≡ 0 [MOD a.2 ^ 2] := Nat.modEq_zero_iff_dvd.2 (hm'.2 a ha)
    have h3 : m ≡ m' [MOD a.2 ^ 2] := Nat.ModEq.add_right_cancel' a.1 (h1.trans h2.symm)
    exact (Nat.modEq_iff_dvd' hle).1 h3
  have hkey : ∀ m ∈ T, ∀ m' ∈ T, m ≤ m' → m / Q = m' / Q → m = m' := by
    intro m hm m' hm' hle hq
    have hmod : m ≡ m' [MOD Q] := (Nat.modEq_iff_dvd' hle).2 (hdiff m hm m' hm' hle)
    have e1 := Nat.div_add_mod m Q
    have e2 := Nat.div_add_mod m' Q
    unfold Nat.ModEq at hmod
    rw [← e1, ← e2, hq, hmod]
  have hcard : T.card ≤ N / Q + 1 := by
    have := Finset.card_le_card_of_injOn (fun m => m / Q) (t := Finset.range (N / Q + 1))
      (s := T) ?_ ?_
    · simpa using this
    · intro m hm
      rw [mem_coe, hT, mem_filter, mem_range] at hm
      rw [mem_coe, mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hm.1))
    · intro m hm m' hm' hq
      rcases le_total m m' with h | h
      · exact hkey m hm m' hm' h hq
      · exact (hkey m' hm' m hm h hq.symm).symm
  have hprod : (N : ℝ) * ∏ a ∈ S, (1 / (a.2 : ℝ) ^ 2) = (N : ℝ) / (Q : ℝ) := by
    rw [hQ, prod_div_distrib, prod_const_one, Nat.cast_prod]
    push_cast
    ring
  rw [hprod]
  calc (T.card : ℝ) ≤ ((N / Q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((N / Q : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (N : ℝ) / (Q : ℝ) + 1 := by
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := Q)
        linarith

theorem card_mul_choose_le {α β : Type*} [DecidableEq β] (X : Finset α) (U : Finset β)
    (G : α → Finset β) (hG : ∀ m ∈ X, G m ⊆ U) (M J : ℕ) (hM : ∀ m ∈ X, M ≤ (G m).card) :
    (X.card : ℝ) * (M.choose J : ℝ) ≤
      ∑ S ∈ U.powersetCard J, ((X.filter (fun m => S ⊆ G m)).card : ℝ) := by
  classical
  have hrepr : ∀ m ∈ X, ((G m).powersetCard J).card =
      ∑ S ∈ U.powersetCard J, (if S ⊆ G m then 1 else 0) := by
    intro m hm
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (hG m hm), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  have hnat : X.card * M.choose J ≤
      ∑ S ∈ U.powersetCard J, (X.filter (fun m => S ⊆ G m)).card := by
    calc X.card * M.choose J = ∑ m ∈ X, M.choose J := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ m ∈ X, ((G m).powersetCard J).card := by
          refine sum_le_sum fun m hm => ?_
          rw [card_powersetCard]
          exact Nat.choose_le_choose J (hM m hm)
      _ = ∑ m ∈ X, ∑ S ∈ U.powersetCard J, (if S ⊆ G m then 1 else 0) :=
          sum_congr rfl hrepr
      _ = ∑ S ∈ U.powersetCard J, ∑ m ∈ X, (if S ⊆ G m then 1 else 0) := sum_comm
      _ = ∑ S ∈ U.powersetCard J, (X.filter (fun m => S ⊆ G m)).card := by
          refine sum_congr rfl fun S _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  exact_mod_cast hnat

end Erdos145Tail

/-
SPDX-License-Identifier: Apache-2.0
See NOTICE for third-party code this file builds on.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import JSP777.Bound

@[expose] public section

/-!
# Few large prime squares in a short block (consequence of abc via linear forms)

From `Consecutive.bound` (an abc-type lower bound for the radical of a product of
`L` consecutive integers, proved from OpenAI's verified results), a block of `L`
consecutive integers near `x` contains at most `R` entries divisible by `p^2` for a
prime `p > x^δ`, once `R δ ≥ 2` and `x` is large.
-/

open Filter Finset Real

namespace Erdos145Tail

/-- If every prime of `P` divides `M` at least squared, then `(∏ P) * rad M ∣ M`. -/
lemma prod_mul_rad_dvd (P : Finset ℕ) (M : ℕ) (hM : M ≠ 0)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ 2 ∣ M) :
    (∏ p ∈ P, p) * Consecutive.rad M ∣ M := by
  have hsub : P ⊆ M.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr
      ⟨(hP p hp).1, dvd_trans (dvd_pow_self p two_ne_zero) (hP p hp).2, hM⟩
  have h1 : (∏ p ∈ P, p) * Consecutive.rad M =
      (∏ p ∈ M.primeFactors \ P, p) * ∏ p ∈ P, p ^ 2 := by
    unfold Consecutive.rad
    rw [← Finset.prod_sdiff hsub]
    simp only [pow_two, Finset.prod_mul_distrib]
    ring
  have h2 : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
    have := Nat.prod_factorization_pow_eq_self hM
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  rw [h1]
  conv_rhs => rw [← h2, ← Finset.prod_sdiff hsub]
  refine mul_dvd_mul (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_)
    (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_)
  · have hp' := (Finset.mem_sdiff.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have h1 : 1 ≤ M.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hM).mp (by simpa using Nat.dvd_of_mem_primeFactors hp')
    exact dvd_pow_self p (by omega)
  · exact pow_dvd_pow p ((hP p hp).1.pow_dvd_iff_le_factorization hM |>.mp (hP p hp).2)

open scoped Classical in
theorem block_bound (δ : ℝ) (hδ : 0 < δ) (R L : ℕ) (hR : 2 ≤ (R : ℝ) * δ) (hL : 2 ≤ L) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * x →
      ((Finset.range L).filter
        (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ m + j)).card ≤ R := by
  have : NeZero L := ⟨by omega⟩
  have : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr hL
  obtain ⟨A, hA⟩ := Consecutive.bound L (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hA
  set N1 : ℕ := max N0 L with hN1
  set B : ℕ := N1 + L with hB
  set C : ℝ := L * Real.log 2 + 3 / 2 * Real.log 3 + A with hC
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (2 * C),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (B : ℝ)] with x hx1 hlogx hxB
  intro m hm hmx
  set S := (Finset.range L).filter
    (fun j => ∃ p : ℕ, p.Prime ∧ x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ m + j) with hS
  by_contra hcon
  push Not at hcon
  have hex : ∀ j, ∃ p : ℕ, j ∈ S → p.Prime ∧ x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ m + j := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using hex
  have hjL : ∀ j ∈ S, j < L := fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hfB : ∀ j ∈ S, B < f j := by
    intro j hj
    have h' : (B : ℝ) < f j := lt_of_le_of_lt hxB (hf j hj).2.1
    exact_mod_cast h'
  rcases lt_or_ge m N1 with hmN | hmN
  · -- small `m`: no prime square `p ^ 2` with `p > x ^ δ` fits in the block
    obtain ⟨j, hj⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hle : f j ^ 2 ≤ m + j := Nat.le_of_dvd (by omega) (hf j hj).2.2
    have hp1 : f j ≤ f j ^ 2 := Nat.le_self_pow two_ne_zero _
    have h1 := hfB j hj
    have h2 := hjL j hj
    omega
  · -- large `m`: use the radical lower bound
    have hinj : Set.InjOn f S := by
      intro j hj j' hj' hjj
      simp only [Finset.mem_coe] at hj hj'
      have h1 := dvd_trans (dvd_pow_self (f j) two_ne_zero) (hf j hj).2.2
      have h2 := dvd_trans (dvd_pow_self (f j') two_ne_zero) (hf j' hj').2.2
      rw [← hjj] at h2
      have hL1 := hjL j hj
      have hL2 := hjL j' hj'
      have hpB := hfB j hj
      rcases le_total j j' with h | h
      · have h3 := Nat.dvd_sub h2 h1
        have h4 : m + j' - (m + j) < f j := by omega
        have := Nat.eq_zero_of_dvd_of_lt h3 h4
        omega
      · have h3 := Nat.dvd_sub h1 h2
        have h4 : m + j - (m + j') < f j := by omega
        have := Nat.eq_zero_of_dvd_of_lt h3 h4
        omega
    set P := S.image f with hP
    have hcardP : P.card = S.card := Finset.card_image_of_injOn hinj
    have hFpos : 0 < Consecutive.F L m := Consecutive.F_pos L (by omega)
    have hPdvd : ∀ p ∈ P, p.Prime ∧ p ^ 2 ∣ Consecutive.F L m := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(hf j hj).1, dvd_trans (hf j hj).2.2 ?_⟩
      exact Finset.dvd_prod_of_mem (fun i : Fin L => m + i.val)
        (Finset.mem_univ (⟨j, hjL j hj⟩ : Fin L))
    have hkey := Nat.le_of_dvd hFpos (prod_mul_rad_dvd P _ hFpos.ne' hPdvd)
    have hFle : Consecutive.F L m ≤ (2 * m) ^ L := by
      unfold Consecutive.F
      calc ∏ i : Fin L, (m + i.val) ≤ ∏ _i : Fin L, (2 * m) :=
            Finset.prod_le_prod (fun i _ => by have := i.isLt; omega)
        _ = (2 * m) ^ L := by simp
    have hQpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hPdvd p hp).1.pos)
    have hrad := Consecutive.rad_pos (Consecutive.F L m)
    have hQ0 : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := Nat.cast_pos.mpr hQpos
    have hr0 : (0 : ℝ) < (Consecutive.rad (Consecutive.F L m) : ℝ) := Nat.cast_pos.mpr hrad
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx0 : (0 : ℝ) < x := by linarith
    have hreal : ((∏ p ∈ P, p : ℕ) : ℝ) * (Consecutive.rad (Consecutive.F L m) : ℝ)
        ≤ (2 * (m : ℝ)) ^ L := by
      have := hkey.trans hFle
      exact_mod_cast this
    have hlog1 : Real.log ((∏ p ∈ P, p : ℕ) : ℝ)
        + Real.log (Consecutive.rad (Consecutive.F L m) : ℝ) ≤ L * Real.log (2 * (m : ℝ)) := by
      rw [← Real.log_mul hQ0.ne' hr0.ne', ← Real.log_pow]
      exact Real.log_le_log (mul_pos hQ0 hr0) hreal
    have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log m :=
      Real.log_mul (by norm_num) hm0.ne'
    have hQlow : (x ^ δ) ^ P.card ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => ?_)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      exact (hf j hj).2.1.le
    have hlogQ : (P.card : ℝ) * (δ * Real.log x) ≤ Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hQlow
      rwa [Real.log_pow, Real.log_rpow hx0] at this
    have hlogx0 : 0 < Real.log x := Real.log_pos hx1
    have ht0 : 0 ≤ δ * Real.log x := (mul_pos hδ hlogx0).le
    have hcardR : (R : ℝ) + 1 ≤ (P.card : ℝ) := by
      rw [hcardP]
      exact_mod_cast hcon
    have hprod1 : ((R : ℝ) + 1) * (δ * Real.log x) ≤ (P.card : ℝ) * (δ * Real.log x) :=
      mul_le_mul_of_nonneg_right hcardR ht0
    have hR2 : 2 * Real.log x ≤ ((R : ℝ) * δ) * Real.log x :=
      mul_le_mul_of_nonneg_right hR hlogx0.le
    have hN0' := hN0 m (le_trans (le_max_left _ _) hmN)
    have hlogm : Real.log (m : ℝ) ≤ Real.log 3 + Real.log x := by
      rw [← Real.log_mul (by norm_num) hx0.ne']
      exact Real.log_le_log hm0 hmx
    rw [hlog2m] at hlog1
    linarith

-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import JSP777.Local

@[expose] public section

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

variable {k n : ℕ}

def F (k n : ℕ) : ℕ := ∏ i : Fin k, (n + i.val)
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma F_pos (k : ℕ) (hn : 0 < n) : 0 < F k n :=
  prod_pos fun i _ => by omega

lemma rad_pos (m : ℕ) : 0 < rad m :=
  prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_le (k : ℕ) (hn : 0 < n) : radical (terms k n) ≤ log (rad (F k n)) := by
  let M := rad (F k n)
  have hp : 0 < M := rad_pos _
  have hgood (w : FinPlace ℚ) (hw : w.abv (M : ℚ) = 1) :
      ∀ i, w.abv (terms k n i) = 1 := by
    have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
      simpa [w.natCast_mem] using w.abv_eq_one_iff (j : 𝓞 ℚ)
    rintro (_|i)
    · exact map_one _
    apply (h (n+i.val)).mpr
    intro hd
    apply (h _).mp hw
    have hd' : n + i.val ∣ F k n := dvd_prod_of_mem (fun j : Fin k => n+j.val) (mem_univ i)
    exact dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr
      ⟨w.resPrime.property, hd.trans hd', (F_pos k hn).ne'⟩)
  have hlight : Gauge.Light (localRad (terms k n)) := localRad_fin (terms_ne hn)
  have hr := (Gauge.hasMean_arch (P := Place ℚ) (log M)).sub (Gauge.hasMean_log (M : ℚ))
  rw [sub_zero] at hr
  rw [radical_eq_mean]
  refine hlight.hasMean.le hr ?_
  intro v
  cases v with
  | inf w =>
    have hw : w.val (M : ℚ) = M := w.map_natCast M
    simp [localRad_inf, Gauge.arch, hw]
  | fin w =>
    simp only [Gauge.arch, Gauge.isArch_place, Place.not_isInf_fin, ite_false,
      Gauge.abv_place, Place.abv_fin, zero_sub]
    by_cases hw : w.abv (M : ℚ) = 1
    · rw [localRad_eq_zero (by
        intro i j
        exact (hgood w hw i).trans (hgood w hw j).symm), hw, Real.log_one, neg_zero]
    · exact (localRad_le _ _).trans (ShortDivisors.step_bound w hp hw)

lemma local_sum [NeZero k] (hn : 0 < n) (hkn : k ≤ n) (v : Place ℚ) :
    ∃ j : Fin k, ∑ i, lam (terms k n) v i ≤
      (∑ l, lam (terms k n) v (idx j l)) + (k:ℝ) * error k v := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image univ (fun i : Fin k =>
    v.abv (terms k n (some i))) univ_nonempty
  refine ⟨j, ?_⟩
  have he : 0 ≤ error k v := by
    have hp := Nat.factorial_pos k
    cases v with
    | inf w =>
      have hw : w.val (k.factorial : ℚ) = k.factorial := w.map_natCast _
      simp [error, Gauge.arch, hw, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    | fin w =>
      simp only [error, Gauge.arch, Gauge.isArch_place, Place.not_isInf_fin, ite_false,
        Place.abv_fin, zero_sub, neg_nonneg]
      exact Real.log_nonpos (w.abv.nonneg _) (by simpa using w.abv_le_one (k.factorial : 𝓞 ℚ))
  have hu : ∑ i ∈ univ.erase j, lam (terms k n) v (some i) ≤ k * error k v := by
    have hle := sum_le_sum (s := univ.erase j) (fun i hi =>
      off_loss hn hkn v i j (mem_erase.mp hi).1 (hmin i (mem_univ _)))
    rw [sum_const, nsmul_eq_mul] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ he)
    exact_mod_cast (card_le_card (erase_subset j univ)).trans_eq
      (by rw [card_univ, Fintype.card_fin])
  rw [Fintype.sum_option, Fin.sum_univ_two, ← sum_erase_add _ _ hj]
  simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma bound (k : ℕ) [Nontrivial (Fin k)] [NeZero k] (η : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ((k:ℝ)-1-η)*log n ≤ log (rad (F k n)) + A := by
  have e : ∃ E : ℕ, 10 * Fintype.card (Fin 2) ≤ E ∧
      factor (Fin 2) (Option (Fin k)) E ≤ 2 + η := by
    simp only [factor, Fintype.card_fin, Nat.cast_ofNat, add_le_add_iff_left]
    exact ((eventually_ge_atTop _).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const hη)).exists
  obtain ⟨E, hE, hf⟩ := e
  obtain ⟨_, hforms⟩ := uniformFormsBound (Fin 2) (Fin k)
  obtain ⟨P, hp, hd, hb⟩ := hforms _ idx 0 frame E hE
  obtain ⟨C, hc⟩ := hb 1 zero_lt_one
  refine ⟨C * cost 1 ℚ + k * (log 2 + log k.factorial), ?_⟩
  filter_upwards [avoid hp hd, eventually_ge_atTop k, eventually_ge_atTop 1] with n hP hkn hn
  rw [← base_eq k] at hP
  choose sel hsel using local_sum hn hkn
  have h := hc ℚ (terms k n) hP (terms_ne hn) (relation n) sel
  have h₁ := (hasMean_sum_lam (terms k n)).le
    ((light_sum_lam (terms k n) (fun v => idx (sel v))).hasMean.add
      ((error_mean k).const_mul k)) hsel
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h₁
  have h₂ := height_lower (k := k) hn
  have h₃ := mul_le_mul_of_nonneg_right hf (projectiveHeight_nonneg (terms k n))
  have hk : 2 ≤ k := by
    have := Fintype.one_lt_card (α := Fin k)
    rw [Fintype.card_fin] at this
    omega
  have h₄ : 0 ≤ (k:ℝ)-1-η := by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_left h₂ h₄, h, radical_le k hn]

end Consecutive


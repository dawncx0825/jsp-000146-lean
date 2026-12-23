-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import JSP777.Frame

@[expose] public section

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

variable {k n : ℕ}

lemma terms_ne (hn : 0 < n) (i : Option (Fin k)) : terms k n i ≠ 0 := by
  cases i with
  | none => exact one_ne_zero
  | some i => exact Nat.cast_ne_zero.mpr (by omega)

lemma finite_max (w : FinPlace ℚ) :
    (Place.fin w).abvMax (terms k n) = 1 := by
  apply le_antisymm
  · apply Place.abvMax_le _ zero_le_one
    rintro (_ | i)
    · simp [terms]
    · simpa [terms] using w.abv_le_one (↑(n+i.val) : 𝓞 ℚ)
  · simpa [terms] using (Place.fin w).le_abvMax (Set.finite_range (terms k n)) none

lemma height_lower [NeZero k] (hn : 0 < n) : log n ≤ projectiveHeight (terms k n) := by
  refine (Gauge.hasMean_arch (P := Place ℚ) (log n)).le
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (terms k n))) ?_
  rintro (w | w)
  all_goals first
    | simp [Gauge.arch, finite_max]
      done
    | simp only [Gauge.arch, Gauge.isArch_place, Place.isInf_inf, ite_true]
      apply log_le_log (by positivity)
      have hw := (Place.inf w).le_abvMax (Set.finite_range (terms k n)) (some 0)
      change w.val (↑(n+(0 : Fin k).val) : ℚ) ≤ _ at hw
      rw [show w.val (↑(n+(0 : Fin k).val) : ℚ) = (↑(n+(0 : Fin k).val) : ℝ)
        from w.map_natCast _] at hw
      simpa using hw

def error (k : ℕ) (v : Place ℚ) : ℝ :=
  Gauge.arch v (log 2 + log k.factorial) - log (v.abv (k.factorial : ℚ))

lemma error_mean (k : ℕ) :
    Gauge.HasMean (error k) (log 2 + log k.factorial) := by
  unfold error
  simpa only [Gauge.abv_place, sub_zero] using
    (Gauge.hasMean_arch (P := Place ℚ) (log 2 + log k.factorial)).sub
      (Gauge.hasMean_log (k.factorial : ℚ))

/-- Except for a single index of minimal absolute value, the local loss
is bounded by the cost of the fixed pairwise differences. -/
lemma off_loss (hn : 0 < n) (hkn : k ≤ n) (v : Place ℚ) (i j : Fin k) (hne : i ≠ j)
    (hj : v.abv (terms k n (some j)) ≤ v.abv (terms k n (some i))) :
    lam (terms k n) v (some i) ≤ error k v := by
  have hk := Nat.factorial_pos k
  cases v with
  | inf w =>
    have hw (a : ℕ) : w.val (a : ℚ) = a := w.map_natCast a
    have hmax : (Place.inf w).abvMax (terms k n) ≤ 2 * ((n+i.val : ℕ) : ℝ) := by
      apply Place.abvMax_le _ (by positivity)
      rintro (_ | a)
      · simp only [terms, map_one]
        exact_mod_cast (by omega : 1 ≤ 2*(n+i.val))
      · simp only [terms, Place.abv_inf, hw]
        exact_mod_cast (by omega : n + a.val ≤ 2*(n+i.val))
    have hpos := (Place.inf w).le_abvMax (Set.finite_range (terms k n)) none
    simp only [terms, map_one] at hpos
    have h := log_le_log (zero_lt_one.trans_le hpos) hmax
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    simp only [lam, error, terms, Gauge.arch, Gauge.isArch_place, Place.isInf_inf,
      ite_true, Place.abv_inf, hw]
    linarith
  | fin w =>
    have hdiff (a b : Fin k) (hab : b.val < a.val) :
        w.abv (k.factorial : ℚ) ≤ max (w.abv (terms k n (some a))) (w.abv (terms k n (some b))) := by
      have hd : a.val - b.val ∣ k.factorial :=
        Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨u, hu⟩ := hd
      have hu' : w.abv (u : ℚ) ≤ 1 := by simpa using w.abv_le_one (u : 𝓞 ℚ)
      rw [hu, Nat.cast_mul, map_mul]
      refine (mul_le_of_le_one_right (w.abv.nonneg _) hu').trans ?_
      have he : ((a.val - b.val : ℕ) : ℚ) =
          terms k n (some a) + -terms k n (some b) := by
        simp only [terms, Nat.cast_add, Nat.cast_sub hab.le]
        ring
      rw [he]
      have h := (Place.fin w).isNonarchimedean (Place.not_isInf_fin _)
        (terms k n (some a)) (-terms k n (some b))
      simpa only [Place.abv_fin, map_neg, AbsoluteValue.map_neg] using h
    have hi : w.abv (k.factorial : ℚ) ≤ w.abv (terms k n (some i)) := by
      rw [Place.abv_fin] at hj
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h|h
      · exact (hdiff j i h).trans (max_le hj le_rfl)
      · exact (hdiff i j h).trans (max_le le_rfl hj)
    have hl := log_le_log (w.abv.pos (by positivity)) hi
    simp only [lam, error, finite_max, log_one, Gauge.arch, Gauge.isArch_place,
      Place.not_isInf_fin, ite_false, Place.abv_fin, zero_sub, neg_le_neg_iff]
    exact hl

end Consecutive


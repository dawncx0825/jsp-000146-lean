-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField Real
open scoped Classical

namespace ShortDivisors

/-- A finite place is a unit on every divisor of a natural number on which it is a unit. -/
lemma unit_of_dvd (w : FinPlace ℚ) {M a : ℕ} (hw : w.abv (M : ℚ) = 1)
    (ha : a ∣ M) : w.abv (a : ℚ) = 1 := by
  have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
    simpa [w.natCast_mem]
      using w.abv_eq_one_iff (j : 𝓞 ℚ)
  exact (h a).mpr fun hd => (h M).mp hw (hd.trans ha)

lemma step_bound (w : FinPlace ℚ) {M : ℕ} (hM : 0 < M) (hw : w.abv (M : ℚ) ≠ 1) :
    step (Place.fin w) ≤ -log (w.abv (M : ℚ)) := by
  have hmem : (M : 𝓞 ℚ) ∈ w.asIdeal := by
    by_contra hn
    exact hw (by simpa using (w.abv_eq_one_iff _).mpr hn)
  have hle : w.abv (M : ℚ) ≤ w.step⁻¹ := by
    simpa using (w.mem_pow_iff (M : 𝓞 ℚ) 1).mp (by simpa using hmem)
  have hp : 0 < w.abv (M : ℚ) := w.abv.pos (by positivity)
  have h := log_le_log hp hle
  rw [Real.log_inv, FinPlace.step, Real.log_rpow (by exact_mod_cast w.resPrime.property.pos)] at h
  simp only [step, div_eq_mul_inv]
  linarith

/-- Pay for the radical only once at each prime dividing M, via the product formula. -/
lemma radical_le {ι : Type} [Finite ι] (z : ι → ℚ) (h₀ : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, z i ≠ 1) {M : ℕ} (hM : 0 < M)
    (hgood : ∀ w : FinPlace ℚ, w.abv (M : ℚ) = 1 →
      ∀ i, w.abv (z i) = 1 ∧ w.abv (1 - z i) = 1) :
    Gauge.mean (jointRad z) ≤ log M := by
  have hr := (Gauge.hasMean_arch (P := Place ℚ) (log M)).sub
    (Gauge.hasMean_log (M : ℚ))
  rw [sub_zero] at hr
  refine (light_jointRad h₀ h₁).hasMean.le hr ?_
  intro v
  cases v with
  | inf w =>
    have hw : w.val (M : ℚ) = M := w.map_natCast M
    unfold jointRad
    split <;> simp [Gauge.arch, step, hw]
  | fin w =>
    simp only [Gauge.arch, Gauge.isArch_place, Place.not_isInf_fin, ite_false,
      Gauge.abv_place, Place.abv_fin, zero_sub]
    by_cases hw : w.abv (M : ℚ) = 1
    · simp [jointRad, hw, hgood w hw]
    · unfold jointRad
      split
      · exact neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _)
          (by simpa using w.abv_le_one (M : 𝓞 ℚ)))
      · exact step_bound w hM hw

end ShortDivisors


-- Modified for Lean 4.35.0 and the module system. See NOTICE.
-- The exposed definition frame uses shift and shift_comp, so both are public.
module

public import JSP737.Basic
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
public import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget
public import OAI.NumberTheory.ABC.HeightBounds

@[expose] public section

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

open MvPolynomial

def terms (k n : ℕ) : Option (Fin k) → ℚ
  | none => 1
  | some i => ↑(n + i.val)

def idx {k : ℕ} (i : Fin k) : Fin 2 → Option (Fin k) := ![none, some i]

def shift (i : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; i, 1]

lemma shift_comp (i : ℤ) : shift i * shift (-i) = 1 := by
  rw [shift, shift, Matrix.mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

def frame {k : ℕ} (i : Fin k) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨shift (-(i.val : ℤ)), shift i.val, by simpa using shift_comp (-(i.val : ℤ)),
    shift_comp i.val⟩

lemma base_eq (k n : ℕ) [NeZero k] : terms k n ∘ idx 0 = ![1, (n : ℚ)] := by
  funext i
  fin_cases i <;> simp [terms,idx]

lemma relation {k : ℕ} [NeZero k] (n : ℕ) (i : Fin k) :
    ((frame i).val.map (Int.castRingHom ℚ)).mulVec (terms k n ∘ idx i) = terms k n ∘ idx 0 := by
  rw [base_eq]
  funext j
  fin_cases j <;> simp [frame, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_two, idx, terms]

lemma avoid {P : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    ∀ᶠ n : ℕ in atTop, aeval ![1, (n : ℚ)] P ≠ 0 := by
  let Q : Polynomial ℚ := aeval ![(1 : Polynomial ℚ), Polynomial.X] P
  have heq (r : ℚ) : aeval ![1, r] P = Polynomial.eval r Q := by
    have he : (Polynomial.aeval r).comp
        (aeval ![(1 : Polynomial ℚ), Polynomial.X] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ) =
        aeval ![1, r] := by
      ext i
      fin_cases i <;> simp
    rw [← he, AlgHom.comp_apply]
    simp [Q]
  have hq : Q ≠ 0 := by
    intro h
    apply mul_ne_zero hp (X_ne_zero 0)
    apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
    intro x
    rw [map_mul, eval_X, ← aeval_eq_eval]
    rcases eq_or_ne (x 0) 0 with h₀|h₀
    · rw [h₀, mul_zero]
    have hx : x 0 • ![(1:ℚ), x 1 / x 0] = x := by
      funext i
      fin_cases i <;> simp [mul_div_cancel₀ _ h₀]
    nth_rw 1 [← hx]
    rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, heq, h, Polynomial.eval_zero, mul_zero, zero_mul]
  obtain ⟨R, hR⟩ := (Polynomial.finite_setOfPred_isRoot hq).bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hn
  rw [heq]
  exact fun h => hn.not_ge (hR h)

end Consecutive


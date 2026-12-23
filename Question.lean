/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
Adapted from FormalConjectures/ErdosProblems/145.lean.
The proof that there are infinitely many squarefree numbers is inlined.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace StatementReview

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective
    (show Set.Infinite {n : ℕ | Squarefree n} from
      Set.Infinite.mono (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime)).injOn

/-- For each real exponent α ≥ 0, the sum of the α-powers of the gaps between successive
squarefree numbers with left endpoint at most x, divided by x, has a finite real limit. -/
theorem solve145 :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  by sorry

end StatementReview

/-
SPDX-License-Identifier: Apache-2.0
Statement check for Erdős Problem 145 (JSP-000146).

The namespace `Erdos145Check` repeats, verbatim, the definitions `s`, `A` and the statement of
`erdos_145` from Formal Conjectures (FormalConjectures/ErdosProblems/145.lean,
Copyright 2025 The Formal Conjectures Authors, Apache-2.0), in a fresh namespace so that nothing
in this project can shadow them. It is then proved from `Erdos145.erdos_145`.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import Answer

@[expose] public section

namespace Erdos145Check

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

theorem erdos_145 :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  Erdos145.erdos_145

end Erdos145Check

#print axioms Erdos145.erdos_145
#print axioms Erdos145Check.erdos_145

#print axioms StatementReview.solve145

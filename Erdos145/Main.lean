/-
SPDX-License-Identifier: Apache-2.0
See NOTICE for third-party code this file builds on.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import Erdos145.Tail

@[expose] public section

/-!
# Erdős Problem 145

For every `α ≥ 0` the limit `lim_{x→∞} (1/x) ∑_{s_n ≤ x} (s_{n+1} - s_n)^α` exists, where
`s_0 < s_1 < ⋯` are the squarefree numbers.  The final statement is verbatim the one in
`FormalConjectures/ErdosProblems/145.lean` (`Erdos145.erdos_145`).

The assembly below is adapted from `erdos_145_le_two` of Eonwoo Yoo's
`erdos-145-squarefree-gaps-lean` (Apache-2.0), with the quadratic tail bound replaced by the
uniform tail bound for every fixed power (`Erdos145Tail.uniform_power_tail`).
-/

open Filter Finset
open scoped Topology

namespace Erdos145Proof

open Erdos145

theorem erdos_145_of_nonneg {α : ℝ} (_hα0 : 0 ≤ α) :
    ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  classical
  set k : ℕ := ⌈α⌉₊ with hk
  have hαk : α ≤ (k : ℝ) := Nat.le_ceil α
  let F : ℝ → ℝ := fun x => 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α
  apply exists_tendsto_of_cauchy_atTop F
  intro ε hε
  obtain ⟨D, hD1, X₀, hX₀, htail⟩ := Erdos145Tail.uniform_power_tail k (ε / 3) (by linarith)
  have hex_c : ∀ d : ℕ, ∃ c : ℝ,
      Tendsto (fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x) atTop (𝓝 c) :=
    exists_gap_density
  choose c hc using hex_c
  let Fsmall : ℝ → ℝ := fun x =>
    ∑ d ∈ Finset.Ico 1 D, ((((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x) * (d : ℝ) ^ α
  let Lsmall : ℝ := ∑ d ∈ Finset.Ico 1 D, c d * (d : ℝ) ^ α
  have hFsmall_tendsto : Tendsto Fsmall atTop (𝓝 Lsmall) := by
    apply tendsto_finsetSum
    intro d _
    exact (hc d).mul_const _
  let Fbig : ℝ → ℝ := fun x =>
    1 / x * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n), (s (n + 1) - s n : ℝ) ^ α
  have hF_split : ∀ x : ℝ, F x = Fsmall x + Fbig x := by
    intro x
    let Ssmall := (A x).filter (fun n => s (n + 1) - s n < D)
    let Sbig := (A x).filter (fun n => D ≤ s (n + 1) - s n)
    have hpart : A x = Ssmall ∪ Sbig := by
      ext n
      simp only [Ssmall, Sbig, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hlt : s (n + 1) - s n < D
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint Ssmall Sbig := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Ssmall, Sbig, Finset.mem_filter] at h1 h2; omega
    have hcast_gap : ∀ n : ℕ, (s (n + 1) - s n : ℝ) = ((s (n + 1) - s n : ℕ) : ℝ) := fun n => by
      rw [Nat.cast_sub (le_of_lt (s_strictMono (show n < n + 1 by omega)))]
    have hsmall_eq : 1 / x * ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α = Fsmall x := by
      have hfiber : ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α =
          ∑ d ∈ Finset.Ico 1 D, ∑ n ∈ (A x).filter (fun n => s (n + 1) - s n = d), (d : ℝ) ^ α := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => s (n + 1) - s n) (t := Finset.Ico 1 D)]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hfeq : Ssmall.filter (fun n => s (n + 1) - s n = d) =
              (A x).filter (fun n => s (n + 1) - s n = d) := by
            ext n; simp only [Ssmall, Finset.mem_filter]
            constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hdD : d < D := (Finset.mem_Ico.mp hd).2
              exact ⟨⟨h1, by omega⟩, h2⟩
          rw [hfeq]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hcast_gap n, (Finset.mem_filter.mp hn).2]
        · intro n hn
          rw [Finset.mem_filter] at hn
          have hlt := s_strictMono (show n < n + 1 by omega)
          exact Finset.mem_Ico.mpr ⟨by omega, hn.2⟩
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        card_A_filter_gap_eq x d (Finset.mem_Ico.mp hd).1]
      ring
    have hF_eq : F x = 1 / x * ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α + Fbig x := by
      dsimp only [F]
      rw [hpart, Finset.sum_union hdisj, mul_add]
    rw [hF_eq, hsmall_eq]
  have hFbig_bound : ∀ x : ℝ, X₀ ≤ x → 0 ≤ Fbig x ∧ Fbig x ≤ ε / 3 := by
    intro x hx
    have h1x : (0 : ℝ) ≤ 1 / x := div_nonneg zero_le_one (by linarith)
    have hcast_gap : ∀ n : ℕ, (s (n + 1) - s n : ℝ) = ((s (n + 1) - s n : ℕ) : ℝ) := fun n => by
      rw [Nat.cast_sub (le_of_lt (s_strictMono (show n < n + 1 by omega)))]
    constructor
    · dsimp [Fbig]
      apply mul_nonneg h1x
      apply Finset.sum_nonneg
      intro n _
      rw [hcast_gap n]
      positivity
    · have hle : Fbig x ≤ 1 / x * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n),
          ((s (n + 1) - s n : ℕ) : ℝ) ^ k := by
        dsimp [Fbig]
        apply mul_le_mul_of_nonneg_left _ h1x
        apply Finset.sum_le_sum
        intro n _
        rw [hcast_gap n]
        have h1 : (1 : ℝ) ≤ ((s (n + 1) - s n : ℕ) : ℝ) := by
          have := s_strictMono (show n < n + 1 by omega)
          exact_mod_cast (by omega : 1 ≤ s (n + 1) - s n)
        calc
          ((s (n + 1) - s n : ℕ) : ℝ) ^ α
              ≤ ((s (n + 1) - s n : ℕ) : ℝ) ^ (k : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 hαk
          _ = ((s (n + 1) - s n : ℕ) : ℝ) ^ (k : ℕ) := Real.rpow_natCast _ k
      exact hle.trans (htail x hx)
  rw [Metric.tendsto_atTop] at hFsmall_tendsto
  obtain ⟨X₁, hX₁⟩ := hFsmall_tendsto (ε / 6) (by linarith)
  refine ⟨max X₁ X₀, fun x₁ hx₁ x₂ hx₂ => ?_⟩
  have hb1 := hFbig_bound x₁ (le_trans (le_max_right _ _) hx₁)
  have hb2 := hFbig_bound x₂ (le_trans (le_max_right _ _) hx₂)
  have hc1 := hX₁ x₁ (le_trans (le_max_left _ _) hx₁)
  have hc2 := hX₁ x₂ (le_trans (le_max_left _ _) hx₂)
  rw [Real.dist_eq] at hc1 hc2
  rw [hF_split x₁, hF_split x₂]
  have hsmall_diff : |Fsmall x₁ - Fsmall x₂| < ε / 3 := by
    calc
      |Fsmall x₁ - Fsmall x₂| = |(Fsmall x₁ - Lsmall) - (Fsmall x₂ - Lsmall)| := by ring_nf
      _ ≤ |Fsmall x₁ - Lsmall| + |Fsmall x₂ - Lsmall| := abs_sub _ _
      _ < ε / 6 + ε / 6 := add_lt_add hc1 hc2
      _ = ε / 3 := by ring
  have hbig_diff : |Fbig x₁ - Fbig x₂| ≤ ε / 3 := by
    rw [abs_le]; constructor <;> linarith
  calc
    |(Fsmall x₁ + Fbig x₁) - (Fsmall x₂ + Fbig x₂)|
        = |(Fsmall x₁ - Fsmall x₂) + (Fbig x₁ - Fbig x₂)| := by ring_nf
    _ ≤ |Fsmall x₁ - Fsmall x₂| + |Fbig x₁ - Fbig x₂| := abs_add_le _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

end Erdos145Proof

namespace Erdos145

theorem erdos_145 :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  fun _ hα => Erdos145Proof.erdos_145_of_nonneg hα

end Erdos145

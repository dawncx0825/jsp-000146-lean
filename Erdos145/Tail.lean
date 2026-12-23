/-
SPDX-License-Identifier: Apache-2.0
See NOTICE for third-party code this file builds on.
-/
-- Modified for Lean 4.35.0 and the module system. See NOTICE.
module

public import Erdos145.Block
public import Erdos145.MidCount
public import Erdos145.CountDyadic

@[expose] public section

/-!
# Uniform tail bound for every fixed power of the gaps

Assembles `block_bound` (abc, via the Langevin bound), `mid_count` and `count_dyadic` over
dyadic ranges of gap length.
-/

open Filter Finset Real
open scoped Classical

namespace Erdos145Tail

open Erdos145 Erdos145Proof

/-- The contribution of one dyadic level `[2^i, 2^(i+1))` of `K = gap - 1`. -/
lemma level_sum_le (x Z : ℝ) (hx : 1 ≤ x) (hZ : 1 ≤ Z) (k i : ℕ) (hT : 2048 ≤ 2 ^ i)
    (hTJ : 8 * (k + 2) ≤ 2 ^ i) (X : Finset ℕ)
    (hX : ∀ n ∈ X, (s n : ℝ) ≤ x ∧ 2 ^ i ≤ s (n + 1) - s n - 1 ∧
      s (n + 1) - s n - 1 < 2 * 2 ^ i ∧
      ((2 ^ i : ℕ) : ℝ) / 4 ≤ ((Finset.Icc 1 (s (n + 1) - s n - 1)).filter (fun h => ∃ p : ℕ,
        p.Prime ∧ (s (n + 1) - s n - 1) / 16 < p ∧ (p : ℝ) ≤ Z ∧ p ^ 2 ∣ s n + h)).card) :
    ∑ n ∈ X, ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤
      2 ^ k * ((k + 2).factorial : ℝ) * 512 ^ (k + 2) * x * (1 / 4) ^ i +
        2 ^ k * ((k + 2).factorial : ℝ) * 16 ^ (k + 2) * ((2 : ℝ) ^ i) ^ k * Z ^ (k + 2) := by
  have hcard := count_dyadic x Z hx hZ (2 ^ i) (k + 2) hT hTJ X hX
  have hterm : ∀ n ∈ X, ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤ (2 * (2 : ℝ) ^ i) ^ k := by
    intro n hn
    obtain ⟨_, _, h2, _⟩ := hX n hn
    have hg : s (n + 1) - s n ≤ 2 * 2 ^ i := by omega
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hg
  calc ∑ n ∈ X, ((s (n + 1) - s n : ℕ) : ℝ) ^ k
      ≤ ∑ _n ∈ X, (2 * (2 : ℝ) ^ i) ^ k := Finset.sum_le_sum hterm
    _ = (X.card : ℝ) * (2 * (2 : ℝ) ^ i) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((k + 2).factorial : ℝ) * (8 / ((2 ^ i : ℕ) : ℝ)) ^ (k + 2) *
          (x * 64 ^ (k + 2) + (2 * ((2 ^ i : ℕ) : ℝ) * Z) ^ (k + 2))) *
          (2 * (2 : ℝ) ^ i) ^ k := by gcongr
    _ = _ := by
      have hpos : (0 : ℝ) < 2 ^ i := by positivity
      rw [show (512 : ℝ) = 8 * 64 by norm_num, show (16 : ℝ) = 2 * 8 by norm_num,
        mul_pow (8 : ℝ) 64, mul_pow (2 : ℝ) 8]
      rw [show ((1 : ℝ) / 4) ^ i = 1 / ((2 : ℝ) ^ i) ^ 2 by
        rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num]
      push_cast
      generalize (2 : ℝ) ^ i = T at hpos ⊢
      have hT0 : T ≠ 0 := hpos.ne'
      rw [div_pow, mul_pow, mul_pow, mul_pow, pow_add T k 2]
      field_simp

theorem uniform_power_tail (k : ℕ) :
    ∀ ε > 0, ∃ D : ℕ, 1 ≤ D ∧ ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (1 / x) * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤ ε := by
  intro ε hε
  -- parameters
  set δ : ℝ := 1 / (4 * (2 * (k : ℝ) + 3)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδ3 : δ * (2 * (k : ℝ) + 3) = 1 / 4 := by
    rw [hδdef]; field_simp
  set R : ℕ := 8 * (2 * k + 3) with hRdef
  set L : ℕ := 64 * R with hLdef
  have hRδ : 2 ≤ (R : ℝ) * δ := by
    rw [hRdef, hδdef]; push_cast
    rw [show (8 * (2 * (k : ℝ) + 3)) * (1 / (4 * (2 * (k : ℝ) + 3))) = 2 by field_simp; ring]
  have hL2 : 2 ≤ L := by rw [hLdef, hRdef]; omega
  have hblock := block_bound δ hδpos R L hRδ hL2
  -- constants
  set A1 : ℝ := 2 ^ k * ((k + 2).factorial : ℝ) * 512 ^ (k + 2) with hA1
  set A2 : ℝ := 2 ^ k * ((k + 2).factorial : ℝ) * 16 ^ (k + 2) with hA2
  have hA1pos : 0 < A1 := by rw [hA1]; positivity
  have hA2pos : 0 < A2 := by rw [hA2]; positivity
  -- the starting dyadic level
  have hgeo : Tendsto (fun i : ℕ => ((1 : ℝ) / 4) ^ i) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨i1, hi1⟩ := (eventually_atTop.mp
    (hgeo.eventually (ge_mem_nhds (show (0 : ℝ) < ε / (4 * A1) by positivity))))
  set i0 : ℕ := max i1 (2048 + 8 * (k + 2) + L + 64) with hi0
  have hi0big : 2048 + 8 * (k + 2) + L + 64 ≤ 2 ^ i0 :=
    le_trans (le_max_right _ _) (Nat.lt_two_pow_self).le
  have hi0geo : ((1 : ℝ) / 4) ^ i0 ≤ ε / (4 * A1) := hi1 i0 (le_max_left _ _)
  clear_value i0 R L
  refine ⟨2 ^ i0 + 1, by omega, ?_⟩
  -- the threshold in x
  have hpow : Tendsto (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, 17 * A2 * 16 ^ k * x ^ (-(3 / 4 : ℝ)) ≤ ε / 2 := by
    have h := hpow.const_mul (17 * A2 * 16 ^ k)
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).mono fun x hx => by simpa [mul_assoc] using hx
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hblock.and hev)
  refine ⟨max X₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  obtain ⟨hblk, hsmall⟩ := hX₁ x (le_trans (le_max_left _ _) hx)
  set Z : ℝ := x ^ δ with hZdef
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hx1 hδpos.le
  set S := (A x).filter (fun n => 2 ^ i0 + 1 ≤ s (n + 1) - s n) with hSdef
  set M : ℕ := ⌊16 * Z⌋₊ + 1 with hMdef
  -- facts about each large gap
  have hfacts : ∀ n ∈ S, (s n : ℝ) ≤ x ∧ 2 ^ i0 ≤ s (n + 1) - s n - 1 ∧
      s n + (s (n + 1) - s n - 1) ≤ 2 * s n ∧
      ((s (n + 1) - s n - 1 : ℕ) : ℝ) / 4 ≤ ((Finset.Icc 1 (s (n + 1) - s n - 1)).filter
        (fun h => ∃ p : ℕ, p.Prime ∧ (s (n + 1) - s n - 1) / 16 < p ∧ (p : ℝ) ≤ Z ∧
          p ^ 2 ∣ s n + h)).card := by
    intro n hn
    rw [hSdef, Finset.mem_filter, mem_A_iff] at hn
    obtain ⟨hnA, hnD⟩ := hn
    have hsx : (s n : ℝ) ≤ x := le_trans (by exact_mod_cast hnA) (Nat.floor_le hxpos.le)
    have h2 := s_succ_le_two_mul n
    have hlt := s_strictMono (show n < n + 1 by omega)
    refine ⟨hsx, by omega, by omega, ?_⟩
    have hK64 : 64 ≤ s (n + 1) - s n - 1 := by omega
    have hKL : L ≤ s (n + 1) - s n - 1 := by omega
    have h3x : (s n : ℝ) + ((s (n + 1) - s n - 1 : ℕ) : ℝ) ≤ 3 * x := by
      have : s n + (s (n + 1) - s n - 1) ≤ 2 * s n := by omega
      have : ((s n + (s (n + 1) - s n - 1) : ℕ) : ℝ) ≤ 2 * (s n : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    exact mid_count x δ R L (by rw [hLdef]) (by omega) hblk n (s (n + 1) - s n - 1) rfl hKL hK64 h3x
  -- the dyadic level of a gap
  have hlvl : ∀ n ∈ S, i0 ≤ Nat.log 2 (s (n + 1) - s n - 1) ∧
      2 ^ Nat.log 2 (s (n + 1) - s n - 1) ≤ s (n + 1) - s n - 1 ∧
      s (n + 1) - s n - 1 < 2 * 2 ^ Nat.log 2 (s (n + 1) - s n - 1) ∧
      ((2 ^ Nat.log 2 (s (n + 1) - s n - 1) : ℕ) : ℝ) < 16 * Z := by
    intro n hn
    obtain ⟨_, hK, _, hcnt⟩ := hfacts n hn
    have hK0 : s (n + 1) - s n - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := i0); omega
    have hle := Nat.pow_log_le_self 2 hK0
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (s (n + 1) - s n - 1)
    rw [pow_succ] at hlt
    refine ⟨Nat.le_log_of_pow_le (by norm_num) hK, hle, by omega, ?_⟩
    -- a prime `p` with `K / 16 < p ≤ Z` exists
    have hK64 : 2048 ≤ s (n + 1) - s n - 1 := le_trans (by omega) hK
    have hpos : (0 : ℝ) < ((Finset.Icc 1 (s (n + 1) - s n - 1)).filter
        (fun h => ∃ p : ℕ, p.Prime ∧ (s (n + 1) - s n - 1) / 16 < p ∧ (p : ℝ) ≤ Z ∧
          p ^ 2 ∣ s n + h)).card := by
      have : (2048 : ℝ) ≤ ((s (n + 1) - s n - 1 : ℕ) : ℝ) := by exact_mod_cast hK64
      linarith
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨p, -, hp16, hpZ, -⟩ := (Finset.mem_filter.mp hh).2
    have hKp : s (n + 1) - s n - 1 < 16 * p := by omega
    have hKp' : ((s (n + 1) - s n - 1 : ℕ) : ℝ) < 16 * (p : ℝ) := by exact_mod_cast hKp
    have : ((2 ^ Nat.log 2 (s (n + 1) - s n - 1) : ℕ) : ℝ) ≤ ((s (n + 1) - s n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    linarith
  have hmaps : ∀ n ∈ S, Nat.log 2 (s (n + 1) - s n - 1) ∈ Finset.Ico i0 M := by
    intro n hn
    obtain ⟨h1, -, -, h4⟩ := hlvl n hn
    refine Finset.mem_Ico.mpr ⟨h1, ?_⟩
    rw [hMdef, Nat.lt_succ_iff]
    apply Nat.le_floor
    have : (Nat.log 2 (s (n + 1) - s n - 1) : ℝ) <
        ((2 ^ Nat.log 2 (s (n + 1) - s n - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    linarith
  -- per-level bound
  have hlevel : ∀ i ∈ Finset.Ico i0 M,
      ∑ n ∈ S.filter (fun n => Nat.log 2 (s (n + 1) - s n - 1) = i),
          ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤
        A1 * x * (1 / 4) ^ i + A2 * (16 * Z) ^ k * Z ^ (k + 2) := by
    intro i hi
    have hi0i : i0 ≤ i := (Finset.mem_Ico.mp hi).1
    have h2i : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi0i
    rcases (S.filter (fun n => Nat.log 2 (s (n + 1) - s n - 1) = i)).eq_empty_or_nonempty with
      hE | ⟨m, hm⟩
    · rw [hE, Finset.sum_empty]; positivity
    obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
    have hTZ : ((2 : ℝ) ^ i) < 16 * Z := by
      have := (hlvl m hmS).2.2.2
      rw [hmi] at this; exact_mod_cast this
    have hb := level_sum_le x Z hx1 hZ1 k i (by omega) (by omega)
      (S.filter (fun n => Nat.log 2 (s (n + 1) - s n - 1) = i)) (by
        intro n hn
        obtain ⟨hnS, hni⟩ := Finset.mem_filter.mp hn
        obtain ⟨hsx, -, -, hcnt⟩ := hfacts n hnS
        obtain ⟨-, h2, h3, -⟩ := hlvl n hnS
        rw [hni] at h2 h3
        refine ⟨hsx, h2, h3, le_trans ?_ hcnt⟩
        have : ((2 ^ i : ℕ) : ℝ) ≤ ((s (n + 1) - s n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith)
    refine hb.trans ?_
    rw [hA1, hA2]
    gcongr
  -- assemble
  have hsplit : ∑ n ∈ S, ((s (n + 1) - s n : ℕ) : ℝ) ^ k =
      ∑ i ∈ Finset.Ico i0 M, ∑ n ∈ S.filter (fun n => Nat.log 2 (s (n + 1) - s n - 1) = i),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ k :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hgeom : ∑ i ∈ Finset.Ico i0 M, ((1 : ℝ) / 4) ^ i ≤ ε / (3 * A1) := by
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    calc ((1 : ℝ) / 4) ^ i0 ≤ ε / (4 * A1) := hi0geo
      _ = ε / (3 * A1) * (1 - 1 / 4) := by field_simp; ring
  have hMZ : (M : ℝ) ≤ 17 * Z := by
    rw [hMdef]; push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 16 * Z by positivity)
    linarith
  have hZpow : Z ^ k * Z ^ (k + 2) * Z = x ^ (1 / 4 : ℝ) := by
    rw [← pow_add, ← pow_succ, hZdef, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    congr 1
    push_cast
    linarith [hδ3]
  have hx14 : x ^ (1 / 4 : ℝ) = x ^ (-(3 / 4 : ℝ)) * x := by
    rw [← Real.rpow_add_one hxpos.ne']; norm_num
  have htotal : ∑ n ∈ S, ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤ ε * x := by
    rw [hsplit]
    calc ∑ i ∈ Finset.Ico i0 M, ∑ n ∈ S.filter (fun n => Nat.log 2 (s (n + 1) - s n - 1) = i),
          ((s (n + 1) - s n : ℕ) : ℝ) ^ k
        ≤ ∑ i ∈ Finset.Ico i0 M, (A1 * x * (1 / 4) ^ i + A2 * (16 * Z) ^ k * Z ^ (k + 2)) :=
          Finset.sum_le_sum hlevel
      _ = A1 * x * ∑ i ∈ Finset.Ico i0 M, ((1 : ℝ) / 4) ^ i +
            ((Finset.Ico i0 M).card : ℝ) * (A2 * (16 * Z) ^ k * Z ^ (k + 2)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ A1 * x * (ε / (3 * A1)) + (17 * Z) * (A2 * (16 * Z) ^ k * Z ^ (k + 2)) := by
          gcongr
          · have hc : ((Finset.Ico i0 M).card : ℝ) ≤ M := by
              rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
            exact hc.trans hMZ
      _ = ε / 3 * x + 17 * A2 * 16 ^ k * (Z ^ k * Z ^ (k + 2) * Z) := by
          field_simp; ring
      _ ≤ ε / 3 * x + ε / 2 * x := by
          rw [hZpow, hx14]
          have := mul_le_mul_of_nonneg_right hsmall hxpos.le
          nlinarith
      _ ≤ ε * x := by nlinarith
  rw [hSdef] at htotal
  calc 1 / x * ∑ n ∈ (A x).filter (fun n => 2 ^ i0 + 1 ≤ s (n + 1) - s n),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ k ≤ 1 / x * (ε * x) := by gcongr
    _ = ε := by field_simp

end Erdos145Tail

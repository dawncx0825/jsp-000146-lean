# Erdős Problem 145 (JSP-000146) in Lean 4

A complete Lean 4 proof of the Formal Conjectures statement `Erdos145.erdos_145`: for every real
α ≥ 0, the limit of (1/x) Σ_{s_n ≤ x} (s_{n+1} − s_n)^α exists, where s_0 < s_1 < … are the
squarefree numbers. No hypotheses. The only axioms used are `propext`, `Classical.choice` and
`Quot.sound`.

* Target theorem: `Erdos145.erdos_145` in `Erdos145/Main.lean`.
* Statement check: `Verify145.lean` repeats the Formal Conjectures definitions and statement
  verbatim in a fresh namespace and proves it from `Erdos145.erdos_145`.
* Mathematical write-up matching the Lean proof: [`PROOF.md`](PROOF.md).

## How the proof goes

1. Erdős's 1951 reduction (fixed-gap densities plus a Cauchy argument) reduces the problem to a
   uniform bound on the tail Σ_{g_n ≥ D} g_n^k for each integer k (`Erdos145/Main.lean`).
2. The tail bound (`Erdos145/Tail.lean`, `uniform_power_tail`) comes from:
   * `Block.lean`: by the abc-strength radical bound for products of consecutive integers,
     a block of L consecutive integers below 3x has at most R entries divisible by p² with
     p > x^δ;
   * `MidCount.lean`: hence a long gap has at least K/4 positions divisible by p² with
     K/16 < p ≤ x^δ;
   * `Comb.lean`, `CountDyadic.lean`: double counting and the Chinese remainder theorem bound the
     number of such gaps in each dyadic range.

The radical bound is proved in Lean in openai/math (Vojta's linear-forms result) and specialised
to consecutive integers in `JSP777/Bound.lean` by Peilin Liu. See `NOTICE` for all third-party
code and credits.

## Build

Lean `v4.34.1` (`lean-toolchain`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
(`lake-manifest.json`).

```bash
lake exe cache get
lake build Erdos145
lake env lean Verify145.lean
```

Expected output of the last command:

```
'Erdos145.erdos_145' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos145Check.erdos_145' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

Apache-2.0 (see `LICENSE` and `NOTICE`).

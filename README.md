# Moments of gaps between squarefree numbers (Erdős 145)

This is a Lean 4.35.0 port of the [JSP-000146 proof](https://github.com/dawncx0825/jsp-000146-lean/tree/1d8dfeb93fc4b2135e1076cdbef748bf826623bb).
For every real α ≥ 0 it proves that the sum of the α-powers of the gaps between
consecutive squarefree integers with left endpoint at most x, divided by x,
has a finite limit as the real number x tends to positive infinity. In
particular a gap crossing x is counted. No ABC hypothesis is assumed.

- [Question.lean](Question.lean) gives the comparison target using Mathlib alone.
  Its single placeholder is intentional.
- [Answer.lean](Answer.lean) proves the target `StatementReview.solve145` by
  applying `Erdos145.erdos_145` from [Main.lean](Erdos145/Main.lean).
- [PROOF.md](PROOF.md) is the original mathematical account. Its build references
  apply to the earlier version. The current build is described below.
- [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) give source credits.
  Eonwoo Yoo supplied the low-moment proof and fixed-gap machinery.
  The present proof for arbitrary exponents uses a radical estimate for blocks
  of consecutive integers and a counting argument for medium prime squares.
  An [earlier registry entry by dumbjack](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000067)
  treats the full range via classical ABC. We make no priority claim.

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

## Reproduce the build and check the statement

Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
are pinned in the project. The first build compiles the vendored proof dependencies.

```bash
lake exe cache get
lake build Question Answer
lake env lean Verify145.lean
```

The statement check also restates the original Formal Conjectures definition
using `Nat.squarefree_infinite`. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. See [comparator.json](comparator.json)
for the exact target. The Actions workflow calls the public Palomar verifier
for mechanical preflight only. Preflight does not register a submission.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

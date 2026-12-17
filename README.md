# Rectangular cut-rank defects

Lean 4 proofs for Chris Heddon's *Phase Transitions, Re-Entrant Dimension Cutoffs, and Weighted Attainment for the Planar Cut-Rank Integral on Rectangles and the Unit Square* (Paper 2).

For a $2:1$ rectangle, the size-two wire pair gives a sharp upper bound on the two-input spectral defect **exactly when $d = 2$ or $d \ge 23$**. Here $d$ bounds the dimension at each of the four sites. In every intermediate dimension, $3 \le d \le 22$, an explicit size-three wire pair exceeds the benchmark by more than $1/10{,}000$ nat. The classification holds over every field.

## Background and contributions

OpenAI's [tensor geometry preprints](https://github.com/openai/math), *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026) and *Arithmetic tensor geometry* (December 12, 2026), study the planar cut-rank integral. It averages log flattening ranks over geometric cuts. Different summands can dominate different cuts, so the integral can fail direct-sum additivity.

Chris Heddon's [Paper 1, `hexagon:2612.02431`](https://hexagonmath.org/2612.02431) ([Lean proofs](https://github.com/9mdlr975/square-cut-rank-defects)) established the uniform unit-square theory. It gives the exact max defect for $m \ge 3$ summands and the spectral supremum $F(d)$ for $d \ge 6$. Every finite unweighted sum falls strictly below $F(d)$.

Paper 2 extends this theory in two directions.

- **Rectangles.** At aspect $4/3$, the spectral curve has no continuous choice of maximizer on $[\log 2,\log 45]$. At this aspect in dimension two, $\{P,Z\}$ maximizes the max defect and $\{P,Q\}$ maximizes the spectral defect. As the aspect ratio increases from one, the binary max defect has seven transitions, with maximizing profiles in the order $A,B,C,D,C,E,F,C$. The paper also proves large-budget spectral asymptotics for every $R>1$ and the re-entrant cutoff at $R=2$.
- **Weighted unit squares.** For every $d \ge 6$, the minimum number of blocks needed to attain $F(d)$ is **four** with arbitrary positive real weights and **six** with at most two distinct positive weights. The proofs give explicit arrays in both cases and rule out attainment when all weight ratios are rational.

The library also gives a direct proof of Paper 1's two-summand rigidity and extends its even-count transition from rank profiles to arrays over arbitrary fields. The even-count theorem leaves $(d,m)=(6,4)$ outside its stated ranges.

## Reproduce the verification

Install Lean through Elan. From the repository root, run

```sh
lake exe cache get && ./verify.sh
```

The [verification script](verify.sh) scans the Lean sources and Lake settings, runs `lake build` and executes `lake env lean VerifyAxioms.lean`. It checks that the root imports every library module and compares the theorem inventory with the [axiom reports](VerifyAxioms.lean). For an independent kernel replay, run

```sh
lake env leanchecker -v RectCutRank
```

| Check | Result |
| --- | --- |
| Lean | `4.34.1` |
| Mathlib | `d13f23b7` (full revision `d13f23b723b8a846827a245b89c10fc7d3f11612`) |
| Kernel replay | 86 modules (1 root, 4 specification, 81 proof) |
| Lean source | 10,631 lines including comments and blank lines (10,017 library and 614 audit) |
| Named theorem audit | 393 distinct declarations, 430 `#print axioms` reports |
| Full inventory | 1,001 theorem and definition entries in proof modules, 149 in the remaining modules |
| Proof checks | 0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 `maxHeartbeats` overrides |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` |

Some equation lemmas occur in several modules, so the report count exceeds the number of distinct names. Every result in Table 6 uses exactly the three listed axioms. Supporting declarations may use fewer.

## Theorem map

Import `RectCutRank` to use the complete library. The [definitions](RectCutRank/Spec/Defs.lean) fix the order of the six cuts, the rectangular weights and the defect functionals. The links below follow Section 7, Table 6 of the paper.

| Result | Lean declaration |
| --- | --- |
| Discontinuous maximizer at $4/3$ | [`Proof.DiscontinuousOptimizerFourThirds`](RectCutRank/Proof/Transition.lean#L26) |
| Distinct binary optima at $4/3$ | [`Proof.FourThirdsBinaryDuel`](RectCutRank/Proof/BinaryDuel.lean#L64) |
| Seven binary phase transitions | [`Proof.BinarySevenTransitions`](RectCutRank/Proof/BinaryTransitions.lean#L7) |
| Spectral asymptotics for $R>1$ | [`Proof.RectangleSpectralAsymptotics`](RectCutRank/Proof/Asymptotics.lean#L21) |
| Re-entrant cutoff at $R=2$ | [`RectCutRank.AspectTwo.aspectTwo_cutoff_iff_ge_2`](RectCutRank/Proof/AspectTwo.lean#L121) |
| Value of the size-two wire pair | [`RectCutRank.AspectTwo.aspectTwo_wire_value`](RectCutRank/Proof/AspectTwo.lean#L23) |
| Exact counterexample range | [`RectCutRank.AspectTwo.aspectTwo_counterexample_iff_ge_2`](RectCutRank/Proof/AspectTwo.lean#L134) |
| Sharp threshold for all larger dimensions | [`RectCutRank.AspectTwo.aspectTwo_sharp_cutoff_all_d_ge_2`](RectCutRank/Proof/AspectTwo.lean#L148) |
| Isolated optimum at $d=2$ | [`RectCutRank.AspectTwo.aspectTwo_binary`](RectCutRank/Proof/AspectTwo.lean#L46) |
| Size-three witnesses for $3 \le d \le 22$ | [`RectCutRank.AspectTwo.aspectTwo_below_23_from_3`](RectCutRank/Proof/AspectTwo.lean#L69) |
| Sharp bound and relaxation gap for $d \ge 23$ | [`RectCutRank.AspectTwo.aspectTwo_sharp_cutoff_23`](RectCutRank/Proof/AspectTwo.lean#L93) |
| Two-summand rigidity on the square | [`Proof.SquarePair.square_two_summand_optimum`](RectCutRank/Proof/Uniform/Pair.lean#L382) |
| Uniform even-count transition | [`Proof.EvenSquareDimensionSixTransition`](RectCutRank/Proof/EvenSquare.lean#L9) |
| Four-block construction | [`Proof.Square.four`](RectCutRank/Proof/Witnesses.lean#L37) |
| Lower bound of four blocks | [`Proof.Square.strict_below_four`](RectCutRank/Proof/WeightedSquare.lean#L50) |
| Six-block construction with two weights | [`Proof.Square.six`](RectCutRank/Proof/Witnesses.lean#L19) |
| Lower bound of six blocks with two weights | [`Proof.Square.strict_below_six_two_weights`](RectCutRank/Proof/WeightedSquare.lean#L62) |
| Weighted maximum and rational-ratio exclusion | [`Proof.WeightedSquareMinBlocksAndRationalExclusion`](RectCutRank/Proof/WeightedSquare.lean#L78) |

## License

[MIT License](LICENSE). Copyright 2026 Chris Heddon.

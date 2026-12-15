# Two short proofs of the upper bound R(3,6) ≤ 18 — Lean formalization

**Verified:** both route-specific upper-bound theorems passed Lean compilation and the axiom audit on 15 December 2026.

Paper: Wang Mite, *Two Short Proofs of the Upper Bound R(3,6) ≤ 18: Red-Edge Matching and X-Line Capacity*, author manuscript V1.1. [Hexagon 2612.02300v1](https://hexagonmath.org/2612.02300v1) · [Paper and source](https://mandolin.github.io/mandolin-maths-base/ramsey/r36/two-short-proofs.html).

The bound (and the exact Ramsey number) is classical. This repository formalizes two specific proof mechanisms; it does not claim a first proof or first formalization of the numerical value. The original X-line route grew out of the author's independent pen-and-paper work; the red-edge matching route was simplified through iterative collaboration with ChatGPT. The Lean development also used AI assistance.

## Verified declarations

| Route | Lean declaration | Statement |
|---|---|---|
| Red-edge three-matching (M1–M2) | [`R36Paper.upper_matching`](R36Paper/MatchingGraph.lean) | `RamseyProp 3 6 18` |
| X-line capacity (X1–X4) | [`R36Paper.upper_xline`](R36Paper/XLine.lean) | `RamseyProp 3 6 18` |

Verified source commit: [`2e2554d2f285335387be1a3badf8ea6e79aa0936`](https://github.com/mandolin/mandolin-maths-r36-lean/commit/2e2554d2f285335387be1a3badf8ea6e79aa0936).
[Successful CI run #11](https://github.com/mandolin/mandolin-maths-r36-lean/actions/runs/49524109965).
The audit checked 231 declarations under `R36Paper`; all were within the allowlist `propext`, `Classical.choice`, `Quot.sound`. Both final declarations have exactly those three axiom dependencies. No `sorryAx`, added axioms or native decision shortcut is used for either upper bound. See [VERIFICATION_TASKS.md](VERIFICATION_TASKS.md) for detailed correspondence and external verification tasks.

## Proof architecture and attribution

- [`R36Paper.Common`](R36Paper/Common.lean): graph hypotheses, low-order Ramsey bounds, five-regularity, codegrees and the number/existence of codegree-one nonedges. Common prerequisites are adapted with attribution from Mayank Kejriwal, [pinned source](https://github.com/mayankkejriwal/small-ramsey-lean/blob/8b95565298eb8dc503310ae7ba4ee92bc1373f85/SmallRamsey/RamseyR36.lean) (MIT; see [THIRD_PARTY_LICENSE](THIRD_PARTY_LICENSE)). The five-regularity reduction is the equivalent upstream argument rather than a line-by-line transcription of Paper I L2.
- [`R36Paper.Matching`](R36Paper/Matching.lean) and [`R36Paper.MatchingGraph`](R36Paper/MatchingGraph.lean): exactly three cross-block matching edges, independent transversal and the two final black-six contradictions, followed by the end-to-end graph theorem.
- [`R36Paper.XLine`](R36Paper/XLine.lean): two black four-cliques, singleton-target injection, joint capacity eight, actual seven-vertex degree sum and edge bound six, a disjoint edge and a two-regular triangle-free five-vertex block (the five-cycle), and the auxiliary ninth-vertex lift. The local X3 lemma uses a degree-one argument instead of the paper's shortest-odd-cycle argument; it establishes the structural properties needed for X4 without enumeration. X4 retains the paper's auxiliary-point proof.
- The route modules do not import or invoke each other's completions. Their shared import `SmallRamsey.RamseySearch` reaches `RamseySmall`, `Ramsey`, and Mathlib, not `RamseyR36`. The upstream completed R(3,6) theorem is not imported or used. The MIT notice retains upstream wording about witness files; no such witness datasets are included here.

The Lean verification here concerns the **upper bound**. The paper also describes a known 17-vertex lower-bound witness, which is not part of these route-specific formalizations.

## Reproduce

With Elan installed, use the committed Lean toolchain and Lake manifest (Lean 4.36.0, pinned Mathlib and upstream Ramsey dependency). On the verified commit:

```sh
git clone https://github.com/mandolin/mandolin-maths-r36-lean.git
cd mandolin-maths-r36-lean
git checkout 2e2554d2f285335387be1a3badf8ea6e79aa0936
lake exe cache get
lake build
```

Avoid updating the dependency lock when reproducing the archived result. The GitHub workflow rejects proof placeholders or added axioms in project source and runs an axiom audit of the namespace. To see the final axiom reports, run `lake env lean R36Paper/MatchingGraph.lean` and `lake env lean R36Paper/XLine.lean`.

External platform verification (Palomar / Prove2Me) is a separate step; a successful GitHub Actions build does not imply acceptance by either platform.

## License

Original repository contributions: Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). Adapted third-party code retains its MIT notice in [THIRD_PARTY_LICENSE](THIRD_PARTY_LICENSE). The manuscript and other upstream dependencies have their own stated licenses.

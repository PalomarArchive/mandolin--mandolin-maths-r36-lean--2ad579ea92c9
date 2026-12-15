# Two short proofs of the upper bound R(3,6) ≤ 18 — Lean development

Author manuscript V1.1 (2026-12-15), [Hexagon 2612.02300v1](https://hexagonmath.org/2612.02300v1), published 2026-12-15. [Paper and source](https://mandolin.github.io/mandolin-maths-base/ramsey/r36/two-short-proofs.html).

**Private development, v0.1; NOT yet a verified formalization of either entire route.** The initial declarations are proof attempts; CI must check them. The exact value is classical, and other formalizations exist. This project aims to verify the two specific completions in the paper, not to claim the first formalization of R(3,6).

## Design

- `R36Paper.Common`: graph hypotheses, low-order bounds, five-regularity, codegrees and the existence/count of codegree-one nonedges. Adapted with attribution from Mayank Kejriwal, [pinned source](https://github.com/mayankkejriwal/small-ramsey-lean/blob/8b95565298eb8dc503310ae7ba4ee92bc1373f85/SmallRamsey/RamseyR36.lean) (MIT; see THIRD_PARTY_LICENSE). The shared reduction uses the equivalent upstream proof of five-regularity. Only the prerequisite portions are copied. The dependency is pinned; the imported module is `SmallRamsey.RamseySearch`, NOT `RamseyR36`. The latter's existing full proof is not imported or used. A fully line-by-line formalization of Paper I's own common L2 remains optional follow-up.
- `R36Paper.Matching`: M1 unmatched vertex/cardinality, M2 independent transversal of three matching edges and the two contrasting black-six contradictions. Graph-level cross-edge uniqueness and the conditional M2 finish are included. `R36Paper.MatchingGraph` now contains the first end-to-end M route draft (`upper_matching`); it still awaits the kernel build.
- `R36Paper.XLine`: X2 singleton target contradiction, local degree demand and arithmetic bound, X4 last black-four lift. Singleton injection and the joint capacity are also drafted. Remaining: derive X1 partition, X3 analytic C5 + K2 classification, auxiliary ninth vertex for X4, and the independent top-level theorem.
- No assumed theorem R(3,6) ≤ 18, no placeholder proofs are introduced. Do not treat a conditional core lemma or even a green build of this initial code as certification of either whole proof.

## Build

With Elan installed:
```sh
lake update
lake exe cache get
lake build
```
CI checks the build and audits axioms. Final theorem names reserved: `R36Paper.upper_matching` and `R36Paper.upper_xline`. Each must give `RamseyProp 3 6 18` (or an equivalent statement on 18 vertices), depend on its own completion rather than the other, and have an acceptable axiom report without sorryAx/native_decide.

## Publication plan

Remain private until both final declarations build and their dependencies are audited; then choose the repository licence before public release, link the stable commit to Hexagon formalizations, and submit the specific route statements for independent verification (not merely the already-known exact value). 

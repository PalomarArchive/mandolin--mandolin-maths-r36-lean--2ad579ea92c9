# Formal verification record and external verification tasks

Paper: Wang Mite, *Two Short Proofs of the Upper Bound R(3,6) ≤ 18: Red-Edge Matching and X-Line Capacity*. Author V1.1, published as [Hexagon 2612.02300v1](https://hexagonmath.org/2612.02300v1), 2026-12-15. [English PDF and source](https://mandolin.github.io/mandolin-maths-base/ramsey/r36/two-short-proofs.html).

**Repository verification completed:** both complete declarations passed at [commit 2e2554d](https://github.com/mandolin/mandolin-maths-r36-lean/commit/2e2554d2f285335387be1a3badf8ea6e79aa0936), [CI run #11](https://github.com/mandolin/mandolin-maths-r36-lean/actions/runs/49524109965) on 2026-12-15. The audit checked 231 declarations; both final declarations depend only on propext, Classical.choice and Quot.sound. External submissions have not yet been made.

The numerical bound is already known. The novelty of these verification tasks is the *specific proof mechanism*, not the numerical value or a first formalization. Do not submit a bare `RamseyProp 3 6 18` request without the route and intermediate statements: such a task may be solved using an unrelated existing proof.

## Task A — Red-edge three-matching (Paper §3, M1–M2)

Goal: for each finite simple graph on 18 vertices, triangle-freeness and independence number at most five imply a contradiction, using the following chain.

1. Shared prerequisites L1–L4: low-order Ramsey upper bounds, 5-regularity, common-neighbour counts of nonedges in {1,2}, and existence of nonedge uz with unique common neighbour v. Equivalent shared reduction is attributed to Kejriwal and earlier literature.
2. Root red edge uv. C=N(u)\{v}, D=N(v)\{u}, each independent of size four and disjoint. Cross edges form a matching; z∈D is unmatched. At most two edges would give two unmatched D vertices and C, a black six-clique. Hence exactly three edges, with unmatched a∈C.
3. W=V\({u,v}∪C∪D) has eight vertices. a has four red neighbours there and four black neighbours T.
4. If some w∈T is black to z, select one endpoint of each matching edge black to w. Those three plus a,z,w are independent. Otherwise each w∈T is red to z, and v is red to z; T∪{v} is independent, and a completes six.

Required proof objects: cross-edge uniqueness, exactly-three matching, independent transversal, both contradiction branches, route-specific final upper bound. Do not import the alternative R(3,6) completion from an existing development.

## Task B — X-line / two-block label capacity (Paper §4, X1–X4)

Same 18-vertex graph assumptions and shared prerequisites, independent completion.

1. Root nonedge uz with unique common neighbour v. P=N(u)\{v}, Q=N(z)\{v}; remainder L of size seven. No independent four in L (would extend by u,z); every s∈L has at least one red neighbour in each P,Q. Exactly three red edges from v to L.
2. For p(s)=|N(s)∩P| and q(s)=|N(s)∩Q|, the indicators of p(s)=1 and q(s)=1 count X-lines, each singleton component directed to its unique target. Two different vertices cannot share a singleton target in one block: they and the opposite root and three other vertices of that block form a black six-clique. Each block capacity is four; joint capacity eight. From 5-regularity, r(s)+ε(s)≤1+x(s). Sum over L: 2e(L)+3≤7+8, so e(L)≤6.
3. Triangle-free L on seven vertices with independence number ≤3 and ≤6 edges is C5 ⊔ K2. The paper proves this by the shortest odd cycle and edge bound. The verified Lean variant instead derives a degree-one vertex, isolates its edge, and establishes that the remaining five-vertex triangle-free block is two-regular with independence number at most two; X4 uses those established properties. Neither argument uses graph enumeration.
4. One endpoint p of K2 must be red to v (three independent neighbours of v cannot all fit in C5). Its P/Q attachment counts are 1 and 2. Delete its unique neighbour p0 from the one-neighbour block. Add an auxiliary vertex h connected by red edges to the remaining three vertices of that block and black to C5. The nine-vertex graph is triangle-free; R(3,4)≤9 forces an independent four not using h because C5 has independence number two. Add p and the opposite root.

Required proof objects: label capacity injection, joint count/degree arithmetic, analytic seven-vertex classification, nine-point auxiliary construction, separate final upper-bound theorem.

## Verified route objects and remaining publication tasks

| Paper section | Lean declarations (namespace R36Paper) | Status |
|---|---|---|
| L1–L4 | `deg_eq`, `codeg`, `exists_unique_common` | verified; shared equivalent reduction attributed |
| M1–M2 | `matched_card_three`, `cross_at_most_one`, `matching_transversal`, `matching_finish`, `upper_matching` | verified |
| X1–X2 | `block_singleton_capacity`, `joint_capacity`, `x_handshake`, `exists_x_configuration` | verified |
| X3 | `x_sparse_structure` | verified; analytic local variant described above |
| X4 | `x_nine_lift`, `no_good_xline`, `upper_xline` | verified |

The independent final statements are both `RamseyProp 3 6 18`. The M and X completions do not import each other; the common import is `SmallRamsey.RamseySearch`, not the existing `RamseyR36` module. This is proof-route verification, not a claim of a new numerical result.

External publication tasks: link the verified source and declarations in Hexagon after repository publication; check for duplicate Palomar/Prove2Me tasks before any submission. Record external acceptance only after its actual confirmation.

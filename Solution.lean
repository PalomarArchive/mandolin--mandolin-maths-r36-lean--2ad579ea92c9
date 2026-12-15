module

public import Mathlib
public import R36Paper.MatchingGraph
public import R36Paper.XLine

@[expose] public section

/-!
# Two route-specific proofs of R(3,6) ≤ 18

The numerical bound is classical. We compare key mathematical steps of
Paper I, sections 3 and 4, plus two complete graph upper-bound statements.
All statements depend only on Mathlib. The completion routes are separate
in the source; common preliminaries are adapted with attribution.
X3 uses the degree-one variant of the paper's five-cycle argument.
Neither upper-bound route is a graph-enumeration proof.
-/

open SimpleGraph Finset
open scoped BigOperators

namespace R36Paper.Palomar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Red triangle-free graph with no independent six-set. -/
structure Good (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c
  ind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 5

/-- An X-line is a singleton component in a two-block red-neighbour label. -/
def singletonCount (p q : ℕ) : ℕ :=
  (if p = 1 then 1 else 0) + (if q = 1 then 1 else 0)

def blockLabel (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (s : V) : Finset V :=
  B.filter (fun x => G.Adj s x)

/-- X3: isolated red edge and a triangle-free two-regular five-point block. -/
structure XSparse (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) where
  p : V
  q : V
  H : Finset V
  pL : p ∈ L
  qL : q ∈ L
  pqne : p ≠ q
  pq : G.Adj p q
  Hsub : H ⊆ L
  Hcard : H.card = 5
  pHnot : p ∉ H
  qHnot : q ∉ H
  cover : insert p (insert q H) = L
  pHblack : ∀ s ∈ H, ¬ G.Adj p s
  qHblack : ∀ s ∈ H, ¬ G.Adj q s
  pDeg : (blockLabel G L p).card = 1
  qDeg : (blockLabel G L q).card = 1
  HnoThree : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2
  HtwoRegular : ∀ s ∈ H, (blockLabel G H s).card = 2

private theorem toCore (h : Good G) : R36Paper.Good G := ⟨h.tri, h.ind⟩

/-- M1: exactly three matched vertices. -/
theorem matched_card_three (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hD : D.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b)
    (z : V) (hz : z ∈ D) (hzC : ∀ c ∈ C, ¬ G.Adj c z) :
    (D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))).card = 3 := by
  exact R36Paper.matched_card_three (toCore h) C D hC hD hCD hiC hiD z hz hzC

/-- M2: independent transversal avoiding the red neighbours of a vertex. -/
theorem matching_transversal (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i)) (w : V) :
    ∃ S : Finset V, S.card = 3 ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
      (∀ x ∈ S, ¬ G.Adj w x) ∧
      (∀ x ∈ S, (∃ i, x = c i) ∨ (∃ i, x = d i)) := by
  exact R36Paper.matching_transversal (toCore h) c d hc hd hcd hcc hdd hcross hmatch w

/-- M2: remaining two cases force a contradiction. -/
theorem matching_finish (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i))
    (a z v : V) (T : Finset V) (hT : T.card = 4)
    (ha : a ∉ T) (hv : v ∉ T) (haz : a ≠ z) (hav : a ≠ v)
    (hvz : G.Adj z v) (hazB : ¬ G.Adj a z) (havB : ¬ G.Adj a v)
    (haT : ∀ w ∈ T, ¬ G.Adj a w)
    (haC : ∀ i, a ≠ c i ∧ a ≠ d i ∧ ¬ G.Adj a (c i) ∧ ¬ G.Adj a (d i))
    (hzC : ∀ i, z ≠ c i ∧ z ≠ d i ∧ ¬ G.Adj z (c i) ∧ ¬ G.Adj z (d i))
    (hsep : ∀ w ∈ T, w ≠ z ∧ ∀ i, w ≠ c i ∧ w ≠ d i) : False := by
  exact R36Paper.matching_finish (toCore h) c d hc hd hcd hcc hdd hcross hmatch a z v T hT ha hv haz hav hvz hazB havB haT haC hzC hsep

/-- X2: one four-vertex block accommodates at most four singleton targets. -/
theorem block_singleton_capacity (h : Good G) (B L : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hLB : Disjoint L B) (z : V) (hzB : z ∉ B) (hzL : z ∉ L)
    (hzBblack : ∀ b ∈ B, ¬ G.Adj z b)
    (hzLblack : ∀ s ∈ L, ¬ G.Adj s z) :
    (L.filter (fun s => (blockLabel G B s).card = 1)).card ≤ 4 := by
  exact R36Paper.block_singleton_capacity (toCore h) B L hB hBI hLB z hzB hzL hzBblack hzLblack

/-- X2: total capacity at most eight. -/
theorem joint_capacity {W : Type*} (L : Finset W) (p q : W → ℕ)
    (hp : (L.filter (fun s => p s = 1)).card ≤ 4)
    (hq : (L.filter (fun s => q s = 1)).card ≤ 4) :
    ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8 := by
  exact R36Paper.joint_capacity L p q hp hq

/-- X2: handshake and degree budgets give at most six red edges. -/
theorem remainder_edges_le_six {W : Type*} (L : Finset W)
    (hL : L.card = 7) (p q r e : W → ℕ) (E : ℕ)
    (hp : ∀ s ∈ L, 1 ≤ p s) (hq : ∀ s ∈ L, 1 ≤ q s)
    (hbudget : ∀ s ∈ L, p s + q s + r s + e s = 5)
    (hcapacity : ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8)
    (hroot : ∑ s ∈ L, e s = 3)
    (hhandshake : ∑ s ∈ L, r s = 2 * E) : E ≤ 6 := by
  exact R36Paper.remainder_edges_le_six L hL p q r e E hp hq hbudget hcapacity hroot hhandshake

/-- X3: sparse seven-vertex structure (degree-one variant). -/
theorem x_sparse_structure_of_degree_sum (h : Good G) (L : Finset V)
    (hL : L.card = 7)
    (hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3)
    (hsum : (∑ s ∈ L, (blockLabel G L s).card) ≤ 12) :
    Nonempty (XSparse G L) := by
  exact (by
    obtain ⟨y⟩ := R36Paper.x_sparse_structure_of_degree_sum (toCore h) L hL hNo4 hsum
    exact ⟨⟨y.p, y.q, y.H, y.pL, y.qL, y.pqne, y.pq, y.Hsub, y.Hcard,
      y.pHnot, y.qHnot, y.cover, y.pHblack, y.qHblack, y.pDeg, y.qDeg,
      y.HnoThree, y.HtwoRegular⟩⟩)

/-- X4: nine-vertex auxiliary construction yields independent four. -/
theorem x_nine_lift (h : Good G) (B H : Finset V) (d : V)
    (hB : B.card = 3) (hH : H.card = 5) (hBH : Disjoint B H)
    (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hHNo3 : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2) :
    ∃ I ⊆ B ∪ H, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  exact R36Paper.x_nine_lift (toCore h) B H d hB hH hBH hBI hHNo3

/-- M1–M2 completion: classical eighteen-point upper bound. -/
theorem upper_matching : ∀ G : SimpleGraph (Fin 18), ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6 := by
  exact R36Paper.upper_matching

/-- X1–X4 completion: same bound, independent route. -/
theorem upper_xline : ∀ G : SimpleGraph (Fin 18), ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6 := by
  exact R36Paper.upper_xline

end R36Paper.Palomar

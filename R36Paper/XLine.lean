import R36Paper.Common

open SimpleGraph Finset
namespace R36Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- X2: the same singleton target in a black four-clique cannot be shared
by two different remainder vertices. Their common red neighbour makes them
black to one another; the other three vertices of the block and the opposite
root complete a forbidden black six-clique. -/
lemma singleton_target_injective (h : Good G) (B : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (s t x z : V) (hx : x ∈ B)
    (hsB : s ∉ B) (htB : t ∉ B) (hzB : z ∉ B)
    (hst : s ≠ t) (hsz : s ≠ z) (htz : t ≠ z)
    (hsx : G.Adj s x) (htx : G.Adj t x)
    (hs : ∀ y ∈ B.erase x, ¬ G.Adj s y)
    (ht : ∀ y ∈ B.erase x, ¬ G.Adj t y)
    (hz : ∀ y ∈ B.erase x, ¬ G.Adj z y)
    (hszB : ¬ G.Adj s z) (htzB : ¬ G.Adj t z) : False := by
  classical
  let C := B.erase x
  have hC : C.card = 3 := by
    dsimp [C]
    rw [card_erase_of_mem hx, hB]
  have hsub : C ⊆ B := erase_subset _ _
  have hCI : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b :=
    fun a ha b hb => hBI a (hsub ha) b (hsub hb)
  have hstB : ¬ G.Adj s t := h.tri hsx.symm htx.symm
  have hzC : z ∉ C := fun hmem => hzB (hsub hmem)
  have htC : t ∉ insert z C := by
    simp only [mem_insert, not_or]
    exact ⟨htz, fun hmem => htB (hsub hmem)⟩
  have hsC : s ∉ insert t (insert z C) := by
    simp only [mem_insert, not_or]
    exact ⟨hst, hsz, fun hmem => hsB (hsub hmem)⟩
  have h1 := indep_insert hCI hz
  have htC' : ∀ y ∈ insert z C, ¬ G.Adj t y := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact htzB
    · exact ht y hy
  have hsC' : ∀ y ∈ insert t (insert z C), ¬ G.Adj s y := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hstB
    rcases mem_insert.1 hy with rfl | hy
    · exact hszB
    · exact hs y hy
  have hbad := h.ind _ (indep_insert (indep_insert h1 htC') hsC')
  rw [card_insert_of_notMem hsC, card_insert_of_notMem htC, card_insert_of_notMem hzC, hC] at hbad
  omega

/-- X2: the indicator for a one-element component of a neighbourhood label. -/
def singletonCount (p q : ℕ) : ℕ :=
  (if p = 1 then 1 else 0) + (if q = 1 then 1 else 0)

/-- X2: the pointwise degree budget requires r + ε ≤ x + 1. -/
lemma x_demand (p q r e : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hbudget : p + q + r + e = 5) :
    r + e ≤ singletonCount p q + 1 := by
  unfold singletonCount
  split_ifs <;> omega

/-- X2: summation of the local degree demand and joint capacity eight.
Assumptions on the two-block capacity and the handshaking sum are exposed;
they must be proved from the actual graph before this gives a route theorem. -/
lemma remainder_edges_le_six {W : Type*} (L : Finset W)
    (hL : L.card = 7) (p q r e : W → ℕ) (E : ℕ)
    (hp : ∀ s ∈ L, 1 ≤ p s) (hq : ∀ s ∈ L, 1 ≤ q s)
    (hbudget : ∀ s ∈ L, p s + q s + r s + e s = 5)
    (hcapacity : ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8)
    (hroot : ∑ s ∈ L, e s = 3)
    (hhandshake : ∑ s ∈ L, r s = 2 * E) : E ≤ 6 := by
  have hsum : (∑ s ∈ L, (r s + e s)) ≤ ∑ s ∈ L, (singletonCount (p s) (q s) + 1) :=
    sum_le_sum (fun s hs => x_demand (p s) (q s) (r s) (e s) (hp s hs) (hq s hs) (hbudget s hs))
  rw [sum_add_distrib, sum_add_distrib, hroot, hhandshake] at hsum
  have hones : (∑ _s ∈ L, (1 : ℕ)) = 7 := by
    simp [hL]
  rw [hones] at hsum
  omega

/-- X4: a black four-clique on the eight-vertex restricted graph can be
extended by the matched edge endpoint and opposite root. -/
lemma lift_finish (h : Good G) (I : Finset V) (hI : I.card = 4)
    (hII : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (p z : V) (hp : p ∉ I) (hz : z ∉ I)
    (hpz : p ≠ z) (hpzB : ¬ G.Adj p z)
    (hpI : ∀ x ∈ I, ¬ G.Adj p x)
    (hzI : ∀ x ∈ I, ¬ G.Adj z x) : False := by
  classical
  have hp' : p ∉ insert z I := by simp [hpz, hp]
  have hpI' : ∀ x ∈ insert z I, ¬ G.Adj p x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hpzB
    · exact hpI x hx
  have hbad := h.ind _ (indep_insert (indep_insert hII hzI) hpI')
  rw [card_insert_of_notMem hp', card_insert_of_notMem hz, hI] at hbad
  omega

#print axioms singleton_target_injective
#print axioms x_demand
#print axioms remainder_edges_le_six
#print axioms lift_finish
end R36Paper

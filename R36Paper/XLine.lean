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

/-- The size of the neighbourhood label in one block. -/
def blockLabel (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (s : V) : Finset V :=
  B.filter (fun x => G.Adj s x)

/-- X2: cardinality of the singleton-component domain is at most four.
This derives capacity from the actual graph rather than assuming it. -/
lemma block_singleton_capacity (h : Good G) (B L : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hLB : Disjoint L B) (z : V) (hzB : z ∉ B) (hzL : z ∉ L)
    (hzBblack : ∀ b ∈ B, ¬ G.Adj z b)
    (hzLblack : ∀ s ∈ L, ¬ G.Adj s z) :
    (L.filter (fun s => (blockLabel G B s).card = 1)).card ≤ 4 := by
  classical
  let S := L.filter (fun s => (blockLabel G B s).card = 1)
  have hchoose : ∀ s : V, ∃ x, s ∈ S → blockLabel G B s = {x} := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨x, hx⟩ := card_eq_one.1 (mem_filter.1 hs).2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨z, fun e => False.elim (hs e)⟩
  choose f hf using hchoose
  have hfm : ∀ s ∈ S, f s ∈ B ∧ G.Adj s (f s) := by
    intro s hs
    have hm : f s ∈ blockLabel G B s := by rw [hf s hs]; simp
    exact mem_filter.1 hm
  have hnone : ∀ s ∈ S, ∀ x ∈ B.erase (f s), ¬ G.Adj s x := by
    intro s hs x hx he
    have hm : x ∈ blockLabel G B s := mem_filter.2 ⟨(mem_erase.1 hx).2, he⟩
    rw [hf s hs, mem_singleton] at hm
    exact (mem_erase.1 hx).1 hm
  have hsub : S ⊆ L := filter_subset _ _
  have hle : S.card ≤ B.card := by
    apply card_le_card_of_injOn f
    · intro s hs
      exact mem_coe.2 (hfm s (mem_coe.1 hs)).1
    · intro s hs t ht he
      have hs' := mem_coe.1 hs
      have ht' := mem_coe.1 ht
      by_contra hne
      have hsB : s ∉ B := fun e => (disjoint_left.1 hLB) (hsub hs') e
      have htB : t ∉ B := fun e => (disjoint_left.1 hLB) (hsub ht') e
      have hsz : s ≠ z := fun e => hzL (e ▸ hsub hs')
      have htz : t ≠ z := fun e => hzL (e ▸ hsub ht')
      have htx : G.Adj t (f s) := by rw [he]; exact (hfm t ht').2
      have htN : ∀ x ∈ B.erase (f s), ¬ G.Adj t x := by rw [he]; exact hnone t ht'
      exact singleton_target_injective h B hB hBI s t (f s) z (hfm s hs').1
        hsB htB hzB hne hsz htz (hfm s hs').2 htx
        (hnone s hs') htN (fun x hx => hzBblack x (mem_erase.1 hx).2)
        (hzLblack s (hsub hs')) (hzLblack t (hsub ht'))
  rw [hB] at hle
  exact hle

/-- Arithmetic form of the joint capacity: two singleton domains each of size
at most four contribute at most eight X-lines. -/
lemma joint_capacity {W : Type*} (L : Finset W) (p q : W → ℕ)
    (hp : (L.filter (fun s => p s = 1)).card ≤ 4)
    (hq : (L.filter (fun s => q s = 1)).card ≤ 4) :
    ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8 := by
  classical
  have h1 : (∑ s ∈ L, (if p s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => p s = 1)).card := by
    rw [← sum_filter]
    simp
  have h2 : (∑ s ∈ L, (if q s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => q s = 1)).card := by
    rw [← sum_filter]
    simp
  simp only [singletonCount, sum_add_distrib, h1, h2]
  omega

#print axioms block_singleton_capacity
#print axioms joint_capacity


/-! ### X1 and X2: graph-level partition and capacity integration -/

/-- Restriction of the red graph to the remainder, with all vertices outside
the remainder isolated. This keeps the vertex type unchanged. -/
def xRestricted (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ L ∧ b ∈ L
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.irrefl h.1⟩

noncomputable def xEdgeCount (G : SimpleGraph V) (L : Finset V) : ℕ := by
  classical
  exact (xRestricted G L).edgeFinset.card

/-- Apply the graph handshaking lemma to the actual seven-vertex remainder. -/
lemma x_handshake (L : Finset V) :
    (∑ s ∈ L, (blockLabel G L s).card) = 2 * xEdgeCount G L := by
  classical
  let H := xRestricted G L
  have hdeg : ∀ s : V, H.degree s = (if s ∈ L then (blockLabel G L s).card else 0) := by
    intro s
    have heq : H.neighborFinset s = if s ∈ L then blockLabel G L s else ∅ := by
      ext t
      rw [mem_neighborFinset]
      by_cases hs : s ∈ L <;>
        simp [H, xRestricted, blockLabel, hs, and_comm]
    change (H.neighborFinset s).card = _
    rw [heq]
    by_cases hs : s ∈ L <;> simp [hs]
  have hs := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun s _ => hdeg s), ← sum_filter] at hs
  have hf : (univ : Finset V).filter (fun s => s ∈ L) = L := by ext s; simp
  rw [hf] at hs
  exact hs

/-- A remainder vertex must have a red neighbour in either opposing black
four-clique, since otherwise that clique together with it and the opposite
root would give six mutually non-adjacent vertices. -/
lemma x_label_positive (h : Good G) (B : Finset V) (s z : V)
    (hB : B.card = 4) (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hsB : s ∉ B) (hzB : z ∉ B) (hsz : s ≠ z)
    (hzblack : ∀ b ∈ B, ¬ G.Adj z b) (hszblack : ¬ G.Adj s z) :
    1 ≤ (blockLabel G B s).card := by
  classical
  by_contra hlt
  have he : blockLabel G B s = ∅ := card_eq_zero.1 (by omega)
  have hsblack : ∀ b ∈ B, ¬ G.Adj s b := by
    intro b hb hab
    have hm : b ∈ blockLabel G B s := mem_filter.2 ⟨hb, hab⟩
    rw [he] at hm
    exact notMem_empty b hm
  have hsn : s ∉ insert z B := by simp [hsz, hsB]
  have hsi : ∀ b ∈ insert z B, ¬ G.Adj s b := by
    intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact hszblack
    · exact hsblack b hb
  have hc := h.ind _ (indep_insert (indep_insert hBI hzblack) hsi)
  rw [card_insert_of_notMem hsn, card_insert_of_notMem hzB, hB] at hc
  omega

/-- The concrete X1 root and X2 numerical conclusions needed by X3–X4.
All fields are derived below from the common prerequisites; none are axioms. -/
structure XConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] where
  u : V
  z : V
  v : V
  P : Finset V
  T : Finset V
  L : Finset V
  Pcard : P.card = 4
  Tcard : T.card = 4
  Lcard : L.card = 7
  Pind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b
  Tind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b
  PT : Disjoint P T
  LP : Disjoint L P
  LT : Disjoint L T
  zP : ∀ b ∈ P, ¬ G.Adj z b
  uT : ∀ b ∈ T, ¬ G.Adj u b
  uL : ∀ b ∈ L, ¬ G.Adj u b
  zL : ∀ b ∈ L, ¬ G.Adj z b
  uLnot : u ∉ L
  zLnot : z ∉ L
  vLnot : v ∉ L
  zPnot : z ∉ P
  uTnot : u ∉ T
  uz : u ≠ z
  uzblack : ¬ G.Adj u z
  noFour : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3
  pPos : ∀ s ∈ L, 1 ≤ (blockLabel G P s).card
  tPos : ∀ s ∈ L, 1 ≤ (blockLabel G T s).card
  budget : ∀ s ∈ L, (blockLabel G P s).card + (blockLabel G T s).card +
    (blockLabel G L s).card + (if G.Adj s v then 1 else 0) = 5
  vThree : (blockLabel G L v).card = 3
  cap : ∑ s ∈ L, singletonCount (blockLabel G P s).card (blockLabel G T s).card ≤ 8
  sparse : xEdgeCount G L ≤ 6

set_option maxHeartbeats 2000000 in
/-- X1 and X2, starting with a codegree-one black edge and deriving the
actual six-edge upper bound. No use of the matching route. -/
theorem exists_x_configuration (h : Good G) (hV : Fintype.card V = 18) (u : V) :
    Nonempty (XConfiguration G) := by
  classical
  obtain ⟨z, hzu, huzB, hcode⟩ := exists_unique_common h hV u
  obtain ⟨v, hv⟩ := card_eq_one.1 hcode
  have hvN : v ∈ G.neighborFinset u ∩ G.neighborFinset z := by rw [hv]; simp
  obtain ⟨huv, hzv⟩ := mem_inter.1 hvN
  rw [mem_neighborFinset] at huv hzv
  have huvne : u ≠ v := by intro e; subst v; exact G.irrefl huv
  have hzvne : z ≠ v := by intro e; subst v; exact G.irrefl hzv
  let P := (G.neighborFinset u).erase v
  let T := (G.neighborFinset z).erase v
  have hP : P.card = 4 := by
    dsimp [P]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv), deg_eq h hV u]
  have hT : T.card = 4 := by
    dsimp [T]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hzv), deg_eq h hV z]
  have hPm : ∀ x ∈ P, x ≠ v ∧ G.Adj u x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hTm : ∀ x ∈ T, x ≠ v ∧ G.Adj z x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hPI : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hPm x hx).2 (hPm y hy).2
  have hTI : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hTm x hx).2 (hTm y hy).2
  have hzP : ∀ x ∈ P, ¬ G.Adj z x := by
    intro x hx he
    have hm : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (hPm x hx).2, (mem_neighborFinset _ _ _).2 he⟩
    rw [hv, mem_singleton] at hm
    exact (hPm x hx).1 hm
  have huT : ∀ x ∈ T, ¬ G.Adj u x := by
    intro x hx he
    have hm : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 he, (mem_neighborFinset _ _ _).2 (hTm x hx).2⟩
    rw [hv, mem_singleton] at hm
    exact (hTm x hx).1 hm
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hzP x hx (hTm x hy).2
  have huP : u ∉ P := fun hx => G.irrefl (hPm u hx).2
  have hzT : z ∉ T := fun hx => G.irrefl (hTm z hx).2
  have huTn : u ∉ T := fun hx => huzB (hTm u hx).2.symm
  have hzPn : z ∉ P := fun hx => huzB (hPm z hx).2
  have hvP : v ∉ P := fun hx => (hPm v hx).1 rfl
  have hvT : v ∉ T := fun hx => (hTm v hx).1 rfl
  have hvK : v ∉ P ∪ T := by simp [hvP, hvT]
  have hzK : z ∉ insert v (P ∪ T) := by simp [hzvne, hzPn, hzT]
  have huK : u ∉ insert z (insert v (P ∪ T)) := by simp [Ne.symm hzu, huvne, huP, huTn]
  let K := insert u (insert z (insert v (P ∪ T)))
  have hK : K.card = 11 := by
    dsimp [K]
    rw [card_insert_of_notMem huK, card_insert_of_notMem hzK, card_insert_of_notMem hvK,
      card_union_of_disjoint hPT, hP, hT]
  let L := (univ : Finset V) \ K
  have hL : L.card = 7 := by
    have hc := card_sdiff_add_card_eq_card (show K ⊆ (univ : Finset V) from subset_univ _)
    rw [card_univ, hV, hK] at hc
    change L.card + 11 = 18 at hc
    omega
  have hsep : ∀ s ∈ L, s ≠ u ∧ s ≠ z ∧ s ≠ v ∧ s ∉ P ∧ s ∉ T := by
    intro s hs
    have hn : s ∉ K := (mem_sdiff.1 hs).2
    simpa [K, mem_insert, mem_union, not_or] using hn
  have hCover : ∀ x : V, x = u ∨ x = z ∨ x = v ∨ x ∈ P ∨ x ∈ T ∨ x ∈ L := by
    intro x
    by_cases hx : x ∈ K
    · have he : x = u ∨ x = z ∨ x = v ∨ x ∈ P ∨ x ∈ T := by simpa [K, mem_union] using hx
      rcases he with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨mem_univ _, hx⟩)))))
  have huL : ∀ s ∈ L, ¬ G.Adj u s := by
    intro s hs he
    exact (hsep s hs).2.2.2.1 (mem_erase.2 ⟨(hsep s hs).2.2.1, (mem_neighborFinset _ _ _).2 he⟩)
  have hzL : ∀ s ∈ L, ¬ G.Adj z s := by
    intro s hs he
    exact (hsep s hs).2.2.2.2 (mem_erase.2 ⟨(hsep s hs).2.2.1, (mem_neighborFinset _ _ _).2 he⟩)
  have huLn : u ∉ L := fun hx => (hsep u hx).1 rfl
  have hzLn : z ∉ L := fun hx => (hsep z hx).2.1 rfl
  have hvLn : v ∉ L := fun hx => (hsep v hx).2.2.1 rfl
  have hLP : Disjoint L P := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (hsep x hx).2.2.2.1 hy
  have hLT : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (hsep x hx).2.2.2.2 hy
  have hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3 := by
    intro I hIL hII
    have hzi : z ∉ I := fun hx => hzLn (hIL hx)
    have hui : u ∉ I := fun hx => huLn (hIL hx)
    have hu' : u ∉ insert z I := by simp [Ne.symm hzu, hui]
    have huI : ∀ a ∈ insert z I, ¬ G.Adj u a := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact huzB
      · exact huL a (hIL ha)
    have hc := h.ind _ (indep_insert (indep_insert hII (fun a ha => hzL a (hIL ha))) huI)
    rw [card_insert_of_notMem hu', card_insert_of_notMem hzi] at hc
    omega
  have hp : ∀ s ∈ L, 1 ≤ (blockLabel G P s).card := by
    intro s hs
    exact x_label_positive h P s z hP hPI ((hsep s hs).2.2.2.1) hzPn
      (hsep s hs).2.1 hzP (fun he => hzL s hs he.symm)
  have ht : ∀ s ∈ L, 1 ≤ (blockLabel G T s).card := by
    intro s hs
    exact x_label_positive h T s u hT hTI ((hsep s hs).2.2.2.2) huTn
      (hsep s hs).1 huT (fun he => huL s hs he.symm)
  have hvPn : ∀ s ∈ P, ¬ G.Adj v s := fun s hs => h.tri huv (hPm s hs).2
  have hvTn : ∀ s ∈ T, ¬ G.Adj v s := fun s hs => h.tri hzv (hTm s hs).2
  have hvN' : G.neighborFinset v = insert u (insert z (blockLabel G L v)) := by
    ext a
    rw [mem_neighborFinset, mem_insert, mem_insert]
    constructor
    · intro ha
      rcases hCover a with rfl | rfl | rfl | haP | haT | haL
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (G.irrefl ha).elim
      · exact (hvPn a haP ha).elim
      · exact (hvTn a haT ha).elim
      · exact Or.inr (Or.inr (mem_filter.2 ⟨haL, ha⟩))
    · rintro (rfl | rfl | ha)
      · exact huv.symm
      · exact hzv.symm
      · exact (mem_filter.1 ha).2
  have hzNot : z ∉ blockLabel G L v := fun hx => hzLn (mem_filter.1 hx).1
  have huNot : u ∉ insert z (blockLabel G L v) := by
    simp only [mem_insert, not_or]
    exact ⟨Ne.symm hzu, fun hx => huLn (mem_filter.1 hx).1⟩
  have hvThree : (blockLabel G L v).card = 3 := by
    have hd := deg_eq h hV v
    rw [hvN', card_insert_of_notMem huNot, card_insert_of_notMem hzNot] at hd
    omega
  have hbudget : ∀ s ∈ L, (blockLabel G P s).card + (blockLabel G T s).card +
      (blockLabel G L s).card + (if G.Adj s v then 1 else 0) = 5 := by
    intro s hs
    let A := blockLabel G P s
    let B := blockLabel G T s
    let C := blockLabel G L s
    let D : Finset V := if G.Adj s v then {v} else ∅
    have hAs : A ⊆ P := filter_subset _ _
    have hBs : B ⊆ T := filter_subset _ _
    have hCs : C ⊆ L := filter_subset _ _
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.disjoint_left.1 hPT) (hAs ha) (hBs hb)
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro a ha hc
      rcases mem_union.1 ha with ha | hb
      · exact (Finset.disjoint_left.1 hLP) (hCs hc) (hAs ha)
      · exact (Finset.disjoint_left.1 hLT) (hCs hc) (hBs hb)
    have hvABC : v ∉ (A ∪ B) ∪ C := by
      simp only [mem_union, not_or]
      exact ⟨⟨fun hv => hvP (hAs hv), fun hv => hvT (hBs hv)⟩, fun hv => hvLn (hCs hv)⟩
    have hABCD : Disjoint ((A ∪ B) ∪ C) D := by
      by_cases he : G.Adj s v
      · rw [Finset.disjoint_left]
        intro a ha hd
        have e : a = v := by simpa [D, he] using hd
        exact hvABC (e ▸ ha)
      · simp [D, he]
    have hD : D.card = if G.Adj s v then 1 else 0 := by
      by_cases he : G.Adj s v <;> simp [D, he]
    have hN : G.neighborFinset s = ((A ∪ B) ∪ C) ∪ D := by
      ext a
      rw [mem_neighborFinset]
      simp only [mem_union, A, B, C, blockLabel, mem_filter]
      constructor
      · intro ha
        rcases hCover a with rfl | rfl | rfl | haP | haT | haL
        · exact (huL s hs ha.symm).elim
        · exact (hzL s hs ha.symm).elim
        · exact Or.inr (by simp [D, ha])
        · exact Or.inl (Or.inl (Or.inl ⟨haP, ha⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨haT, ha⟩))
        · exact Or.inl (Or.inr ⟨haL, ha⟩)
      · rintro (((ha | hb) | hc) | hd)
        · exact ha.2
        · exact hb.2
        · exact hc.2
        · by_cases he : G.Adj s v
          · have e : a = v := by simpa [D, he] using hd
            simpa [e] using he
          · simp [D, he] at hd
    have hd := deg_eq h hV s
    rw [hN, card_union_of_disjoint hABCD, card_union_of_disjoint hABC,
      card_union_of_disjoint hAB, hD] at hd
    exact hd
  have hcapP := block_singleton_capacity h P L hP hPI hLP z hzPn hzLn
    hzP (fun s hs he => hzL s hs he.symm)
  have hcapT := block_singleton_capacity h T L hT hTI hLT u huTn huLn
    huT (fun s hs he => huL s hs he.symm)
  have hcap := joint_capacity L (fun s => (blockLabel G P s).card)
    (fun s => (blockLabel G T s).card) hcapP hcapT
  have hroot : (∑ s ∈ L, (if G.Adj s v then 1 else 0 : ℕ)) = 3 := by
    have he : L.filter (fun s => G.Adj s v) = blockLabel G L v := by
      ext s
      simp only [blockLabel, mem_filter]
      exact ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, he, hvThree]
  have hsparse := remainder_edges_le_six L hL (fun s => (blockLabel G P s).card)
    (fun s => (blockLabel G T s).card) (fun s => (blockLabel G L s).card)
    (fun s => if G.Adj s v then 1 else 0) (xEdgeCount G L)
    hp ht hbudget hcap hroot (x_handshake (G := G) L)
  exact ⟨⟨u, z, v, P, T, L, hP, hT, hL, hPI, hTI, hPT, hLP, hLT,
    hzP, huT, huL, hzL, huLn, hzLn, hvLn, hzPn, huTn, Ne.symm hzu,
    huzB, hNo4, hp, ht, hbudget, hvThree, hcap, hsparse⟩⟩

#print axioms x_handshake
#print axioms exists_x_configuration

end R36Paper

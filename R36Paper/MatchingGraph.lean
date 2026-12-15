module

public import R36Paper.Matching

@[expose] public section

open SimpleGraph Finset
namespace R36Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Paper I §3, intended end-to-end graph proof: the red-edge matching route.
No R(3,6) result is used as an input. This draft must pass CI before it is certified. -/
theorem no_good_matching (h : Good G) (hV : Fintype.card V = 18) (u : V) : False := by
  classical
  obtain ⟨z, hzu, huzB, hcode⟩ := exists_unique_common h hV u
  obtain ⟨v, hv⟩ := card_eq_one.1 hcode
  have hvN : v ∈ G.neighborFinset u ∩ G.neighborFinset z := by rw [hv]; simp
  obtain ⟨huv, hzv⟩ := mem_inter.1 hvN
  rw [mem_neighborFinset] at huv hzv
  have huvne : u ≠ v := by intro e; subst v; exact G.irrefl huv
  have hzvne : z ≠ v := by intro e; subst v; exact G.irrefl hzv
  let C := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  have hC : C.card = 4 := by
    dsimp [C]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv), deg_eq h hV u]
  have hD : D.card = 4 := by
    dsimp [D]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm), deg_eq h hV v]
  have hCm : ∀ x ∈ C, x ≠ v ∧ G.Adj u x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hDm : ∀ x ∈ D, x ≠ u ∧ G.Adj v x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hCI : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hCm x hx).2 (hCm y hy).2
  have hDI : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hDm x hx).2 (hDm y hy).2
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact h.tri huv (hCm x hx).2 (hDm x hy).2
  have hzD : z ∈ D := mem_erase.2 ⟨hzu, (mem_neighborFinset _ _ _).2 hzv.symm⟩
  have hzC : ∀ x ∈ C, ¬ G.Adj x z := by
    intro x hx he
    have hmem : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (hCm x hx).2, (mem_neighborFinset _ _ _).2 he.symm⟩
    rw [hv, mem_singleton] at hmem
    exact (hCm x hx).1 hmem
  let J := D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))
  have hJ : J.card = 3 := matched_card_three h C D hC hD hCD hCI hDI z hzD hzC
  have hJsub : J ⊆ D := filter_subset _ _
  let B := {b // b ∈ J}
  have hBc : Fintype.card B = 3 := by
    dsimp [B]
    rw [Fintype.card_coe, hJ]
  let e : Fin 3 ≃ B := Fintype.equivOfCardEq (by simpa using hBc.symm)
  let d : Fin 3 → V := fun i => (e i).1
  have hdJ : ∀ i, d i ∈ J := fun i => (e i).2
  have hdD : ∀ i, d i ∈ D := fun i => hJsub (hdJ i)
  have hd : Function.Injective d := by
    intro i j he
    apply e.injective
    exact Subtype.ext he
  have hdAll : ∀ b ∈ J, ∃ i, d i = b := by
    intro b hb
    refine ⟨e.symm ⟨b, hb⟩, ?_⟩
    simp [d]
  have hex : ∀ i : Fin 3, ∃ c, c ∈ C ∧ G.Adj c (d i) := by
    intro i
    have hn := (mem_filter.1 (hdJ i)).2
    push Not at hn
    exact hn
  choose c hc using hex
  have hcIn : ∀ i, c i ∈ C := fun i => (hc i).1
  have hmatch : ∀ i, G.Adj (c i) (d i) := fun i => (hc i).2
  have hcInj : Function.Injective c := by
    intro i j he
    apply hd
    exact cross_at_most_one h hV huv.symm (hcIn i) (hdD i) (hdD j)
      (hmatch i) (by rw [he]; exact hmatch j)
  have hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j) := by
    intro i j hne he
    exact hne (hd (cross_at_most_one h hV huv.symm (hcIn i) (hdD i) (hdD j) (hmatch i) he))
  have hcd : ∀ i j, c i ≠ d j := by
    intro i j he
    exact (Finset.disjoint_left.1 hCD) (hcIn i) (he.symm ▸ hdD j)
  let M := (univ : Finset (Fin 3)).image c
  have hM : M.card = 3 := by
    dsimp [M]
    rw [card_image_of_injective _ hcInj]
    simp
  have hMC : M ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact hcIn i
  have hleft := card_sdiff_add_card_eq_card hMC
  obtain ⟨a, ha⟩ : (C \ M).Nonempty := card_pos.1 (by omega)
  have haC : a ∈ C := (mem_sdiff.1 ha).1
  have haM : a ∉ M := (mem_sdiff.1 ha).2
  have hac : ∀ i, a ≠ c i := by
    intro i he
    apply haM
    exact mem_image.2 ⟨i, mem_univ i, he.symm⟩
  have haD : ∀ b ∈ D, ¬ G.Adj a b := by
    intro b hb he
    have hbJ : b ∈ J := mem_filter.2 ⟨hb, fun hnone => hnone a haC he⟩
    obtain ⟨i, hi⟩ := hdAll b hbJ
    have had : G.Adj (d i) a := by rw [hi]; exact he.symm
    have heq := cross_at_most_one h hV huv (hdD i) (hcIn i) haC (hmatch i).symm had
    exact hac i heq.symm
  have haU : G.Adj u a := (hCm a haC).2
  have hazB : ¬ G.Adj a z := haD z hzD
  have haz : a ≠ z := by
    intro he
    exact (Finset.disjoint_left.1 hCD) haC (he.symm ▸ hzD)
  have havB : ¬ G.Adj a v := h.tri haU huv
  have hav : a ≠ v := (hCm a haC).1
  have huC : u ∉ C := fun hx => G.irrefl (hCm u hx).2
  have huD : u ∉ D := fun hx => (hDm u hx).1 rfl
  have hvC : v ∉ C := fun hx => (hCm v hx).1 rfl
  have hvD : v ∉ D := fun hx => G.irrefl (hDm v hx).2
  have hvU : v ∉ C ∪ D := by simp [hvC, hvD]
  have huU : u ∉ insert v (C ∪ D) := by simp [huvne, huC, huD]
  let K := insert u (insert v (C ∪ D))
  have hK : K.card = 10 := by
    dsimp [K]
    rw [card_insert_of_notMem huU, card_insert_of_notMem hvU, card_union_of_disjoint hCD, hC, hD]
  let W := (univ : Finset V) \ K
  have hW : W.card = 8 := by
    have h0 := card_sdiff_add_card_eq_card (show K ⊆ (univ : Finset V) from subset_univ _)
    rw [card_univ, hV, hK] at h0
    change W.card + 10 = 18 at h0
    omega
  have hWsep : ∀ w ∈ W, w ≠ u ∧ w ≠ v ∧ w ∉ C ∧ w ∉ D := by
    intro w hw
    have hn : w ∉ K := (mem_sdiff.1 hw).2
    simpa [K, mem_insert, mem_union, not_or] using hn
  let A := (G.neighborFinset a).erase u
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 haU.symm), deg_eq h hV a]
  have hAW : A ⊆ W := by
    intro x hx
    have hx' := mem_erase.1 hx
    have hax : G.Adj a x := (mem_neighborFinset _ _ _).1 hx'.2
    have hxv : x ≠ v := fun e => havB (by rw [← e]; exact hax)
    have hxC : x ∉ C := fun hmem => hCI a haC x hmem hax
    have hxD : x ∉ D := fun hmem => haD x hmem hax
    exact mem_sdiff.2 ⟨mem_univ _, by simp [K, hx'.1, hxv, hxC, hxD]⟩
  let T := W \ A
  have hT : T.card = 4 := by
    have h0 := card_sdiff_add_card_eq_card hAW
    change T.card + A.card = W.card at h0
    omega
  have hTW : T ⊆ W := sdiff_subset
  have haT : a ∉ T := fun hm => (hWsep a (hTW hm)).2.2.1 haC
  have hvT : v ∉ T := fun hm => (hWsep v (hTW hm)).2.1 rfl
  have haTB : ∀ w ∈ T, ¬ G.Adj a w := by
    intro w hw he
    exact (mem_sdiff.1 hw).2 (mem_erase.2 ⟨(hWsep w (hTW hw)).1, (mem_neighborFinset _ _ _).2 he⟩)
  have hznotJ : z ∉ J := fun hm => (mem_filter.1 hm).2 hzC
  refine matching_finish h c d hcInj hd hcd
    (fun i j => hCI _ (hcIn i) _ (hcIn j))
    (fun i j => hDI _ (hdD i) _ (hdD j)) hcross hmatch
    a z v T hT haT hvT haz hav hzv hazB havB haTB ?_ ?_ ?_
  · intro i
    refine ⟨hac i, ?_, hCI a haC _ (hcIn i), haD _ (hdD i)⟩
    intro he
    exact (Finset.disjoint_left.1 hCD) haC (he.symm ▸ hdD i)
  · intro i
    refine ⟨?_, ?_, ?_, hDI z hzD _ (hdD i)⟩
    · intro he; exact (Finset.disjoint_left.1 hCD) (hcIn i) (he ▸ hzD)
    · intro he; exact hznotJ (he.symm ▸ hdJ i)
    · exact fun he => hzC _ (hcIn i) he.symm
  · intro w hw
    obtain ⟨_, _, hWC, hWD⟩ := hWsep w (hTW hw)
    exact ⟨fun e => hWD (e.symm ▸ hzD),
      fun i => ⟨fun e => hWC (e.symm ▸ hcIn i), fun e => hWD (e.symm ▸ hdD i)⟩⟩

/-- Final route-M statement, once this file passes kernel checking. -/
theorem upper_matching : RamseyProp 3 6 18 := by
  intro G
  classical
  by_contra h
  have hg : Good G := good_of_not h
  exact no_good_matching hg (by simp) (0 : Fin 18)

#print axioms upper_matching
end R36Paper

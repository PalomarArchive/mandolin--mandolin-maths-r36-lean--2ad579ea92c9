module

public import R36Paper.Common

@[expose] public section

open SimpleGraph Finset
namespace R36Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- M1: if two independent blocks of size four are disjoint, at most one
vertex of the second block can have no red attachment to the first. -/
lemma unmatched_le_one (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b) :
    (D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d)).card ≤ 1 := by
  classical
  let U := D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d)
  have hsub : U ⊆ D := filter_subset _ _
  have hdisj : Disjoint C U := hCD.mono_right hsub
  have hI := h.ind (C ∪ U) (indep_union hiC
    (fun x hx y hy => hiD x (hsub hx) y (hsub hy))
    (fun c hc d hd => (mem_filter.1 hd).2 c hc))
  rw [card_union_of_disjoint hdisj, hC] at hI
  change U.card ≤ 1
  omega

/-- M1: with a known unmatched vertex, exactly three vertices in the second
block have red attachments. This is the cardinal part of the three-matching. -/
lemma matched_card_three (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hD : D.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b)
    (z : V) (hz : z ∈ D) (hzC : ∀ c ∈ C, ¬ G.Adj c z) :
    (D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))).card = 3 := by
  classical
  have hU := unmatched_le_one h C D hC hCD hiC hiD
  have hzU : z ∈ D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d) :=
    mem_filter.2 ⟨hz, hzC⟩
  have hpos := card_pos.2 ⟨z, hzU⟩
  have hsum := card_filter_add_card_filter_not (s := D)
    (fun d => ∀ c ∈ C, ¬ G.Adj c d)
  omega

/-- M2: picking one endpoint from each of three matching edges, all black
to w, gives an independent triple. The hypotheses encode the matching and
the two independent blocks, not the sought Ramsey bound. -/
lemma matching_transversal (h : Good G) (c d : Fin 3 → V)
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
  classical
  let f : Fin 3 → V := fun i => if G.Adj w (c i) then d i else c i
  have hinj : Function.Injective f := by
    intro i j e
    by_cases hi : G.Adj w (c i) <;> by_cases hj : G.Adj w (c j)
    · exact hd (by simpa [f, hi, hj] using e)
    · have e' : d i = c j := by simpa [f, hi, hj] using e
      exact False.elim (hcd j i e'.symm)
    · have e' : c i = d j := by simpa [f, hi, hj] using e
      exact False.elim (hcd i j e')
    · exact hc (by simpa [f, hi, hj] using e)
  have hblack : ∀ i, ¬ G.Adj w (f i) := by
    intro i
    by_cases hi : G.Adj w (c i)
    · simpa [f, hi] using (fun he : G.Adj w (d i) => h.tri hi he (hmatch i))
    · simp [f, hi]
  have hind : ∀ i j, ¬ G.Adj (f i) (f j) := by
    intro i j
    by_cases e : i = j
    · subst j
      exact G.irrefl
    by_cases hi : G.Adj w (c i) <;> by_cases hj : G.Adj w (c j)
    · simpa [f, hi, hj] using hdd i j
    · simpa [f, hi, hj] using (fun he : G.Adj (d i) (c j) => hcross j i (fun hji => e hji.symm) he.symm)
    · simpa [f, hi, hj] using hcross i j e
    · simpa [f, hi, hj] using hcc i j
  refine ⟨univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simp
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    exact hind i j
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact hblack i
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    by_cases hi : G.Adj w (c i)
    · exact Or.inr ⟨i, by simp [f, hi]⟩
    · exact Or.inl ⟨i, by simp [f, hi]⟩

/-- M2, first branch: independent triple plus three distinct black vertices. -/
lemma six_from_triple (h : Good G) (S : Finset V) (hS : S.card = 3)
    (hI : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (a z w : V)
    (ha : a ∉ S) (hz : z ∉ S) (hw : w ∉ S)
    (haz : a ≠ z) (haw : a ≠ w) (hzw : z ≠ w)
    (haS : ∀ x ∈ S, ¬ G.Adj a x)
    (hzS : ∀ x ∈ S, ¬ G.Adj z x)
    (hwS : ∀ x ∈ S, ¬ G.Adj w x)
    (hazB : ¬ G.Adj a z) (hawB : ¬ G.Adj a w) (hzwB : ¬ G.Adj z w) : False := by
  classical
  have hz' : z ∉ insert w S := by simp [hzw, hz]
  have ha' : a ∉ insert z (insert w S) := by simp [haz, haw, ha]
  have h1 := indep_insert hI hwS
  have h2 : ∀ x ∈ insert w S, ¬ G.Adj z x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hzwB
    · exact hzS x hx
  have h3 : ∀ x ∈ insert z (insert w S), ¬ G.Adj a x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hazB
    rcases mem_insert.1 hx with rfl | hx
    · exact hawB
    · exact haS x hx
  have hbad := h.ind _ (indep_insert (indep_insert h1 h2) h3)
  rw [card_insert_of_notMem ha', card_insert_of_notMem hz', card_insert_of_notMem hw, hS] at hbad
  omega

/-- M2, final branch: the four black neighbours of a are all red to z and
v is red to z. Triangle-freeness makes T ∪ {v} independent, and a completes six. -/
lemma matching_final_branch (h : Good G) (T : Finset V)
    (hT : T.card = 4) (a v z : V) (ha : a ∉ T) (hv : v ∉ T)
    (hav : a ≠ v) (hvz : G.Adj z v)
    (hzT : ∀ t ∈ T, G.Adj z t) (haT : ∀ t ∈ T, ¬ G.Adj a t)
    (havB : ¬ G.Adj a v) : False := by
  classical
  have hI : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hzT x hx) (hzT y hy)
  have hvT : ∀ x ∈ T, ¬ G.Adj v x := fun x hx => h.tri hvz (hzT x hx)
  have ha' : a ∉ insert v T := by simp [hav, ha]
  have haT' : ∀ x ∈ insert v T, ¬ G.Adj a x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact havB
    · exact haT x hx
  have hbad := h.ind _ (indep_insert (indep_insert hI hvT) haT')
  rw [card_insert_of_notMem ha', card_insert_of_notMem hv, hT] at hbad
  omega

#print axioms matched_card_three
#print axioms matching_transversal
#print axioms six_from_triple
#print axioms matching_final_branch

/-- M1, graph-level cross-edge uniqueness. Applied with the roots reversed,
this proves that all red edges between the two black four-cliques form a matching. -/
lemma cross_at_most_one (h : Good G) (hV : Fintype.card V = 18)
    {u v b c₁ c₂ : V} (huv : G.Adj u v)
    (hb : b ∈ (G.neighborFinset v).erase u)
    (hc₁ : c₁ ∈ (G.neighborFinset u).erase v)
    (hc₂ : c₂ ∈ (G.neighborFinset u).erase v)
    (he₁ : G.Adj b c₁) (he₂ : G.Adj b c₂) : c₁ = c₂ := by
  classical
  rw [mem_erase, mem_neighborFinset] at hb hc₁ hc₂
  by_contra hne
  have hblack : ¬ G.Adj u b := h.tri huv.symm hb.2
  have hcodeg := (codeg h hV hb.1.symm hblack).2
  have hS : ({v, c₁, c₂} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ⟨huv, hb.2.symm⟩
    · exact ⟨hc₁.2, he₁⟩
    · exact ⟨hc₂.2, he₂⟩
  have hv : v ∉ ({c₁, c₂} : Finset V) := by simp [Ne.symm hc₁.1, Ne.symm hc₂.1]
  have hcard : ({v, c₁, c₂} : Finset V).card = 3 := by
    rw [card_insert_of_notMem hv, card_pair_eq_two_iff.2 hne]
  have hle := card_le_card hS
  omega

/-- M2, both branches combined: the normalised local configuration of Paper I
is impossible. All geometric assumptions are stated explicitly; the next step
is to derive them from the actual root edge and matching construction. -/
lemma matching_finish (h : Good G) (c d : Fin 3 → V)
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
  classical
  by_cases hzT : ∀ w ∈ T, G.Adj z w
  · exact matching_final_branch h T hT a v z ha hv hav hvz hzT haT havB
  · push Not at hzT
    obtain ⟨w, hw, hzwB⟩ := hzT
    obtain ⟨S, hS, hI, hwS, hmem⟩ :=
      matching_transversal h c d hc hd hcd hcc hdd hcross hmatch w
    have haS : a ∉ S := by
      intro hm
      rcases hmem a hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (haC i).1 hi
      · exact (haC i).2.1 hi
    have hzS : z ∉ S := by
      intro hm
      rcases hmem z hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (hzC i).1 hi
      · exact (hzC i).2.1 hi
    have hwNot : w ∉ S := by
      intro hm
      rcases hmem w hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ((hsep w hw).2 i).1 hi
      · exact ((hsep w hw).2 i).2 hi
    have haBlack : ∀ x ∈ S, ¬ G.Adj a x := by
      intro x hx
      rcases hmem x hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi]; exact (haC i).2.2.1
      · rw [hi]; exact (haC i).2.2.2
    have hzBlack : ∀ x ∈ S, ¬ G.Adj z x := by
      intro x hx
      rcases hmem x hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi]; exact (hzC i).2.2.1
      · rw [hi]; exact (hzC i).2.2.2
    have haw : a ≠ w := fun e => ha (by simpa [e] using hw)
    exact six_from_triple h S hS hI a z w haS hzS hwNot haz haw (hsep w hw).1.symm
      haBlack hzBlack hwS hazB (haT w hw) hzwB

#print axioms cross_at_most_one
#print axioms matching_finish

end R36Paper

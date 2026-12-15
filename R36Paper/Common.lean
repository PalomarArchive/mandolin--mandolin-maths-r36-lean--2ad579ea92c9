module

/-
Common prerequisites L1–L4, NOT the new completions.
Adapted from Mayank Kejriwal, SmallRamsey/RamseyR36.lean, commit 8b95565298eb8dc503310ae7ba4ee92bc1373f85, MIT licence.
Only Steps 1–3 and the neighbourhood double counting part of Step 4 are reused.
Importing RamseySearch (not RamseyR36) avoids importing the existing R(3,6) theorem.
The five-regularity proof is the upstream equivalent reduction, not yet a line-by-line
formalization of Paper I L2. See THIRD_PARTY_LICENSE.
-/
public import SmallRamsey.RamseySearch

@[expose] public section

open SimpleGraph Finset
namespace R36Paper

theorem ramseyProp_3_5_14 : RamseyProp 3 5 14 :=
  (ramseyProp_two 5).add ramseyProp_3_4_9 (by decide)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A hypothetical counterexample: no triangle, and no 6 mutually
non-adjacent vertices. -/
structure Good (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c
  ind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 5

omit [Fintype V] [DecidableRel G.Adj] in
lemma good_of_not (hG : ¬ (¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6)) : Good G := by
  have h3 : G.CliqueFree 3 := by
    by_contra h; exact hG (Or.inl h)
  have h6 : Gᶜ.CliqueFree 6 := by
    by_contra h; exact hG (Or.inr h)
  constructor
  · intro a b c hab hac hbc
    exact (exists_triangle_iff.2 ⟨a, b, c, hab, hac, hbc⟩) h3
  · intro S hS
    by_contra hlt
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
    refine h6 T ⟨?_, hTc⟩
    intro a ha b hb hab
    rw [compl_adj]
    exact ⟨hab, hS a (hTS (mem_coe.1 ha)) b (hTS (mem_coe.1 hb))⟩

/-! ### Tools for building sets of mutually non-adjacent vertices -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_insert {S : Finset V} {x : V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hx : ∀ a ∈ S, ¬ G.Adj x a) : ∀ a ∈ insert x S, ∀ b ∈ insert x S, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]; exact G.irrefl
  · rw [ha]; exact hx b hb
  · rw [hb]; exact fun e => hx a ha e.symm
  · exact hS a ha b hb

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_union {S T : Finset V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) (hST : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b) :
    ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_union] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hS a ha b hb
  · exact hST a ha b hb
  · exact fun e => hST b hb a ha e.symm
  · exact hT a ha b hb

/-- In a triangle-free graph, a Ramsey bound `R(3,t) ≤ n` produces `t`
mutually non-adjacent vertices inside any set of `n` vertices. -/
lemma exists_indep (h : Good G) {t n : ℕ} (hR : RamseyProp 3 t n) (S : Finset V)
    (hS : n ≤ S.card) :
    ∃ I ⊆ S, I.card = t ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  let f : {x // x ∈ S} ↪ V := Function.Embedding.subtype _
  have hcard : n ≤ Fintype.card {x // x ∈ S} := by rw [Fintype.card_coe]; exact hS
  rcases hR.of_card hcard (G.comap f) with h1 | h1
  · exfalso
    rw [exists_triangle_iff] at h1
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h1
    exact h.tri hab hac hbc
  · unfold CliqueFree at h1
    push Not at h1
    obtain ⟨I', hI'⟩ := h1
    refine ⟨I'.map f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · rw [card_map]; exact hI'.card_eq
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      by_cases e : a' = b'
      · rw [e] at hab; exact G.irrefl hab
      · have := hI'.isClique (mem_coe.2 ha') (mem_coe.2 hb') e
        rw [compl_adj] at this
        exact this.2 hab

/-! ### Step 1: every vertex has 4 or 5 neighbours -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma nb_indep (h : Good G) (v : V) [Fintype (G.neighborSet v)] :
    ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b :=
  fun _ ha _ hb => h.tri ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb)

lemma deg_le (h : Good G) (v : V) : (G.neighborFinset v).card ≤ 5 :=
  h.ind _ (nb_indep h v)

/-- The non-neighbours of `v` (other than `v` itself). -/
def Q (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)

lemma mem_Q {v x : V} : x ∈ Q G v ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [Q]

lemma card_Q (v : V) : (Q G v).card + (G.neighborFinset v).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ ¬ G.Adj v x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ ¬ G.Adj v x))) = insert v (G.neighborFinset v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
    tauto
  have h3 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
    card_insert_of_notMem (by simp)
  rw [h2, h3, card_univ] at h1
  unfold Q
  omega

lemma four_le_deg (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    4 ≤ (G.neighborFinset v).card := by
  by_contra hlt
  have hQ : 14 ≤ (Q G v).card := by
    have := card_Q (G := G) v
    omega
  obtain ⟨I, hIQ, hIc, hI⟩ := exists_indep h ramseyProp_3_5_14 (Q G v) hQ
  have hv : v ∉ I := fun hv => (mem_Q.1 (hIQ hv)).1 rfl
  have := h.ind (insert v I) (indep_insert hI (fun a ha => (mem_Q.1 (hIQ ha)).2))
  rw [card_insert_of_notMem hv, hIc] at this
  omega

/-! ### Step 2: non-adjacent vertices have at least 8 neighbours between them -/

lemma eight_le_union (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) : 8 ≤ (G.neighborFinset v ∪ G.neighborFinset w).card := by
  by_contra hlt
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x))) ⊆
      insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w)) := by
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_neighborFinset]
    tauto
  have h3 := card_le_card h2
  have h4 := card_insert_le v (insert w (G.neighborFinset v ∪ G.neighborFinset w))
  have h5 := card_insert_le w (G.neighborFinset v ∪ G.neighborFinset w)
  rw [card_univ, hV] at h1
  have hC : 9 ≤ (univ.filter (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)).card := by
    omega
  obtain ⟨I, hIC, hIc, hI⟩ := exists_indep h ramseyProp_3_4_9 _ hC
  have hm : ∀ x ∈ I, x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x := fun x hx => by
    simpa using hIC hx
  have hw : w ∉ I := fun hw => (hm w hw).2.1 rfl
  have hv : v ∉ insert w I := by
    rw [mem_insert]
    rintro (e | e)
    · exact hvw e
    · exact (hm v e).1 rfl
  have := h.ind (insert v (insert w I))
    (indep_insert (indep_insert hI (fun a ha => (hm a ha).2.2.2)) (fun a ha => by
      rw [mem_insert] at ha
      rcases ha with ha | ha
      · rw [ha]; exact hadj
      · exact (hm a ha).2.2.1))
  rw [card_insert_of_notMem hv, card_insert_of_notMem hw, hIc] at this
  omega

/-! ### Step 3: every vertex has exactly 5 neighbours -/

lemma deg_eq (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    (G.neighborFinset v).card = 5 := by
  have h4 := four_le_deg h hV v
  have h5 := deg_le h v
  by_contra hne
  obtain ⟨u, hu⟩ : (G.neighborFinset v).Nonempty := card_pos.1 (by omega)
  have huv : G.Adj v u := (mem_neighborFinset _ _ _).1 hu
  have hBc : 3 ≤ ((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm)]
    have := four_le_deg h hV u
    omega
  -- a neighbour `b ≠ v` of `u` is adjacent to no other neighbour of `v`
  have key : ∀ a ∈ (G.neighborFinset v).erase u, ∀ b ∈ (G.neighborFinset u).erase v,
      ¬ G.Adj a b := by
    intro u' hu' b hb hadj
    rw [mem_erase, mem_neighborFinset] at hb hu'
    have hvb : ¬ G.Adj v b := fun e => h.tri huv.symm hb.2 e
    have h8 := eight_le_union h hV (Ne.symm hb.1) hvb
    have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset b)
    have h5b := deg_le h b
    have h2 : 1 < (G.neighborFinset v ∩ G.neighborFinset b).card := by
      rw [one_lt_card]
      refine ⟨u, ?_, u', ?_, Ne.symm hu'.1⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨huv, hb.2.symm⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨hu'.2, hadj.symm⟩
    omega
  have hdisj : Disjoint ((G.neighborFinset v).erase u) ((G.neighborFinset u).erase v) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    rw [mem_erase, mem_neighborFinset] at ha ha'
    exact h.tri huv ha.2 ha'.2
  have := h.ind ((G.neighborFinset v).erase u ∪ (G.neighborFinset u).erase v)
    (indep_union
      (fun a ha b hb => nb_indep h v a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (fun a ha b hb => nb_indep h u a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      key)
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hu] at this
  omega

/-- Two distinct non-adjacent vertices have 1 or 2 common neighbours. -/
lemma codeg (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) :
    1 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card ∧
      (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2 := by
  have h8 := eight_le_union h hV hvw hadj
  have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have hv := deg_eq h hV v
  have hw := deg_eq h hV w
  refine ⟨?_, by omega⟩
  by_contra h0
  have hempty : G.neighborFinset v ∩ G.neighborFinset w = ∅ := card_eq_zero.1 (by omega)
  have hwv : w ∉ G.neighborFinset v := by rw [mem_neighborFinset]; exact hadj
  have := h.ind (insert w (G.neighborFinset v)) (indep_insert (nb_indep h v) (fun a ha e => by
    have : a ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨(mem_neighborFinset _ _ _).1 ha, e⟩
    rw [hempty] at this
    exact notMem_empty a this))
  rw [card_insert_of_notMem hwv, hv] at this
  omega



/-- The neighbours of `v` that are adjacent to `w`. -/
def R (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => G.Adj u w)

lemma mem_R {v w u : V} : u ∈ R G v w ↔ G.Adj v u ∧ G.Adj u w := by
  simp [R]

lemma R_eq_inter (v w : V) : R G v w = G.neighborFinset v ∩ G.neighborFinset w := by
  ext u
  rw [mem_R, mem_inter, mem_neighborFinset, mem_neighborFinset]
  exact ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩

lemma card_R (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hw : w ∈ Q G v) :
    1 ≤ (R G v w).card ∧ (R G v w).card ≤ 2 := by
  rw [R_eq_inter]
  exact codeg h hV (Ne.symm (mem_Q.1 hw).1) (mem_Q.1 hw).2


/-- The non-neighbours of `v` that are adjacent to `u`. -/
def Bq (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  (Q G v).filter (fun b => G.Adj u b)

lemma mem_Bq {v u b : V} : b ∈ Bq G v u ↔ b ∈ Q G v ∧ G.Adj u b := by
  simp [Bq]

lemma card_Bq (h : Good G) (hV : Fintype.card V = 18) {v u : V} (hu : G.Adj v u) :
    (Bq G v u).card = 4 := by
  have h1 : Bq G v u = (G.neighborFinset u).erase v := by
    ext b
    rw [mem_Bq, mem_Q, mem_erase, mem_neighborFinset]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, fun e => h.tri hu.symm hh.2 e⟩, hh.2⟩⟩
  rw [h1, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hu.symm), deg_eq h hV u]


/-- L4: every root has exactly four non-neighbours of codegree one. -/
lemma card_unique_common (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    ((Q G v).filter (fun w => (R G v w).card = 1)).card = 4 := by
  -- double counting of the edges between neighbours and non-neighbours of v
  have hsum : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = ∑ w ∈ Q G v, (R G v w).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have hL : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = 20 := by
    rw [sum_congr rfl (fun u hu => card_Bq h hV ((mem_neighborFinset _ _ _).1 hu)),
      sum_const, deg_eq h hV v]
    rfl
  have hQ : (Q G v).card = 12 := by
    have := card_Q (G := G) v
    have := deg_eq h hV v
    omega
  have hsplit := sum_filter_add_sum_filter_not (Q G v) (fun w => (R G v w).card = 1)
    (fun w => (R G v w).card)
  have hcards := card_filter_add_card_filter_not (s := Q G v) (fun w => (R G v w).card = 1)
  have h1 : ∑ w ∈ (Q G v).filter (fun w => (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => (R G v w).card = 1)).card := by
    rw [sum_congr rfl (fun w hw => (mem_filter.1 hw).2), sum_const, smul_eq_mul, mul_one]
  have h2 : ∑ w ∈ (Q G v).filter (fun w => ¬ (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => ¬ (R G v w).card = 1)).card * 2 := by
    rw [sum_congr rfl (fun w hw => (by
      have := card_R h hV (mem_filter.1 hw).1
      have := (mem_filter.1 hw).2
      omega : (R G v w).card = 2)), sum_const, smul_eq_mul]
  have hQ1 : ((Q G v).filter (fun w => (R G v w).card = 1)).card = 4 := by
    rw [h1, h2, ← hsum, hL] at hsplit
    omega
  exact hQ1

lemma exists_unique_common (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ (G.neighborFinset v ∩ G.neighborFinset w).card = 1 := by
  have hc := card_unique_common h hV v
  obtain ⟨w, hw⟩ : ((Q G v).filter (fun w => (R G v w).card = 1)).Nonempty :=
    card_pos.1 (by omega)
  obtain ⟨hwQ, hwR⟩ := mem_filter.1 hw
  rw [R_eq_inter] at hwR
  exact ⟨w, (mem_Q.1 hwQ).1, (mem_Q.1 hwQ).2, hwR⟩

#print axioms deg_eq
#print axioms codeg
#print axioms exists_unique_common
end R36Paper

module

/- Module-format adaptation of SmallRamsey/RamseySmall.lean, from Mayank Kejriwal's small-ramsey-lean,
   https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85
   MIT licence; see THIRD_PARTY_LICENSE. Original mathematical content retained. -/
/-
  More small Ramsey numbers, proved in Lean:

      R(3,4) = 9,    R(4,4) = 18,    R(3,3,3) = 17.

  The method is the same in each case.
  * Upper bound: a counting argument at one vertex, which reduces the problem
    to a smaller Ramsey number already proved.
  * Lower bound: one explicit colouring, checked exhaustively by Lean.

  This file builds on `SmallRamsey/Ramsey.lean`, which defines `RamseyProp`
  and `ramsey` and proves R(3,3) = 6.
-/
public import SmallRamsey.Ramsey

@[expose] public section

open SimpleGraph Finset

/-! ## General tools -/

/-- To pin down a Ramsey number it is enough to show the property holds at
`n + 1` and fails at `n`. -/
lemma ramsey_eq {s t n : ℕ} (h : RamseyProp s t (n + 1)) (h' : ¬ RamseyProp s t n) :
    ramsey s t = n + 1 := by
  unfold ramsey
  apply le_antisymm
  · exact Nat.sInf_le h
  · apply le_csInf ⟨n + 1, h⟩
    intro m hm
    by_contra hlt
    exact h' (RamseyProp.mono hm (by omega))

/-- Swapping the two colours. -/
lemma RamseyProp.symm {s t n : ℕ} (h : RamseyProp s t n) : RamseyProp t s n := by
  intro G
  have := h Gᶜ
  rw [compl_compl] at this
  exact this.symm

/-- A red clique among some of the vertices is a red clique. -/
lemma not_cliqueFree_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f).CliqueFree k) : ¬ G.CliqueFree k :=
  fun hG => h (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)

/-- A blue clique among some of the vertices is a blue clique. -/
lemma not_cliqueFree_compl_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f)ᶜ.CliqueFree k) : ¬ Gᶜ.CliqueFree k := by
  refine fun hG => h (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
  intro a b hab
  simpa [compl_adj] using hab

/-- The Ramsey property transfers from `Fin n` to any vertex set with at
least `n` elements. -/
lemma RamseyProp.of_card {s t n : ℕ} (h : RamseyProp s t n) {V : Type*} [Fintype V]
    (hV : n ≤ Fintype.card V) (G : SimpleGraph V) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases h (G.comap f) with h1 | h1
  · exact Or.inl (not_cliqueFree_of_comap f G h1)
  · exact Or.inr (not_cliqueFree_compl_of_comap f G h1)

/-- If all the vertices in the image of `f` are red neighbours of `v`, a red
`k`-clique among them extends, by adding `v`, to a red `(k+1)`-clique. -/
lemma not_cliqueFree_succ_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) (v : V)
    (hf : ∀ w, G.Adj v (f w)) {k : ℕ} (h : ¬ (G.comap f).CliqueFree k) :
    ¬ G.CliqueFree (k + 1) := by
  classical
  unfold CliqueFree at h ⊢
  push Not at h ⊢
  obtain ⟨S, hS⟩ := h
  refine ⟨insert v (S.map f), IsNClique.insert ?_ ?_⟩
  · rw [isNClique_iff]
    refine ⟨?_, by rw [card_map]; exact hS.card_eq⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hS.isClique hx' hy' (fun e => hxy (by rw [e]))
  · intro b hb
    obtain ⟨w, -, rfl⟩ := mem_map.1 hb
    exact hf w

/-- **The key step (red version).** Suppose `a` vertices force a red
`s`-clique or a blue `t`-clique. If a vertex `v` has at least `a` red
neighbours, then the whole graph has a red `(s+1)`-clique or a blue
`t`-clique: look only at the red neighbours of `v`. -/
lemma step_red {V : Type*} (G : SimpleGraph V) {s t a : ℕ} (ha : RamseyProp s t a)
    (v : V) [Fintype (G.neighborSet v)] (hv : a ≤ G.degree v) :
    ¬ G.CliqueFree (s + 1) ∨ ¬ Gᶜ.CliqueFree t := by
  -- `f` is the inclusion of the red neighbours of `v` into `V`
  let f : {x // x ∈ G.neighborFinset v} ↪ V := Function.Embedding.subtype _
  have hcard : a ≤ Fintype.card {x // x ∈ G.neighborFinset v} := by
    rw [Fintype.card_coe]; exact hv
  rcases ha.of_card hcard (G.comap f) with h1 | h1
  · left
    exact not_cliqueFree_succ_of_comap f G v
      (fun w => (mem_neighborFinset G v w.1).1 w.2) h1
  · right
    exact not_cliqueFree_compl_of_comap f G h1

/-- **The key step (blue version)**: the same with the colours swapped. -/
lemma step_blue {V : Type*} (G : SimpleGraph V) {s t b : ℕ} (hb : RamseyProp s t b)
    (v : V) [Fintype (Gᶜ.neighborSet v)] (hv : b ≤ Gᶜ.degree v) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree (t + 1) := by
  have := step_red Gᶜ hb.symm v hv
  rw [compl_compl] at this
  exact this.symm

/-- `R(2,t) ≤ t`: with `t` vertices, either there is a red edge, or every
edge is blue and all `t` vertices form a blue clique. -/
lemma ramseyProp_two (t : ℕ) : RamseyProp 2 t t := by
  intro G
  by_cases h : G.CliqueFree 2
  · right
    rw [cliqueFree_two] at h
    subst h
    rw [compl_bot]
    exact (not_cliqueFree_iff_top_isContained t).2 (IsContained.refl _)
  · exact Or.inl h

/-! ## Tools for the lower bounds -/

/-- No four mutually adjacent vertices means no 4-clique. -/
lemma cliqueFree_four_of {V : Type*} {G : SimpleGraph V}
    (h : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) :
    G.CliqueFree 4 := by
  by_contra hc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).1 hc
  have key : ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) :=
    fun i j hij => f.toHom.map_adj hij
  exact h ⟨f 0, f 1, f 2, f 3, key _ _ (by decide), key _ _ (by decide),
    key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩

/-- A *circulant* graph on `n` vertices arranged in a circle: `i` and `j` are
adjacent when the step from one to the other, going round the circle, is one
of the distances listed in `D`. -/
def circulant (n : ℕ) (D : List ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + n - j.val) % n ∈ D ∨ (j.val + n - i.val) % n ∈ D)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (D : List ℕ) : DecidableRel (circulant n D).Adj := fun i j => by
  unfold circulant; infer_instance

/-! ## R(3,4) = 9 -/

/-- Upper bound. Take any vertex `v` among 9; it has 8 other vertices.
* 4 or more red neighbours: among them a red edge (red triangle with `v`) or
  a blue 4-clique.
* 6 or more blue neighbours: among them a red triangle or a blue triangle
  (blue 4-clique with `v`), by R(3,3) = 6.
* Otherwise every vertex has exactly 3 red neighbours. But then the red
  degrees add up to 9 × 3 = 27, which is odd, while a sum of degrees is always
  twice the number of edges. Contradiction. -/
theorem ramseyProp_3_4_9 : RamseyProp 3 4 9 := by
  intro G
  classical
  by_contra hcon
  have hall : ∀ v, G.degree v = 3 := by
    intro v
    have hdeg : Gᶜ.degree v = 9 - 1 - G.degree v := by simpa using G.degree_compl v
    have hlt : G.degree v < 9 := by simpa using G.degree_lt_card_verts v
    have h4 : ¬ 4 ≤ G.degree v := fun h => hcon (step_red G (ramseyProp_two 4) v h)
    have h6 : ¬ 6 ≤ Gᶜ.degree v := fun h => hcon (step_blue G ramseyProp_3_3_6 v h)
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Lower bound: 8 vertices in a circle, red between neighbours and between
opposite vertices, blue otherwise. No red triangle and no blue 4-clique. -/
theorem not_ramseyProp_3_4_8 : ¬ RamseyProp 3 4 8 := by
  intro h
  rcases h (circulant 8 [1, 4]) with h1 | h1
  · rw [exists_triangle_iff] at h1
    revert h1
    decide
  · apply h1
    apply cliqueFree_four_of
    simp only [compl_adj]
    decide +kernel

theorem ramsey_3_4 : ramsey 3 4 = 9 :=
  ramsey_eq ramseyProp_3_4_9 not_ramseyProp_3_4_8

/-! ## R(4,4) = 18 -/

/-- Upper bound. A vertex among 18 has 17 others, so at least 9 red or at
least 9 blue neighbours. Apply R(3,4) = 9 (or its mirror image) to them. -/
theorem ramseyProp_4_4_18 : RamseyProp 4 4 18 := by
  intro G
  classical
  have hdeg : Gᶜ.degree 0 = 18 - 1 - G.degree 0 := by
    simpa using G.degree_compl (0 : Fin 18)
  have hlt : G.degree 0 < 18 := by simpa using G.degree_lt_card_verts (0 : Fin 18)
  have hcases : 9 ≤ G.degree 0 ∨ 9 ≤ Gᶜ.degree 0 := by omega
  rcases hcases with h | h
  · exact step_red G ramseyProp_3_4_9 0 h
  · exact step_blue G ramseyProp_3_4_9.symm 0 h

/-- Lower bound: the Paley graph on 17 vertices. Two vertices are red when
their difference is a square modulo 17 (±1, ±2, ±4, ±8), blue otherwise.
Lean checks all 4-element subsets in both colours. -/
theorem not_ramseyProp_4_4_17 : ¬ RamseyProp 4 4 17 := by
  intro h
  rcases h (circulant 17 [1, 2, 4, 8]) with h1 | h1
  · apply h1
    apply cliqueFree_four_of
    decide +kernel
  · apply h1
    apply cliqueFree_four_of
    simp only [compl_adj]
    decide +kernel

theorem ramsey_4_4 : ramsey 4 4 = 18 :=
  ramsey_eq ramseyProp_4_4_18 not_ramseyProp_4_4_17

/-! ## R(3,3,3) = 17 (three colours)

A 3-colouring of the complete graph on `n` vertices is a symmetric function
`c` assigning one of three colours to each pair. -/

/-- Every 3-colouring of the complete graph on `n` vertices has a
one-coloured triangle. -/
def RamseyProp3 (n : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin 3, (∀ i j, c i j = c j i) →
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x z = c y z

/-- The three-colour Ramsey number `R(3,3,3)`. -/
noncomputable def ramsey333 : ℕ := sInf {n | RamseyProp3 n}

lemma RamseyProp3.mono {m n : ℕ} (h : RamseyProp3 m) (hmn : m ≤ n) : RamseyProp3 n := by
  intro c hc
  obtain ⟨x, y, z, hxy, hxz, hyz, h1, h2⟩ :=
    h (fun i j => c (Fin.castLE hmn i) (Fin.castLE hmn j)) (fun i j => hc _ _)
  have hinj := Fin.castLE_injective hmn
  exact ⟨_, _, _, hinj.ne hxy, hinj.ne hxz, hinj.ne hyz, h1, h2⟩

/-- Upper bound. Vertex 0 has 16 edges in 3 colours, so some colour `k`
occurs at least 6 times; let `S` be those 6 neighbours. If any pair in `S`
has colour `k`, it makes a triangle with vertex 0. Otherwise `S` is coloured
with only the two remaining colours, and R(3,3) = 6 gives a triangle. -/
theorem ramseyProp3_17 : RamseyProp3 17 := by
  intro c hc
  classical
  -- pigeonhole: some colour k is used on more than 5 of the 16 edges at 0
  obtain ⟨k, -, hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin 17)).erase 0) (t := (univ : Finset (Fin 3)))
    (f := fun x => c 0 x) (n := 5) (fun _ _ => mem_univ _) (by simp)
  set S := {x ∈ (univ : Finset (Fin 17)).erase 0 | c 0 x = k} with hS
  have hmem : ∀ x : {x // x ∈ S}, (0 : Fin 17) ≠ x.1 ∧ c 0 x.1 = k := by
    intro x
    have : x.1 ∈ ((univ : Finset (Fin 17)).erase 0).filter (fun y => c 0 y = k) := x.2
    rw [mem_filter, mem_erase] at this
    exact ⟨fun e => this.1.1 e.symm, this.2⟩
  by_cases hA : ∃ x y : {x // x ∈ S}, x ≠ y ∧ c x.1 y.1 = k
  · -- a pair inside S with colour k: triangle 0, x, y in colour k
    obtain ⟨x, y, hxy, hcxy⟩ := hA
    refine ⟨0, x.1, y.1, (hmem x).1, (hmem y).1, fun e => hxy (Subtype.ext e), ?_, ?_⟩
    · rw [(hmem x).2, (hmem y).2]
    · rw [(hmem y).2, hcxy]
  · -- no pair inside S has colour k: only colours k+1 and k+2 occur in S
    push Not at hA
    let H : SimpleGraph {x // x ∈ S} :=
      { Adj := fun a b => a ≠ b ∧ c a.1 b.1 = k + 1
        symm := ⟨fun a b h => ⟨h.1.symm, by rw [hc]; exact h.2⟩⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    have hcard : 6 ≤ Fintype.card {x // x ∈ S} := by
      rw [Fintype.card_coe]; omega
    -- in Fin 3, a colour different from k and from k+1 must be k+2
    have third : ∀ k x : Fin 3, x ≠ k → x ≠ k + 1 → x = k + 2 := by decide
    have blue : ∀ a b : {x // x ∈ S}, Hᶜ.Adj a b → c a.1 b.1 = k + 2 := by
      intro a b hab
      rw [compl_adj] at hab
      exact third k _ (hA a b hab.1) (fun e => hab.2 ⟨hab.1, e⟩)
    have ne : ∀ a b : {x // x ∈ S}, a ≠ b → a.1 ≠ b.1 := fun a b h e => h (Subtype.ext e)
    rcases ramseyProp_3_3_6.of_card hcard H with h1 | h1
    · -- triangle in colour k+1
      rw [exists_triangle_iff] at h1
      obtain ⟨x, y, z, hxy, hxz, hyz⟩ := h1
      exact ⟨x.1, y.1, z.1, ne _ _ hxy.1, ne _ _ hxz.1, ne _ _ hyz.1,
        by rw [hxy.2, hxz.2], by rw [hxz.2, hyz.2]⟩
    · -- triangle in colour k+2
      rw [exists_triangle_iff] at h1
      obtain ⟨x, y, z, hxy, hxz, hyz⟩ := h1
      exact ⟨x.1, y.1, z.1, ne _ _ hxy.ne, ne _ _ hxz.ne, ne _ _ hyz.ne,
        by rw [blue _ _ hxy, blue _ _ hxz], by rw [blue _ _ hxz, blue _ _ hyz]⟩

/-- The colour of a pair in the 16-vertex colouring below, as a function of
the bitwise XOR `d` of the two vertex labels. The 15 nonzero values of `d`
are split into three groups of five (the cosets of the cubes in the field
with 16 elements); no group contains two elements together with their XOR. -/
def colour16 (d : ℕ) : Fin 3 :=
  if d ∈ [1, 8, 10, 12, 15] then 0 else if d ∈ [2, 3, 7, 11, 13] then 1 else 2

/-- Lower bound: a 3-colouring of the complete graph on 16 vertices with no
one-coloured triangle. Lean checks all triples. -/
theorem not_ramseyProp3_16 : ¬ RamseyProp3 16 := by
  intro h
  have := h (fun i j => colour16 (i.val ^^^ j.val))
    (fun i j => by rw [Nat.xor_comm])
  revert this
  decide +kernel

theorem ramsey_3_3_3 : ramsey333 = 17 := by
  unfold ramsey333
  apply le_antisymm
  · exact Nat.sInf_le ramseyProp3_17
  · apply le_csInf ⟨17, ramseyProp3_17⟩
    intro m hm
    by_contra hlt
    exact not_ramseyProp3_16 (RamseyProp3.mono hm (by omega))

/-! ## Axiom check -/

#print axioms ramsey_3_4
#print axioms ramsey_4_4
#print axioms ramsey_3_3_3

module

/- Module-format adaptation of SmallRamsey/Ramsey.lean, from Mayank Kejriwal's small-ramsey-lean,
   https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85
   MIT licence; see THIRD_PARTY_LICENSE. Original mathematical content retained. -/
/-
  The Ramsey number R(3,3) = 6, stated and proved in Lean.

  In words: among any 6 people there are 3 mutual friends or 3 mutual
  strangers, and 6 is the smallest number for which this is guaranteed.

  Encoding. A red/blue colouring of the complete graph on n vertices is the
  same thing as a graph `G` on n vertices: red edges are the edges of `G`,
  blue edges are the edges of its complement `Gᶜ`. A "red triangle" is a
  3-clique in `G`; a "blue triangle" is a 3-clique in `Gᶜ`.
-/
public import Mathlib

@[expose] public section

open SimpleGraph

/-! ## The definitions -/

/-- `RamseyProp s t n`: every red/blue colouring of the complete graph on `n`
vertices contains a red clique of size `s` or a blue clique of size `t`. -/
def RamseyProp (s t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t

/-- The Ramsey number `R(s,t)`: the least `n` for which `RamseyProp s t n`
holds. -/
noncomputable def ramsey (s t : ℕ) : ℕ := sInf {n | RamseyProp s t n}

/-! ## Two small tools -/

/-- "Not triangle-free" simply means "there is a triangle". -/
lemma exists_triangle_iff {V : Type*} {G : SimpleGraph V} :
    ¬ G.CliqueFree 3 ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  unfold CliqueFree
  push Not
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    exact ⟨a, b, c, hab, hac, hbc⟩
  · rintro ⟨a, b, c, hab, hac, hbc⟩
    exact ⟨{a, b, c}, is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩⟩

/-- If the property holds for `m` vertices it holds for any larger number `n`:
just look at the first `m` of the `n` vertices. -/
lemma RamseyProp.mono {s t m n : ℕ} (h : RamseyProp s t m) (hmn : m ≤ n) :
    RamseyProp s t n := by
  intro G
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  rcases h (G.comap f) with h1 | h1
  · left
    exact fun hG => h1 (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)
  · right
    refine fun hG => h1 (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
    intro a b hab
    simpa [compl_adj] using hab

/-! ## Upper bound: 6 vertices always suffice

This is the classical pigeonhole argument, split into two steps. -/

/-- **Step 1.** If some vertex `v` has at least 3 red neighbours `a, b, c`,
we are done: either two of them are joined in red (a red triangle with `v`),
or all three pairs are blue (a blue triangle `a b c`). -/
lemma triangle_of_three_neighbours {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] (h : 2 < G.degree v) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 3 := by
  rw [exists_triangle_iff, exists_triangle_iff]
  -- pick three distinct neighbours of v
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h
  rw [mem_neighborFinset] at ha hb hc
  by_cases h1 : G.Adj a b
  · exact Or.inl ⟨v, a, b, ha, hb, h1⟩          -- red triangle v a b
  by_cases h2 : G.Adj a c
  · exact Or.inl ⟨v, a, c, ha, hc, h2⟩          -- red triangle v a c
  by_cases h3 : G.Adj b c
  · exact Or.inl ⟨v, b, c, hb, hc, h3⟩          -- red triangle v b c
  -- none of ab, ac, bc is red, so all are blue: blue triangle a b c
  exact Or.inr ⟨a, b, c, ⟨hab, h1⟩, ⟨hac, h2⟩, ⟨hbc, h3⟩⟩

/-- **Step 2.** With 6 vertices, vertex `0` has 5 other vertices to connect
to, so at least 3 of those edges have the same colour. Apply Step 1 to that
colour. -/
theorem ramseyProp_3_3_6 : RamseyProp 3 3 6 := by
  intro G
  classical
  -- red degree + blue degree of vertex 0 is 5
  have hdeg : Gᶜ.degree 0 = 6 - 1 - G.degree 0 := by
    simpa using G.degree_compl (0 : Fin 6)
  have hle : G.degree 0 < 6 := by
    simpa using G.degree_lt_card_verts (0 : Fin 6)
  -- so one of them is at least 3
  have hcases : 2 < G.degree 0 ∨ 2 < Gᶜ.degree 0 := by omega
  rcases hcases with h | h
  · exact triangle_of_three_neighbours G 0 h
  · -- same argument with the colours swapped (the complement of Gᶜ is G)
    have := triangle_of_three_neighbours Gᶜ 0 h
    rw [compl_compl] at this
    exact this.symm

/-! ## Lower bound: 5 vertices are not enough

The witness is the pentagon: colour the 5 sides red and the 5 diagonals blue.
Neither colour contains a triangle. -/

/-- The pentagon: `i` and `j` are adjacent when they differ by 1 modulo 5. -/
def pentagon : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by omega⟩

instance : DecidableRel pentagon.Adj := fun i j => by
  unfold pentagon; infer_instance

theorem not_ramseyProp_3_3_5 : ¬ RamseyProp 3 3 5 := by
  intro h
  have h5 := h pentagon
  rw [exists_triangle_iff, exists_triangle_iff] at h5
  -- Both claims are finite checks over all triples of 5 vertices;
  -- `decide` asks Lean to evaluate them.
  revert h5
  simp only [compl_adj]
  decide

/-! ## The theorem -/

theorem ramsey_3_3 : ramsey 3 3 = 6 := by
  unfold ramsey
  apply le_antisymm
  · -- R(3,3) ≤ 6 because 6 has the property
    exact Nat.sInf_le ramseyProp_3_3_6
  · -- R(3,3) ≥ 6 because nothing below 6 has it
    apply le_csInf ⟨6, ramseyProp_3_3_6⟩
    intro m hm
    by_contra hlt
    exact not_ramseyProp_3_3_5 (RamseyProp.mono hm (by omega))

#print axioms ramsey_3_3

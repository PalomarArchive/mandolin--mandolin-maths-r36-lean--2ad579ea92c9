module

/- Module-format adaptation of SmallRamsey/RamseySearch.lean, from Mayank Kejriwal's small-ramsey-lean,
   https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85
   MIT licence; see THIRD_PARTY_LICENSE. Original mathematical content retained. -/
/-
  A verified clique search, and general bounds.

  Part 1 defines a small program `hasClique` that searches a graph for a
  clique of a given size, and proves it never misses one. After that, to show
  a concrete graph has no k-clique, it is enough to *run* the program inside
  Lean and observe that it answers `false`. Every lower bound in
  `RamseyTable.lean` is proved this way.

  Part 2 proves the general recurrences
      R(s,t) ≤ R(s-1,t) + R(s,t-1)
  and its improvement by one when both terms are even.
-/
public import SmallRamsey.RamseySmall

@[expose] public section

open SimpleGraph Finset

/-! ## Part 1. A verified clique search -/

/-- `hasClique adj rem k chosen` answers: can the mutually adjacent vertices
in `chosen` be extended by `k` more vertices taken from the list `rem`, so
that all of them are mutually adjacent?

It scans `rem` from the front. For the first vertex `v` there are two options:
take `v` (allowed only if `v` is adjacent to everything chosen so far), or
skip it. -/
def hasClique (adj : ℕ → ℕ → Bool) : List ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | [], _ + 1, _ => false
  | v :: rest, k + 1, chosen =>
      (chosen.all (fun c => adj c v) && hasClique adj rest k (v :: chosen))
        || hasClique adj rest (k + 1) chosen

/-- **The search never misses a clique.** If `S` is a set of `k` mutually
adjacent vertices from `rem`, each adjacent to everything in `chosen`, the
search answers `true`. -/
theorem hasClique_of_clique (adj : ℕ → ℕ → Bool) :
    ∀ (rem : List ℕ) (k : ℕ) (chosen : List ℕ) (S : Finset ℕ),
      (∀ a ∈ S, a ∈ rem) → S.card = k →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = true) →
      (∀ c ∈ chosen, ∀ a ∈ S, adj c a = true) →
      hasClique adj rem k chosen = true := by
  intro rem
  induction rem with
  | nil =>
    intro k chosen S hsub hcard _ _
    cases k with
    | zero => simp [hasClique]
    | succ k =>
      exfalso
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem
        (fun a ha => by simpa using hsub a ha)
      rw [hS] at hcard
      simp at hcard
  | cons v rest ih =>
    intro k chosen S hsub hcard hadj hch
    cases k with
    | zero => simp [hasClique]
    | succ k =>
      simp only [hasClique, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
      by_cases hv : v ∈ S
      · -- v belongs to the clique: take it
        left
        refine ⟨fun c hc => hch c hc v hv, ?_⟩
        apply ih k (v :: chosen) (S.erase v)
        · intro a ha
          rw [Finset.mem_erase] at ha
          have h := hsub a ha.2
          rw [List.mem_cons] at h
          rcases h with h | h
          · exact absurd h ha.1
          · exact h
        · rw [Finset.card_erase_of_mem hv, hcard]; rfl
        · intro a ha b hb hab
          exact hadj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro c hc a ha
          rw [Finset.mem_erase] at ha
          rw [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hadj c hv a ha.2 (Ne.symm ha.1)
          · exact hch c hc a ha.2
      · -- v is not in the clique: skip it
        right
        apply ih (k + 1) chosen S _ hcard hadj hch
        intro a ha
        have h := hsub a ha
        rw [List.mem_cons] at h
        rcases h with h | h
        · exact absurd (h ▸ ha) hv
        · exact h

/-- If the search answers `false`, the graph has no `k`-clique. Here `adj` is
any program that says `true` on every edge of `G`. -/
theorem cliqueFree_of_search {n k : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ i j : Fin n, G.Adj i j → adj i j = true)
    (h : hasClique adj (List.range n) k [] = false) : G.CliqueFree k := by
  intro S hS
  have key := hasClique_of_clique adj (List.range n) k [] (S.map Fin.valEmbedding) ?_ ?_ ?_ ?_
  · rw [h] at key
    exact Bool.false_ne_true key
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ha
    exact List.mem_range.2 x.2
  · rw [Finset.card_map]
    exact hS.card_eq
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
    exact hadj x y (hS.isClique hx hy (fun e => hab (by rw [e])))
  · intro c hc
    simp at hc

/-- The graph on `n` vertices described by a program `adj`: `i` and `j` are
joined when `adj i j` or `adj j i` says `true`. -/
def boolGraph (n : ℕ) (adj : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj i j = true ∨ adj j i = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- No red `k`-clique, by running the search on the red edges. -/
theorem boolGraph_cliqueFree {n k : ℕ} {adj : ℕ → ℕ → Bool}
    (h : hasClique (fun i j => adj i j || adj j i) (List.range n) k [] = false) :
    (boolGraph n adj).CliqueFree k :=
  cliqueFree_of_search _ _ (fun i j hij => by simpa [Bool.or_eq_true] using hij.2) h

/-- No blue `k`-clique, by running the search on the blue edges. -/
theorem boolGraph_compl_cliqueFree {n k : ℕ} {adj : ℕ → ℕ → Bool}
    (h : hasClique (fun i j => !(adj i j || adj j i)) (List.range n) k [] = false) :
    (boolGraph n adj)ᶜ.CliqueFree k :=
  cliqueFree_of_search _ _ (fun i j hij => by
    rw [compl_adj] at hij
    have h2 : ¬ (adj i j = true ∨ adj j i = true) := fun h' => hij.2 ⟨hij.1, h'⟩
    simpa [Bool.or_eq_true] using h2) h

/-- To refute `RamseyProp s t n`, give a colouring and run the two searches. -/
theorem not_ramseyProp_of_search {s t n : ℕ} (adj : ℕ → ℕ → Bool)
    (hred : hasClique (fun i j => adj i j || adj j i) (List.range n) s [] = false)
    (hblue : hasClique (fun i j => !(adj i j || adj j i)) (List.range n) t [] = false) :
    ¬ RamseyProp s t n := by
  intro h
  rcases h (boolGraph n adj) with h1 | h1
  · exact h1 (boolGraph_cliqueFree hred)
  · exact h1 (boolGraph_compl_cliqueFree hblue)

/-- Circulant colouring: red when the circular distance is in the list `D`. -/
def circAdj (n : ℕ) (D : List ℕ) (i j : ℕ) : Bool :=
  D.contains ((i + n - j) % n)

/-- Colouring given by a table: row `i` is a number whose binary digits mark
the red neighbours of vertex `i`. -/
def tableAdj (rows : List ℕ) (i j : ℕ) : Bool :=
  (rows.getD i 0).testBit j

/-! ## Part 2. General upper bounds -/

/-- **The basic recurrence**, `R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t)`.
A vertex among `a + b` has `a + b - 1` others, so it has at least `a` red
neighbours or at least `b` blue ones. -/
theorem RamseyProp.add {s t a b : ℕ} (ha : RamseyProp s (t + 1) a)
    (hb : RamseyProp (s + 1) t b) (hpos : 0 < a + b) :
    RamseyProp (s + 1) (t + 1) (a + b) := by
  intro G
  classical
  let v : Fin (a + b) := ⟨0, hpos⟩
  have hdeg : Gᶜ.degree v = a + b - 1 - G.degree v := by simpa using G.degree_compl v
  have hlt : G.degree v < a + b := by simpa using G.degree_lt_card_verts v
  have hcases : a ≤ G.degree v ∨ b ≤ Gᶜ.degree v := by omega
  rcases hcases with h | h
  · exact step_red G ha v h
  · exact step_blue G hb v h

/-- **The parity improvement.** If `a` and `b` are both even, one vertex fewer
is enough: `R(s+1, t+1) ≤ a + b - 1`. Otherwise every vertex would have
exactly `a - 1` red neighbours; an odd number of vertices each of odd degree
is impossible, because degrees add up to twice the number of edges. -/
theorem RamseyProp.add_even {s t a b : ℕ} (ha : RamseyProp s (t + 1) a)
    (hb : RamseyProp (s + 1) t b) (hae : Even a) (hbe : Even b) (hpos : 0 < a) :
    RamseyProp (s + 1) (t + 1) (a + b - 1) := by
  intro G
  classical
  obtain ⟨a', rfl⟩ := hae
  obtain ⟨b', rfl⟩ := hbe
  by_contra hcon
  have hall : ∀ v, G.degree v = a' + a' - 1 := by
    intro v
    have hdeg : Gᶜ.degree v = a' + a' + (b' + b') - 1 - 1 - G.degree v := by
      simpa using G.degree_compl v
    have hlt : G.degree v < a' + a' + (b' + b') - 1 := by
      simpa using G.degree_lt_card_verts v
    have h1 : ¬ a' + a' ≤ G.degree v := fun h => hcon (step_red G ha v h)
    have h2 : ¬ b' + b' ≤ Gᶜ.degree v := fun h => hcon (step_blue G hb v h)
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hodd : Odd ((a' + a' + (b' + b') - 1) * (a' + a' - 1)) :=
    Odd.mul ⟨a' + b' - 1, by omega⟩ ⟨a' - 1, by omega⟩
  rw [hsum] at hodd
  exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hodd

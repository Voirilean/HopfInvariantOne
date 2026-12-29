import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj

/-!
# Structure of compatible quadruples from the intersection subset

This file proves `SurjStructure p q K Q` for every compatible quadruple
`Q : CartanQuadrupleData (NN p q K)` satisfying `tableRedQuadrupleValid p q K Q`.
The proof unpacks the regular-pair conditions:
the outer `(p + q - K)`-regular pair `(U, V)` on `univ` determines `U` and `V`
by the parity of the number of earlier intersection points, and the inner
`0`-regular pairs `(A₀, B₀)` and `(A₁, B₁)` are the lower and upper prefixes of
`U` and `V` at the unique splitting vertices.
-/

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjStructurePart

attribute [local instance] Classical.propDecidable

private lemma even_one_false : ¬ Even (1 : ℕ) := by
  rintro ⟨k, hk⟩
  omega

/-- A `0`-regular pair is split at its unique intersection vertex into the
lower and upper prefixes of its union. -/
private lemma regular0_inter_of_mem {n : ℕ} {W A B : Finset (Fin n)}
    (h : IsRegularPair 0 W A B) {m : Fin n} (hm : m ∈ A ∩ B) :
    A ∩ B = {m} ∧
      (∀ x, x ∈ A ↔ x ∈ W ∧ x ≤ m) ∧
      (∀ x, x ∈ B ↔ x ∈ W ∧ m ≤ x) := by
  rcases h with ⟨hunion, hcard, hpar⟩
  have hcard1 : (A ∩ B).card = 1 := by simpa using hcard
  obtain ⟨m', hm'⟩ := Finset.card_eq_one.mp hcard1
  have hmm' : m = m' := by
    have hm_in : m ∈ ({m'} : Finset (Fin n)) := by
      rw [← hm']
      exact hm
    simpa using hm_in
  have hinter : A ∩ B = {m} := by
    rw [hm']
    rw [← hmm']
  have hmemA : ∀ x, x ∈ A ↔ x ∈ W ∧ x ≤ m := by
    intro x
    constructor
    · intro hxA
      have hxW : x ∈ W := by
        have hx : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
        simpa [hunion] using hx
      refine ⟨hxW, ?_⟩
      by_contra hxle
      have hmlt : m < x := lt_of_not_ge hxle
      have hxnot : x ∉ A ∩ B := by
        rw [hinter]
        simp only [Finset.mem_singleton]
        exact ne_of_gt hmlt
      have hp := hpar x hxW hxnot
      rw [hp] at hxA
      rw [hinter] at hxA
      have hfilt : Finset.filter (fun y : Fin n => y < x) {m} = {m} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h
          exact h.1
        · intro h
          subst h
          exact ⟨rfl, hmlt⟩
      rw [hfilt] at hxA
      simp only [Finset.card_singleton] at hxA
      exact even_one_false hxA
    · rintro ⟨hxW, hxle⟩
      by_cases hxm : x = m
      · have hxinter : x ∈ A ∩ B := by
          rw [hxm]
          exact hm
        exact (Finset.mem_inter.mp hxinter).1
      · have hxlt : x < m := lt_of_le_of_ne hxle hxm
        have hxnot : x ∉ A ∩ B := by
          rw [hinter]
          simp only [Finset.mem_singleton]
          exact hxm
        have hp := hpar x hxW hxnot
        rw [hp]
        rw [hinter]
        have hfilt : Finset.filter (fun y : Fin n => y < x) {m} = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y hy
          rw [Finset.mem_singleton] at hy
          subst hy
          exact not_lt.mpr (le_of_lt hxlt)
        rw [hfilt]
        simp
  have hmemB : ∀ x, x ∈ B ↔ x ∈ W ∧ m ≤ x := by
    intro x
    constructor
    · intro hxB
      have hxW : x ∈ W := by
        have hx : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hxB)
        simpa [hunion] using hx
      refine ⟨hxW, ?_⟩
      by_contra hxle
      have hxlt : x < m := lt_of_not_ge hxle
      have hxA : x ∈ A := (hmemA x).mpr ⟨hxW, le_of_lt hxlt⟩
      have hxinter : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hinter] at hxinter
      simp only [Finset.mem_singleton] at hxinter
      exact (ne_of_lt hxlt) hxinter
    · rintro ⟨hxW, hmx⟩
      rcases eq_or_lt_of_le hmx with hxm | hmlt
      · have hxinter : x ∈ A ∩ B := by
          rw [← hxm]
          exact hm
        exact (Finset.mem_inter.mp hxinter).2
      · have hxnotA : x ∉ A := by
          intro hxA
          have hxle : x ≤ m := (hmemA x).mp hxA |>.2
          exact (not_le_of_gt hmlt) hxle
        have hxunion : x ∈ A ∪ B := by simpa [hunion] using hxW
        rcases Finset.mem_union.mp hxunion with hxA | hxB
        · exact absurd hxA hxnotA
        · exact hxB
  exact ⟨hinter, hmemA, hmemB⟩

/-- The structure of a compatible quadruple is determined by its intersection
and the two splitting points. -/
theorem surj_structure (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (hQ : tableRedQuadrupleValid p q K Q) :
    SurjStructure p q K Q := by
  rcases Q with ⟨U, V, A0, A1, B0, B1⟩
  dsimp only [tableRedQuadrupleValid, CartanQuadrupleValid] at hQ
  rcases hQ with ⟨hUcard, hVcard, hA0card, hA1card, hB0card, hB1card, h0, h1, houter⟩
  have h0card1 : (A0 ∩ B0).card = 1 := by simpa using h0.2.1
  have h1card1 : (A1 ∩ B1).card = 1 := by simpa using h1.2.1
  have hex0 : ∃ x : Fin (NN p q K), x ∈ A0 ∩ B0 := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0card1
    exact ⟨x, by rw [hx]; simp⟩
  have hex1 : ∃ x : Fin (NN p q K), x ∈ A1 ∩ B1 := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1card1
    exact ⟨x, by rw [hx]; simp⟩
  have hfirst_in : firstSplit p q K (U, V, A0, A1, B0, B1) ∈ A0 ∩ B0 := by
    unfold firstSplit
    dsimp only
    rw [dif_pos hex0]
    exact hex0.choose_spec
  have hsecond_in : secondSplit p q K (U, V, A0, A1, B0, B1) ∈ A1 ∩ B1 := by
    unfold secondSplit
    dsimp only
    rw [dif_pos hex1]
    exact hex1.choose_spec
  obtain ⟨hA0B0_eq, hmemA0, hmemB0⟩ :=
    regular0_inter_of_mem h0 hfirst_in
  obtain ⟨hA1B1_eq, hmemA1, hmemB1⟩ :=
    regular0_inter_of_mem h1 hsecond_in
  rcases houter with ⟨hUVunion, hUVcard, hUVpar⟩
  have hmemU : ∀ x : Fin (NN p q K),
      x ∈ U ↔ x ∈ U ∩ V ∨ Even (((U ∩ V).filter (fun y => y < x)).card) := by
    intro x
    by_cases hx : x ∈ U ∩ V
    · constructor
      · intro _
        exact Or.inl hx
      · intro _
        exact (Finset.mem_inter.mp hx).1
    · have hp := hUVpar x (Finset.mem_univ x) hx
      constructor
      · intro hxU
        exact Or.inr (hp.mp hxU)
      · intro h
        rcases h with h | he
        · exact absurd h hx
        · exact hp.mpr he
  have hmemV : ∀ x : Fin (NN p q K),
      x ∈ V ↔ x ∈ U ∩ V ∨ Odd (((U ∩ V).filter (fun y => y < x)).card) := by
    intro x
    by_cases hx : x ∈ U ∩ V
    · constructor
      · intro _
        exact Or.inl hx
      · intro _
        exact (Finset.mem_inter.mp hx).2
    · have hp := hUVpar x (Finset.mem_univ x) hx
      have hxUnion : x ∈ U ∪ V := by
        rw [hUVunion]
        exact Finset.mem_univ x
      constructor
      · intro hxV
        have hxnotU : x ∉ U := by
          intro hxU
          exact hx (Finset.mem_inter.mpr ⟨hxU, hxV⟩)
        have hnotEven : ¬ Even (((U ∩ V).filter (fun y => y < x)).card) := by
          intro he
          exact hxnotU (hp.mpr he)
        exact Or.inr (Nat.not_even_iff_odd.mp hnotEven)
      · intro h
        rcases h with h | hodd
        · exact absurd h hx
        · have hnotEven : ¬ Even (((U ∩ V).filter (fun y => y < x)).card) :=
            Nat.not_even_iff_odd.mpr hodd
          have hxnotU : x ∉ U := fun hxU => hnotEven (hp.mp hxU)
          rcases Finset.mem_union.mp hxUnion with hxU | hxV
          · exact absurd hxU hxnotU
          · exact hxV
  have hfirst_mem : firstSplit p q K (U, V, A0, A1, B0, B1) ∈ U := by
    have hA : firstSplit p q K (U, V, A0, A1, B0, B1) ∈ A0 :=
      (Finset.mem_inter.mp hfirst_in).1
    have hUnion : firstSplit p q K (U, V, A0, A1, B0, B1) ∈ A0 ∪ B0 :=
      Finset.mem_union.mpr (Or.inl hA)
    rwa [h0.1] at hUnion
  have hsecond_mem : secondSplit p q K (U, V, A0, A1, B0, B1) ∈ V := by
    have hA : secondSplit p q K (U, V, A0, A1, B0, B1) ∈ A1 :=
      (Finset.mem_inter.mp hsecond_in).1
    have hUnion : secondSplit p q K (U, V, A0, A1, B0, B1) ∈ A1 ∪ B1 :=
      Finset.mem_union.mpr (Or.inl hA)
    rwa [h1.1] at hUnion
  refine
    { card_inter := ?_
      first_mem := hfirst_mem
      second_mem := hsecond_mem
      mem_U := ?_
      mem_V := ?_
      mem_A0 := ?_
      mem_B0 := ?_
      mem_A1 := ?_
      mem_B1 := ?_
      inter_A0B0 := ?_
      inter_A1B1 := ?_
      union_A0B0 := ?_
      union_A1B1 := ?_
      card_U := hUcard
      card_V := hVcard
      card_A0 := hA0card
      card_A1 := hA1card
      card_B0 := hB0card
      card_B1 := hB1card }
  · simpa [interFaces, DD] using hUVcard
  · intro x
    simpa [interFaces] using hmemU x
  · intro x
    simpa [interFaces] using hmemV x
  · exact hmemA0
  · exact hmemB0
  · exact hmemA1
  · exact hmemB1
  · exact hA0B0_eq
  · exact hA1B1_eq
  · exact h0.1
  · exact h1.1

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjStructurePart

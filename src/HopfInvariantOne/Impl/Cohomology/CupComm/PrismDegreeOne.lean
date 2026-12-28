import HopfInvariantOne.Specs.ReversePrism

/-!
# Degree-1 Reverse-Prism Cochain Homotopy (Hatcher §3.2, Theorem 3.11)

Proves `DegreeOneReverseHomotopy`: on mod 2 singular 1-cochains `φ ∈ C¹(X; ℤ₂)`,
`reverseCochain 1 φ + φ = coboundary X 0 (reversePrismOp 0 φ) + reversePrismOp 1 (coboundary X 1 φ)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.PrismDegreeOne

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupCommAux
open HopfInvariantOne.Specs.ReversePrism

/-- Typed coordinate access on `StdSimplex n` for any `n : ℕ`. -/
private noncomputable def pt {n : ℕ} (t : StdSimplex n) (j : Fin (n + 1)) : NNReal :=
  t.1 j

/-- Extensionality for continuous self-maps of `StdSimplex 1` in terms of `Fin 2` coordinates. -/
private lemma simplex1_ext {f g : C(StdSimplex 1, StdSimplex 1)}
    (h : ∀ (t : StdSimplex 1) (m : Fin 2), pt (f t) m = pt (g t) m) : f = g := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext m
  exact h t m

/-- Coordinate formula for `faceMap i : Δ^m → Δ^{m+1}`. -/
private lemma faceMap_coord {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex m) (j : Fin (m + 2)) :
    pt (faceMap i t) j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => i.succAbove a = j), pt t a := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp [SimplexCategory.toTopMap, pt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private lemma faceMap1_0_coord (t : StdSimplex 1) :
    pt (faceMap (0 : Fin 3) t) 0 = 0 ∧
    pt (faceMap (0 : Fin 3) t) 1 = pt t 0 ∧
    pt (faceMap (0 : Fin 3) t) 2 = pt t 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [faceMap_coord, Finset.sum_filter, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private lemma faceMap1_1_coord (t : StdSimplex 1) :
    pt (faceMap (1 : Fin 3) t) 0 = pt t 0 ∧
    pt (faceMap (1 : Fin 3) t) 1 = 0 ∧
    pt (faceMap (1 : Fin 3) t) 2 = pt t 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [faceMap_coord, Finset.sum_filter, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private lemma faceMap1_2_coord (t : StdSimplex 1) :
    pt (faceMap (2 : Fin 3) t) 0 = pt t 0 ∧
    pt (faceMap (2 : Fin 3) t) 1 = pt t 1 ∧
    pt (faceMap (2 : Fin 3) t) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [faceMap_coord, Finset.sum_filter, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private lemma faceMap0_0_coord (s : StdSimplex 0) :
    pt (faceMap (0 : Fin 2) s) 0 = 0 ∧ pt (faceMap (0 : Fin 2) s) 1 = 1 := by
  have hs : pt s 0 = 1 := by
    have h : ∑ i : Fin 1, pt s i = 1 := s.2
    rw [Fin.sum_univ_one] at h
    exact h
  refine ⟨?_, ?_⟩ <;>
    rw [faceMap_coord, Finset.sum_filter, Fin.sum_univ_one] <;>
    simp [Fin.succAbove, hs]

private lemma faceMap0_1_coord (s : StdSimplex 0) :
    pt (faceMap (1 : Fin 2) s) 0 = 1 ∧ pt (faceMap (1 : Fin 2) s) 1 = 0 := by
  have hs : pt s 0 = 1 := by
    have h : ∑ i : Fin 1, pt s i = 1 := s.2
    rw [Fin.sum_univ_one] at h
    exact h
  refine ⟨?_, ?_⟩ <;>
    rw [faceMap_coord, Finset.sum_filter, Fin.sum_univ_one] <;>
    simp [Fin.succAbove, hs]

private lemma simplex1_sum (t : StdSimplex 1) : pt t 0 + pt t 1 = 1 := by
  have h : ∑ i : Fin 2, pt t i = 1 := t.2
  rw [Fin.sum_univ_two] at h
  exact h

private lemma revPrism0_comp_face0 :
    (revPrismMap (0 : Fin 2)).comp (faceMap (0 : Fin 3)) = reverseMap 1 := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_0_coord t
  fin_cases m
  · change revPrismCoord (0 : Fin 2) (faceMap (0 : Fin 3) t) 0 = pt t (0 : Fin 2).rev
    rw [revPrismCoord_of_eq rfl]
    change pt (faceMap (0 : Fin 3) t) 0 + pt (faceMap (0 : Fin 3) t) 2 = pt t 1
    rw [hf.1, hf.2.2, zero_add]
  · change revPrismCoord (0 : Fin 2) (faceMap (0 : Fin 3) t) 1 = pt t (1 : Fin 2).rev
    rw [revPrismCoord_of_gt (by decide)]
    change pt (faceMap (0 : Fin 3) t) 1 = pt t 0
    exact hf.2.1

private lemma revPrism0_comp_face1 :
    (revPrismMap (0 : Fin 2)).comp (faceMap (1 : Fin 3)) =
      (faceMap (1 : Fin 2)).comp (revPrismMap (0 : Fin 1)) := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_1_coord t
  have hd := faceMap0_1_coord (revPrismMap (0 : Fin 1) t)
  fin_cases m
  · change revPrismCoord (0 : Fin 2) (faceMap (1 : Fin 3) t) 0 =
      pt (faceMap (1 : Fin 2) (revPrismMap (0 : Fin 1) t)) 0
    rw [revPrismCoord_of_eq rfl, hd.1]
    change pt (faceMap (1 : Fin 3) t) 0 + pt (faceMap (1 : Fin 3) t) 2 = 1
    rw [hf.1, hf.2.2, simplex1_sum]
  · change revPrismCoord (0 : Fin 2) (faceMap (1 : Fin 3) t) 1 =
      pt (faceMap (1 : Fin 2) (revPrismMap (0 : Fin 1) t)) 1
    rw [revPrismCoord_of_gt (by decide), hd.2]
    change pt (faceMap (1 : Fin 3) t) 1 = 0
    exact hf.2.1

private lemma revPrism0_comp_face2 :
    (revPrismMap (0 : Fin 2)).comp (faceMap (2 : Fin 3)) = ContinuousMap.id (StdSimplex 1) := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_2_coord t
  fin_cases m
  · change revPrismCoord (0 : Fin 2) (faceMap (2 : Fin 3) t) 0 = pt t 0
    rw [revPrismCoord_of_eq rfl]
    change pt (faceMap (2 : Fin 3) t) 0 + pt (faceMap (2 : Fin 3) t) 2 = pt t 0
    rw [hf.1, hf.2.2, add_zero]
  · change revPrismCoord (0 : Fin 2) (faceMap (2 : Fin 3) t) 1 = pt t 1
    rw [revPrismCoord_of_gt (by decide)]
    change pt (faceMap (2 : Fin 3) t) 1 = pt t 1
    exact hf.2.1

private lemma revPrism1_comp_face0 :
    (revPrismMap (1 : Fin 2)).comp (faceMap (0 : Fin 3)) =
      (faceMap (0 : Fin 2)).comp (revPrismMap (0 : Fin 1)) := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_0_coord t
  have hd := faceMap0_0_coord (revPrismMap (0 : Fin 1) t)
  fin_cases m
  · change revPrismCoord (1 : Fin 2) (faceMap (0 : Fin 3) t) 0 =
      pt (faceMap (0 : Fin 2) (revPrismMap (0 : Fin 1) t)) 0
    rw [revPrismCoord_of_lt (by decide), hd.1]
    change pt (faceMap (0 : Fin 3) t) 0 = 0
    exact hf.1
  · change revPrismCoord (1 : Fin 2) (faceMap (0 : Fin 3) t) 1 =
      pt (faceMap (0 : Fin 2) (revPrismMap (0 : Fin 1) t)) 1
    rw [revPrismCoord_of_eq rfl, hd.2]
    change pt (faceMap (0 : Fin 3) t) 1 + pt (faceMap (0 : Fin 3) t) 2 = 1
    rw [hf.2.1, hf.2.2, simplex1_sum]

private lemma revPrism1_comp_face1 :
    (revPrismMap (1 : Fin 2)).comp (faceMap (1 : Fin 3)) = ContinuousMap.id (StdSimplex 1) := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_1_coord t
  fin_cases m
  · change revPrismCoord (1 : Fin 2) (faceMap (1 : Fin 3) t) 0 = pt t 0
    rw [revPrismCoord_of_lt (by decide)]
    change pt (faceMap (1 : Fin 3) t) 0 = pt t 0
    exact hf.1
  · change revPrismCoord (1 : Fin 2) (faceMap (1 : Fin 3) t) 1 = pt t 1
    rw [revPrismCoord_of_eq rfl]
    change pt (faceMap (1 : Fin 3) t) 1 + pt (faceMap (1 : Fin 3) t) 2 = pt t 1
    rw [hf.2.1, hf.2.2, zero_add]

private lemma revPrism1_comp_face2 :
    (revPrismMap (1 : Fin 2)).comp (faceMap (2 : Fin 3)) = ContinuousMap.id (StdSimplex 1) := by
  apply simplex1_ext
  intro t m
  have hf := faceMap1_2_coord t
  fin_cases m
  · change revPrismCoord (1 : Fin 2) (faceMap (2 : Fin 3) t) 0 = pt t 0
    rw [revPrismCoord_of_lt (by decide)]
    change pt (faceMap (2 : Fin 3) t) 0 = pt t 0
    exact hf.1
  · change revPrismCoord (1 : Fin 2) (faceMap (2 : Fin 3) t) 1 = pt t 1
    rw [revPrismCoord_of_eq rfl]
    change pt (faceMap (2 : Fin 3) t) 1 + pt (faceMap (2 : Fin 3) t) 2 = pt t 1
    rw [hf.2.1, hf.2.2, add_zero]

/-- Degree-1 reverse-prism cochain homotopy identity `ρ* + id = δH + Hδ` on mod 2 1-cochains
(Hatcher §3.2, Theorem 3.11). -/
theorem identity : DegreeOneReverseHomotopy := by
  intro X _ φ
  ext σ
  change φ (σ.comp (reverseMap 1)) + φ σ =
    (∑ i : Fin 2, ∑ k : Fin 1, φ ((σ.comp (faceMap i)).comp (revPrismMap k))) +
    (∑ k : Fin 2, ∑ i : Fin 3, φ ((σ.comp (revPrismMap k)).comp (faceMap i)))
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    ContinuousMap.comp_assoc,
    revPrism0_comp_face0, revPrism0_comp_face1, revPrism0_comp_face2,
    revPrism1_comp_face0, revPrism1_comp_face1, revPrism1_comp_face2,
    ContinuousMap.comp_id]
  have h2 : (2 : ZMod 2) = 0 := by decide
  set a := φ (σ.comp (reverseMap 1))
  set b := φ σ
  set d0 := φ (σ.comp ((faceMap (0 : Fin 2)).comp (revPrismMap (0 : Fin 1))))
  set d1 := φ (σ.comp ((faceMap (1 : Fin 2)).comp (revPrismMap (0 : Fin 1))))
  calc
    a + b = a + b + 2 * d0 + 2 * d1 + 2 * b := by rw [h2]; ring
    _ = d0 + d1 + (a + d1 + b + (d0 + b + b)) := by ring

end HopfInvariantOne.Impl.Cohomology.CupComm.PrismDegreeOne

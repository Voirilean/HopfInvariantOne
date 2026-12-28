import HopfInvariantOne.Specs.CupCommAux

/-!
# Vertex Reversal Is a Mod 2 Cochain Map (`M3E1`)

Proves `ReverseChainMapBundle`: the dual vertex-reversal operator `ρⁿ = reverseCochain n`
commutes with the mod 2 singular coboundary `coboundary X n` (Hatcher §3.2, Theorem 3.11).

The key geometric identity is
`faceMap i ∘ reverseMap n = reverseMap (n + 1) ∘ faceMap i.rev`,
which follows from `(i.succAbove a).rev = i.rev.succAbove a.rev`.
Summing over `i : Fin (n + 2)` and reindexing by `Fin.revPerm` yields `δ ∘ ρ = ρ ∘ δ`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.ReverseChain

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupCommAux
open CategoryTheory

private lemma succAbove_rev {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a).rev = i.rev.succAbove a.rev := by
  ext
  by_cases h : a.1 < i.1
  · have h1 : a.castSucc < i := h
    have h2 : i.rev ≤ a.rev.castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_rev, Fin.coe_castSucc]
      omega
    rw [Fin.succAbove_of_castSucc_lt i a h1, Fin.succAbove_of_le_castSucc i.rev a.rev h2]
    simp only [Fin.val_rev, Fin.coe_castSucc, Fin.val_succ]
    omega
  · have h1 : i ≤ a.castSucc := Nat.le_of_not_lt h
    have h2 : a.rev.castSucc < i.rev := by
      rw [Fin.lt_def]
      simp only [Fin.val_rev, Fin.coe_castSucc]
      omega
    rw [Fin.succAbove_of_le_castSucc i a h1, Fin.succAbove_of_castSucc_lt i.rev a.rev h2]
    simp only [Fin.val_rev, Fin.coe_castSucc, Fin.val_succ]
    omega

private lemma faceMap_apply_val {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (j : Fin (n + 2)) :
    (faceMap i t).1 j =
      ∑ a : Fin (n + 1), if i.succAbove a = j then t.1 a else 0 := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private lemma faceMap_comp_reverseMap {n : ℕ} (i : Fin (n + 2)) :
    (faceMap i).comp (reverseMap n) = (reverseMap (n + 1)).comp (faceMap i.rev) := by
  ext1 t
  apply Subtype.ext
  funext j
  change (faceMap i (reverseMap n t)).1 j = (faceMap i.rev t).1 j.rev
  rw [faceMap_apply_val, faceMap_apply_val]
  have h1 :
      (∑ a : Fin (n + 1), if i.succAbove a = j then (reverseMap n t).1 a else 0) =
        ∑ b : Fin (n + 1), if i.succAbove b.rev = j then t.1 b else 0 := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rfl
  rw [h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hiff : i.succAbove b.rev = j ↔ i.rev.succAbove b = j.rev := by
    constructor
    · intro h
      have := congrArg Fin.rev h
      rwa [succAbove_rev, Fin.rev_rev] at this
    · intro h
      have := congrArg Fin.rev h
      rw [succAbove_rev, Fin.rev_rev, Fin.rev_rev] at this
      exact this
  exact if_congr hiff rfl rfl

theorem comm_coboundary {X : Type} [TopologicalSpace X] (n : ℕ) (φ : SingCochain X n) :
    coboundary X n (reverseCochain n φ) = reverseCochain (n + 1) (coboundary X n φ) := by
  funext σ
  change (∑ i : Fin (n + 2), φ ((σ.comp (faceMap i)).comp (reverseMap n))) =
    ∑ i : Fin (n + 2), φ ((σ.comp (reverseMap (n + 1))).comp (faceMap i))
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply]
  congr 1
  rw [ContinuousMap.comp_assoc, faceMap_comp_reverseMap, ← ContinuousMap.comp_assoc]

/-- The bundled proof of `ReverseChainMapBundle` (`M3E1`). -/
theorem bundle : ReverseChainMapBundle where
  comm_coboundary := fun n φ => comm_coboundary n φ

end HopfInvariantOne.Impl.Cohomology.CupComm.ReverseChain

import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet

/-!
# Naturality of Superlevel Chains under Injective Face Maps

Proves that `posVals`, `levelDim`, `levelVal`, `levelSet`, and `levelWeightFun`
are natural with respect to injective simplicial operators `ι : [r] ↪ [d]`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet

/-- Pushforward of coordinates under an injective simplicial operator `ι : [r] ↪ [d]`. -/
lemma toTopMap_inj_apply_self {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) (i : Fin (r + 1)) :
    (SimplexCategory.toTop.map ι u).1 (ι.toOrderHom i) = u.1 i := by
  rw [toTopMap_apply]
  have hsing : Finset.univ.filter (fun j : Fin (r + 1) => ι.toOrderHom j = ι.toOrderHom i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hι h, fun h => h ▸ rfl⟩
  rw [hsing, Finset.sum_singleton]

lemma toTopMap_inj_apply_not_mem {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (u : StdSimplex r) {j : Fin (d + 1)} (hj : j ∉ Set.range ι.toOrderHom) :
    (SimplexCategory.toTop.map ι u).1 j = 0 := by
  rw [toTopMap_apply]
  have hemp : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
    intro h
    exact hj ⟨i, h⟩
  rw [hemp, Finset.sum_empty]

lemma posVals_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) :
    posVals (SimplexCategory.toTop.map ι u) = posVals u := by
  ext c
  simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, rfl⟩, hpos⟩
    by_cases hj : j ∈ Set.range ι.toOrderHom
    · rcases hj with ⟨i, rfl⟩
      rw [toTopMap_inj_apply_self ι hι u i] at hpos ⊢
      exact ⟨⟨i, rfl⟩, hpos⟩
    · rw [toTopMap_inj_apply_not_mem ι u hj] at hpos
      exact False.elim (lt_irrefl 0 hpos)
  · rintro ⟨⟨i, rfl⟩, hpos⟩
    refine ⟨⟨ι.toOrderHom i, toTopMap_inj_apply_self ι hι u i⟩, hpos⟩

lemma levelDim_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) :
    levelDim (SimplexCategory.toTop.map ι u) = levelDim u := by
  unfold levelDim
  rw [posVals_toTopMap_inj ι hι u]

lemma levelVal_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) (m : Fin (levelDim u + 1)) :
    levelVal (SimplexCategory.toTop.map ι u) (m.cast (by rw [levelDim_toTopMap_inj ι hι u])) =
      levelVal u m := by
  have hS : posVals (SimplexCategory.toTop.map ι u) = posVals u := posVals_toTopMap_inj ι hι u
  have hd : levelDim (SimplexCategory.toTop.map ι u) = levelDim u := levelDim_toTopMap_inj ι hι u
  unfold levelVal
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hS, hd]
  intro hp1 hp2
  rfl

lemma levelSet_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) (m : Fin (levelDim u + 1)) :
    levelSet (SimplexCategory.toTop.map ι u) (m.cast (by rw [levelDim_toTopMap_inj ι hι u])) =
      (levelSet u m).image ι.toOrderHom := by
  ext j
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [levelVal_toTopMap_inj ι hι u m]
  constructor
  · intro hle
    by_cases hj : j ∈ Set.range ι.toOrderHom
    · rcases hj with ⟨i, rfl⟩
      rw [toTopMap_inj_apply_self ι hι u i] at hle
      exact ⟨i, hle, rfl⟩
    · rw [toTopMap_inj_apply_not_mem ι u hj] at hle
      exact False.elim (not_lt_of_ge hle (levelVal_pos u m))
  · rintro ⟨i, hi, rfl⟩
    rw [toTopMap_inj_apply_self ι hι u i]
    exact hi

lemma levelWeightFun_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) (m : Fin (levelDim u + 1)) :
    levelWeightFun (SimplexCategory.toTop.map ι u)
      (m.cast (by rw [levelDim_toTopMap_inj ι hι u])) = levelWeightFun u m := by
  have hd : levelDim (SimplexCategory.toTop.map ι u) = levelDim u := levelDim_toTopMap_inj ι hι u
  let m' : Fin (levelDim (SimplexCategory.toTop.map ι u) + 1) := m.cast (by rw [hd])
  change levelWeightFun (SimplexCategory.toTop.map ι u) m' = levelWeightFun u m
  unfold levelWeightFun
  rw [levelSet_toTopMap_inj ι hι u m, Finset.card_image_of_injective _ hι,
      levelVal_toTopMap_inj ι hι u m]
  congr 2
  by_cases hm : m.1 < levelDim u
  · have hm' : m'.1 < levelDim (SimplexCategory.toTop.map ι u) := by
      show m.1 < levelDim (SimplexCategory.toTop.map ι u); omega
    rw [dif_pos hm', dif_pos hm]
    simpa [m'] using levelVal_toTopMap_inj ι hι u ⟨m.1 + 1, by omega⟩
  · have hm' : ¬ m'.1 < levelDim (SimplexCategory.toTop.map ι u) := by
      show ¬ m.1 < levelDim (SimplexCategory.toTop.map ι u); omega
    rw [dif_neg hm', dif_neg hm]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat

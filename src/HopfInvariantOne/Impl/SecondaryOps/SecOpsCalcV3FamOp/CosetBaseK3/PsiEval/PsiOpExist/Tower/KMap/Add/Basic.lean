import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic

/-!
# Base-Level H-Space Addition on `E_m` for `Ψ` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP_ADD`)

Proves `KMapBaseAddExistsPsi` directly from mainline `emSpaceHAddExists` and
`emProdMapHomotopicOfCohom`, adapting `PsiExist.Op.Tower.KMap.Add.Basic` from
`∏_{r ≤ d.J} emSpace (m + 2^r)` to `∏_{i : Fin 3} emSpace (m + psiDeg i)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Add.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic

/-- Continuous concatenation of two continuous families of paths `F, G : Y × I → Z`
matching at `F (y, 1) = G (y, 0)`. -/
private noncomputable def concatPathFam {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F G : C(Y × unitInterval, Z)) (hFG : ∀ y : Y, F (y, 1) = G (y, 0)) :
    C(Y × unitInterval, Z) where
  toFun p :=
    if (p.2 : ℝ) ≤ (1 / 2 : ℝ) then
      F (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ)))
    else
      G (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact F.continuous.comp
        (continuous_fst.prod_mk
          (continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
    · exact G.continuous.comp
        (continuous_fst.prod_mk
          (continuous_projIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
    · intro p hp
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by
        apply Subtype.ext
        rw [hp]
        norm_num [Set.projIcc]
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
        apply Subtype.ext
        rw [hp]
        norm_num [Set.projIcc]
      rw [h1, h0]
      exact hFG p.1

private lemma concatPathFam_zero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F G : C(Y × unitInterval, Z)) (hFG : ∀ y : Y, F (y, 1) = G (y, 0)) (y : Y) :
    concatPathFam F G hFG (y, 0) = F (y, 0) := by
  have hle : ((0 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  simp only [concatPathFam, ContinuousMap.coe_mk, if_pos hle]
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    apply Subtype.ext
    norm_num [Set.projIcc]
  rw [h0]

private lemma concatPathFam_one {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F G : C(Y × unitInterval, Z)) (hFG : ∀ y : Y, F (y, 1) = G (y, 0)) (y : Y) :
    concatPathFam F G hFG (y, 1) = G (y, 1) := by
  have hnotle : ¬ (((1 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ)) := by norm_num
  simp only [concatPathFam, ContinuousMap.coe_mk, if_neg hnotle]
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    apply Subtype.ext
    norm_num [Set.projIcc]
  rw [h1]

theorem kMapBaseAddExistsPsi : KMapBaseAddExistsPsi := by
  intro S _σ hS _hσ ι m hm kMap hkMap Y _ g₁ g₂
  obtain ⟨add_m, hadd_m⟩ := emSpaceHAddExists ι m hm
  have hmi : ∀ i : Fin 3, 1 ≤ m + psiDeg i := fun i => Nat.le_add_right_of_le hm
  let add_i : ∀ i : Fin 3,
      C(emSpace (m + psiDeg i) × emSpace (m + psiDeg i), emSpace (m + psiDeg i)) :=
    fun i => (emSpaceHAddExists ι (m + psiDeg i) (hmi i)).choose
  have hadd_i : ∀ i : Fin 3,
      cohomologyMap (add_i i) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        cohomologyMap ContinuousMap.fst (m + psiDeg i) (ι.ι (m + psiDeg i)) +
          cohomologyMap ContinuousMap.snd (m + psiDeg i) (ι.ι (m + psiDeg i)) :=
    fun i => (emSpaceHAddExists ι (m + psiDeg i) (hmi i)).choose_spec
  let k_i : ∀ i : Fin 3, C(emSpace m, emSpace (m + psiDeg i)) :=
    fun i => (emPsiProdProj m i).comp kMap
  let kProd : ∀ i : Fin 3,
      C(emSpace m × emSpace m, emSpace (m + psiDeg i) × emSpace (m + psiDeg i)) :=
    fun i =>
      ⟨fun p => (k_i i p.1, k_i i p.2),
        ((k_i i).continuous.comp continuous_fst).prod_mk ((k_i i).continuous.comp continuous_snd)⟩
  have hhtpy : ∀ i : Fin 3,
      ContinuousMap.Homotopic ((add_i i).comp (kProd i)) ((k_i i).comp add_m) := by
    intro i
    apply emProdMapHomotopicOfCohom ι m (m + psiDeg i) hm (hmi i)
    have hfst : ContinuousMap.fst.comp (kProd i) = (k_i i).comp ContinuousMap.fst := rfl
    have hsnd : ContinuousMap.snd.comp (kProd i) = (k_i i).comp ContinuousMap.snd := rfl
    calc
      cohomologyMap ((add_i i).comp (kProd i)) (m + psiDeg i) (ι.ι (m + psiDeg i))
          = cohomologyMap (kProd i) (m + psiDeg i)
              (cohomologyMap (add_i i) (m + psiDeg i) (ι.ι (m + psiDeg i))) := by
            rw [cohomologyMap_comp]; rfl
      _ = cohomologyMap (kProd i) (m + psiDeg i)
            (cohomologyMap ContinuousMap.fst (m + psiDeg i) (ι.ι (m + psiDeg i)) +
              cohomologyMap ContinuousMap.snd (m + psiDeg i) (ι.ι (m + psiDeg i))) := by
            rw [hadd_i i]
      _ = cohomologyMap (ContinuousMap.fst.comp (kProd i)) (m + psiDeg i) (ι.ι (m + psiDeg i)) +
            cohomologyMap (ContinuousMap.snd.comp (kProd i)) (m + psiDeg i) (ι.ι (m + psiDeg i)) := by
            rw [map_add, cohomologyMap_comp, cohomologyMap_comp]; rfl
      _ = cohomologyMap ((k_i i).comp ContinuousMap.fst) (m + psiDeg i) (ι.ι (m + psiDeg i)) +
            cohomologyMap ((k_i i).comp ContinuousMap.snd) (m + psiDeg i) (ι.ι (m + psiDeg i)) := by
            rw [hfst, hsnd]
      _ = cohomologyMap ContinuousMap.fst (m + psiDeg i) (S.sq (psiDeg i) m (ι.ι m)) +
            cohomologyMap ContinuousMap.snd (m + psiDeg i) (S.sq (psiDeg i) m (ι.ι m)) := by
            rw [cohomologyMap_comp (k_i i) ContinuousMap.fst,
                cohomologyMap_comp (k_i i) ContinuousMap.snd]
            simp only [LinearMap.comp_apply, k_i, hkMap i]
      _ = S.sq (psiDeg i) m (cohomologyMap ContinuousMap.fst m (ι.ι m)) +
            S.sq (psiDeg i) m (cohomologyMap ContinuousMap.snd m (ι.ι m)) := by
            rw [← hS.natural (psiDeg i) ContinuousMap.fst m (ι.ι m),
                ← hS.natural (psiDeg i) ContinuousMap.snd m (ι.ι m)]
      _ = S.sq (psiDeg i) m
            (cohomologyMap ContinuousMap.fst m (ι.ι m) +
              cohomologyMap ContinuousMap.snd m (ι.ι m)) := by
            rw [← map_add]
      _ = S.sq (psiDeg i) m (cohomologyMap add_m m (ι.ι m)) := by
            rw [← hadd_m]
      _ = cohomologyMap add_m (m + psiDeg i) (S.sq (psiDeg i) m (ι.ι m)) := by
            exact hS.natural (psiDeg i) add_m m (ι.ι m)
      _ = cohomologyMap ((k_i i).comp add_m) (m + psiDeg i) (ι.ι (m + psiDeg i)) := by
            rw [cohomologyMap_comp (k_i i) add_m]
            simp only [LinearMap.comp_apply, k_i, hkMap i]
  let H_i : ∀ i : Fin 3,
      ContinuousMap.Homotopy ((add_i i).comp (kProd i)) ((k_i i).comp add_m) :=
    fun i => (hhtpy i).some
  let ρ_i : ∀ i : Fin 3,
      Path (kMap (emBasepoint m) i) (add_i i (kMap (emBasepoint m) i, kMap (emBasepoint m) i)) :=
    fun i =>
      @PathConnectedSpace.somePath _ _ (emSpacePathConn (m + psiDeg i) (hmi i))
        (kMap (emBasepoint m) i) (add_i i (kMap (emBasepoint m) i, kMap (emBasepoint m) i))
  let p₁ : C(Y, emSpace m) := (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₁
  let p₂ : C(Y, emSpace m) := (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₂
  let pairP : C(Y, emSpace m × emSpace m) :=
    ⟨fun y => (p₁ y, p₂ y), p₁.continuous.prod_mk p₂.continuous⟩
  let γCoord : ∀ i : Fin 3, C(Y × unitInterval, emSpace (m + psiDeg i)) := fun i =>
    let F₁ : C(Y × unitInterval, emSpace (m + psiDeg i)) :=
      ⟨fun q => ρ_i i q.2, (ρ_i i).continuous.comp continuous_snd⟩
    let F₂ : C(Y × unitInterval, emSpace (m + psiDeg i)) :=
      ⟨fun q => add_i i ((g₁ q.1).1.2 q.2 i, (g₂ q.1).1.2 q.2 i), by
        have h1 : Continuous (fun q : Y × unitInterval => (g₁ q.1).1.2 q.2 i) :=
          (continuous_apply i).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_snd.comp (continuous_subtype_val.comp g₁.continuous)).comp
                continuous_fst).prod_mk continuous_snd))
        have h2 : Continuous (fun q : Y × unitInterval => (g₂ q.1).1.2 q.2 i) :=
          (continuous_apply i).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_snd.comp (continuous_subtype_val.comp g₂.continuous)).comp
                continuous_fst).prod_mk continuous_snd))
        exact (add_i i).continuous.comp (h1.prod_mk h2)⟩
    let F₃ : C(Y × unitInterval, emSpace (m + psiDeg i)) :=
      ⟨fun q => H_i i (q.2, pairP q.1),
        (H_i i).continuous.comp (continuous_snd.prod_mk (pairP.continuous.comp continuous_fst))⟩
    have h12 : ∀ y : Y, F₁ (y, 1) = F₂ (y, 0) := fun y => by
      show ρ_i i 1 = add_i i ((g₁ y).1.2 0 i, (g₂ y).1.2 0 i)
      rw [(ρ_i i).target, (g₁ y).2.1, (g₂ y).2.1]
    let F₁₂ := concatPathFam F₁ F₂ h12
    have h123 : ∀ y : Y, F₁₂ (y, 1) = F₃ (y, 0) := fun y => by
      rw [concatPathFam_one]
      show add_i i ((g₁ y).1.2 1 i, (g₂ y).1.2 1 i) = H_i i (0, pairP y)
      rw [(g₁ y).2.2, (g₂ y).2.2]
      exact ((H_i i).map_zero_left (pairP y)).symm
    concatPathFam F₁₂ F₃ h123
  let γAll : C(Y × unitInterval, ∀ i : Fin 3, emSpace (m + psiDeg i)) :=
    ⟨fun q i => γCoord i q, continuous_pi fun i => (γCoord i).continuous⟩
  let γCurried : C(Y, C(unitInterval, ∀ i : Fin 3, emSpace (m + psiDeg i))) :=
    ContinuousMap.curry γAll
  let g₃ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m))) :=
    ⟨fun y =>
      ⟨(add_m (pairP y), γCurried y),
        ⟨funext fun i => by
          show γCoord i (y, 0) = kMap (emBasepoint m) i
          simp only [γCoord]
          rw [concatPathFam_zero, concatPathFam_zero]
          exact (ρ_i i).source,
         funext fun i => by
          show γCoord i (y, 1) = kMap (add_m (pairP y)) i
          simp only [γCoord]
          rw [concatPathFam_one]
          exact (H_i i).map_one_left (pairP y)⟩⟩,
      ((add_m.continuous.comp pairP.continuous).prod_mk γCurried.continuous).subtype_mk _⟩
  refine ⟨g₃, ?_⟩
  have hproj :
      (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₃ = add_m.comp pairP := rfl
  have hfstP : ContinuousMap.fst.comp pairP = p₁ := rfl
  have hsndP : ContinuousMap.snd.comp pairP = p₂ := rfl
  calc
    cohomologyMap ((homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₃) m (ι.ι m)
        = cohomologyMap (add_m.comp pairP) m (ι.ι m) := by rw [hproj]
    _ = cohomologyMap pairP m (cohomologyMap add_m m (ι.ι m)) := by
          rw [cohomologyMap_comp]; rfl
    _ = cohomologyMap pairP m
          (cohomologyMap ContinuousMap.fst m (ι.ι m) +
            cohomologyMap ContinuousMap.snd m (ι.ι m)) := by
          rw [hadd_m]
    _ = cohomologyMap (ContinuousMap.fst.comp pairP) m (ι.ι m) +
          cohomologyMap (ContinuousMap.snd.comp pairP) m (ι.ι m) := by
          rw [map_add, cohomologyMap_comp, cohomologyMap_comp]; rfl
    _ = cohomologyMap p₁ m (ι.ι m) + cohomologyMap p₂ m (ι.ι m) := by
          rw [hfstP, hsndP]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Add.Basic

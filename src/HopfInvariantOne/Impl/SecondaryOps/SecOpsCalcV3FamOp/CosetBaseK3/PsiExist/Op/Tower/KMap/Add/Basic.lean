import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic

/-!
# Proof-carrying reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD`

Reduces `KMapBaseAddExistsK2` to two flat, independent sub-obligations:
1. `EMSpaceHAddExists`: H-space addition `emAdd : emSpace q × emSpace q → emSpace q` for `q ≥ 1`;
2. `EMProdMapHomotopicOfCohom`: homotopy uniqueness of maps `emSpace m × emSpace m → emSpace q`
   with equal pullback of `ι_q`.

Given any classifying map `kMap : emSpace m → ∏_r emSpace (m + 2^r)` realizing `Sq^{2^r}(ι_m)`,
the linearity of `Sq^{2^r}` shows `add_r ∘ (k_r × k_r)` and `k_r ∘ add_m` pull back `ι_{m+2^r}`
to the same class, so they are homotopic via `H_r`. Concatenating a fixed path `ρ_r` from
`b₀ r` to `add_r (b₀ r, b₀ r)` (using path-connectedness of `emSpace (m + 2^r)`), the pointwise
sum of paths `add_r (γ₁ t r, γ₂ t r)`, and the homotopy path `H_r (t, (x₁, x₂))` yields a lift
`g₃ : Y → HomotopyFiber kMap (kMap (emBasepoint m))` whose base projection is `add_m ∘ (p∘g₁, p∘g₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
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

theorem kMapBaseAddExistsK2 : KMapBaseAddExistsK2 := by
  intro S α σ hS _hα _hσ ι d m hm kMap hkMap Y _ g₁ g₂
  obtain ⟨add_m, hadd_m⟩ := emSpaceHAddExists ι m hm
  have hmr : ∀ r : Fin (d.J + 1), 1 ≤ m + 2 ^ r.1 := fun r => Nat.le_add_right_of_le hm
  let add_r : ∀ r : Fin (d.J + 1),
      C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)) :=
    fun r => (emSpaceHAddExists ι (m + 2 ^ r.1) (hmr r)).choose
  have hadd_r : ∀ r : Fin (d.J + 1),
      cohomologyMap (add_r r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        cohomologyMap ContinuousMap.fst (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
          cohomologyMap ContinuousMap.snd (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) :=
    fun r => (emSpaceHAddExists ι (m + 2 ^ r.1) (hmr r)).choose_spec
  let k_r : ∀ r : Fin (d.J + 1), C(emSpace m, emSpace (m + 2 ^ r.1)) :=
    fun r => (emProdProj m d.J r).comp kMap
  let kProd : ∀ r : Fin (d.J + 1),
      C(emSpace m × emSpace m, emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1)) :=
    fun r =>
      ⟨fun p => (k_r r p.1, k_r r p.2),
        ((k_r r).continuous.comp continuous_fst).prod_mk ((k_r r).continuous.comp continuous_snd)⟩
  have hhtpy : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic ((add_r r).comp (kProd r)) ((k_r r).comp add_m) := by
    intro r
    apply emProdMapHomotopicOfCohom ι m (m + 2 ^ r.1) hm (hmr r)
    have hfst : ContinuousMap.fst.comp (kProd r) = (k_r r).comp ContinuousMap.fst := rfl
    have hsnd : ContinuousMap.snd.comp (kProd r) = (k_r r).comp ContinuousMap.snd := rfl
    calc
      cohomologyMap ((add_r r).comp (kProd r)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))
          = cohomologyMap (kProd r) (m + 2 ^ r.1)
              (cohomologyMap (add_r r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) := by
            rw [cohomologyMap_comp]; rfl
      _ = cohomologyMap (kProd r) (m + 2 ^ r.1)
            (cohomologyMap ContinuousMap.fst (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
              cohomologyMap ContinuousMap.snd (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) := by
            rw [hadd_r r]
      _ = cohomologyMap (ContinuousMap.fst.comp (kProd r)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
            cohomologyMap (ContinuousMap.snd.comp (kProd r)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) := by
            rw [map_add, cohomologyMap_comp, cohomologyMap_comp]; rfl
      _ = cohomologyMap ((k_r r).comp ContinuousMap.fst) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
            cohomologyMap ((k_r r).comp ContinuousMap.snd) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) := by
            rw [hfst, hsnd]
      _ = cohomologyMap ContinuousMap.fst (m + 2 ^ r.1) (S.sq (2 ^ r.1) m (ι.ι m)) +
            cohomologyMap ContinuousMap.snd (m + 2 ^ r.1) (S.sq (2 ^ r.1) m (ι.ι m)) := by
            rw [cohomologyMap_comp (k_r r) ContinuousMap.fst,
                cohomologyMap_comp (k_r r) ContinuousMap.snd]
            simp only [LinearMap.comp_apply, k_r, hkMap r]
      _ = S.sq (2 ^ r.1) m (cohomologyMap ContinuousMap.fst m (ι.ι m)) +
            S.sq (2 ^ r.1) m (cohomologyMap ContinuousMap.snd m (ι.ι m)) := by
            rw [← hS.natural (2 ^ r.1) ContinuousMap.fst m (ι.ι m),
                ← hS.natural (2 ^ r.1) ContinuousMap.snd m (ι.ι m)]
      _ = S.sq (2 ^ r.1) m
            (cohomologyMap ContinuousMap.fst m (ι.ι m) +
              cohomologyMap ContinuousMap.snd m (ι.ι m)) := by
            rw [← map_add]
      _ = S.sq (2 ^ r.1) m (cohomologyMap add_m m (ι.ι m)) := by
            rw [← hadd_m]
      _ = cohomologyMap add_m (m + 2 ^ r.1) (S.sq (2 ^ r.1) m (ι.ι m)) := by
            exact hS.natural (2 ^ r.1) add_m m (ι.ι m)
      _ = cohomologyMap ((k_r r).comp add_m) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) := by
            rw [cohomologyMap_comp (k_r r) add_m]
            simp only [LinearMap.comp_apply, k_r, hkMap r]
  let H_r : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy ((add_r r).comp (kProd r)) ((k_r r).comp add_m) :=
    fun r => (hhtpy r).some
  let ρ_r : ∀ r : Fin (d.J + 1),
      Path (kMap (emBasepoint m) r) (add_r r (kMap (emBasepoint m) r, kMap (emBasepoint m) r)) :=
    fun r =>
      @PathConnectedSpace.somePath _ _ (emSpacePathConn (m + 2 ^ r.1) (hmr r))
        (kMap (emBasepoint m) r) (add_r r (kMap (emBasepoint m) r, kMap (emBasepoint m) r))
  let p₁ : C(Y, emSpace m) := (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₁
  let p₂ : C(Y, emSpace m) := (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g₂
  let pairP : C(Y, emSpace m × emSpace m) :=
    ⟨fun y => (p₁ y, p₂ y), p₁.continuous.prod_mk p₂.continuous⟩
  let γCoord : ∀ r : Fin (d.J + 1), C(Y × unitInterval, emSpace (m + 2 ^ r.1)) := fun r =>
    let F₁ : C(Y × unitInterval, emSpace (m + 2 ^ r.1)) :=
      ⟨fun q => ρ_r r q.2, (ρ_r r).continuous.comp continuous_snd⟩
    let F₂ : C(Y × unitInterval, emSpace (m + 2 ^ r.1)) :=
      ⟨fun q => add_r r ((g₁ q.1).1.2 q.2 r, (g₂ q.1).1.2 q.2 r), by
        have h1 : Continuous (fun q : Y × unitInterval => (g₁ q.1).1.2 q.2 r) :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_snd.comp (continuous_subtype_val.comp g₁.continuous)).comp
                continuous_fst).prod_mk continuous_snd))
        have h2 : Continuous (fun q : Y × unitInterval => (g₂ q.1).1.2 q.2 r) :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_snd.comp (continuous_subtype_val.comp g₂.continuous)).comp
                continuous_fst).prod_mk continuous_snd))
        exact (add_r r).continuous.comp (h1.prod_mk h2)⟩
    let F₃ : C(Y × unitInterval, emSpace (m + 2 ^ r.1)) :=
      ⟨fun q => H_r r (q.2, pairP q.1),
        (H_r r).continuous.comp (continuous_snd.prod_mk (pairP.continuous.comp continuous_fst))⟩
    have h12 : ∀ y : Y, F₁ (y, 1) = F₂ (y, 0) := fun y => by
      show ρ_r r 1 = add_r r ((g₁ y).1.2 0 r, (g₂ y).1.2 0 r)
      rw [(ρ_r r).target, (g₁ y).2.1, (g₂ y).2.1]
    let F₁₂ := concatPathFam F₁ F₂ h12
    have h123 : ∀ y : Y, F₁₂ (y, 1) = F₃ (y, 0) := fun y => by
      rw [concatPathFam_one]
      show add_r r ((g₁ y).1.2 1 r, (g₂ y).1.2 1 r) = H_r r (0, pairP y)
      rw [(g₁ y).2.2, (g₂ y).2.2]
      exact ((H_r r).map_zero_left (pairP y)).symm
    concatPathFam F₁₂ F₃ h123
  let γAll : C(Y × unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    ⟨fun q r => γCoord r q, continuous_pi fun r => (γCoord r).continuous⟩
  let γCurried : C(Y, C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))) :=
    ContinuousMap.curry γAll
  let g₃ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m))) :=
    ⟨fun y =>
      ⟨(add_m (pairP y), γCurried y),
        ⟨funext fun r => by
          show γCoord r (y, 0) = kMap (emBasepoint m) r
          simp only [γCoord]
          rw [concatPathFam_zero, concatPathFam_zero]
          exact (ρ_r r).source,
         funext fun r => by
          show γCoord r (y, 1) = kMap (add_m (pairP y)) r
          simp only [γCoord]
          rw [concatPathFam_one]
          exact (H_r r).map_one_left (pairP y)⟩⟩,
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

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Basic

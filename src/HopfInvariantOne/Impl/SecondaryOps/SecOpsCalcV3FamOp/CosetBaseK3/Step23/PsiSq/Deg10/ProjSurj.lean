import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-!
# Surjectivity of `π^* : H^{10}(E₁₂; ℤ₂) → H^{10}(E₈; ℤ₂)`

Drops the `r = 2` (`emSpace 12`) factor from the universal `k = 2` Postnikov space `E₈`
to obtain the reduced two-stage space `E₁₂` (killing only `r < min (d₂.J + 1) 2`, i.e.
`emSpace 9` and `emSpace 10`), and proves that the forgetful projection `π : E₈ → E₁₂`
induces a surjection on `H^{10}(-; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

/-- For any `7`-connected base `B` and `k₂ : B → K(ℤ₂, 12)`, the homotopy fiber projection
`p : HomotopyFiber k₂ (k₂ b₀) → B` induces a surjection on `H^{10}(-; ℤ₂)`. -/
lemma homotopyFiberProj_surj_deg10 {B : Type} [TopologicalSpace B]
    (hB : IsNConnected 7 B) (k₂ : C(B, emSpace 12)) (b₀ : B) :
    Function.Surjective (cohomologyMap (homotopyFiberProj k₂ (k₂ b₀)) 10) := by
  intro x
  let E := HomotopyFiber k₂ (k₂ b₀)
  let p := homotopyFiberProj k₂ (k₂ b₀)
  let F : Set E := p ⁻¹' {b₀}
  have hK11 : IsNConnected 11 (emSpace 12) := isNConnected_emSpace 12 (by omega)
  have hK7 : IsNConnected 7 (emSpace 12) := isNConnected_mono (by omega) hK11
  have hLoop : IsNConnected 10
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 12) (k₂ b₀)) :=
    isNConnected_loopSpace (by omega) hK11 (k₂ b₀)
  haveI hSub : Subsingleton
      (SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 12) (k₂ b₀)) 10) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic.connectedCohomologyVanishing
      10 _ hLoop 10 (by omega) (by omega)
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 12) (k₂ b₀)) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg k₂ e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl k₂ b₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) 10 x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply,
      Subsingleton.elim (cohomologyMap (homotopyFiberIncl k₂ b₀) 10 x) 0, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F 10) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F 10, LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hsurj : Function.Surjective (relCohomologyMap p (Set.mapsTo_preimage p {b₀}) 10) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic.homotopyFiberProj_relCohomologyMap_surjective
      7 (by omega) hB hK7 k₂ b₀ (r := 9) (by omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap B {b₀} 10 v, ?_⟩
  have hnat : cohomologyMap p 10 (relToAbsMap B {b₀} 10 v) =
      relToAbsMap E F 10 (relCohomologyMap p (Set.mapsTo_preimage p {b₀}) 10 v) := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rfl
  rw [hnat, hv, hu]

/-- Reduced target product `∏_{r < min(J+1, 2)} K(ℤ₂, 8 + 2^r)` (dropping `r = 2`, i.e. `K(ℤ₂, 12)`). -/
abbrev RedProd (J : ℕ) : Type :=
  ∀ r : Fin (min (J + 1) 2), emSpace (8 + 2 ^ r.1)

/-- Reduced classifying map `k₁₂ : K(ℤ₂, 8) → RedProd J` obtained by dropping `r = 2`. -/
noncomputable def redKMap {J : ℕ}
    (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1))) :
    C(emSpace 8, RedProd J) where
  toFun x r := k x ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩
  continuous_toFun := continuous_pi fun r =>
    (continuous_apply (⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩ : Fin (J + 1))).comp k.continuous

/-- Reduced two-stage Postnikov space `E₁₂ = HomotopyFiber (redKMap k) _`. -/
abbrev RedSpace {J : ℕ}
    (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1))) : Type :=
  HomotopyFiber (redKMap k) (redKMap k (emBasepoint 8))

/-- Forgetful projection `π : E₈ → E₁₂` dropping the `r = 2` path coordinate. -/
noncomputable def forgetToRed {J : ℕ}
    (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1))) :
    C(HomotopyFiber k (k (emBasepoint 8)), RedSpace k) where
  toFun e :=
    ⟨(e.1.1,
      ⟨fun t r => e.1.2 t ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩,
       continuous_pi fun r =>
         (continuous_apply (⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩ : Fin (J + 1))).comp e.1.2.continuous⟩),
     funext fun r => congrFun e.2.1 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩,
     funext fun r => congrFun e.2.2 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk
      (continuous_fst.comp continuous_subtype_val) ?_) _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun r =>
      (continuous_apply (⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩ : Fin (J + 1))).comp
        (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
          continuous_snd))

lemma isNConnected_redSpace {J : ℕ}
    (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1))) :
    IsNConnected 7 (RedSpace k) := by
  have hB : IsNConnected 7 (emSpace 8) := isNConnected_emSpace 8 (by omega)
  have hK : IsNConnected 8 (RedProd J) := by
    refine isNConnected_pi fun r => ?_
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : 8 ≤ 8 + 2 ^ r.1 - 1)
      (isNConnected_emSpace (8 + 2 ^ r.1) (by omega))
  exact isNConnected_homotopyFiber (n := 8) (by omega) hB hK (redKMap k) (emBasepoint 8)

/-- For `J ≤ 2`, `forgetToRed k : E₈ → E₁₂` induces a surjection on `H^{10}(-; ℤ₂)`. -/
theorem forgetToRed_cohomology_surj {J : ℕ} (hJ : J ≤ 2)
    (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1))) :
    Function.Surjective (cohomologyMap (forgetToRed k) 10) := by
  by_cases hJ1 : J ≤ 1
  · -- `min (J + 1) 2 = J + 1`: `forgetToRed k` has a continuous inverse.
    have hmin : min (J + 1) 2 = J + 1 := Nat.min_eq_left (by omega)
    let invMap : C(RedSpace k, HomotopyFiber k (k (emBasepoint 8))) :=
      { toFun := fun e =>
          ⟨(e.1.1,
            ⟨fun t r => e.1.2 t ⟨r.1, by omega⟩,
             continuous_pi fun (r : Fin (J + 1)) =>
               (continuous_apply (⟨r.1, by omega⟩ : Fin (min (J + 1) 2))).comp e.1.2.continuous⟩),
           funext fun r => congrFun e.2.1 ⟨r.1, by omega⟩,
           funext fun r => congrFun e.2.2 ⟨r.1, by omega⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prod_mk
            (continuous_fst.comp continuous_subtype_val) ?_) _
          apply ContinuousMap.continuous_of_continuous_uncurry
          exact continuous_pi fun (r : Fin (J + 1)) =>
            (continuous_apply (⟨r.1, by omega⟩ : Fin (min (J + 1) 2))).comp
              (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
                continuous_snd)) }
    have hcomp : invMap.comp (forgetToRed k) = ContinuousMap.id _ := by
      ext e : 1; apply Subtype.ext; apply Prod.ext
      · rfl
      · ext t r; rfl
    intro x
    refine ⟨cohomologyMap invMap 10 x, ?_⟩
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomp, cohomologyMap_id]; rfl
  · -- `J = 2`: `E₈ ≃ₜ HomotopyFiber k₂ (k₂ e₀)` over `E₁₂`, where `k₂ : E₁₂ → emSpace 12`.
    have hJ2 : J = 2 := by omega
    subst hJ2
    let e₀ : RedSpace k := hofibBasepoint (redKMap k) (emBasepoint 8)
    let k₂ : C(RedSpace k, emSpace 12) :=
      ⟨fun e => k e.1.1 ⟨2, by omega⟩,
       (continuous_apply (⟨2, by omega⟩ : Fin 3)).comp (k.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
    let toIter : C(HomotopyFiber k (k (emBasepoint 8)), HomotopyFiber k₂ (k₂ e₀)) :=
      { toFun := fun e =>
          ⟨(forgetToRed k e,
            ⟨fun t => e.1.2 t ⟨2, by omega⟩,
             (continuous_apply (⟨2, by omega⟩ : Fin 3)).comp e.1.2.continuous⟩),
           congrFun e.2.1 ⟨2, by omega⟩,
           congrFun e.2.2 ⟨2, by omega⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prod_mk (forgetToRed k).continuous ?_) _
          apply ContinuousMap.continuous_of_continuous_uncurry
          exact (continuous_apply (⟨2, by omega⟩ : Fin 3)).comp
            (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
              continuous_snd)) }
    let ofIter : C(HomotopyFiber k₂ (k₂ e₀), HomotopyFiber k (k (emBasepoint 8))) :=
      { toFun := fun z =>
          ⟨(z.1.1.1.1,
            ⟨fun t r => if hr : r.1 < 2 then z.1.1.1.2 t ⟨r.1, hr⟩
                        else cast (by have h2 : r.1 = 2 := (by omega); rw [h2]; rfl) (z.1.2 t),
             continuous_pi fun r => by
               by_cases hr : r.1 < 2
               · simp only [dif_pos hr]
                 exact (continuous_apply (⟨r.1, hr⟩ : Fin 2)).comp z.1.1.1.2.continuous
               · simp only [dif_neg hr]
                 have hr2 : r.1 = 2 := by omega
                 revert hr; cases r with | mk rv hrv =>
                   dsimp only at hr2; subst hr2; intro _; exact z.1.2.continuous⟩),
           funext fun r => by
             by_cases hr : r.1 < 2
             · simp only [ContinuousMap.coe_mk, dif_pos hr]; exact congrFun z.1.1.2.1 ⟨r.1, hr⟩
             · simp only [ContinuousMap.coe_mk, dif_neg hr]
               have hr2 : r.1 = 2 := by omega
               revert hr; cases r with | mk rv hrv =>
                 dsimp only at hr2; subst hr2; intro _; exact z.2.1,
           funext fun r => by
             by_cases hr : r.1 < 2
             · simp only [ContinuousMap.coe_mk, dif_pos hr]; exact congrFun z.1.1.2.2 ⟨r.1, hr⟩
             · simp only [ContinuousMap.coe_mk, dif_neg hr]
               have hr2 : r.1 = 2 := by omega
               revert hr; cases r with | mk rv hrv =>
                 dsimp only at hr2; subst hr2; intro _; exact z.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prod_mk
            (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) ?_) _
          apply ContinuousMap.continuous_of_continuous_uncurry
          exact continuous_pi fun (r : Fin 3) => by
            by_cases hr : r.1 < 2
            · have hfun : (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                  (if h : r.1 < 2 then p.1.1.1.1.2 p.2 ⟨r.1, h⟩
                  else cast (by have h2 : r.1 = 2 := (by omega); rw [h2]; rfl) (p.1.1.2 p.2) :
                    emSpace (8 + 2 ^ r.1))) =
                  fun p => p.1.1.1.1.2 p.2 ⟨r.1, hr⟩ := by funext p; exact dif_pos hr
              change Continuous (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                  (if h : r.1 < 2 then p.1.1.1.1.2 p.2 ⟨r.1, h⟩
                  else cast (by have h2 : r.1 = 2 := (by omega); rw [h2]; rfl) (p.1.1.2 p.2) :
                    emSpace (8 + 2 ^ r.1)))
              rw [hfun]
              exact (continuous_apply (⟨r.1, hr⟩ : Fin 2)).comp (continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp
                  (continuous_subtype_val.comp continuous_fst)))).prod_mk continuous_snd))
            · have hr2 : r.1 = 2 := by omega
              revert hr; cases r with | mk rv hrv =>
                dsimp only at hr2; subst hr2; intro hr
                have hfun : (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                    if h : (2 : ℕ) < 2 then p.1.1.1.1.2 p.2 ⟨2, h⟩ else p.1.1.2 p.2) =
                    fun p => p.1.1.2 p.2 := by funext p; exact dif_neg hr
                change Continuous (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                    if h : (2 : ℕ) < 2 then p.1.1.1.1.2 p.2 ⟨2, h⟩ else p.1.1.2 p.2)
                rw [hfun]
                exact continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
                    continuous_snd) }
    have hleft : ofIter.comp toIter = ContinuousMap.id _ := by
      ext e : 1; apply Subtype.ext; apply Prod.ext
      · rfl
      · ext t r
        by_cases hr : r.1 < 2
        · simp only [ContinuousMap.comp_apply, ofIter, toIter, forgetToRed, ContinuousMap.coe_mk,
            dif_pos hr]; rfl
        · have hr2 : r.1 = 2 := by omega
          revert hr; cases r with | mk rv hrv =>
            dsimp only at hr2; subst hr2; intro _
            simp only [ContinuousMap.comp_apply, ofIter, toIter, ContinuousMap.coe_mk,
              lt_self_iff_false, dite_false]; rfl
    have hproj : (homotopyFiberProj k₂ (k₂ e₀)).comp toIter = forgetToRed k := by
      ext e : 1; rfl
    intro x
    obtain ⟨y, hy⟩ := homotopyFiberProj_surj_deg10 (isNConnected_redSpace k) k₂ e₀
      (cohomologyMap ofIter 10 x)
    refine ⟨y, ?_⟩
    rw [← hproj, cohomologyMap_comp, LinearMap.comp_apply, hy,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hleft, cohomologyMap_id]; rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj

import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethVanish

/-!
# Proof of `AuxStdFibCupSquareStep` (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_CUPSQ`)

Proves `∀ r ≥ 2, MidDegPullbackVanishAt r → TwoStageStdCycleVanishAt r` via the universal
cup-square factorization `g₁' × g₁' : |Sing(ℂP^∞)| × |Sing(ℂP^∞)| → E₁' × E₁'`, symmetry,
slice vanishing, diagonal pullback, and `kunneth_diag_vanish`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit (hofibBasepoint)
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
open HopfInvariantOne.Impl.Cohomology.Main (cupProduct_natural)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
  (counit_comp_singMap counitEquiv singSimpMap mem_indet_of_counit)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethVanish

noncomputable section

private lemma sq_vanish_twoStage_iota {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    {m r : ℕ} (hm : 1 ≤ m)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)))
    (hk : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj m r j).comp k) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m (ι.ι m)) :
    ∀ d : ℕ, 0 < d → d ≤ 2 ^ r →
      S.sq d m (cohomologyMap (homotopyFiberProj k (k (emBasepoint m))) m (ι.ι m)) = 0 := by
  refine sq_eq_zero_of_pow_two_zero hα (k := r) fun j hj => ?_
  let j' : Fin (r + 1) := ⟨j, by omega⟩
  rw [hS.natural, ← hk j', ← cohomologyMap_comp]
  let H : ContinuousMap.Homotopy
      (ContinuousMap.const (HomotopyFiber k (k (emBasepoint m))) (k (emBasepoint m) j'))
      (((emProdProj m r j').comp k).comp (homotopyFiberProj k (k (emBasepoint m)))) :=
    { toFun := fun ⟨t, e⟩ => e.1.2 t j'
      continuous_toFun :=
        (continuous_apply j').comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
              continuous_fst))
      map_zero_left := fun e => congrFun e.2.1 j'
      map_one_left := fun e => congrFun e.2.2 j' }
  rw [← congrArg (fun L => L (ι.ι (m + 2 ^ j)))
    (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H (m + 2 ^ j))]
  exact cohomologyMap_const_eq_zero _ (m + 2 ^ j) (Nat.le_add_right_of_le hm) (ι.ι (m + 2 ^ j))

private lemma sq_crossProd_iota_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    {m r : ℕ} (hm : 1 ≤ m)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)))
    (hk : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj m r j).comp k) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m (ι.ι m))
    (j : Fin (r + 1)) :
    let ι₁ := cohomologyMap (homotopyFiberProj k (k (emBasepoint m))) m (ι.ι m)
    S.sq (2 ^ j.1) (m + m) (crossProd m m ι₁ ι₁) = 0 := by
  intro ι₁
  simp only [crossProd, hS.sq_cartan]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≤ 2 ^ j.1 := by rw [Finset.mem_range] at hi; omega
  have hpow : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.2)
  rw [dif_pos hij]
  have hterm : cupProduct (m + i) (m + (2 ^ j.1 - i))
      (S.sq i m (cohomologyMap ContinuousMap.fst m ι₁))
      (S.sq (2 ^ j.1 - i) m (cohomologyMap ContinuousMap.snd m ι₁)) = 0 := by
    rw [hS.natural i ContinuousMap.fst m ι₁, hS.natural (2 ^ j.1 - i) ContinuousMap.snd m ι₁]
    by_cases hi0 : i = 0
    · rw [hi0, Nat.sub_zero,
        sq_vanish_twoStage_iota hS hα ι hm k hk (2 ^ j.1) (Nat.two_pow_pos j.1) hpow,
        map_zero, map_zero]
    · rw [sq_vanish_twoStage_iota hS hα ι hm k hk i (by omega) (by omega),
        map_zero, map_zero, LinearMap.zero_apply]
  rw [hterm, map_zero]

set_option maxHeartbeats 400000 in
/-- Main theorem for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_CUPSQ`. -/
theorem auxStdFibCupSquareStep : AuxStdFibCupSquareStep := by
  intro r hr hMid S α σ hS hα hσ ι CP hCP p hp hrp s z hz_deg hz_supp _hz_cyc
    k_z hk_z φ_z hφ_fiber g_z hg_z η hη
  have h2p_ge4 : 4 ≤ 2 ^ p := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hp; norm_num at this; exact this
  have h2r_le_2p : 2 ^ r ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hrp
  have h2r_ge4 : 4 ≤ 2 ^ r := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr; norm_num at this; exact this
  let m₁ := 2 * 2 ^ p
  let m := 4 * 2 ^ p + s
  let D := 4 * 2 ^ p + 2 ^ r
  have hm₁_ge : 8 ≤ m₁ := by dsimp only [m₁]; omega
  have hm_ge : 16 ≤ m := by dsimp only [m]; omega
  have hD_eq : m + (2 ^ r + 1 - 1) = D + s := by dsimp only [m, D]; omega
  have hD_ge : 1 ≤ D := by dsimp only [D]; omega
  let CP' := GeomReal (singSimpSet CP.space)
  let qCP : C(CP', CP.space) := geomRealCounit CP.space
  -- Step 1: Build two-stage Postnikov space `E₁'` over `K(ℤ₂, m₁)` and lift `y^{2^p}` to `g₁'`.
  let k₁' := buildKMapGeneral S ι m₁ (by omega) r
  have hk₁' := buildKMapGeneral_spec S ι m₁ (by omega) r
  let E₁' := HomotopyFiber k₁' (k₁' (emBasepoint m₁))
  let ι₁ : SingCohomology E₁' m₁ :=
    cohomologyMap (homotopyFiberProj k₁' (k₁' (emBasepoint m₁))) m₁ (ι.ι m₁)
  obtain ⟨g₁', hg₁'⟩ := twoStageLiftExists hS ι (by omega) k₁' hk₁' (cupPowEven CP.y (2 ^ p))
    (fun j => sq_vanish_cp_two_pow hCP p (2 ^ j.1) (Nat.two_pow_pos j.1)
      (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.lt_succ_iff.mp j.2); omega))
  -- Step 2: Lift `Σ^s(ι₁ × ι₁)` to `h : |Sing(Σ^s(E₁' × E₁'))| → E_z`.
  let uProd : SingCohomology (iterSusp s (E₁' × E₁')) m :=
    cohomologyCast (by dsimp only [m, m₁]; ring : (m₁ + m₁) + s = m)
      (iterSuspEquiv S σ s (m₁ + m₁) (by omega) (crossProd m₁ m₁ ι₁ ι₁))
  have huProd_sq : ∀ j : Fin (r + 1), S.sq (2 ^ j.1) m uProd = 0 := by
    intro j
    dsimp only [uProd]
    have hsq_cast : ∀ {a b : ℕ} (hab : a = b) (x : SingCohomology (iterSusp s (E₁' × E₁')) a),
        S.sq (2 ^ j.1) b (cohomologyCast hab x) =
          cohomologyCast (congrArg (· + 2 ^ j.1) hab) (S.sq (2 ^ j.1) a x) := by
      intro a b hab x; subst hab; rfl
    rw [hsq_cast, ← iterSuspEquiv_sq hσ.props s (2 ^ j.1) (m₁ + m₁) (by omega),
      sq_crossProd_iota_zero hS hα ι (by omega) k₁' hk₁' j, map_zero, map_zero, map_zero]
  obtain ⟨h, hh⟩ := twoStageLiftExists hS ι (by omega) k_z hk_z uProd huProd_sq
  -- Desuspend `h^* φ_z` to `W₀ ∈ H^D(E₁' × E₁')` and pull back to `W ∈ H^D(CP' × CP')`.
  let desuspMap : ∀ {Y : Type} [TopologicalSpace Y],
      SingCohomology (GeomReal (singSimpSet (iterSusp s Y))) (m + (2 ^ r + 1 - 1)) ≃ₗ[ZMod 2]
        SingCohomology Y D := fun {Y} _ =>
    (counitEquiv (iterSusp s Y) (m + (2 ^ r + 1 - 1))).symm.trans
      ((cohomologyCast hD_eq).trans (iterSuspEquiv S σ s D hD_ge).symm)
  let W₀ : SingCohomology (E₁' × E₁') D := desuspMap (cohomologyMap h (m + (2 ^ r + 1 - 1)) φ_z)
  let W : SingCohomology (CP' × CP') D := cohomologyMap (ContinuousMap.prodMap g₁' g₁') D W₀
  have hdesusp_eq : ∀ {Y : Type} [TopologicalSpace Y] (x : SingCohomology Y D),
      desuspMap (cohomologyMap (geomRealCounit (iterSusp s Y)) (m + (2 ^ r + 1 - 1))
        (cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge x))) = x := by
    intro Y _ x
    dsimp only [desuspMap, LinearEquiv.trans_apply]
    have h1 : (counitEquiv (iterSusp s Y) (m + (2 ^ r + 1 - 1))).symm
        (cohomologyMap (geomRealCounit (iterSusp s Y)) (m + (2 ^ r + 1 - 1))
          (cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge x))) =
        cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge x) :=
      LinearEquiv.symm_apply_apply (counitEquiv (iterSusp s Y) (m + (2 ^ r + 1 - 1))) _
    rw [h1, cohomologyCast_trans, cohomologyCast_rfl, LinearEquiv.symm_apply_apply]
  have hdesusp_nat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (x : SingCohomology (GeomReal (singSimpSet (iterSusp s Y))) (m + (2 ^ r + 1 - 1))),
      desuspMap (cohomologyMap (geomRealMap (singSimpMap (iterSuspMap s f))) (m + (2 ^ r + 1 - 1)) x) =
        cohomologyMap f D (desuspMap x) := by
    intro X Y _ _ f x
    obtain ⟨y, rfl⟩ : ∃ y : SingCohomology Y D,
        x = cohomologyMap (geomRealCounit (iterSusp s Y)) (m + (2 ^ r + 1 - 1))
          (cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge y)) :=
      ⟨desuspMap x, by apply desuspMap.injective; rw [hdesusp_eq]⟩
    rw [hdesusp_eq, ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp,
      cohomologyMap_cast, iterSuspEquiv_natural hσ s f D hD_ge y, hdesusp_eq]
  have hW₀_susp : cohomologyMap h (m + (2 ^ r + 1 - 1)) φ_z =
      cohomologyMap (geomRealCounit (iterSusp s (E₁' × E₁'))) (m + (2 ^ r + 1 - 1))
        (cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge W₀)) := by
    apply desuspMap.injective; rw [hdesusp_eq]
  have hpull_uProd : ∀ {X : Type} [TopologicalSpace X] (f : C(X, E₁' × E₁')),
      cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp
          (h.comp (geomRealMap (singSimpMap (iterSuspMap s f))))) m (ι.ι m) =
        cohomologyMap (geomRealCounit (iterSusp s X)) m
          (cohomologyCast (by dsimp only [m, m₁]; ring : (m₁ + m₁) + s = m)
            (iterSuspEquiv S σ s (m₁ + m₁) (by omega)
              (cohomologyMap f (m₁ + m₁) (crossProd m₁ m₁ ι₁ ι₁)))) := by
    intro X _ f
    have hcomp : (homotopyFiberProj k_z (k_z (emBasepoint m))).comp
        (h.comp (geomRealMap (singSimpMap (iterSuspMap s f)))) =
        ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp h).comp
          (geomRealMap (singSimpMap (iterSuspMap s f))) := rfl
    rw [hcomp, cohomologyMap_comp, hh, ← cohomologyMap_comp, counit_comp_singMap,
      cohomologyMap_comp, cohomologyMap_cast, iterSuspEquiv_natural hσ s f (m₁ + m₁) (by omega)]
  -- Step 3: Symmetry `swapMap^* W = W`.
  have hW_sym : cohomologyMap (swapMap CP') D W = W := by
    have hswap_proj : cohomologyMap (swapMap E₁') (m₁ + m₁) (crossProd m₁ m₁ ι₁ ι₁) =
        crossProd m₁ m₁ ι₁ ι₁ := by
      rw [crossProd_swap]; rfl
    have hEq_swap : cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp h) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp
          (h.comp (geomRealMap (singSimpMap (iterSuspMap s (swapMap E₁')))))) m (ι.ι m) := by
      rw [hh, hpull_uProd (swapMap E₁'), hswap_proj]
    have hdiff_indet := twoStageLiftUniq hα ι (by omega) (by omega)
      z hz_deg k_z φ_z hφ_fiber h (h.comp (geomRealMap (singSimpMap (iterSuspMap s (swapMap E₁')))))
      hEq_swap
    have hW₀_diff_indet : W₀ - cohomologyMap (swapMap E₁') D W₀ ∈
        indeterminacy S α z (2 ^ r + 1) hz_deg (4 * 2 ^ p) := by
      have hc := mem_indet_of_counit hα (by
        have heq1 : cohomologyMap h (m + (2 ^ r + 1 - 1)) φ_z -
            cohomologyMap (h.comp (geomRealMap (singSimpMap (iterSuspMap s (swapMap E₁')))))
              (m + (2 ^ r + 1 - 1)) φ_z =
            cohomologyMap (geomRealCounit (iterSusp s (E₁' × E₁'))) (m + (2 ^ r + 1 - 1))
              (cohomologyCast hD_eq.symm (iterSuspEquiv S σ s D hD_ge
                (W₀ - cohomologyMap (swapMap E₁') D W₀))) := by
          rw [map_sub, map_sub, map_sub, ← hW₀_susp]
          congr 1
          rw [cohomologyMap_comp, hW₀_susp, ← cohomologyMap_comp, counit_comp_singMap,
            cohomologyMap_comp, cohomologyMap_cast, iterSuspEquiv_natural hσ s (swapMap E₁') D hD_ge]
        rw [← heq1]; exact hdiff_indet)
      exact mem_indet_of_iterSusp hα hσ.props (m := 4 * 2 ^ p) (by omega) s (by convert hc using 1)
    have h0 := prodMap_indet_vanish hS hα hCP hp hrp z hz_deg hz_supp k₁' g₁' hW₀_diff_indet
    have hswap_nat : (ContinuousMap.prodMap g₁' g₁').comp (swapMap CP') =
        (swapMap E₁').comp (ContinuousMap.prodMap g₁' g₁') := by ext ⟨a, b⟩ <;> rfl
    change cohomologyMap (ContinuousMap.prodMap g₁' g₁') D
      (W₀ - cohomologyMap (swapMap E₁') D W₀) = 0 at h0
    rw [map_sub, ← cohomologyMap_comp, ← hswap_nat, cohomologyMap_comp] at h0
    exact (sub_eq_zero.mp h0).symm
  -- Step 4: Slice vanishing `(prodInl x₀)^* W = 0` and `(prodInr x₀)^* W = 0`.
  have hIndet_CP'_bot : indeterminacy S α z (2 ^ r + 1) hz_deg
      (X := GeomReal (singSimpSet (iterSusp s CP'))) m = ⊥ :=
    indet_counit_eq_bot hα (indet_iterSusp_eq_bot hα hσ.props (m := 4 * 2 ^ p) (by omega)
      (indet_cp'_vanish hS hα hCP hrp z hz_deg hz_supp) s)
  obtain ⟨x₀⟩ := cp'_nonempty hCP
  have hW_sliceL : cohomologyMap (prodInl x₀) D W = 0 := by
    let fL : C(CP', E₁' × E₁') := (ContinuousMap.prodMap g₁' g₁').comp (prodInl x₀)
    have hfL_zero : cohomologyMap fL (m₁ + m₁) (crossProd m₁ m₁ ι₁ ι₁) = 0 := by
      dsimp only [fL]
      rw [cohomologyMap_comp, crossProd_natural, crossProd, cupProduct_natural]
      have hsnd : ContinuousMap.snd.comp (prodInl x₀) = ContinuousMap.const CP' x₀ := by ext x; rfl
      rw [← cohomologyMap_comp (f := ContinuousMap.snd) (g := prodInl x₀), hsnd,
        cohomologyMap_const_eq_zero x₀ m₁ (by omega), map_zero]
    let cE := ContinuousMap.const (GeomReal (singSimpSet (iterSusp s CP')))
      (hofibBasepoint k_z (emBasepoint m))
    have hEqL : cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp
        (h.comp (geomRealMap (singSimpMap (iterSuspMap s fL))))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp cE) m (ι.ι m) := by
      rw [hpull_uProd fL, hfL_zero, map_zero, map_zero, map_zero]
      change 0 = cohomologyMap (ContinuousMap.const _ (emBasepoint m)) m (ι.ι m)
      rw [cohomologyMap_const_eq_zero _ m (by omega)]
    have hdiff := twoStageLiftUniq hα ι (by omega) (by omega)
      z hz_deg k_z φ_z hφ_fiber (h.comp (geomRealMap (singSimpMap (iterSuspMap s fL)))) cE hEqL
    rw [hIndet_CP'_bot, Submodule.mem_bot, sub_eq_zero,
      cohomologyMap_const_eq_zero _ (m + (2 ^ r + 1 - 1)) (by omega)] at hdiff
    have h1 := congrArg desuspMap hdiff
    rw [map_zero, cohomologyMap_comp, hdesusp_nat fL] at h1
    change cohomologyMap fL D W₀ = 0 at h1
    dsimp only [fL] at h1
    rwa [cohomologyMap_comp] at h1
  have hW_sliceR : cohomologyMap (prodInr x₀) D W = 0 := by
    have hcomp : (swapMap CP').comp (prodInr x₀) = prodInl x₀ := by ext x <;> rfl
    rw [← hW_sym, ← cohomologyMap_comp, hcomp, hW_sliceL]
  -- Step 5: Diagonal pullback `diagMap^* W = qCP^* η`.
  have hW_diag : cohomologyMap (diagMap CP') D W = cohomologyMap qCP D η := by
    let fD : C(CP', E₁' × E₁') := (ContinuousMap.prodMap g₁' g₁').comp (diagMap CP')
    have hfD_eq : cohomologyMap fD (m₁ + m₁) (crossProd m₁ m₁ ι₁ ι₁) =
        cohomologyMap qCP (m₁ + m₁)
          (cohomologyCast (by dsimp only [m₁]; rw [Nat.pow_succ]; ring :
            2 * 2 ^ (p + 1) = m₁ + m₁) (cupPowEven CP.y (2 ^ (p + 1)))) := by
      dsimp only [fD]
      rw [cohomologyMap_comp, crossProd_natural, crossProd_diag]
      have hgi : cohomologyMap g₁' m₁ ι₁ = cohomologyMap qCP m₁ (cupPowEven CP.y (2 ^ p)) := by
        dsimp only [ι₁]; rw [← cohomologyMap_comp]; exact hg₁'
      rw [hgi, ← cupProduct_natural, cupPowEven_add, cohomologyMap_cast]
      have hadd : 2 ^ p + 2 ^ p = 2 ^ (p + 1) := by rw [Nat.pow_succ]; ring
      rw [← cupPowEven_congr CP.y hadd, cohomologyMap_cast, cohomologyMap_cast, cohomologyCast_trans]
    let gD : C(GeomReal (singSimpSet (iterSusp s CP')),
        HomotopyFiber k_z (k_z (emBasepoint m))) :=
      g_z.comp (geomRealMap (singSimpMap (iterSuspMap s qCP)))
    have hEqD : cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp
        (h.comp (geomRealMap (singSimpMap (iterSuspMap s fD))))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp gD) m (ι.ι m) := by
      rw [hpull_uProd fD, hfD_eq]
      have hgD_proj : cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp gD) m (ι.ι m) =
          cohomologyMap (geomRealMap (singSimpMap (iterSuspMap s qCP))) m
            (cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp g_z) m (ι.ι m)) := by
        rw [← cohomologyMap_comp]; rfl
      rw [hgD_proj, hg_z, ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp]
      apply congrArg (cohomologyMap (geomRealCounit (iterSusp s CP')) m)
      have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
          (x : SingCohomology CP' a),
          iterSuspEquiv S σ s b hb (cohomologyCast hab x) =
            cohomologyCast (congrArg (· + s) hab) (iterSuspEquiv S σ s a ha x) := by
        intro a b hab ha hb x; subst hab; rfl
      rw [cohomologyMap_cast, hcast_eq _ (by omega) (by omega), cohomologyCast_trans,
        cohomologyMap_cast, iterSuspEquiv_natural hσ s qCP (2 * 2 ^ (p + 1)) (by omega)]
    have hdiff := twoStageLiftUniq hα ι (by omega) (by omega)
      z hz_deg k_z φ_z hφ_fiber (h.comp (geomRealMap (singSimpMap (iterSuspMap s fD)))) gD hEqD
    rw [hIndet_CP'_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    have h1 := congrArg desuspMap hdiff
    rw [cohomologyMap_comp, hdesusp_nat fD] at h1
    change cohomologyMap fD D W₀ = desuspMap (cohomologyMap gD (m + (2 ^ r + 1 - 1)) φ_z) at h1
    have h2 : desuspMap (cohomologyMap gD (m + (2 ^ r + 1 - 1)) φ_z) = cohomologyMap qCP D η := by
      dsimp only [gD]
      rw [cohomologyMap_comp, hη, ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp,
        cohomologyMap_cast, iterSuspEquiv_natural hσ s qCP D hD_ge η, hdesusp_eq]
    rw [h2] at h1
    dsimp only [fD] at h1
    rwa [cohomologyMap_comp] at h1
  -- Step 6–8: Künneth decomposition, slice killing, and diagonal vanishing.
  have hdiag0 : cohomologyMap (diagMap CP') D W = 0 :=
    kunneth_diag_vanish hr hMid hS hα hσ ι CP hCP hp hrp k₁' hk₁' g₁' hg₁' W₀ x₀
      hW_sym hW_sliceL hW_sliceR
  rw [hW_diag] at hdiag0
  exact (counit_bijective CP.space D).1 (by rw [hdiag0, map_zero])

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.Basic

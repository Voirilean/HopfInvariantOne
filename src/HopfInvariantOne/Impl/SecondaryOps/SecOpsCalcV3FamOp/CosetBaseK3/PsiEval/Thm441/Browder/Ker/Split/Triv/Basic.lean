import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Homeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.NullTriv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.FiberFactor

/-!
# Proof of `M10M_BROWDER_KER_SPLIT_TRIV` (`PsiLoopCounitTriv`)

Combines `Homeo.psiLoopHofibToLoop_cohom_bijective`, `NullTriv.psiLoopG_counit_nullhomotopic`,
`PathTriv.trivForward_cohom_bijective`, and `FiberFactor` to prove `PsiLoopCounitTriv`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Homeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.NullTriv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.FiberFactor

private lemma cohomologyMap_apply_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap f n (cohomologyMap g n x) = cohomologyMap (g.comp f) n x := by
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]

private lemma mul1_cohom_class4
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (γ₀ : psiLoopY4 S σ ι ψ) :
    let b₁ : emSpace 6 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
    let mul1 : C(psiLoopY45 S σ ι ψ, psiLoopY4 S σ ι ψ) :=
      ((loopMul (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁)
          (loopBasepoint b₁)).comp (prodInl γ₀)).comp ContinuousMap.fst
    cohomologyMap mul1 4 (psiLoopY4Class4 S σ ι ψ) = psiLoopY45Class4 S σ ι ψ := by
  intro b₁ mul1
  change cohomologyMap (((loopMul _ _).comp (prodInl γ₀)).comp ContinuousMap.fst) 4
    (psiLoopY4Class4 S σ ι ψ) = cohomologyMap ContinuousMap.fst 4 (psiLoopY4Class4 S σ ι ψ)
  rw [cohomologyMap_comp, LinearMap.comp_apply]
  congr 1
  rw [cohomologyMap_comp, LinearMap.comp_apply]
  have hprim := loopSuspPrimitive S σ hS hσ
    (loopBasepoint b₁) 4 (by decide)
    ((σ.susp 5 (by decide)).symm (cohomologyMap (evalLoop (emSpace 6) b₁) 6 (ι.ι 6)))
  change cohomologyMap (loopMul _ _) 4 (psiLoopY4Class4 S σ ι ψ) = _ at hprim
  rw [hprim, map_add, cohomologyMap_apply_comp, cohomologyMap_apply_comp]
  have hfst : ContinuousMap.fst.comp (prodInl γ₀) = ContinuousMap.id (psiLoopY4 S σ ι ψ) := by ext y; rfl
  have hsnd : ContinuousMap.snd.comp (prodInl γ₀) = ContinuousMap.const (psiLoopY4 S σ ι ψ) γ₀ := by ext y; rfl
  have hconst0 : cohomologyMap (ContinuousMap.const (psiLoopY4 S σ ι ψ) γ₀) 4
      (psiLoopY4Class4 S σ ι ψ) = 0 :=
    cohomologyMap_const_eq_zero γ₀ 4 (by decide) (psiLoopY4Class4 S σ ι ψ)
  rw [hfst, hsnd]
  change cohomologyMap (ContinuousMap.id (psiLoopY4 S σ ι ψ)) 4 (psiLoopY4Class4 S σ ι ψ) +
      cohomologyMap (ContinuousMap.const (psiLoopY4 S σ ι ψ) γ₀) 4 (psiLoopY4Class4 S σ ι ψ) =
    psiLoopY4Class4 S σ ι ψ
  rw [hconst0, add_zero, cohomologyMap_id]
  rfl

theorem psiLoopCounitTriv : PsiLoopCounitTriv := by
  intro S σ hS hσ ι ψ
  let B := psiLoopE2Prime S σ ι ψ
  let X := GeomReal (singSimpSet B)
  let x₀ : X := geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ)
  have hx₀ : geomRealCounit B x₀ = psiLoopE2PrimeBase S σ ι ψ :=
    geomRealCounit_basepoint _
  obtain ⟨G⟩ := psiLoopG_counit_nullhomotopic S σ hS hσ ι ψ
  let b₁ : emSpace 6 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
  let b₂ : emSpace 7 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2
  let α : C(X × psiLoopY45 S σ ι ψ,
      HomotopyFiber ((psiLoopG S σ ι ψ).comp (geomRealCounit B)) (psiLoopGBase S σ ι ψ)) :=
    (trivForward G).comp
      (ContinuousMap.prodMap (ContinuousMap.id X)
        (pairLoopMap (loopBasepoint b₁) (loopBasepoint b₂)))
  let Φ : C(X × psiLoopY45 S σ ι ψ, psiLoopSpace S σ ι ψ) :=
    (psiLoopHofibToLoop S σ ι ψ).comp
      ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α)
  let j := trivInrFactor S σ ι ψ α (fun _ => rfl)
  have hΦ_inr : Φ.comp (prodInr x₀) = (psiOmegaFiberIncl S σ ι ψ).comp j :=
    phi_comp_prodInr_eq S σ ι ψ α (fun _ => rfl)
  let γ₀ : psiLoopY4 S σ ι ψ :=
    ⟨⟨fun t => (G (t, x₀)).1,
        continuous_fst.comp (G.continuous.comp (continuous_id.prod_mk continuous_const))⟩,
      congrArg Prod.fst (G.apply_zero x₀),
      by
        have h1 : G (1, x₀) = psiLoopG S σ ι ψ (geomRealCounit B x₀) := G.apply_one x₀
        change (G (1, x₀)).1 = loopBasepoint b₁
        rw [h1, hx₀]
        apply Subtype.ext; ext s; rfl⟩
  refine ⟨x₀, α, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `psiLoopHofibToLoop` induces cohomology bijections
    exact psiLoopHofibToLoop_cohom_bijective S σ ι ψ
  · -- 2. `α` induces cohomology bijections
    intro q
    rw [cohomologyMap_comp]
    exact (pairLoopMap_prod_bijective (X := X) (loopBasepoint b₁) (loopBasepoint b₂) q).comp
      (trivForward_cohom_bijective G q)
  · -- 3. `hu2_inl`: `(Φ ∘ prodInl y₀)^* u_2 = counit^* u'_2`
    unfold psiLoopU2 psiLoopU2Prime
    have hnat1 := hσ.natural (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) 2 (by decide)
    have hnat2 := hσ.natural (geomRealCounit B) 2 (by decide)
    apply (σ.susp 2 (by decide)).injective
    rw [hnat1, hnat2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine (cohomologyMap_apply_comp _ _ 3 _).trans
      ((congrArg (fun f => cohomologyMap f 3 (ι.ι 3)) ?_).trans
        (cohomologyMap_apply_comp _ _ 3 _).symm)
    ext z
    refine Quot.inductionOn z fun ⟨x, s⟩ => ?_
    simp only [ContinuousMap.comp_apply, suspMap, evalLoop, homotopyFiberProj, ContinuousMap.coe_mk]
    rfl
  · -- 4. `hu2_inr`: `(Φ ∘ prodInr x₀)^* u_2 = 0`
    unfold psiLoopU2
    apply (σ.susp 2 (by decide)).injective
    rw [map_zero, hσ.natural (Φ.comp (prodInr x₀)) 2 (by decide), LinearEquiv.apply_symm_apply]
    refine (cohomologyMap_apply_comp _ _ 3 _).trans ?_
    have hconst :
        ((homotopyFiberProj (ψ.univ 3 (by decide)).kMap ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))).comp
          (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))).comp
          (suspMap (Φ.comp (prodInr x₀))) =
        ContinuousMap.const _ (emBasepoint 3) := by
      ext z
      refine Quot.inductionOn z fun ⟨y, s⟩ => ?_
      simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, suspMap, evalLoop,
        homotopyFiberProj, ContinuousMap.coe_mk]
      change ((geomRealCounit B x₀).1 s).1.1 = emBasepoint 3
      rw [hx₀]; rfl
    rw [hconst]
    exact cohomologyMap_const_eq_zero (emBasepoint 3) 3 (by decide) (ι.ι 3)
  · -- 5. `hx4`: `(Φ ∘ prodInr x₀)^* ext.x₄ = psiLoopY45Class4`
    intro ext
    rw [hΦ_inr, cohomologyMap_comp, LinearMap.comp_apply, ext.hx₄_fiber]
    let mul1 : C(psiLoopY45 S σ ι ψ, psiLoopY4 S σ ι ψ) :=
      ((loopMul (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁)
          (loopBasepoint b₁)).comp (prodInl γ₀)).comp ContinuousMap.fst
    rw [← mul1_cohom_class4 S σ hS hσ ι ψ γ₀]
    apply (σ.susp 4 (by decide)).injective
    apply (σ.susp 5 (by decide)).injective
    rw [hσ.natural j 4 (by decide), hσ.natural mul1 4 (by decide)]
    unfold psiOmegaFiberClass psiLoopClass psiLoopY4Class4
    have hL1 :
        (σ.susp 4 (by decide))
          ((σ.susp (3 + psiDeg 1 - 2) (by decide)).symm
            ((cohomologyCast (by omega))
              ((cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) (3 + psiDeg 1 - 1))
                ((σ.susp (3 + psiDeg 1 - 1) (by decide)).symm
                  ((cohomologyCast (by omega))
                    ((cohomologyMap ((emPsiProdProj 3 1).comp
                        (evalLoop (∀ k : Fin 3, emSpace (3 + psiDeg k))
                          ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)))) (3 + psiDeg 1))
                      (ι.ι (3 + psiDeg 1)))))))) =
        (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 5)
          ((σ.susp 5 (by decide)).symm
            ((cohomologyMap ((emPsiProdProj 3 1).comp
                (evalLoop (∀ k : Fin 3, emSpace (3 + psiDeg k))
                  ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)))) 6)
              (ι.ι 6))) :=
      LinearEquiv.apply_symm_apply (σ.susp 4 (by decide)) _
    rw [hL1, LinearEquiv.apply_symm_apply]
    have hL2 :
        (cohomologyMap (suspMap j) (4 + 1))
          ((cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 5)
            ((σ.susp 5 (by decide)).symm
              ((cohomologyMap ((emPsiProdProj 3 1).comp
                  (evalLoop (∀ k : Fin 3, emSpace (3 + psiDeg k))
                    ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)))) 6)
                (ι.ι 6)))) =
        cohomologyMap ((evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)).comp (suspMap j)) 5
          ((σ.susp 5 (by decide)).symm
            ((cohomologyMap ((emPsiProdProj 3 1).comp
                (evalLoop (∀ k : Fin 3, emSpace (3 + psiDeg k))
                  ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)))) 6)
              (ι.ι 6))) :=
      cohomologyMap_apply_comp _ _ 5 _
    have hR2 :
        (cohomologyMap (suspMap mul1) (4 + 1))
          ((cohomologyMap (evalLoop (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁)
              (loopBasepoint b₁)) 5)
            ((σ.susp 5 (by decide)).symm
              ((cohomologyMap (evalLoop (emSpace 6) b₁) 6) (ι.ι 6)))) =
        cohomologyMap ((evalLoop (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁)
            (loopBasepoint b₁)).comp (suspMap mul1)) 5
          ((σ.susp 5 (by decide)).symm
            ((cohomologyMap (evalLoop (emSpace 6) b₁) 6) (ι.ι 6))) :=
      cohomologyMap_apply_comp _ _ 5 _
    rw [hL2, hR2, hσ.natural _ 5 (by decide), hσ.natural _ 5 (by decide),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine (cohomologyMap_apply_comp _ _ 6 _).trans
      (Eq.trans ?_ (cohomologyMap_apply_comp _ _ 6 _).symm)
    let F : C(psiLoopY45 S σ ι ψ × unitInterval × unitInterval, emSpace 6) :=
      ⟨fun p => ((mul1 p.1).1 p.2.2).1 p.2.1,
        ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (mul1.continuous.comp continuous_fst)).prod_mk
              (continuous_snd.comp continuous_snd)))).prod_mk
            (continuous_fst.comp continuous_snd))⟩
    have hF : ∀ y s t, s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → F (y, s, t) = b₁ := by
      intro y s t h
      rcases h with rfl | rfl | rfl | rfl
      · exact ((mul1 y).1 t).2.1
      · exact ((mul1 y).1 t).2.2
      · exact congrArg (fun γ : Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁ => γ.1 s) (mul1 y).2.1
      · exact congrArg (fun γ : Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁ => γ.1 s) (mul1 y).2.2
    have hLHS :
        ((emPsiProdProj 3 1).comp (evalLoop (∀ k : Fin 3, emSpace (3 + psiDeg k))
            ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)))).comp
          (suspMap ((evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)).comp (suspMap j))) =
        doubleSuspMap b₁ F hF := by
      ext z
      refine Quot.inductionOn z fun ⟨u, t⟩ => Quot.inductionOn u fun ⟨y, s⟩ => ?_
      simp only [ContinuousMap.comp_apply, suspMap, evalLoop, doubleSuspMap, emPsiProdProj,
        ContinuousMap.coe_mk]
      change (((α (x₀, y)).1.2 t).1.1 s) = ((mul1 y).1 t).1 s
      change (if (t : ℝ) ≤ 1 / 2 then (y.1.1 (unitHalfLeft t), y.2.1 (unitHalfLeft t))
        else G (unitHalfRight t, x₀)).1.1 s =
        (if (t : ℝ) ≤ 1 / 2 then y.1.1 (unitHalfLeft t) else (G (unitHalfRight t, x₀)).1).1 s
      split_ifs <;> rfl
    have hRHS :
        (evalLoop (emSpace 6) b₁).comp
          (suspMap ((evalLoop (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₁)
            (loopBasepoint b₁)).comp (suspMap mul1))) =
        doubleSuspMap b₁
          ⟨fun p => F (p.1, p.2.2, p.2.1),
            F.continuous.comp (continuous_fst.prod_mk
              ((continuous_snd.comp continuous_snd).prod_mk (continuous_fst.comp continuous_snd)))⟩
          (fun y s t h => hF y t s (by tauto)) := by
      ext z
      refine Quot.inductionOn z fun ⟨u, t⟩ => Quot.inductionOn u fun ⟨y, s⟩ => ?_
      simp only [ContinuousMap.comp_apply, suspMap, evalLoop, doubleSuspMap, ContinuousMap.coe_mk]
      rfl
    rw [hLHS, hRHS]
    exact doubleSusp_swap_cohomologyMap hσ ι b₁ F hF 4 (by decide) (ι.ι 6)
  · -- 6. `hfib_inr`: `(Ωi_3)^* z = 0 → (Φ ∘ prodInr x₀)^* z = 0`
    intro q z hz
    rw [hΦ_inr, cohomologyMap_comp, LinearMap.comp_apply, hz, map_zero]
  · -- 7. `hfib_inl`: `(Ωi_3)^* z = 0 → counit^* c = (Φ ∘ prodInl y₀)^* z → (Ωi'_2)^* c = 0`
    intro q z c hz heq
    let F' := psiLoopF2Prime S σ ι ψ
    let incMap : C(GeomReal (singSimpSet F'), X) :=
      geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ))
    have hcomm : (geomRealCounit B).comp incMap =
        (psiLoopE2PrimeIncl S σ ι ψ).comp (geomRealCounit F') :=
      counit_comp_singMap (psiLoopE2PrimeIncl S σ ι ψ)
    let m_fib := trivInlFiberFactor S σ ι ψ α (fun _ => rfl)
    have hfac : (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))).comp incMap =
        (psiOmegaFiberIncl S σ ι ψ).comp m_fib :=
      phi_comp_prodInl_inc_eq S σ ι ψ α (fun _ => rfl)
    have hstep := congrArg (cohomologyMap incMap q) heq
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      hcomm, hfac,
      cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_comp, LinearMap.comp_apply,
      hz, map_zero] at hstep
    exact (counit_cohomology_bijective F' q).1 (by rw [hstep, map_zero])

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Basic

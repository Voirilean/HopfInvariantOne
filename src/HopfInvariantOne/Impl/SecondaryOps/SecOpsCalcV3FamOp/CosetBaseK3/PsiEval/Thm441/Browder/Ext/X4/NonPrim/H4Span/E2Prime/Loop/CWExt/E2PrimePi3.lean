import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.SuspSphereHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Deg2Sphere
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

/-!
# Classification of `ker(u₃^*)` in `π₃(E'_2)`

Proves:
1. `isNConnected_psiE2Prime`: `E'_2 = hofib(k_0 : K(ℤ₂, 3) → K(ℤ₂, 4))` is 2-connected.
2. `sq1_psiE2PrimeU3_eq_zero`: `Sq¹(u₃) = 0` in `H⁴(E'_2; ℤ₂)`.
3. `exists_e2Prime_fund_sphere`: there is a pointed map `g₀ : S³ → E'_2` with `g₀^*(u₃) ≠ 0`.
4. `e2Prime_pi3_ker_dichotomy`: for any pointed `h : S³ → E'_2` with `h^*(u₃) = 0`, either `h`
   is nullhomotopic or `sphereSum b₀ h (g₀ ∘ deg2Sphere3)` is nullhomotopic.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.E2PrimePi3

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Deg2Sphere
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

noncomputable section

lemma isNConnected_psiE2Prime
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    IsNConnected 2 (psiE2Prime S σ ι ψ) :=
  isNConnected_homotopyFiber (n := 3) (by decide)
    (isNConnected_emSpace 3 (by decide))
    (isNConnected_emSpace 4 (by decide))
    (psiK0Map S σ ι ψ) (emBasepoint 3)

lemma sq1_psiE2PrimeU3_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    S.sq 1 3 (psiE2PrimeU3 S σ ι ψ) = 0 := by
  let k := psiK0Map S σ ι ψ
  let k₀ := k (emBasepoint 3)
  let p := homotopyFiberProj k k₀
  have hk0 : cohomologyMap k 4 (ι.ι 4) = S.sq 1 3 (ι.ι 3) :=
    (ψ.univ 3 (by decide)).hkMap 0
  have h1 : S.sq 1 3 (psiE2PrimeU3 S σ ι ψ) = cohomologyMap (k.comp p) 4 (ι.ι 4) := by
    change S.sq 1 3 (cohomologyMap p 3 (ι.ι 3)) = _
    rw [hS.natural 1 p 3 (ι.ι 3), ← hk0, cohomologyMap_comp, LinearMap.comp_apply]
  rw [h1]
  let H : ContinuousMap.Homotopy (k.comp p) (ContinuousMap.const (psiE2Prime S σ ι ψ) k₀) :=
    { toContinuousMap :=
        ⟨fun tp => tp.2.1.2 (unitInterval.symm tp.1),
          ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
              (unitInterval.continuous_symm.comp continuous_fst))⟩
      map_zero_left := fun q => by
        change q.1.2 (unitInterval.symm 0) = k q.1.1
        rw [unitInterval.symm_zero]; exact q.2.2
      map_one_left := fun q => by
        change q.1.2 (unitInterval.symm 1) = k₀
        rw [unitInterval.symm_one]; exact q.2.1 }
  rw [homotopy_invariance H 4]
  exact cohomologyMap_const_eq_zero_of_pos k₀ (by decide) (ι.ι 4)

lemma exists_e2Prime_fund_sphere
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    ∃ g₀ : C(Sphere 3, psiE2Prime S σ ι ψ),
      g₀ (northPole 3) = psiE2PrimeBase S σ ι ψ ∧
      cohomologyMap g₀ 3 (psiE2PrimeU3 S σ ι ψ) ≠ 0 := by
  let k := psiK0Map S σ ι ψ
  let k₀ := k (emBasepoint 3)
  let p := homotopyFiberProj k k₀
  let f₃ : C(Sphere 3, emSpace 3) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap 3 (by decide)
  obtain ⟨H⟩ := (isNConnected_emSpace 4 (by decide)).2 3 (by decide) (by decide)
    (ContinuousMap.const (Sphere 3) k₀) (k.comp f₃)
  let g_raw : C(Sphere 3, psiE2Prime S σ ι ψ) :=
    ⟨fun s =>
      ⟨(f₃ s, ⟨fun t => H (t, s), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩),
        H.map_zero_left s, H.map_one_left s⟩,
      Continuous.subtype_mk
        (f₃.continuous.prod_mk
          (ContinuousMap.continuous_of_continuous_uncurry _
            ((H.continuous.comp continuous_swap).congr fun _ => rfl))) _⟩
  have hpg : p.comp g_raw = f₃ := ContinuousMap.ext fun _ => rfl
  haveI : PathConnectedSpace (psiE2Prime S σ ι ψ) := (isNConnected_psiE2Prime S σ ι ψ).1
  obtain ⟨g₀, hg₀_np, hg₀_htpy⟩ := adjustBasepoint_sphere3 (psiE2PrimeBase S σ ι ψ) g_raw
  refine ⟨g₀, hg₀_np, ?_⟩
  obtain ⟨K⟩ := hg₀_htpy
  rw [homotopy_invariance K 3]
  change cohomologyMap g_raw 3 (cohomologyMap p 3 (ι.ι 3)) ≠ 0
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hpg]
  exact cohomologyMap_emFundSphereMap_ne_zero 3 (by decide) (ι.ι 3) (ι.hι 3)

private lemma homotopy_comp_left {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₁ f₂ : C(X, Y)} (g : C(Y, Z))
    (h : ContinuousMap.Homotopic f₁ f₂) :
    ContinuousMap.Homotopic (g.comp f₁) (g.comp f₂) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toContinuousMap := g.comp H.toContinuousMap
    map_zero_left := fun x => congrArg g (H.map_zero_left x)
    map_one_left := fun x => congrArg g (H.map_one_left x) }⟩

private lemma homotopy_comp_right {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g₁ g₂ : C(Y, Z)} (f : C(X, Y))
    (h : ContinuousMap.Homotopic g₁ g₂) :
    ContinuousMap.Homotopic (g₁.comp f) (g₂.comp f) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toContinuousMap := H.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap f)
    map_zero_left := fun x => H.map_zero_left (f x)
    map_one_left := fun x => H.map_one_left (f x) }⟩

lemma e2Prime_pi3_ker_dichotomy
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (g₀ : C(Sphere 3, psiE2Prime S σ ι ψ))
    (hg₀_np : g₀ (northPole 3) = psiE2PrimeBase S σ ι ψ)
    (hg₀_ne : cohomologyMap g₀ 3 (psiE2PrimeU3 S σ ι ψ) ≠ 0)
    (h : C(Sphere 3, psiE2Prime S σ ι ψ))
    (hh_np : h (northPole 3) = psiE2PrimeBase S σ ι ψ)
    (hh_ker : cohomologyMap h 3 (psiE2PrimeU3 S σ ι ψ) = 0) :
    ContinuousMap.Homotopic h (ContinuousMap.const (Sphere 3) (psiE2PrimeBase S σ ι ψ)) ∨
    ContinuousMap.Homotopic
      (sphereSum (psiE2PrimeBase S σ ι ψ) h (g₀.comp deg2Sphere3) hh_np
        (by change g₀ (deg2Sphere3 (northPole 3)) = _; rw [deg2Sphere3_northPole, hg₀_np]))
      (ContinuousMap.const (Sphere 3) (psiE2PrimeBase S σ ι ψ)) := by
  let k := psiK0Map S σ ι ψ
  let x₀ := emBasepoint 3
  let k₀ := k x₀
  let b₀ := psiE2PrimeBase S σ ι ψ
  let p := homotopyFiberProj k k₀
  let u₃ := psiE2PrimeU3 S σ ι ψ
  -- Lift `h` and `g₀ ∘ deg2Sphere3` to `LoopSpace (emSpace 4) k₀`
  have hph_null : ContinuousMap.Homotopic (p.comp h) (ContinuousMap.const (Sphere 3) x₀) := by
    apply emSpacePiNIso 3 (by decide) (ι.ι 3) (ι.hι 3)
    rw [cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_const_eq_zero_of_pos x₀ (by decide) (ι.ι 3)]
    exact hh_ker
  obtain ⟨l_h, hl_h⟩ := homotopyFiber_lift_nullhomotopic k x₀ h hph_null
  have hpg2_null : ContinuousMap.Homotopic (p.comp (g₀.comp deg2Sphere3))
      (ContinuousMap.const (Sphere 3) x₀) := by
    apply emSpacePiNIso 3 (by decide) (ι.ι 3) (ι.hι 3)
    rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_deg2Sphere3_eq_zero S σ hσ, LinearMap.zero_apply,
      cohomologyMap_const_eq_zero_of_pos x₀ (by decide) (ι.ι 3)]
  obtain ⟨l_g2, hl_g2⟩ := homotopyFiber_lift_nullhomotopic k x₀ (g₀.comp deg2Sphere3) hpg2_null
  -- Adjoint `adj : C(S³, ΩK(ℤ₂,4)) → C(S⁴, K(ℤ₂,4))`
  let adj : C(Sphere 3, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) k₀) →
      C(Sphere 4, emSpace 4) := fun l =>
    (evalLoop (emSpace 4) k₀).comp ((suspMap l).comp ((suspSphereHomeo 3).symm : C(Sphere 4, Suspension (Sphere 3))))
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) k₀) :=
    (isNConnected_loopSpace (n := 3) (by decide) (isNConnected_emSpace 4 (by decide)) k₀).1
  have hadj_inj : ∀ l₁ l₂ : C(Sphere 3, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) k₀),
      cohomologyMap (adj l₁) 4 (ι.ι 4) = cohomologyMap (adj l₂) 4 (ι.ι 4) →
      ContinuousMap.Homotopic l₁ l₂ := by
    intro l₁ l₂ heq
    have hhtpy : ContinuousMap.Homotopic (adj l₁) (adj l₂) :=
      emSpacePiNIso 4 (by decide) (ι.ι 4) (ι.hι 4) (adj l₁) (adj l₂) heq
    have hpre := homotopy_comp_right (suspSphereHomeo 3 : C(Suspension (Sphere 3), Sphere 4)) hhtpy
    have hsimp : ∀ l : C(Sphere 3, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) k₀),
        (adj l).comp (suspSphereHomeo 3 : C(Suspension (Sphere 3), Sphere 4)) =
          (evalLoop (emSpace 4) k₀).comp (suspMap l) := fun l => by
      apply ContinuousMap.ext; intro z
      change evalLoop (emSpace 4) k₀ (suspMap l ((suspSphereHomeo 3).symm (suspSphereHomeo 3 z))) = _
      rw [Homeomorph.symm_apply_apply]; rfl
    rw [hsimp l₁, hsimp l₂] at hpre
    exact loop_homotopic_of_adj_homotopic k₀ l₁ l₂ hpre
  let l₀ : C(Sphere 3, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) k₀) :=
    ContinuousMap.const (Sphere 3) ⟨ContinuousMap.const unitInterval k₀, rfl, rfl⟩
  have hadj_l₀ : adj l₀ = ContinuousMap.const (Sphere 4) k₀ := by
    apply ContinuousMap.ext; intro w
    change evalLoop (emSpace 4) k₀ (suspMap l₀ ((suspSphereHomeo 3).symm w)) = k₀
    refine Quot.inductionOn ((suspSphereHomeo 3).symm w) fun ⟨s, t⟩ => ?_
    dsimp only [evalLoop, suspMap, l₀, ContinuousMap.coe_mk, ContinuousMap.const_apply]
  have hincl_l₀ : (homotopyFiberIncl k x₀).comp l₀ = ContinuousMap.const (Sphere 3) b₀ := by
    apply ContinuousMap.ext; intro s
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply ContinuousMap.ext; intro t; rfl
  have hlg2_ne : cohomologyMap (adj l_g2) 4 (ι.ι 4) ≠ 0 := by
    intro h0
    have hl_null : ContinuousMap.Homotopic l_g2 l₀ := by
      apply hadj_inj
      rw [h0, hadj_l₀, cohomologyMap_const_eq_zero_of_pos k₀ (by decide) (ι.ι 4)]
    have hg2_null : ContinuousMap.Homotopic (g₀.comp deg2Sphere3)
        (ContinuousMap.const (Sphere 3) b₀) := by
      have h1 := homotopy_comp_left (homotopyFiberIncl k x₀) hl_null
      rw [hincl_l₀] at h1
      exact hl_g2.trans h1
    exact deg2Sphere3_no_extension S σ hS hσ b₀ u₃
      (sq1_psiE2PrimeU3_eq_zero S σ hS ι ψ) g₀ hg₀_ne hg2_null
  -- `H⁴(S⁴; ℤ₂)` has dimension 1 over `ZMod 2`, so `adj l_h^*(ι_4)` is either `0` or `adj l_g2^*(ι_4)`
  have hS4_fr : Module.finrank (ZMod 2) (SingCohomology (Sphere 4) 4) = 1 :=
    (sphere_cohomology 4 (by decide) 4).1 (Or.inr rfl)
  haveI : Module.Finite (ZMod 2) (SingCohomology (Sphere 4) 4) :=
    Module.finite_of_finrank_pos (by omega)
  have hli : LinearIndependent (ZMod 2) (fun _ : Unit => cohomologyMap (adj l_g2) 4 (ι.ι 4)) :=
    linearIndependent_unique _ hlg2_ne
  have htop : Submodule.span (ZMod 2)
      (Set.range (fun _ : Unit => cohomologyMap (adj l_g2) 4 (ι.ι 4))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_unit, hS4_fr]
  have hmem : cohomologyMap (adj l_h) 4 (ι.ι 4) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun _ : Unit => cohomologyMap (adj l_g2) 4 (ι.ι 4))) := by
    rw [htop]; trivial
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  fin_cases c
  · -- Case 0: `adj l_h^*(ι_4) = 0`, so `h` is nullhomotopic
    left
    have h0 : cohomologyMap (adj l_h) 4 (ι.ι 4) = 0 := by
      simpa using hc.symm
    have hl_null : ContinuousMap.Homotopic l_h l₀ := by
      apply hadj_inj
      rw [h0, hadj_l₀, cohomologyMap_const_eq_zero_of_pos k₀ (by decide) (ι.ι 4)]
    have h1 := homotopy_comp_left (homotopyFiberIncl k x₀) hl_null
    rw [hincl_l₀] at h1
    exact hl_h.trans h1
  · -- Case 1: `adj l_h^*(ι_4) = adj l_g2^*(ι_4)`, so `h ≃ g₀ ∘ deg2Sphere3`, hence `sphereSum` is nullhomotopic
    right
    have heq : cohomologyMap (adj l_h) 4 (ι.ι 4) = cohomologyMap (adj l_g2) 4 (ι.ι 4) := by
      simpa using hc.symm
    have hl_eq : ContinuousMap.Homotopic l_h l_g2 := hadj_inj l_h l_g2 heq
    have hfree : ContinuousMap.Homotopic h (g₀.comp deg2Sphere3) :=
      (hl_h.trans (homotopy_comp_left (homotopyFiberIncl k x₀) hl_eq)).trans hl_g2.symm
    haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (psiE2Prime S σ ι ψ) b₀) :=
      (isNConnected_loopSpace (n := 2) (by decide) (isNConnected_psiE2Prime S σ ι ψ) b₀).1
    exact sphereSum_homotopic_const_of_free_homotopy b₀ h (g₀.comp deg2Sphere3) hh_np
      (by change g₀ (deg2Sphere3 (northPole 3)) = b₀; rw [deg2Sphere3_northPole, hg₀_np]) hfree

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.E2PrimePi3

import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.AdjLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

/-!
# Cohomology Equivalences `emSpace 2 → ΩK(ℤ₂, 3)` and `emSpace 2 → Ω²K(ℤ₂, 4)`

Proves that `etaEMBase 2 : emSpace 2 → ΩK(ℤ₂, 3)` and
`etaEMLoop2 b₀ : emSpace 2 → Ω²(emSpace 4, b₀)` induce bijections on `SingCohomology` in every
degree `q ≥ 1` and pull back `psiLoopEM3Class2` and `psiLoopF2PrimeClass2` to `ι.ι 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv

noncomputable section

private def emSpaceFamilyVal : EMSpaceFamily :=
  let h_iso := geomRealCohomIso
  let h_coho := emSimpCohoAndNorm
  let h_htpy := emSpaceHomotopy
  let h_susp := emSpaceSuspMap
  let ι_fn : ∀ n, SingCohomology (emSpace n) n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).symm (emFundSimpClass n)
  have h_ι : ∀ n, geomRealUnitCohom (emSimpSet n) n (ι_fn n) = emFundSimpClass n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).apply_symm_apply (emFundSimpClass n)
  { K := emSpace
    top := fun n => instTopologicalSpaceGeomReal (emSimpSet n)
    ι := ι_fn
    ι_ne_zero := fun n hn h0 => (h_coho.1 n hn).1 (by rw [← h_ι n, h0, map_zero])
    h_n_span := fun n hn x => by
      rcases (h_coho.1 n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
      · exact Or.inl ((h_iso (emSimpSet n) n).1 (by rw [h0, map_zero]))
      · exact Or.inr ((h_iso (emSimpSet n) n).1 (by rw [h1, h_ι n]))
    rep := fun n hn {X} _ x => by
      obtain ⟨φ, hφ⟩ := h_coho.2 n hn x
      refine ⟨GeomReal (singSimpSet X), instTopologicalSpaceGeomReal (singSimpSet X),
        geomRealCounit X, geomRealMap φ, ?_, ?_⟩
      · intro q a b hab
        rw [← geomRealUnitCohom_counit X q a, ← geomRealUnitCohom_counit X q b, hab]
      · apply (h_iso (singSimpSet X) n).1
        rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, h_ι n, hφ]
    path_conn := h_htpy.1
    pi_vanish := h_htpy.2.1
    pi_n_iso := fun n hn => h_htpy.2.2 n hn (ι_fn n) (h_ι n)
    susp_map := fun n hn => h_susp n hn (ι_fn (n + 1)) (h_ι (n + 1)) }

private def emFundClassesVal : EMFundClasses where
  ι := emSpaceFamilyVal.ι
  hι n := (Equiv.ofBijective _ (geomRealCohomIso (emSimpSet n) n)).apply_symm_apply (emFundSimpClass n)

private lemma emAdd_cancel_right (n : ℕ) (x y : emSpace n) :
    emAdd n (emAdd n (x, y), y) = x := by
  let S := emSimpSet n
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle n d
  set z : GeomReal (simpProd S S) := geomRealProdToSimp S hfin (x, y)
  have hxy : geomRealProdFromSimp S z = (x, y) := geomRealProdFromSimp_toSimp S hfin (x, y)
  have hx : x = (geomRealProdFromSimp S z).1 := (congrArg Prod.fst hxy).symm
  have hy : y = (geomRealProdFromSimp S z).2 := (congrArg Prod.snd hxy).symm
  rw [hx, hy]
  refine Quot.inductionOn z fun ⟨⟨d, ⟨c₁, c₂⟩⟩, t⟩ => ?_
  let z₀ : GeomReal (simpProd S S) := Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (c₁, c₂)⟩, t⟩
  have h1 : emAdd n ((geomRealProdFromSimp S z₀).1, (geomRealProdFromSimp S z₀).2) =
      Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle c₁ c₂⟩, t⟩ := by
    change geomRealMap (emAddSimp n) (geomRealProdToSimp S hfin (geomRealProdFromSimp S z₀)) = _
    rw [geomRealProdToSimp_fromSimp S hfin z₀]; rfl
  rw [h1]
  let z₁ : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (addEMCocycle c₁ c₂, c₂)⟩, t⟩
  have hz₁ : geomRealProdFromSimp S z₁ =
      (Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle c₁ c₂⟩, t⟩, (geomRealProdFromSimp S z₀).2) := rfl
  change geomRealMap (emAddSimp n) (geomRealProdToSimp S hfin _) = _
  rw [← hz₁, geomRealProdToSimp_fromSimp S hfin z₁]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (addEMCocycle c₁ c₂) c₂⟩, t⟩ = _
  have hcc : addEMCocycle (addEMCocycle c₁ c₂) c₂ = c₁ := by
    apply Subtype.ext; funext α
    change (c₁.1 α + c₂.1 α) + c₂.1 α = c₁.1 α
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcc]; rfl

private def translateLoopHomeo (n : ℕ) (b₀ : emSpace n) :
    Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n) (emBasepoint n) ≃ₜ
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n) b₀ where
  toFun := translateLoop n b₀
  invFun γ :=
    ⟨(translateEM n b₀).comp γ.1,
     by
       have h0 : translateEM n b₀ (emBasepoint n) = b₀ :=
         (translateLoop n b₀ ⟨ContinuousMap.const unitInterval (emBasepoint n), rfl, rfl⟩).2.1
       change translateEM n b₀ (γ.1 0) = emBasepoint n
       rw [γ.2.1]; conv_lhs => arg 2; rw [← h0]
       exact emAdd_cancel_right n (emBasepoint n) b₀,
     by
       have h0 : translateEM n b₀ (emBasepoint n) = b₀ :=
         (translateLoop n b₀ ⟨ContinuousMap.const unitInterval (emBasepoint n), rfl, rfl⟩).2.1
       change translateEM n b₀ (γ.1 1) = emBasepoint n
       rw [γ.2.2]; conv_lhs => arg 2; rw [← h0]
       exact emAdd_cancel_right n (emBasepoint n) b₀⟩
  left_inv γ := by apply Subtype.ext; ext t; exact emAdd_cancel_right n (γ.1 t) b₀
  right_inv γ := by apply Subtype.ext; ext t; exact emAdd_cancel_right n (γ.1 t) b₀
  continuous_toFun := (translateLoop n b₀).continuous
  continuous_invFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp (translateEM n b₀)).comp continuous_subtype_val) _

private def pathFiberEqHomeo {B : Type} [TopologicalSpace B] {a₀ a₁ b₀ b₁ : B}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) : PathFiber B a₀ a₁ ≃ₜ PathFiber B b₀ b₁ where
  toFun γ := ⟨⟨γ.1.1, γ.1.2.trans h₀⟩, γ.2.trans h₁⟩
  invFun γ := ⟨⟨γ.1.1, γ.1.2.trans h₀.symm⟩, γ.2.trans h₁.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _

private def pathFiberToLoop (B : Type) [TopologicalSpace B] (b₀ : B) :
    PathFiber B b₀ b₀ ≃ₜ Specs.SecOpsCosetModelSplit.LoopSpace B b₀ where
  toFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  invFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

theorem etaEMBase_hasBallLift (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    HasBallLift (etaEMBase p) k := by
  let e : PathFiber (emSpace (p + 1))
      (suspEps p (suspSouth (emBasepoint p))) (suspEps p (suspNorth (emBasepoint p))) ≃ₜ
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (p + 1)) (emBasepoint (p + 1)) :=
    (pathFiberEqHomeo (suspEps_pole_zero p (emBasepoint p))
      (suspEps_pole_one p (emBasepoint p))).trans
      (pathFiberToLoop (emSpace (p + 1)) (emBasepoint (p + 1)))
  have hfac : etaEMBase p = (⟨e, e.continuous⟩ : C(_, _)).comp (adjMap (suspEps p) (emBasepoint p)) := by
    ext x; apply Subtype.ext; ext t
    simp [etaEMBase, e, pathFiberEqHomeo, pathFiberToLoop, adjMap, restrictPair, coneBaseHomeo, coneToPath]
  rw [hfac]
  exact hasBallLift_postcomp_homeo _ e k
    (adjMap_ball_lift emSpaceFamilyVal p hp (emBasepoint p) (suspEps p)
      (suspEps_pullback_eq_suspCohomMap emFundClassesVal p hp) k)

theorem etaEMLoop_hasBallLift (p : ℕ) (hp : 1 ≤ p) (b₀ : emSpace (p + 1)) (k : ℕ) :
    HasBallLift (etaEMLoop p b₀) k :=
  hasBallLift_postcomp_homeo (etaEMBase p) (translateLoopHomeo (p + 1) b₀) k
    (etaEMBase_hasBallLift p hp k)

theorem etaEMBase_cohomology_bijective (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (cohomologyMap (etaEMBase p) q) := by
  haveI : PathConnectedSpace (emSpace (p + 1)) := emSpaceFamilyVal.path_conn (p + 1) (by omega)
  haveI : PathConnectedSpace (PathFiber (emSpace (p + 1)) (emBasepoint (p + 1)) (emBasepoint (p + 1))) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨(pathFiberToLoop (emSpace (p + 1)) (emBasepoint (p + 1))).symm (loopBasepoint (emBasepoint (p + 1)))⟩
      (emSpaceFamilyVal.pi_vanish (p + 1) (by omega) 1 (by omega))
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (p + 1)) (emBasepoint (p + 1))) :=
    (pathFiberToLoop (emSpace (p + 1)) (emBasepoint (p + 1))).surjective.pathConnectedSpace
      (pathFiberToLoop (emSpace (p + 1)) (emBasepoint (p + 1))).continuous
  exact cohomologyMap_bijective_of_mappingCyl_pairCompress (etaEMBase p)
    (pairCompress_of_hasBallLift (emBasepoint p) (etaEMBase p) (etaEMBase_hasBallLift p hp) (q + 1))
    q hq le_rfl

/-- Composite weak equivalence `emSpace 2 → Ω(emSpace 3) → Ω(Ω(emSpace 4, b₀), loopBasepoint b₀)`. -/
def etaEMLoop2 (b₀ : emSpace 4) :
    C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (loopBasepoint b₀)) :=
  (⟨fun γ => ⟨γ.1,
      γ.2.1.trans (etaEMLoop_basepoint 3 (by decide) b₀),
      γ.2.2.trans (etaEMLoop_basepoint 3 (by decide) b₀)⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩ :
      C(Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (etaEMLoop 3 b₀ (emBasepoint 3)),
        Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (loopBasepoint b₀))).comp
    ((loopMap (etaEMLoop 3 b₀) (emBasepoint 3)).comp (etaEMBase 2))

theorem etaEMLoop2_cohomology_bijective (b₀ : emSpace 4) (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (cohomologyMap (etaEMLoop2 b₀) q) := by
  haveI : PathConnectedSpace (emSpace 4) := emSpaceFamilyVal.path_conn 4 (by decide)
  haveI : PathConnectedSpace (PathFiber (emSpace 4) (emBasepoint 4) (emBasepoint 4)) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨(pathFiberToLoop (emSpace 4) (emBasepoint 4)).symm (loopBasepoint (emBasepoint 4))⟩
      (emSpaceFamilyVal.pi_vanish 4 (by decide) 1 (by decide))
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) (emBasepoint 4)) :=
    (pathFiberToLoop (emSpace 4) (emBasepoint 4)).surjective.pathConnectedSpace
      (pathFiberToLoop (emSpace 4) (emBasepoint 4)).continuous
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    (translateLoopHomeo 4 b₀).surjective.pathConnectedSpace (translateLoopHomeo 4 b₀).continuous
  have hpi1 : ∀ f : C(Sphere 1, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀),
      ContinuousMap.Homotopic f (ContinuousMap.const (Sphere 1) (loopBasepoint b₀)) := fun f => by
    obtain ⟨D, hD⟩ := loopSpace_sphere_ball_extend b₀ 1
      (fun g => sphere_extend_ball_of_nullhomotopic g
        ⟨b₀, emSpaceHomotopy.2.1 4 (by decide) 2 (by decide) g (ContinuousMap.const (Sphere 2) b₀)⟩) f
    obtain ⟨c, hc⟩ := sphere_nullhomotopic_of_ball_extend D f (fun x => hD x)
    obtain ⟨γ⟩ := PathConnectedSpace.joined c (loopBasepoint b₀)
    exact hc.trans ⟨{
      toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }⟩
  haveI : PathConnectedSpace (PathFiber (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (etaEMLoop 3 b₀ (emBasepoint 3))
      (etaEMLoop 3 b₀ (emBasepoint 3))) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨(pathFiberToLoop _ _).symm (loopBasepoint _)⟩
      (fun f g => (hpi1 f).trans (hpi1 g).symm)
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (etaEMLoop 3 b₀ (emBasepoint 3))) :=
    (pathFiberToLoop _ _).surjective.pathConnectedSpace (pathFiberToLoop _ _).continuous
  have hbij1 : Function.Bijective (cohomologyMap (etaEMBase 2) q) :=
    etaEMBase_cohomology_bijective 2 (by decide) q hq
  have hbij2 : Function.Bijective (cohomologyMap (loopMap (etaEMLoop 3 b₀) (emBasepoint 3)) q) :=
    cohomologyMap_bijective_of_mappingCyl_pairCompress (loopMap (etaEMLoop 3 b₀) (emBasepoint 3))
      (pairCompress_of_hasBallLift (loopBasepoint (emBasepoint 3))
        (loopMap (etaEMLoop 3 b₀) (emBasepoint 3))
        (fun k => loopMap_hasBallLift (etaEMLoop 3 b₀) (emBasepoint 3) k
          (etaEMLoop_hasBallLift 3 (by decide) b₀ (k + 1))) (q + 1))
      q hq le_rfl
  let eBase : Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (etaEMLoop 3 b₀ (emBasepoint 3)) ≃ₜ
      Specs.SecOpsCosetModelSplit.LoopSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) (loopBasepoint b₀) :=
    { toFun := fun γ => ⟨γ.1, γ.2.1.trans (etaEMLoop_basepoint 3 (by decide) b₀),
        γ.2.2.trans (etaEMLoop_basepoint 3 (by decide) b₀)⟩
      invFun := fun γ => ⟨γ.1, γ.2.1.trans (etaEMLoop_basepoint 3 (by decide) b₀).symm,
        γ.2.2.trans (etaEMLoop_basepoint 3 (by decide) b₀).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  have hbij3 : Function.Bijective (cohomologyMap (⟨eBase, eBase.continuous⟩ : C(_, _)) q) :=
    bijective_cohomologyMap_of_homotopyEquiv
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eBase.toHomotopyEquiv q
  change Function.Bijective (cohomologyMap (((⟨eBase, eBase.continuous⟩ : C(_, _)).comp
    ((loopMap (etaEMLoop 3 b₀) (emBasepoint 3)).comp (etaEMBase 2)))) q)
  rw [cohomologyMap_comp, cohomologyMap_comp]
  exact hbij1.comp (hbij2.comp hbij3)

theorem cohomologyMap_etaEMBase_psiLoopEM3Class2 (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) :
    cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι) = ι.ι 2 := by
  rcases emSpace_cohomology_eq_zero_or_fund ι 2 (by decide)
      (cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι)) with h0 | h1
  · exfalso
    have h2 : σ.susp 2 (by decide) (cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι)) = 0 := by
      rw [h0, map_zero]
    rw [hσ.natural (etaEMBase 2) 2 (by decide)] at h2
    unfold psiLoopEM3Class2 at h2
    rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp,
      evalLoop_comp_suspMap_etaEMBase 2, suspEps_pullback_eq_suspCohomMap ι 2 (by decide)] at h2
    have hι0 : ι.ι 2 = 0 :=
      (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective 2 (by decide)).1
        (by rw [h2, map_zero])
    exact (emSimpCohoAndNorm.1 2 (by decide)).1 (by rw [← ι.hι 2, hι0, map_zero])
  · exact h1

theorem cohomologyMap_etaEMLoop2_psiLoopF2PrimeClass2 (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (ψ : UniversalPsiOp S σ ι) :
    cohomologyMap (etaEMLoop2 (psiK0Map S σ ι ψ (emBasepoint 3))) 2
      (psiLoopF2PrimeClass2 S σ ι ψ) = ι.ι 2 := by
  let b₀ := psiK0Map S σ ι ψ (emBasepoint 3)
  let f₃ : SingCohomology (psiF2Prime S σ ι ψ) 3 :=
    (σ.susp 3 (by decide)).symm (cohomologyMap (evalLoop (emSpace 4) b₀) 4 (ι.ι 4))
  have hf₃ : cohomologyMap (etaEMLoop 3 b₀) 3 f₃ = ι.ι 3 := by
    rcases emSpace_cohomology_eq_zero_or_fund ι 3 (by decide)
        (cohomologyMap (etaEMLoop 3 b₀) 3 f₃) with h0 | h1
    · exfalso
      have h2 : σ.susp 3 (by decide) (cohomologyMap (etaEMLoop 3 b₀) 3 f₃) = 0 := by
        rw [h0, map_zero]
      rw [hσ.natural (etaEMLoop 3 b₀) 3 (by decide)] at h2
      dsimp only [f₃] at h2
      rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp] at h2
      have hcomp : (evalLoop (emSpace 4) b₀).comp (suspMap (etaEMLoop 3 b₀)) =
          (translateEM 4 b₀).comp (suspEps 3) := by
        ext z; refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
        simp [evalLoop, suspMap, etaEMLoop, translateLoop, etaEMBase]
      rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply,
        cohomologyMap_translateEM ι 4 (by decide) b₀,
        suspEps_pullback_eq_suspCohomMap ι 3 (by decide)] at h2
      have hι0 : ι.ι 3 = 0 :=
        (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective 3 (by decide)).1
          (by rw [h2, map_zero])
      exact (emSimpCohoAndNorm.1 3 (by decide)).1 (by rw [← ι.hι 3, hι0, map_zero])
    · exact h1
  rcases emSpace_cohomology_eq_zero_or_fund ι 2 (by decide)
      (cohomologyMap (etaEMLoop2 b₀) 2 (psiLoopF2PrimeClass2 S σ ι ψ)) with h0 | h1
  · exfalso
    have h2 : σ.susp 2 (by decide) (cohomologyMap (etaEMLoop2 b₀) 2 (psiLoopF2PrimeClass2 S σ ι ψ)) = 0 := by
      rw [h0, map_zero]
    rw [hσ.natural (etaEMLoop2 b₀) 2 (by decide)] at h2
    unfold psiLoopF2PrimeClass2 at h2
    erw [LinearEquiv.apply_symm_apply] at h2
    have hcomp : (evalLoop (psiF2Prime S σ ι ψ) (psiF2PrimeBase S σ ι ψ)).comp
        (suspMap (etaEMLoop2 b₀)) = (etaEMLoop 3 b₀).comp (suspEps 2) := by
      ext z; refine Quot.inductionOn z fun ⟨x, t⟩ => by
        simp only [evalLoop, suspMap, etaEMLoop2, loopMap, etaEMBase,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.curry_apply]; rfl
    have h2' : cohomologyMap ((evalLoop (psiF2Prime S σ ι ψ) (psiF2PrimeBase S σ ι ψ)).comp
        (suspMap (etaEMLoop2 b₀))) 3 f₃ = 0 := by rw [cohomologyMap_comp]; exact h2
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hf₃,
      suspEps_pullback_eq_suspCohomMap ι 2 (by decide)] at h2'
    have hι0 : ι.ι 2 = 0 :=
      (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective 2 (by decide)).1
        (by rw [h2', map_zero])
    exact (emSimpCohoAndNorm.1 2 (by decide)).1 (by rw [← ι.hι 2, hι0, map_zero])
  · exact h1

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv

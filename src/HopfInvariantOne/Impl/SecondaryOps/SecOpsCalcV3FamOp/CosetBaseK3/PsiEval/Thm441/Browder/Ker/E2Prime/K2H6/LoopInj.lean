import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.AdjLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexRetract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.MappingCyl
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.ConeTrans
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Degree-6 Cohomology Injection `H^6(ΩK(ℤ₂, 3); ℤ₂) ↪ H^6(K(ℤ₂, 2); ℤ₂)`

Specializes the adjoint-map `PairCompress` argument of `Fin/Loop/Basic.lean` to the
single-factor case `emSpace 2 → Ω(emSpace 3, emBasepoint 3)` in degree `6`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.LoopInj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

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

private def pathFiberEqHomeo {B : Type} [TopologicalSpace B] {a₀ a₁ b₀ b₁ : B}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) : PathFiber B a₀ a₁ ≃ₜ PathFiber B b₀ b₁ := by
  subst h₀; subst h₁; exact Homeomorph.refl _

private theorem adjMap_em2_cohomology_injective :
    let Y := PathFiber (emSpace 3)
      (suspEps 2 (suspSouth (emBasepoint 2)))
      (suspEps 2 (suspNorth (emBasepoint 2)))
    let F : C(emSpace 2, Y) := adjMap (suspEps 2) (emBasepoint 2)
    Function.Injective (cohomologyMap F 6) := by
  intro Y F
  haveI : PathConnectedSpace (emSpace 2) := emSpaceFamilyVal.path_conn 2 (by omega)
  haveI : PathConnectedSpace (emSpace 3) := emSpaceFamilyVal.path_conn 3 (by omega)
  haveI : PathConnectedSpace Y :=
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨adjMap (suspEps 2) (emBasepoint 2) (emBasepoint 2)⟩
      (emSpaceFamilyVal.pi_vanish 3 (by omega) 1 (by omega))
  let x₀ : emSpace 2 := emBasepoint 2
  have hcomp : PairCompress (MappingCyl F) (Set.range (cylInX F)) 6 :=
    { compress_zero := fun z => by
        obtain ⟨H⟩ := cylInY_comp_cylRetract_homotopic F
        obtain ⟨γ⟩ := PathConnectedSpace.joined (cylRetract F z) (F x₀)
        let α : unitInterval → MappingCyl F := fun t =>
          if (t : ℝ) ≤ 1 / 3 then H (clamp01 (1 - 3 * (t : ℝ)), z)
          else if (t : ℝ) ≤ 2 / 3 then cylInY F (γ (clamp01 (3 * (t : ℝ) - 1)))
          else Quot.mk (CylRel F) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))
        have hα_cont : Continuous α := by
          have hc23 : Continuous (fun t : unitInterval =>
              if (t : ℝ) ≤ 2 / 3 then cylInY F (γ (clamp01 (3 * (t : ℝ) - 1)))
              else Quot.mk (CylRel F) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))) := by
            refine Continuous.if_le
              ((cylInY F).continuous.comp (γ.continuous.comp (continuous_clamp01.comp
                ((continuous_const.mul continuous_subtype_val).sub continuous_const))))
              (continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prod_mk
                (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))))))
              continuous_subtype_val continuous_const fun t ht => ?_
            rw [show 3 * (t : ℝ) - 1 = 1 by linarith, clamp01_one le_rfl, γ.target,
              show 3 - 3 * (t : ℝ) = 1 by linarith, clamp01_one le_rfl]
            exact (Quot.sound (CylRel.glue x₀)).symm
          refine Continuous.if_le
            (H.continuous.comp ((continuous_clamp01.comp
              (continuous_const.sub (continuous_const.mul continuous_subtype_val))).prod_mk continuous_const))
            hc23 continuous_subtype_val continuous_const fun t ht => ?_
          rw [if_pos (by linarith), show 1 - 3 * (t : ℝ) = 0 by linarith, clamp01_zero le_rfl, H.apply_zero,
            show 3 * (t : ℝ) - 1 = 0 by linarith, clamp01_zero le_rfl, γ.source]; rfl
        refine ⟨⟨α, hα_cont⟩, ?_, ⟨x₀, ?_⟩⟩
        · change α 0 = z; dsimp only [α]
          rw [if_pos (by norm_num), Set.Icc.coe_zero, show 1 - 3 * (0 : ℝ) = 1 by norm_num,
            clamp01_one le_rfl, H.apply_one]; rfl
        · change cylInX F x₀ = α 1; dsimp only [α]
          rw [if_neg (by norm_num), if_neg (by norm_num), Set.Icc.coe_one,
            show 3 - 3 * (1 : ℝ) = 0 by norm_num, clamp01_zero le_rfl]; rfl
      compress_succ := fun k _ σ hbd => by
        let e := simplexBallHomeo k
        let σB : C(ClosedBall (k + 1), MappingCyl F) := σ.comp ⟨e.symm, e.symm.continuous⟩
        have hbdB : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w ∈ Set.range (cylInX F) := fun w hw => by
          have hiff := simplexBallHomeo_boundary_iff (e.symm w)
          rw [e.apply_symm_apply w] at hiff
          obtain ⟨i, hi⟩ := hiff.mp hw
          exact hbd (e.symm w) ⟨i, by exact_mod_cast hi⟩
        let gS : C(Sphere k, emSpace 2) :=
          ⟨fun x => (cylInX_homeo F).symm ⟨σB ⟨x.1, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
            hbdB _ (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
            (cylInX_homeo F).symm.continuous.comp (Continuous.subtype_mk
              (σB.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun x => by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)))) _)⟩
        have hgS_eq : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
            σB w = cylInX F (gS ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) := fun w hw => by
          have h1 := (cylInX_homeo F).apply_symm_apply ⟨σB w, hbdB w hw⟩
          exact (congrArg Subtype.val h1).symm
        let D₁ : C(ClosedBall (k + 1), Y) := (cylRetract F).comp σB
        obtain ⟨β, K, hβS, hK0, hK1, hKbd⟩ :=
          adjMap_ball_lift emSpaceFamilyVal 2 (by omega) (emBasepoint 2) (suspEps 2)
            (suspEps_pullback_eq_suspCohomMap emFundClassesVal 2 (by omega)) k D₁ gS (fun w hw => by
              change cylRetract F (σB w) = _
              rw [hgS_eq w hw]; rfl)
        have hβ : ∀ w, ‖w.1‖ = 1 → σB w = cylInX F (β w) := fun w hw => by
          rw [hgS_eq w hw]; congr 1; exact (hβS w hw).symm
        obtain ⟨G, hG0, hG1, hGbd⟩ := mappingCyl_rel_boundary_compress F σB β hβ K hK0 hK1 hKbd
        refine ⟨G.comp ⟨fun p => (p.1, e p.2), continuous_fst.prod_mk (e.continuous.comp continuous_snd)⟩,
          fun u => by change G (0, e u) = σ u; rw [hG0 (e u)]; exact congrArg σ (e.symm_apply_apply u),
          fun u => hG1 (e u),
          fun t u hu => by
            have hw : ‖(e u).1‖ = 1 := by
              rw [simplexBallHomeo_boundary_iff]; obtain ⟨i, hi⟩ := hu; exact ⟨i, by exact_mod_cast hi⟩
            change G (t, e u) = σ u
            rw [hGbd t (e u) hw]; exact congrArg σ (e.symm_apply_apply u)⟩ }
  exact cohomologyMap_injective_of_mappingCyl_pairCompress F hcomp 6 (by omega) (le_refl 6)

/-- There exists an injective `ZMod 2`-linear map
`H^6(ΩK(ℤ₂, 3); ℤ₂) → H^6(K(ℤ₂, 2); ℤ₂)`. -/
theorem exists_loopEM3_to_emSpace2_inj :
    ∃ g : SingCohomology psiLoopEM3 6 →ₗ[ZMod 2] SingCohomology (emSpace 2) 6,
      Function.Injective g := by
  let Y := PathFiber (emSpace 3)
    (suspEps 2 (suspSouth (emBasepoint 2)))
    (suspEps 2 (suspNorth (emBasepoint 2)))
  let e : psiLoopEM3 ≃ₜ Y :=
    (pathFiberToLoop (emSpace 3) (emBasepoint 3)).symm.trans
      (pathFiberEqHomeo (suspEps_pole_zero 2 (emBasepoint 2)).symm
        (suspEps_pole_one 2 (emBasepoint 2)).symm)
  have hbij := SerreCWCellExcision.bijective_cohomologyMap_of_homotopyEquiv e.toHomotopyEquiv 6
  let eCohom : SingCohomology psiLoopEM3 6 ≃ₗ[ZMod 2] SingCohomology Y 6 :=
    (LinearEquiv.ofBijective _ hbij).symm
  let F : C(emSpace 2, Y) := adjMap (suspEps 2) (emBasepoint 2)
  exact ⟨(cohomologyMap F 6).comp eCohom.toLinearMap,
    adjMap_em2_cohomology_injective.comp eCohom.injective⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.LoopInj

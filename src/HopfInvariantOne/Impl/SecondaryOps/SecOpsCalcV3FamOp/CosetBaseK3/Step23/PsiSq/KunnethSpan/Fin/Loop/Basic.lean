import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.SimpProdFin
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.AdjLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexRetract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.MappingCyl
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.ConeTrans
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-! Finite mod-2 cohomology of loop spaces of finite products of EM spaces (`loopEMProdFiniteCohom`). -/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

noncomputable section

/-- Explicit `EMSpaceFamily` whose spaces are definitionally `emSpace n`. -/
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

/-- Right cancellation `emAdd n (emAdd n (x, y), y) = x` in mod-2 H-space addition. -/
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
    rw [geomRealProdToSimp_fromSimp S hfin z₀]
    rfl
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
  rw [hcc]
  rfl

private lemma translateEM_invol (n : ℕ) (b₀ x : emSpace n) :
    translateEM n b₀ (translateEM n b₀ x) = x :=
  emAdd_cancel_right n x b₀

private lemma translateEM_basepoint_self (n : ℕ) (b₀ : emSpace n) :
    translateEM n b₀ b₀ = emBasepoint n := by
  have h0 : translateEM n b₀ (emBasepoint n) = b₀ :=
    (translateLoop n b₀ ⟨ContinuousMap.const unitInterval (emBasepoint n), rfl, rfl⟩).2.1
  exact (congrArg (translateEM n b₀) h0.symm).trans (translateEM_invol n b₀ (emBasepoint n))

/-- Translation homeomorphism `Ω(emSpace n, emBasepoint n) ≃ₜ Ω(emSpace n, b₀)`. -/
private def translateLoopHomeo (n : ℕ) (b₀ : emSpace n) :
    Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n) (emBasepoint n) ≃ₜ
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n) b₀ where
  toFun := translateLoop n b₀
  invFun γ :=
    ⟨(translateEM n b₀).comp γ.1,
     by change translateEM n b₀ (γ.1 0) = emBasepoint n; rw [γ.2.1, translateEM_basepoint_self],
     by change translateEM n b₀ (γ.1 1) = emBasepoint n; rw [γ.2.2, translateEM_basepoint_self]⟩
  left_inv γ := by apply Subtype.ext; ext t; exact translateEM_invol n b₀ (γ.1 t)
  right_inv γ := by apply Subtype.ext; ext t; exact translateEM_invol n b₀ (γ.1 t)
  continuous_toFun := (translateLoop n b₀).continuous
  continuous_invFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp (translateEM n b₀)).comp continuous_subtype_val) _

/-- Homeomorphism `Ω(∀ r, X r, b₀) ≃ₜ ∀ r, Ω(X r, b₀ r)`. -/
private def loopSpacePiSplitHomeo {ι : Type} (X : ι → Type) [∀ r, TopologicalSpace (X r)]
    (b₀ : ∀ r, X r) :
    Specs.SecOpsCosetModelSplit.LoopSpace (∀ r, X r) b₀ ≃ₜ
      ∀ r, Specs.SecOpsCosetModelSplit.LoopSpace (X r) (b₀ r) where
  toFun γ r :=
    ⟨(ContinuousMap.eval r).comp γ.1, congrFun γ.2.1 r, congrFun γ.2.2 r⟩
  invFun f :=
    ⟨⟨fun t r => (f r).1 t, continuous_pi fun r => (f r).1.continuous⟩,
     funext fun r => (f r).2.1, funext fun r => (f r).2.2⟩
  left_inv γ := by apply Subtype.ext; ext t r; rfl
  right_inv f := by funext r; apply Subtype.ext; ext t; rfl
  continuous_toFun := continuous_pi fun r => Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp (ContinuousMap.eval r)).comp continuous_subtype_val) _
  continuous_invFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine continuous_pi fun r => ?_
    change Continuous (fun p : (∀ r, Specs.SecOpsCosetModelSplit.LoopSpace (X r) (b₀ r)) × unitInterval => (p.1 r).1 p.2)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst)).prod_mk continuous_snd)

private def pathFiberCast {a b : ℕ} (h : a = b) :
    PathFiber (emSpace a) (emBasepoint a) (emBasepoint a) ≃ₜ
      PathFiber (emSpace b) (emBasepoint b) (emBasepoint b) := by
  subst h; exact Homeomorph.refl _

private def pathFiberEqHomeo {B : Type} [TopologicalSpace B] {a₀ a₁ b₀ b₁ : B}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) : PathFiber B a₀ a₁ ≃ₜ PathFiber B b₀ b₁ := by
  subst h₀; subst h₁; exact Homeomorph.refl _

private lemma pathConnectedSpace_pi {ι : Type*} {Z : ι → Type*} [∀ r, TopologicalSpace (Z r)]
    (h : ∀ r, PathConnectedSpace (Z r)) : PathConnectedSpace (∀ r, Z r) :=
  ⟨⟨fun r => (h r).nonempty.some⟩, fun x y => by
    have hj : ∀ r, Joined (x r) (y r) := fun r => (h r).joined (x r) (y r)
    exact ⟨⟨⟨fun t r => (hj r).somePath t, continuous_pi fun r => (hj r).somePath.continuous⟩,
      funext fun r => (hj r).somePath.source, funext fun r => (hj r).somePath.target⟩⟩⟩

/-- Product adjoint map `F : (∀ r, emSpace (g r)) → (∀ r, PathFiber (emSpace (g r + 1)) ...)`
induces an injective map on `SingCohomology` in every degree `q ≥ 1`. -/
private theorem pi_adjMap_cohomology_injective (J : ℕ) (g : Fin (J + 1) → ℕ)
    (hg : ∀ r, 1 ≤ g r) (q : ℕ) (hq : 1 ≤ q) :
    let X := ∀ r : Fin (J + 1), emSpace (g r)
    let Y := ∀ r : Fin (J + 1),
      PathFiber (emSpace (g r + 1))
        (suspEps (g r) (suspSouth (emBasepoint (g r))))
        (suspEps (g r) (suspNorth (emBasepoint (g r))))
    let F : C(X, Y) :=
      ⟨fun x r => adjMap (suspEps (g r)) (emBasepoint (g r)) (x r),
       continuous_pi fun r =>
         (adjMap (suspEps (g r)) (emBasepoint (g r))).continuous.comp (continuous_apply r)⟩
    Function.Injective (cohomologyMap F q) := by
  intro X Y F
  haveI : ∀ r : Fin (J + 1), PathConnectedSpace (emSpace (g r)) :=
    fun r => emSpaceFamilyVal.path_conn (g r) (hg r)
  haveI : ∀ r : Fin (J + 1), PathConnectedSpace (emSpace (g r + 1)) :=
    fun r => emSpaceFamilyVal.path_conn (g r + 1) (by have := hg r; omega)
  have hYpc : ∀ r : Fin (J + 1), PathConnectedSpace
      (PathFiber (emSpace (g r + 1))
        (suspEps (g r) (suspSouth (emBasepoint (g r))))
        (suspEps (g r) (suspNorth (emBasepoint (g r))))) := fun r =>
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨adjMap (suspEps (g r)) (emBasepoint (g r)) (emBasepoint (g r))⟩
      (emSpaceFamilyVal.pi_vanish (g r + 1) (by have := hg r; omega) 1 (by have := hg r; omega))
  haveI : PathConnectedSpace Y := pathConnectedSpace_pi hYpc
  let x₀ : X := fun r => emBasepoint (g r)
  have hcomp : PairCompress (MappingCyl F) (Set.range (cylInX F)) q :=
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
        let gS : C(Sphere k, X) :=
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
        have hlift : ∀ r : Fin (J + 1),
            ∃ (βr : C(ClosedBall (k + 1), emSpace (g r)))
              (Kr : C(unitInterval × ClosedBall (k + 1),
                PathFiber (emSpace (g r + 1))
                  (suspEps (g r) (suspSouth (emBasepoint (g r))))
                  (suspEps (g r) (suspNorth (emBasepoint (g r)))))),
              (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
                βr w = gS ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ r) ∧
              (∀ w, Kr (0, w) = D₁ w r) ∧
              (∀ w, Kr (1, w) = adjMap (suspEps (g r)) (emBasepoint (g r)) (βr w)) ∧
              (∀ s w, ‖w.1‖ = 1 → Kr (s, w) = adjMap (suspEps (g r)) (emBasepoint (g r)) (βr w)) :=
          fun r => adjMap_ball_lift emSpaceFamilyVal (g r) (hg r) (emBasepoint (g r)) (suspEps (g r))
            (suspEps_pullback_eq_suspCohomMap emFundClassesVal (g r) (hg r)) k
            ((ContinuousMap.eval r).comp D₁) ((ContinuousMap.eval r).comp gS) (fun w hw => by
              change (cylRetract F (σB w)) r = _
              rw [hgS_eq w hw]; rfl)
        let β : C(ClosedBall (k + 1), X) :=
          ⟨fun w r => (hlift r).choose w, continuous_pi fun r => (hlift r).choose.continuous⟩
        let K : C(unitInterval × ClosedBall (k + 1), Y) :=
          ⟨fun p r => (hlift r).choose_spec.choose p,
           continuous_pi fun r => (hlift r).choose_spec.choose.continuous⟩
        have hβ : ∀ w, ‖w.1‖ = 1 → σB w = cylInX F (β w) := fun w hw => by
          rw [hgS_eq w hw]; congr 1; funext r
          exact ((hlift r).choose_spec.choose_spec.1 w hw).symm
        have hK0 : ∀ w, K (0, w) = D₁ w := fun w => funext fun r => (hlift r).choose_spec.choose_spec.2.1 w
        have hK1 : ∀ w, K (1, w) = F (β w) := fun w => funext fun r => (hlift r).choose_spec.choose_spec.2.2.1 w
        have hKbd : ∀ s w, ‖w.1‖ = 1 → K (s, w) = F (β w) := fun s w hw =>
          funext fun r => (hlift r).choose_spec.choose_spec.2.2.2 s w hw
        obtain ⟨G, hG0, hG1, hGbd⟩ := mappingCyl_rel_boundary_compress F σB β hβ K hK0 hK1 hKbd
        refine ⟨G.comp ⟨fun p => (p.1, e p.2), continuous_fst.prod_mk (e.continuous.comp continuous_snd)⟩,
          fun u => by change G (0, e u) = σ u; rw [hG0 (e u)]; exact congrArg σ (e.symm_apply_apply u),
          fun u => hG1 (e u),
          fun t u hu => by
            have hw : ‖(e u).1‖ = 1 := by
              rw [simplexBallHomeo_boundary_iff]; obtain ⟨i, hi⟩ := hu; exact ⟨i, by exact_mod_cast hi⟩
            change G (t, e u) = σ u
            rw [hGbd t (e u) hw]; exact congrArg σ (e.symm_apply_apply u)⟩ }
  exact cohomologyMap_injective_of_mappingCyl_pairCompress F hcomp q hq (le_refl q)

/-- Main theorem: `SingCohomology (LoopSpace (∀ r, emSpace (f r)) b₀) q` is finite in every degree. -/
theorem loopEMProdFiniteCohom : LoopEMProdFiniteCohom := by
  intro J f hf b₀ q
  let g : Fin (J + 1) → ℕ := fun r => f r - 1
  have hg : ∀ r, 1 ≤ g r := fun r => by dsimp only [g]; have := hf r; omega
  have hfg : ∀ r, f r = g r + 1 := fun r => by dsimp only [g]; have := hf r; omega
  let Y := ∀ r : Fin (J + 1),
    PathFiber (emSpace (g r + 1))
      (suspEps (g r) (suspSouth (emBasepoint (g r))))
      (suspEps (g r) (suspNorth (emBasepoint (g r))))
  let eCoord : ∀ r : Fin (J + 1),
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (f r)) (b₀ r) ≃ₜ
        PathFiber (emSpace (g r + 1))
          (suspEps (g r) (suspSouth (emBasepoint (g r))))
          (suspEps (g r) (suspNorth (emBasepoint (g r)))) := fun r =>
    ((translateLoopHomeo (f r) (b₀ r)).symm.trans
      (pathFiberToLoop (emSpace (f r)) (emBasepoint (f r))).symm).trans
      ((pathFiberCast (hfg r)).trans
        (pathFiberEqHomeo (suspEps_pole_zero (g r) (emBasepoint (g r))).symm
          (suspEps_pole_one (g r) (emBasepoint (g r))).symm))
  let eTotal : Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (J + 1), emSpace (f r)) b₀ ≃ₜ Y :=
    (loopSpacePiSplitHomeo (fun r => emSpace (f r)) b₀).trans (Homeomorph.piCongrRight eCoord)
  have hbij := SerreCWCellExcision.bijective_cohomologyMap_of_homotopyEquiv eTotal.toHomotopyEquiv q
  suffices Finite (SingCohomology Y q) by
    exact Finite.of_equiv (SingCohomology Y q) (Equiv.ofBijective _ hbij)
  cases q with
  | zero =>
    haveI : ∀ r : Fin (J + 1), PathConnectedSpace (emSpace (g r + 1)) :=
      fun r => emSpaceFamilyVal.path_conn (g r + 1) (by have := hg r; omega)
    have hYpc : ∀ r : Fin (J + 1), PathConnectedSpace
        (PathFiber (emSpace (g r + 1))
          (suspEps (g r) (suspSouth (emBasepoint (g r))))
          (suspEps (g r) (suspNorth (emBasepoint (g r))))) := fun r =>
      pathConnectedSpace_pathFiber_of_pi1_trivial _ _
        ⟨adjMap (suspEps (g r)) (emBasepoint (g r)) (emBasepoint (g r))⟩
        (emSpaceFamilyVal.pi_vanish (g r + 1) (by have := hg r; omega) 1 (by have := hg r; omega))
    haveI : PathConnectedSpace Y := pathConnectedSpace_pi hYpc
    let y₀ : Y := fun r => adjMap (suspEps (g r)) (emBasepoint (g r)) (emBasepoint (g r))
    exact Finite.of_equiv (ZMod 2) (singCohomologyZeroEquivOfPathConnected y₀).toEquiv.symm
  | succ k =>
    let X := ∀ r : Fin (J + 1), emSpace (g r)
    let F : C(X, Y) :=
      ⟨fun x r => adjMap (suspEps (g r)) (emBasepoint (g r)) (x r),
       continuous_pi fun r =>
         (adjMap (suspEps (g r)) (emBasepoint (g r))).continuous.comp (continuous_apply r)⟩
    have hinj : Function.Injective (cohomologyMap F (k + 1)) :=
      pi_adjMap_cohomology_injective J g hg (k + 1) (Nat.succ_pos k)
    haveI : Finite (SingCohomology X (k + 1)) := finite_singCohomology_pi_emSpace J g (k + 1)
    exact Finite.of_injective (cohomologyMap F (k + 1)) hinj

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic

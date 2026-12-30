import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCosetExistTowerKMapSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SquareRot

/-!
# Compatible Suspension Maps on Two-Stage Postnikov Towers (`M10M_SQFAM_COSET_EXIST_TOWER_KMAP_SUSP`)

Proves `KMapSuspTowerExists`: given any classifying map family
`kMap m : emSpace m → ∏_{r ≤ J} emSpace (m + 2^r)` realizing `Sq^{2^r}(ι_m)`, constructs
compatible suspension maps `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}` satisfying
`hsuspE_proj`, `hsusp_comm`, and `hsuspF_loop`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerKMapSplit
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SquareRot

private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega

private lemma cohomologyMap_id_apply {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    cohomologyMap (ContinuousMap.id X) n x = x := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ k =>
    refine Submodule.Quotient.induction_on _ x fun c => ?_
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (n : ℕ) (x : SingCohomology Y n) :
    cohomologyMap f n x = cohomologyMap g n x :=
  Nonempty.elim h fun H =>
    congrArg (fun L => L x)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H n)

private lemma cohomologyMap_const_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n) :
    cohomologyMap (ContinuousMap.const X y₀) n x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hfac : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext _; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI := HopfInvariantOne.Impl.Cohomology.SphereCoho.subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) (k + 1) x) 0, map_zero]

private lemma emSpace_cohomology_eq_zero_or_fund (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology (emSpace n) n) : x = 0 ∨ x = ι.ι n := by
  have hbij := geomRealCohomIso (emSimpSet n) n
  have hspec := emFundSimpClass_spec n hn
  rcases hspec.2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
  · left; exact hbij.1 (by rw [h0, map_zero])
  · right; exact hbij.1 (by rw [h1, ι.hι n])

private lemma emFund_ne_zero (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n) : ι.ι n ≠ 0 := by
  intro h0
  have h1 := ι.hι n
  rw [h0, map_zero] at h1
  exact (emFundSimpClass_spec n hn).1 h1.symm

private lemma suspEps_pullback_eq_susp (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p) :
    cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) = σ.susp p hp (ι.ι p) := by
  set y : SingCohomology (emSpace p) p :=
    (σ.susp p hp).symm (cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)))
  have hy : σ.susp p hp y = cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) :=
    (σ.susp p hp).apply_symm_apply _
  rcases emSpace_cohomology_eq_zero_or_fund ι p hp y with hy0 | hy1
  · exfalso
    have hne : cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) ≠ 0 := by
      rw [suspEps_pullback_eq_suspCohomMap ι p hp]
      intro h0
      exact emFund_ne_zero ι p hp
        ((suspCohomMap_bijective (X := emSpace p) p hp).1 (by rw [h0, map_zero]))
    exact hne (by rw [← hy, hy0, map_zero])
  · rw [← hy, hy1]

/-- Suspension inversion `[x, t] ↦ [x, 1 - t]`. -/
private noncomputable def suspFlip {X : Type} [TopologicalSpace X] :
    C(Suspension X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, unitInterval.symm p.2))
    (by
      intro a b h
      cases h with
      | zero x x' =>
        change Quot.mk SuspRel (x, unitInterval.symm 0) = Quot.mk SuspRel (x', unitInterval.symm 0)
        rw [unitInterval.symm_zero]; exact Quot.sound (SuspRel.one x x')
      | one x x' =>
        change Quot.mk SuspRel (x, unitInterval.symm 1) = Quot.mk SuspRel (x', unitInterval.symm 1)
        rw [unitInterval.symm_one]; exact Quot.sound (SuspRel.zero x x'))
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))

private lemma suspFlip_comp_suspFlip {X : Type} [TopologicalSpace X] :
    (suspFlip (X := X)).comp (suspFlip (X := X)) = ContinuousMap.id (Suspension X) := by
  ext z; refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
  dsimp only [suspFlip, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
  rw [unitInterval.symm_symm]

private lemma suspEps_comp_suspFlip_pullback (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p) :
    cohomologyMap ((suspEps p).comp suspFlip) (p + 1) (ι.ι (p + 1)) = σ.susp p hp (ι.ι p) := by
  set y : SingCohomology (emSpace p) p :=
    (σ.susp p hp).symm (cohomologyMap ((suspEps p).comp suspFlip) (p + 1) (ι.ι (p + 1)))
  have hy : σ.susp p hp y = cohomologyMap ((suspEps p).comp suspFlip) (p + 1) (ι.ι (p + 1)) :=
    (σ.susp p hp).apply_symm_apply _
  rcases emSpace_cohomology_eq_zero_or_fund ι p hp y with hy0 | hy1
  · exfalso
    have hzero : cohomologyMap suspFlip (p + 1) (cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1))) = 0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hy, hy0, map_zero]
    have h1 := congrArg (cohomologyMap suspFlip (p + 1)) hzero
    rw [map_zero, ← LinearMap.comp_apply, ← cohomologyMap_comp, suspFlip_comp_suspFlip,
      cohomologyMap_id_apply, suspEps_pullback_eq_susp S σ ι p hp] at h1
    exact emFund_ne_zero ι p hp ((σ.susp p hp).injective (by rw [h1, map_zero]))
  · rw [← hy, hy1]

/-- Degree cast homeomorphism `emSpace a ≃ₜ emSpace b` along `a = b`. -/
private def emSpaceCast {a b : ℕ} (h : a = b) : C(emSpace a, emSpace b) :=
  h ▸ ContinuousMap.id (emSpace a)

private lemma emSpaceCast_basepoint {a b : ℕ} (h : a = b) :
    emSpaceCast h (emBasepoint a) = emBasepoint b := by
  subst h; rfl

private lemma cohomologyMap_emSpaceCast (ι : EMFundClasses) {a b : ℕ} (h : a = b) :
    cohomologyMap (emSpaceCast h) b (ι.ι b) = cohomologyCast h (ι.ι a) := by
  subst h
  change cohomologyMap (ContinuousMap.id (emSpace a)) a (ι.ι a) = cohomologyCast rfl (ι.ι a)
  rw [cohomologyMap_id_apply]; rfl

/-- Suspension time coordinate `[x, s] ↦ s` on `Suspension X`. -/
private def suspTime {X : Type} [TopologicalSpace X] : C(Suspension X, unitInterval) where
  toFun := Quot.lift (fun p : X × unitInterval => p.2) (by
    intro a b h; cases h <;> rfl)
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- Basepoint slice `[x, s] ↦ [x₀, s]` on `Suspension X`. -/
private def suspBaseSlice {X : Type} [TopologicalSpace X] (x₀ : X) :
    C(Suspension X, Suspension X) where
  toFun z := Quot.mk (SuspRel (X := X)) (x₀, suspTime z)
  continuous_toFun := continuous_quot_mk.comp (continuous_const.prod_mk suspTime.continuous)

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
        apply Subtype.ext; rw [hp]; norm_num [Set.projIcc]
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
        apply Subtype.ext; rw [hp]; norm_num [Set.projIcc]
      rw [h1, h0]; exact hFG p.1

private lemma concatPathFam_zero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F G : C(Y × unitInterval, Z)) (hFG : ∀ y : Y, F (y, 1) = G (y, 0)) (y : Y) :
    concatPathFam F G hFG (y, 0) = F (y, 0) := by
  have hle : ((0 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  simp only [concatPathFam, ContinuousMap.coe_mk, if_pos hle]
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    apply Subtype.ext; norm_num [Set.projIcc]
  rw [h0]

private lemma concatPathFam_one {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F G : C(Y × unitInterval, Z)) (hFG : ∀ y : Y, F (y, 1) = G (y, 0)) (y : Y) :
    concatPathFam F G hFG (y, 1) = G (y, 1) := by
  have hnotle : ¬ (((1 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ)) := by norm_num
  simp only [concatPathFam, ContinuousMap.coe_mk, if_neg hnotle]
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    apply Subtype.ext; norm_num [Set.projIcc]
  rw [h1]

/-- Reparameterization homotopy shrinking a trailing constant path `γ ⋆ const(γ 1)` to `γ`. -/
private noncomputable def shrinkTrailingConst {Z : Type} [TopologicalSpace Z]
    (γ : C(unitInterval, Z)) (u t : unitInterval) : Z :=
  γ (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (u : ℝ)) * (t : ℝ)))

private lemma cohomologyMap_cohomologyCast {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {a b : ℕ} (h : a = b) (x : SingCohomology B a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma susp_cohomologyCast_eq {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {p q r s : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hpq : p = q) (hpr : p = r) (hqs : q + 1 = s) (hrs : r + 1 = s)
    (y : SingCohomology X r) :
    σ.susp q hq (cohomologyCast hpq (cohomologyCast hpr.symm y)) =
      cohomologyCast hqs.symm (cohomologyCast hrs (σ.susp r hr y)) := by
  subst hpq; subst hpr; subst hqs; rfl

private lemma continuous_of_lc_prod_quot {K E Y : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace E] [TopologicalSpace Y] {r : E → E → Prop}
    (f : K × Quot r → Y)
    (hf : Continuous (fun p : K × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : K => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨C, hC_comp, hC_int, hC_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ C, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : C ×ˢ ({e'} : Set E) ⊆
        (fun p : K × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hC_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hC_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hC_V ht) he'')
  refine ⟨interior C ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩
    exact hx' t (interior_subset ht)
  · exact ⟨hC_int, fun t ht => hC_sub ht⟩

private lemma continuous_susp_susp_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : unitInterval → X × unitInterval → unitInterval → Y)
    (hΦ : Continuous (fun p : (unitInterval × unitInterval) × (X × unitInterval) =>
      Φ p.1.1 p.2 p.1.2))
    (h1 : ∀ θ t a b, SuspRel a b → Φ θ a t = Φ θ b t)
    (h2 : ∀ θ a b, SuspRel a b →
      Quot.lift (fun p => Φ θ p a.2) (h1 θ a.2) a.1 =
      Quot.lift (fun p => Φ θ p b.2) (h1 θ b.2) b.1) :
    Continuous (fun p : unitInterval × Suspension (Suspension X) =>
      Quot.lift (fun q : Suspension X × unitInterval =>
        Quot.lift (fun r => Φ p.1 r q.2) (h1 p.1 q.2) q.1) (h2 p.1) p.2) := by
  apply continuous_of_lc_prod_quot
  have hcomp : Continuous (fun p : (unitInterval × unitInterval) × Suspension X =>
      Quot.lift (fun r => Φ p.1.1 r p.1.2) (h1 p.1.1 p.1.2) p.2) := by
    apply continuous_of_lc_prod_quot
    exact hΦ
  have hg : Continuous (fun p : unitInterval × (Suspension X × unitInterval) =>
      ((p.1, p.2.2), p.2.1)) :=
    (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)).prod_mk
      (continuous_fst.comp continuous_snd)
  exact hcomp.comp hg

private lemma kMapSuspLoopCohom (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (J m : ℕ) (hm : 1 ≤ m)
    (b₀ : ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1))
    (b₁ : ∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1))
    (r : Fin (J + 1))
    (τ : C(emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)))
    (T : C(emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)))
    (hτ_base : τ (b₀ r) = emBasepoint (m + 2 ^ r.1))
    (hT_base : T (emBasepoint ((m + 1) + 2 ^ r.1)) = b₁ r)
    (hτ_cohom : cohomologyMap τ (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = ι.ι (m + 2 ^ r.1))
    (hT_cohom : cohomologyMap T ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) = ι.ι ((m + 1) + 2 ^ r.1))
    (suspF : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
        (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) b₀),
      HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
        (∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) b₁))
    (hdeg : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1)
    (hsuspF_apply : ∀ (γ : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
        (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) b₀) (s t : unitInterval),
      (suspF (Quot.mk SuspRel (γ, s))).1 t r =
        T (emSpaceCast hdeg (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ (γ.1 t r), s))))) :
    cohomologyMap suspF ((m + 1) + 2 ^ r.1 - 1)
        (loopClass S σ ι (m + 1) J (one_le_add_right hm) b₁ r) =
      cohomologyCast
        (by have := Nat.two_pow_pos r.1; omega :
          (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
        (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
          (loopClass S σ ι m J hm b₀ r)) := by
  let F₀ := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) b₀
  let castR : C(emSpace ((m + 2 ^ r.1) + 1), emSpace ((m + 1) + 2 ^ r.1)) := emSpaceCast hdeg
  have hq_pos : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  have hq1_pos : 1 ≤ (m + 1) + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  have hdeg1 : (m + 2 ^ r.1 - 1) + 1 = m + 2 ^ r.1 := by have := Nat.two_pow_pos r.1; omega
  have hdeg2 : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1 := by
    have := Nat.two_pow_pos r.1; omega
  have hdeg3 : ((m + 1) + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 := by
    have := Nat.two_pow_pos r.1; omega
  apply (σ.susp ((m + 1) + 2 ^ r.1 - 1) hq1_pos).injective
  rw [hσ.natural suspF ((m + 1) + 2 ^ r.1 - 1) hq1_pos]
  unfold loopClass
  rw [(σ.susp ((m + 1) + 2 ^ r.1 - 1) hq1_pos).apply_symm_apply]
  let Φ_raw : C(F₀ × (unitInterval × unitInterval), emSpace ((m + 1) + 2 ^ r.1)) :=
    { toFun := fun p =>
        T (castR (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ (p.1.1 p.2.2 r), p.2.1))))
      continuous_toFun := by
        have heval : Continuous (fun p : F₀ × (unitInterval × unitInterval) => p.1.1 p.2.2 r) :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp continuous_fst).prod_mk (continuous_snd.comp continuous_snd)))
        exact T.continuous.comp (castR.continuous.comp ((suspEps (m + 2 ^ r.1)).continuous.comp
          (continuous_quot_mk.comp
            ((τ.continuous.comp heval).prod_mk (continuous_fst.comp continuous_snd))))) }
  have hΦ_bdry : ∀ (γ : F₀) (s t : unitInterval),
      s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → Φ_raw (γ, (s, t)) = b₁ r := by
    intro γ s t hst
    rcases hst with rfl | rfl | rfl | rfl
    · change T (castR (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0)))) = b₁ r
      rw [suspEps_pole_zero, emSpaceCast_basepoint, hT_base]
    · change T (castR (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1)))) = b₁ r
      rw [suspEps_pole_one, emSpaceCast_basepoint, hT_base]
    · change T (castR (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ (γ.1 0 r), s)))) = b₁ r
      rw [γ.2.1, hτ_base, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) s,
        emSpaceCast_basepoint, hT_base]
    · change T (castR (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ (γ.1 1 r), s)))) = b₁ r
      rw [γ.2.2, hτ_base, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) s,
        emSpaceCast_basepoint, hT_base]
  let f₀ : C(Suspension (Suspension F₀), emSpace ((m + 1) + 2 ^ r.1)) :=
    ((emProdProj (m + 1) J r).comp (evalLoop _ b₁)).comp (suspMap suspF)
  let ev₀ : C(Suspension F₀, emSpace (m + 2 ^ r.1)) :=
    (emProdProj m J r).comp (evalLoop _ b₀)
  let f₁ : C(Suspension (Suspension F₀), emSpace ((m + 1) + 2 ^ r.1)) :=
    T.comp (castR.comp (((suspEps (m + 2 ^ r.1)).comp suspFlip).comp
      (suspMap (τ.comp ev₀))))
  have hf_htpy : ContinuousMap.Homotopic f₀ f₁ := by
    let Hstep : unitInterval → Suspension F₀ × unitInterval → emSpace ((m + 1) + 2 ^ r.1) :=
      fun θ q =>
        Quot.lift (fun p : F₀ × unitInterval => Φ_raw (p.1, squareRot (θ, (p.2, q.2))))
          (by
            intro a b hab
            cases hab with
            | zero γ₁ γ₂ =>
              dsimp only
              rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ 0 q.2 (Or.inl rfl)),
                  hΦ_bdry γ₂ _ _ (squareRot_boundary θ 0 q.2 (Or.inl rfl))]
            | one γ₁ γ₂ =>
              dsimp only
              rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ 1 q.2 (Or.inr (Or.inl rfl))),
                  hΦ_bdry γ₂ _ _ (squareRot_boundary θ 1 q.2 (Or.inr (Or.inl rfl)))])
          q.1
    have hHstep_lift : ∀ θ, ∀ a b : Suspension F₀ × unitInterval,
        SuspRel a b → Hstep θ a = Hstep θ b := by
      intro θ a b hab
      cases hab with
      | zero z₁ z₂ =>
        refine Quot.inductionOn z₁ fun ⟨γ₁, s₁⟩ => Quot.inductionOn z₂ fun ⟨γ₂, s₂⟩ => ?_
        change Φ_raw (γ₁, squareRot (θ, (s₁, 0))) = Φ_raw (γ₂, squareRot (θ, (s₂, 0)))
        rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ s₁ 0 (Or.inr (Or.inr (Or.inl rfl)))),
            hΦ_bdry γ₂ _ _ (squareRot_boundary θ s₂ 0 (Or.inr (Or.inr (Or.inl rfl))))]
      | one z₁ z₂ =>
        refine Quot.inductionOn z₁ fun ⟨γ₁, s₁⟩ => Quot.inductionOn z₂ fun ⟨γ₂, s₂⟩ => ?_
        change Φ_raw (γ₁, squareRot (θ, (s₁, 1))) = Φ_raw (γ₂, squareRot (θ, (s₂, 1)))
        rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ s₁ 1 (Or.inr (Or.inr (Or.inr rfl)))),
            hΦ_bdry γ₂ _ _ (squareRot_boundary θ s₂ 1 (Or.inr (Or.inr (Or.inr rfl))))]
    have hcont : Continuous (fun p : unitInterval × Suspension (Suspension F₀) =>
        Quot.lift (Hstep p.1) (hHstep_lift p.1) p.2) :=
      continuous_susp_susp_homotopy
        (fun θ p t => Φ_raw (p.1, squareRot (θ, (p.2, t))))
        (Φ_raw.continuous.comp
          ((continuous_fst.comp continuous_snd).prod_mk
            (squareRot.continuous.comp
              ((continuous_fst.comp continuous_fst).prod_mk
                ((continuous_snd.comp continuous_snd).prod_mk (continuous_snd.comp continuous_fst))))))
        (fun θ t a b hab => by
          cases hab with
          | zero γ₁ γ₂ =>
            dsimp only
            rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ 0 t (Or.inl rfl)),
                hΦ_bdry γ₂ _ _ (squareRot_boundary θ 0 t (Or.inl rfl))]
          | one γ₁ γ₂ =>
            dsimp only
            rw [hΦ_bdry γ₁ _ _ (squareRot_boundary θ 1 t (Or.inr (Or.inl rfl))),
                hΦ_bdry γ₂ _ _ (squareRot_boundary θ 1 t (Or.inr (Or.inl rfl)))])
        hHstep_lift
    refine ⟨{
      toFun := fun p => Quot.lift (Hstep p.1) (hHstep_lift p.1) p.2
      continuous_toFun := hcont
      map_zero_left := fun w => by
        refine Quot.inductionOn w fun ⟨z, t⟩ => Quot.inductionOn z fun ⟨γ, s⟩ => ?_
        change Φ_raw (γ, squareRot (0, (s, t))) = f₀ (Quot.mk SuspRel (Quot.mk SuspRel (γ, s), t))
        rw [squareRot_zero]
        dsimp only [Φ_raw, f₀, suspMap, evalLoop, emProdProj, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        exact (hsuspF_apply γ s t).symm
      map_one_left := fun w => by
        refine Quot.inductionOn w fun ⟨z, t⟩ => Quot.inductionOn z fun ⟨γ, s⟩ => ?_
        change Φ_raw (γ, squareRot (1, (s, t))) = f₁ (Quot.mk SuspRel (Quot.mk SuspRel (γ, s), t))
        rw [squareRot_one]
        dsimp only [Φ_raw, f₁, ev₀, suspMap, suspFlip, evalLoop, emProdProj,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    }⟩
  have hcohom_eq : cohomologyMap f₀ ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
      cohomologyMap f₁ ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) :=
    cohomologyMap_homotopic hf_htpy _ _
  have hf₁_val : cohomologyMap f₁ ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
      cohomologyCast hdeg (σ.susp (m + 2 ^ r.1) (one_le_add_right hm)
        (cohomologyMap ev₀ (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))) := by
    dsimp only [f₁]
    rw [cohomologyMap_comp, LinearMap.comp_apply, hT_cohom,
      cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_emSpaceCast ι hdeg,
      cohomologyMap_cohomologyCast _ hdeg,
      cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_comp_suspFlip_pullback S σ ι (m + 2 ^ r.1) (one_le_add_right hm),
      ← hσ.natural _ (m + 2 ^ r.1) (one_le_add_right hm) (ι.ι (m + 2 ^ r.1)),
      cohomologyMap_comp, LinearMap.comp_apply, hτ_cohom]
  have hcast_lhs : cohomologyMap (suspMap suspF) (((m + 1) + 2 ^ r.1 - 1) + 1)
      (cohomologyCast hdeg3.symm
        (cohomologyMap ((emProdProj (m + 1) J r).comp (evalLoop _ b₁))
          ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)))) =
      cohomologyCast hdeg3.symm
        (cohomologyMap f₀ ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1))) := by
    rw [cohomologyMap_cohomologyCast _ hdeg3.symm, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  rw [hcast_lhs, hcohom_eq, hf₁_val, (σ.susp (m + 2 ^ r.1 - 1) hq_pos).apply_symm_apply]
  exact (susp_cohomologyCast_eq σ hq1_pos (one_le_add_right hm) hdeg2 hdeg1 hdeg3 hdeg _).symm

private lemma shrinkTrailingConst_continuous {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (Γ : C(Y × unitInterval, Z)) :
    Continuous (fun p : (unitInterval × Y) × unitInterval =>
      Γ (p.1.2, Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (p.1.1 : ℝ)) * (p.2 : ℝ)))) := by
  refine Γ.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk ?_)
  exact continuous_projIcc.comp
    ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd))

/-- Degree-level construction of `(suspE, suspF)` for a single step `m → m + 1`. -/
private theorem kMapSuspStep (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (hS : SteenrodSquaresAxioms S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) {k : ℕ} (d : StdCycle S α k)
    (m : ℕ) (hm : 1 ≤ m)
    (k₀ : C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)))
    (k₁ : C(emSpace (m + 1), ∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1)))
    (hk₀ : ∀ r : Fin (d.J + 1),
      cohomologyMap ((emProdProj m d.J r).comp k₀) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m))
    (hk₁ : ∀ r : Fin (d.J + 1),
      cohomologyMap ((emProdProj (m + 1) d.J r).comp k₁) ((m + 1) + 2 ^ r.1)
          (ι.ι ((m + 1) + 2 ^ r.1)) =
        S.sq (2 ^ r.1) (m + 1) (ι.ι (m + 1))) :
    ∃ (suspE : C(Suspension (HomotopyFiber k₀ (k₀ (emBasepoint m))),
        HomotopyFiber k₁ (k₁ (emBasepoint (m + 1)))))
      (suspF : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
          (k₀ (emBasepoint m))),
        HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1))
          (k₁ (emBasepoint (m + 1))))),
      (cohomologyMap ((homotopyFiberProj _ _).comp suspE) (m + 1) (ι.ι (m + 1)) =
        σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))) ∧
      (∀ (q : ℕ) (x : SingCohomology (HomotopyFiber k₁ (k₁ (emBasepoint (m + 1)))) q),
        cohomologyMap (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m)))) q x =
          cohomologyMap ((homotopyFiberIncl k₁ (emBasepoint (m + 1))).comp suspF) q x) ∧
      (∀ r : Fin (d.J + 1),
        cohomologyMap suspF ((m + 1) + 2 ^ r.1 - 1)
            (loopClass S σ ι (m + 1) d.J (one_le_add_right hm) (k₁ (emBasepoint (m + 1))) r) =
          cohomologyCast
            (by have := Nat.two_pow_pos r.1; omega :
              (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
            (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
              (loopClass S σ ι m d.J hm (k₀ (emBasepoint m)) r))) := by
  let b₀ := k₀ (emBasepoint m)
  let b₁ := k₁ (emBasepoint (m + 1))
  let E₀ := HomotopyFiber k₀ b₀
  let E₁ := HomotopyFiber k₁ b₁
  let F₀ := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) b₀
  let F₁ := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1)) b₁
  -- Choose H-space additions on `emSpace (m + 2^r)` and `emSpace ((m + 1) + 2^r)`.
  have hadd₀_ex : ∀ r : Fin (d.J + 1), ∃ add : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1),
      emSpace (m + 2 ^ r.1)),
      (∀ x, add (emBasepoint (m + 2 ^ r.1), x) = x) ∧
      (∀ x y, add (add (x, y), y) = x) ∧
      cohomologyMap add (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        cohomologyMap ContinuousMap.fst (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
        cohomologyMap ContinuousMap.snd (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) :=
    fun r => emSpaceGroupOp ι (m + 2 ^ r.1) (one_le_add_right hm)
  have hadd₁_ex : ∀ r : Fin (d.J + 1), ∃ add : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1),
      emSpace ((m + 1) + 2 ^ r.1)),
      (∀ x, add (emBasepoint ((m + 1) + 2 ^ r.1), x) = x) ∧
      (∀ x y, add (add (x, y), y) = x) ∧
      cohomologyMap add ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        cohomologyMap ContinuousMap.fst ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) +
        cohomologyMap ContinuousMap.snd ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) :=
    fun r => emSpaceGroupOp ι ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm))
  let add₀ := fun r => (hadd₀_ex r).choose
  have hadd₀_zero := fun r => (hadd₀_ex r).choose_spec.1
  have hadd₀_cancel := fun r => (hadd₀_ex r).choose_spec.2.1
  have hadd₀_cohom := fun r => (hadd₀_ex r).choose_spec.2.2
  let add₁ := fun r => (hadd₁_ex r).choose
  have hadd₁_zero := fun r => (hadd₁_ex r).choose_spec.1
  have hadd₁_cancel := fun r => (hadd₁_ex r).choose_spec.2.1
  have hadd₁_cohom := fun r => (hadd₁_ex r).choose_spec.2.2
  -- Translation maps `τ_r : x ↦ add₀ r (x, b₀ r)` and `T_r : x ↦ add₁ r (x, b₁ r)`.
  let τ : ∀ r : Fin (d.J + 1), C(emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)) := fun r =>
    (add₀ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r)))
  let T : ∀ r : Fin (d.J + 1), C(emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)) := fun r =>
    (add₁ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r)))
  have hτ_base : ∀ r, τ r (b₀ r) = emBasepoint (m + 2 ^ r.1) := fun r => by
    change add₀ r (b₀ r, b₀ r) = emBasepoint (m + 2 ^ r.1)
    have h := hadd₀_cancel r (emBasepoint (m + 2 ^ r.1)) (b₀ r)
    rw [hadd₀_zero r (b₀ r)] at h
    exact h
  have hT_base : ∀ r, T r (emBasepoint ((m + 1) + 2 ^ r.1)) = b₁ r := fun r =>
    hadd₁_zero r (b₁ r)
  have hτ_cohom : ∀ r, cohomologyMap (τ r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = ι.ι (m + 2 ^ r.1) := by
    intro r
    change cohomologyMap ((add₀ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r)))) _ _ = _
    rw [cohomologyMap_comp, LinearMap.comp_apply, hadd₀_cohom r, map_add]
    have h1 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r))) (m + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.fst : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) = ι.ι (m + 2 ^ r.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_id_apply _ _
    have h2 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r))) (m + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.snd : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) = 0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_const_zero (b₀ r) (m + 2 ^ r.1) (one_le_add_right hm) _
    rw [h1, h2, add_zero]
  have hT_cohom : ∀ r, cohomologyMap (T r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
      ι.ι ((m + 1) + 2 ^ r.1) := by
    intro r
    change cohomologyMap ((add₁ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r)))) _ _ = _
    rw [cohomologyMap_comp, LinearMap.comp_apply, hadd₁_cohom r, map_add]
    have h1 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r))) ((m + 1) + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.fst : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)))
          ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1))) =
        ι.ι ((m + 1) + 2 ^ r.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_id_apply _ _
    have h2 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r))) ((m + 1) + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.snd : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)))
          ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1))) = 0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_const_zero (b₁ r) ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm)) _
    rw [h1, h2, add_zero]
  -- Cast map `emSpace ((m + 2^r) + 1) → emSpace ((m + 1) + 2^r)`.
  have hdeg : ∀ r : Fin (d.J + 1), (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1 := fun r => by omega
  let castR : ∀ r : Fin (d.J + 1), C(emSpace ((m + 2 ^ r.1) + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => emSpaceCast (hdeg r)
  -- Compare `g₁ r := k₁_r ∘ suspEps m` and `g₂ r := T r ∘ castR r ∘ suspEps (m + 2^r) ∘ suspMap (τ r ∘ k₀_r)`.
  let g₁ : ∀ r : Fin (d.J + 1), C(Suspension (emSpace m), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => ((emProdProj (m + 1) d.J r).comp k₁).comp (suspEps m)
  let g₂ : ∀ r : Fin (d.J + 1), C(Suspension (emSpace m), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => (T r).comp ((castR r).comp ((suspEps (m + 2 ^ r.1)).comp
      (suspMap ((τ r).comp ((emProdProj m d.J r).comp k₀)))))
  have hg_htpy : ∀ r : Fin (d.J + 1), ContinuousMap.Homotopic (g₂ r) (g₁ r) := by
    intro r
    apply suspMapHomotopicOfCohom ι m ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm))
    have hLHS : cohomologyMap (g₂ r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        cohomologyCast (hdeg r) (σ.susp (m + 2 ^ r.1) (one_le_add_right hm) (S.sq (2 ^ r.1) m (ι.ι m))) := by
      dsimp only [g₂]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hT_cohom r,
        cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_emSpaceCast ι (hdeg r),
        cohomologyMap_cohomologyCast _ (hdeg r),
        cohomologyMap_comp, LinearMap.comp_apply,
        suspEps_pullback_eq_susp S σ ι (m + 2 ^ r.1) (one_le_add_right hm),
        ← hσ.natural _ (m + 2 ^ r.1) (one_le_add_right hm) (ι.ι (m + 2 ^ r.1)),
        cohomologyMap_comp, LinearMap.comp_apply, hτ_cohom r, hk₀ r]
    have hRHS : cohomologyMap (g₁ r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        S.sq (2 ^ r.1) (m + 1) (σ.susp m hm (ι.ι m)) := by
      dsimp only [g₁]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hk₁ r,
        ← hS.natural (2 ^ r.1) (suspEps m) (m + 1) (ι.ι (m + 1)),
        suspEps_pullback_eq_susp S σ ι m hm]
    rw [hLHS, hRHS]
    exact hσ.props.susp_sq (2 ^ r.1) m hm (ι.ι m)
  -- Re-center each homotopy `H_r` so that `H'_r (t, [emBasepoint m, s]) = b₁ r` for all `t, s`.
  let H_raw : ∀ r : Fin (d.J + 1), ContinuousMap.Homotopy (g₂ r) (g₁ r) :=
    fun r => Classical.choice (hg_htpy r)
  have hg₁_base : ∀ r (s : unitInterval),
      g₁ r (Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r s => by
    change k₁ (suspEps m (Quot.mk SuspRel (emBasepoint m, s))) r = k₁ (emBasepoint (m + 1)) r
    rw [suspEps_basepoint m hm s]
  have hg₂_base : ∀ r (s : unitInterval),
      g₂ r (Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r s => by
    dsimp only [g₂, ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
    change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (b₀ r), s)))) = b₁ r
    rw [hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) s, emSpaceCast_basepoint, hT_base r]
  let H : ∀ r : Fin (d.J + 1), ContinuousMap.Homotopy (g₂ r) (g₁ r) := fun r =>
    { toFun := fun p =>
        add₁ r (add₁ r (H_raw r p, H_raw r (p.1, suspBaseSlice (emBasepoint m) p.2)), b₁ r)
      continuous_toFun :=
        (add₁ r).continuous.comp
          (((add₁ r).continuous.comp
            ((H_raw r).continuous.prod_mk
              ((H_raw r).continuous.comp
                (continuous_fst.prod_mk ((suspBaseSlice (emBasepoint m)).continuous.comp continuous_snd))))).prod_mk
            continuous_const)
      map_zero_left := fun z => by
        change add₁ r (add₁ r (H_raw r (0, z), H_raw r (0, Quot.mk SuspRel (emBasepoint m, suspTime z))), b₁ r) = g₂ r z
        rw [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_zero, hg₂_base r (suspTime z), hadd₁_cancel r]
      map_one_left := fun z => by
        change add₁ r (add₁ r (H_raw r (1, z), H_raw r (1, Quot.mk SuspRel (emBasepoint m, suspTime z))), b₁ r) = g₁ r z
        rw [ContinuousMap.Homotopy.apply_one, ContinuousMap.Homotopy.apply_one, hg₁_base r (suspTime z), hadd₁_cancel r] }
  have hH_base : ∀ r (t s : unitInterval),
      H r (t, Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r t s => by
    change add₁ r (add₁ r (H_raw r (t, Quot.mk SuspRel (emBasepoint m, s)),
      H_raw r (t, Quot.mk SuspRel (emBasepoint m, s))), b₁ r) = b₁ r
    have hself : ∀ x : emSpace ((m + 1) + 2 ^ r.1), add₁ r (x, x) = emBasepoint ((m + 1) + 2 ^ r.1) := by
      intro x
      have h := hadd₁_cancel r (emBasepoint ((m + 1) + 2 ^ r.1)) x
      rw [hadd₁_zero r x] at h
      exact h
    rw [hself, hadd₁_zero r]
  -- Define `P₂(r)` on `(E₀ × I) × I` and concatenate with `H r` to build `suspE`.
  let P₂ : ∀ r : Fin (d.J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r =>
      { toFun := fun q =>
          T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (q.1.1.1.2 q.2 r), q.1.2))))
        continuous_toFun := by
          have heval : Continuous (fun q : (E₀ × unitInterval) × unitInterval => q.1.1.1.2 q.2 r) :=
            (continuous_apply r).comp
              (ContinuousEval.continuous_eval.comp
                (((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).comp continuous_fst).prod_mk
                  continuous_snd))
          exact (T r).continuous.comp ((castR r).continuous.comp ((suspEps (m + 2 ^ r.1)).continuous.comp
            (continuous_quot_mk.comp
              (((τ r).continuous.comp heval).prod_mk (continuous_snd.comp continuous_fst))))) }
  let P₃ : ∀ r : Fin (d.J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r =>
      { toFun := fun q => H r (q.2, Quot.mk SuspRel (q.1.1.1.1, q.1.2))
        continuous_toFun := (H r).continuous.comp
          (continuous_snd.prod_mk (continuous_quot_mk.comp
            (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).comp continuous_fst).prod_mk
              (continuous_snd.comp continuous_fst)))) }
  have hP₂₃ : ∀ r (y : E₀ × unitInterval), P₂ r (y, 1) = P₃ r (y, 0) := fun r ⟨e, s⟩ => by
    change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (e.1.2 1 r), s)))) =
      H r (0, Quot.mk SuspRel (e.1.1, s))
    rw [e.2.2, ContinuousMap.Homotopy.apply_zero]
    dsimp only [g₂, ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
    rfl
  let γE_coord : ∀ r : Fin (d.J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => concatPathFam (P₂ r) (P₃ r) (hP₂₃ r)
  let γE_prod : C((E₀ × unitInterval) × unitInterval, ∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    ⟨fun q r => γE_coord r q, continuous_pi fun r => (γE_coord r).continuous⟩
  let suspE_raw : C(E₀ × unitInterval, E₁) :=
    { toFun := fun y =>
        ⟨(suspEps m (Quot.mk SuspRel (y.1.1.1, y.2)), ContinuousMap.curry γE_prod y),
         ⟨funext fun r => by
            change γE_coord r (y, 0) = b₁ r
            rw [concatPathFam_zero]
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1.2 0 r), y.2)))) = b₁ r
            rw [y.1.2.1, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r],
          funext fun r => by
            change γE_coord r (y, 1) = k₁ (suspEps m (Quot.mk SuspRel (y.1.1.1, y.2))) r
            rw [concatPathFam_one]
            change H r (1, Quot.mk SuspRel (y.1.1.1, y.2)) = _
            rw [ContinuousMap.Homotopy.apply_one]; rfl⟩⟩
      continuous_toFun := by
        have hbase : Continuous (fun y : E₀ × unitInterval =>
            suspEps m (Quot.mk SuspRel (y.1.1.1, y.2))) :=
          (suspEps m).continuous.comp (continuous_quot_mk.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
        exact (hbase.prod_mk (ContinuousMap.curry γE_prod).continuous).subtype_mk _ }
  let suspE : C(Suspension E₀, E₁) :=
    { toFun := Quot.lift suspE_raw (by
        intro a b hab
        cases hab with
        | zero e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · change suspEps m (Quot.mk SuspRel (e₁.1.1, 0)) = suspEps m (Quot.mk SuspRel (e₂.1.1, 0))
            rw [suspEps_pole_zero, suspEps_pole_zero]
          · ext t r
            change concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₁, 0), t) =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₂, 0), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            split_ifs
            · change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0)))) =
                T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0))))
              rw [suspEps_pole_zero, suspEps_pole_zero]
            · change H r (_, Quot.mk SuspRel (e₁.1.1, 0)) = H r (_, Quot.mk SuspRel (e₂.1.1, 0))
              rw [Quot.sound (SuspRel.zero e₁.1.1 e₂.1.1)]
        | one e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · change suspEps m (Quot.mk SuspRel (e₁.1.1, 1)) = suspEps m (Quot.mk SuspRel (e₂.1.1, 1))
            rw [suspEps_pole_one, suspEps_pole_one]
          · ext t r
            change concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₁, 1), t) =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₂, 1), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            split_ifs
            · change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1)))) =
                T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1))))
              rw [suspEps_pole_one, suspEps_pole_one]
            · change H r (_, Quot.mk SuspRel (e₁.1.1, 1)) = H r (_, Quot.mk SuspRel (e₂.1.1, 1))
              rw [Quot.sound (SuspRel.one e₁.1.1 e₂.1.1)])
      continuous_toFun := continuous_quot_lift _ suspE_raw.continuous }
  -- Define `suspF : Suspension F₀ → F₁` directly by `(γ, s) ↦ (t ↦ r ↦ T r (castR r (suspEps (m + 2^r) [τ r (γ t r), s])))`.
  let γF_prod : C((F₀ × unitInterval) × unitInterval, ∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    { toFun := fun q r =>
        T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (q.1.1.1 q.2 r), q.1.2))))
      continuous_toFun := continuous_pi fun r => by
        have heval : Continuous (fun q : (F₀ × unitInterval) × unitInterval => q.1.1.1 q.2 r) :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prod_mk continuous_snd))
        exact (T r).continuous.comp ((castR r).continuous.comp ((suspEps (m + 2 ^ r.1)).continuous.comp
          (continuous_quot_mk.comp
            (((τ r).continuous.comp heval).prod_mk (continuous_snd.comp continuous_fst))))) }
  let suspF_raw : C(F₀ × unitInterval, F₁) :=
    { toFun := fun y =>
        ⟨ContinuousMap.curry γF_prod y,
         ⟨funext fun r => by
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1 0 r), y.2)))) = b₁ r
            rw [y.1.2.1, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r],
          funext fun r => by
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1 1 r), y.2)))) = b₁ r
            rw [y.1.2.2, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r]⟩⟩
      continuous_toFun := (ContinuousMap.curry γF_prod).continuous.subtype_mk _ }
  let suspF : C(Suspension F₀, F₁) :=
    { toFun := Quot.lift suspF_raw (by
        intro a b hab
        cases hab with
        | zero γ₁ γ₂ =>
          apply Subtype.ext; ext t r
          change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0)))) =
            T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0))))
          rw [suspEps_pole_zero, suspEps_pole_zero]
        | one γ₁ γ₂ =>
          apply Subtype.ext; ext t r
          change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1)))) =
            T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1))))
          rw [suspEps_pole_one, suspEps_pole_one])
      continuous_toFun := continuous_quot_lift _ suspF_raw.continuous }
  have hsuspE_mk : ∀ (e : E₀) (s : unitInterval),
      suspE (Quot.mk SuspRel (e, s)) = suspE_raw (e, s) := fun _ _ => rfl
  have hsuspF_mk : ∀ (γ : F₀) (s : unitInterval),
      suspF (Quot.mk SuspRel (γ, s)) = suspF_raw (γ, s) := fun _ _ => rfl
  refine ⟨suspE, suspF, ?_, ?_, ?_⟩
  · -- (1) `hsuspE_proj`: `p₁ ∘ suspE = suspEps m ∘ suspMap p₀`.
    have hcomp : (homotopyFiberProj k₁ b₁).comp suspE =
        (suspEps m).comp (suspMap (homotopyFiberProj k₀ b₀)) := by
      ext z; refine Quot.inductionOn z fun ⟨e, s⟩ => ?_
      simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
      rw [hsuspE_mk]; rfl
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι m hm, ← hσ.natural _ m hm (ι.ι m)]
  · -- (2) `hsusp_comm`: `suspE ∘ suspMap i₀ ~ i₁ ∘ suspF` by shrinking the constant second half.
    have hcomm_htpy : ContinuousMap.Homotopic
        (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m))))
        ((homotopyFiberIncl k₁ (emBasepoint (m + 1))).comp suspF) := by
      let Γ : C((unitInterval × Suspension F₀) × unitInterval,
          ∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
        { toFun := fun p =>
            (suspF p.1.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (p.1.1 : ℝ)) * (p.2 : ℝ)))
          continuous_toFun := by
            have heval : Continuous (fun q : Suspension F₀ × unitInterval => (suspF q.1).1 q.2) :=
              ContinuousEval.continuous_eval.comp
                ((continuous_subtype_val.comp (suspF.continuous.comp continuous_fst)).prod_mk continuous_snd)
            exact shrinkTrailingConst_continuous ⟨_, heval⟩ }
      refine ⟨{
        toFun := fun q =>
          ⟨(emBasepoint (m + 1), ContinuousMap.curry Γ q),
           ⟨by
              change (suspF q.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 0)) = b₁
              have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 0) = 0 := by
                apply Subtype.ext; norm_num [Set.projIcc]
              rw [h0, (suspF q.2).2.1],
            by
              change (suspF q.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 1)) = b₁
              have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 1) = 1 := by
                apply Subtype.ext; simp only [mul_one, Set.coe_projIcc, Set.Icc.coe_one]
                have hge : (1 : ℝ) ≤ 2 - (q.1 : ℝ) := by linarith [q.1.2.2]
                rw [min_eq_left hge, max_eq_right zero_le_one]
              rw [h1, (suspF q.2).2.2]⟩⟩
        continuous_toFun :=
          (continuous_const.prod_mk (ContinuousMap.curry Γ).continuous).subtype_mk _
        map_zero_left := fun z => by
          refine Quot.inductionOn z fun ⟨γ, s⟩ => ?_
          have hE : (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m)))) (Quot.mk SuspRel (γ, s)) =
              suspE_raw (homotopyFiberIncl k₀ (emBasepoint m) γ, s) := by
            simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
            exact hsuspE_mk _ _
          rw [hE]
          apply Subtype.ext; apply Prod.ext
          · change emBasepoint (m + 1) = suspEps m (Quot.mk SuspRel (emBasepoint m, s))
            rw [suspEps_basepoint m hm s]
          · ext t r
            change (suspF (Quot.mk SuspRel (γ, s))).1
                (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (0 : ℝ)) * (t : ℝ))) r =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((homotopyFiberIncl k₀ (emBasepoint m) γ, s), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            by_cases ht : (t : ℝ) ≤ 1 / 2
            · rw [if_pos ht, sub_zero, hsuspF_mk]; rfl
            · rw [if_neg ht, sub_zero]
              have hge : (1 : ℝ) ≤ 2 * (t : ℝ) := by linarith
              have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 := by
                apply Subtype.ext; simp only [Set.coe_projIcc, Set.Icc.coe_one]
                rw [min_eq_left hge, max_eq_right zero_le_one]
              rw [h1]
              have hL : (suspF (Quot.mk SuspRel (γ, s))).1 1 r = b₁ r :=
                congrFun (suspF (Quot.mk SuspRel (γ, s))).2.2 r
              rw [hL]
              exact (hH_base r _ s).symm
        map_one_left := fun z => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · ext t r
            change (suspF z).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (1 : ℝ)) * (t : ℝ))) r =
              (suspF z).1 t r
            have ht : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (1 : ℝ)) * (t : ℝ)) = t := by
              simp only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
              exact Set.projIcc_of_mem zero_le_one t.2
            rw [ht]
      }⟩
    intro q x
    exact cohomologyMap_homotopic hcomm_htpy q x
  · -- (3) `hsuspF_loop`: compare via the boundary-preserving quarter-turn `squareRot`.
    intro r
    exact kMapSuspLoopCohom S σ hσ ι d.J m hm b₀ b₁ r (τ r) (T r)
      (hτ_base r) (hT_base r) (hτ_cohom r) (hT_cohom r) suspF (hdeg r)
      (fun γ s t => by rw [hsuspF_mk]; rfl)

/-- Entry point for `M10M_SQFAM_COSET_EXIST_TOWER_KMAP_SUSP`. -/
theorem kMapSuspTowerExists : KMapSuspTowerExists := by
  intro S α σ hS _hα hσ ι k _hk d kMap hkMap
  have hstep : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ (suspE : C(Suspension (HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
          HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))))
        (suspF : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
            ((kMap m hm) (emBasepoint m))),
          HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1))
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))))),
        (cohomologyMap ((homotopyFiberProj _ _).comp suspE) (m + 1) (ι.ι (m + 1)) =
          σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))) ∧
        (∀ (q : ℕ) (x : SingCohomology (HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))) q),
          cohomologyMap (suspE.comp (suspMap (homotopyFiberIncl (kMap m hm) (emBasepoint m)))) q x =
            cohomologyMap ((homotopyFiberIncl (kMap (m + 1) (one_le_add_right hm))
                (emBasepoint (m + 1))).comp suspF) q x) ∧
        (∀ r : Fin (d.J + 1),
          cohomologyMap suspF ((m + 1) + 2 ^ r.1 - 1)
              (loopClass S σ ι (m + 1) d.J (one_le_add_right hm)
                ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))) r) =
            cohomologyCast
              (by have := Nat.two_pow_pos r.1; omega :
                (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
              (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                (loopClass S σ ι m d.J hm ((kMap m hm) (emBasepoint m)) r))) :=
    fun m hm => kMapSuspStep S α σ hS hσ ι d m hm (kMap m hm) (kMap (m + 1) (one_le_add_right hm))
      (hkMap m hm) (hkMap (m + 1) (one_le_add_right hm))
  exact ⟨fun m hm => (hstep m hm).choose,
    fun m hm => (hstep m hm).choose_spec.choose,
    fun m hm => (hstep m hm).choose_spec.choose_spec.1,
    fun m hm => (hstep m hm).choose_spec.choose_spec.2.1,
    fun m hm => (hstep m hm).choose_spec.choose_spec.2.2⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.Basic

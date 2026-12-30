import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.SphereProd

/-!
# Relative Mod 2 Cohomology of `(ClosedBall (p + 1) × F, S^p × F)`

Proves `DiskProductRelCohomologyStatement` (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_STEP_DISK_PROD`):
for `p ≥ 1`, path-connected `F`, and every `q : ℕ`, the projection
`pr₁ : (ClosedBall (p + 1) × F, S^p × F) → (ClosedBall (p + 1), S^p)` induces:
1. an injective map on `H^q(-; ℤ₂)`;
2. a bijection whenever `q ≤ p + 1`;
3. a bijection whenever `p + 1 < q` and `Subsingleton (SingCohomology F (q - (p + 1)))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd

private theorem hiBundle : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

private theorem lesBundle : PairExactnessBundle :=
  HopfInvariantOne.Impl.Cohomology.PairLES.bundle

private theorem excBundle : ExcisionBundle :=
  HopfInvariantOne.Impl.Cohomology.Excision.bundle

/-- Straight-line contraction of `ClosedBall d` to its center `0`. -/
private noncomputable def closedBallContractible (d : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.const (ClosedBall d) (closedBallCenter d))
      (ContinuousMap.id (ClosedBall d)) where
  toFun tx :=
    ⟨(tx.1 : ℝ) • tx.2.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg tx.1.2.1]
      have hx : ‖tx.2.1‖ ≤ 1 := by
        have h := tx.2.2
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact h
      nlinarith [tx.1.2.1, tx.1.2.2, norm_nonneg tx.2.1]⟩
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by apply Subtype.ext; simp [closedBallCenter]
  map_one_left x := by apply Subtype.ext; simp

/-- Homeomorphism `S^p × F ≃ₜ pr₁ ⁻¹' closedBallBoundary p`. -/
private noncomputable def boundaryProdHomeomorph (p : ℕ) (F : Type) [TopologicalSpace F] :
    Sphere p × F ≃ₜ
      ↥((ContinuousMap.fst : C(ClosedBall (p + 1) × F, ClosedBall (p + 1))) ⁻¹'
        closedBallBoundary p) where
  toFun q := ⟨(sphereToClosedBall p q.1, q.2), ⟨q.1, rfl⟩⟩
  invFun b :=
    (⟨b.1.1.1, by
      rcases b.2 with ⟨s, hs⟩
      have hval : b.1.1.1 = s.1 := (congrArg Subtype.val hs).symm
      rw [hval]
      exact s.2⟩, b.1.2)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · rfl
  right_inv b := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; rfl
    · rfl
  continuous_toFun :=
    (((sphereToClosedBall p).continuous.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous (fun b :
        ↥((ContinuousMap.fst : C(ClosedBall (p + 1) × F, ClosedBall (p + 1))) ⁻¹'
          closedBallBoundary p) => b.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (h1.subtype_mk _).prod_mk (continuous_snd.comp continuous_subtype_val)

/-- Relative cohomology of `(ClosedBall (p + 1) × F, S^p × F)` expressed via `H*(F)`. -/
private theorem diskProdRelCohomologyEquiv (p : ℕ) (F : Type) [TopologicalSpace F] (q : ℕ) :
    let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
    let B : Set (ClosedBall (p + 1) × F) := pr₁ ⁻¹' closedBallBoundary p
    (q ≤ p → Subsingleton (RelSingCohomology (ClosedBall (p + 1) × F) B q)) ∧
    (p + 1 ≤ q → Nonempty (RelSingCohomology (ClosedBall (p + 1) × F) B q ≃ₗ[ZMod 2]
      SingCohomology F (q - (p + 1)))) := by
  intro pr₁ B
  let jB : C(↥B, ClosedBall (p + 1) × F) := subtypeIncl B
  let πD : C(ClosedBall (p + 1) × F, F) := ContinuousMap.snd
  let ιD : C(F, ClosedBall (p + 1) × F) :=
    ⟨fun f => (closedBallCenter (p + 1), f), continuous_const.prod_mk continuous_id⟩
  have hπDιD : πD.comp ιD = ContinuousMap.id F := by ext f; rfl
  have hιDπD : ContinuousMap.Homotopy (ιD.comp πD) (ContinuousMap.id (ClosedBall (p + 1) × F)) :=
    prodIdHomotopy (closedBallContractible (p + 1))
  let eB := boundaryProdHomeomorph p F
  let secB : C(F, ↥B) := (eB : C(Sphere p × F, ↥B)).comp (ptIncl p F)
  let rMap : ∀ k : ℕ, SingCohomology ↥B k →ₗ[ZMod 2]
      SingCohomology (ClosedBall (p + 1) × F) k :=
    fun k => (cohomologyMap πD k).comp (cohomologyMap secB k)
  have hr : ∀ k : ℕ, (rMap k).comp (cohomologyMap jB k) = LinearMap.id := by
    intro k
    let eD := cohomologyEquivOfHomotopyEquiv hiBundle πD ιD
      (by rw [hπDιD]; exact ContinuousMap.Homotopy.refl _) hιDπD k
    ext x
    have hsec : (πD.comp jB).comp secB = ContinuousMap.id F := by ext f; rfl
    have h1 : cohomologyMap secB k (cohomologyMap jB k (eD (eD.symm x))) = eD.symm x := by
      change ((cohomologyMap secB k).comp ((cohomologyMap jB k).comp (cohomologyMap πD k)))
        (eD.symm x) = eD.symm x
      rw [← cohomologyMap_comp, ← cohomologyMap_comp, hsec, cohomologyMap_id]; rfl
    change eD (cohomologyMap secB k (cohomologyMap jB k x)) = x
    conv_lhs => rw [← eD.apply_symm_apply x]
    rw [h1, eD.apply_symm_apply]
  rcases relZeroAndSuccOfSplitInj lesBundle B rMap hr with ⟨hsub0, hsucc⟩
  cases q with
  | zero =>
    exact ⟨fun _ => hsub0, fun h => by omega⟩
  | succ r =>
    rcases hsucc r with ⟨eRel⟩
    let eD := cohomologyEquivOfHomotopyEquiv hiBundle πD ιD
      (by rw [hπDιD]; exact ContinuousMap.Homotopy.refl _) hιDπD r
    have hkerEq : LinearMap.ker (rMap r) = LinearMap.ker (cohomologyMap secB r) := by
      ext x
      simp only [LinearMap.mem_ker, rMap, LinearMap.comp_apply]
      exact ⟨fun h => eD.injective (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
    let eCoh : SingCohomology ↥B r ≃ₗ[ZMod 2] SingCohomology (Sphere p × F) r :=
      cohomologyEquivOfHomotopyEquiv hiBundle (eB : C(Sphere p × F, ↥B))
        (eB.symm : C(↥B, Sphere p × F))
        (by
          have h : (eB : C(Sphere p × F, ↥B)).comp (eB.symm : C(↥B, Sphere p × F)) =
              ContinuousMap.id ↥B :=
            ContinuousMap.ext fun b => eB.apply_symm_apply b
          rw [h]; exact ContinuousMap.Homotopy.refl _)
        (by
          have h : (eB.symm : C(↥B, Sphere p × F)).comp (eB : C(Sphere p × F, ↥B)) =
              ContinuousMap.id (Sphere p × F) :=
            ContinuousMap.ext fun q => eB.symm_apply_apply q
          rw [h]; exact ContinuousMap.Homotopy.refl _) r
    let eKer : LinearMap.ker (cohomologyMap secB r) ≃ₗ[ZMod 2] prodKernel p F r :=
      { toFun := fun x => ⟨eCoh x.1, by
          change cohomologyMap (ptIncl p F) r (cohomologyMap (eB : C(Sphere p × F, ↥B)) r x.1) = 0
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
          exact x.2⟩
        map_add' := fun x y => Subtype.ext (map_add eCoh x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul eCoh c x.1)
        invFun := fun y => ⟨eCoh.symm y.1, by
          change cohomologyMap secB r (eCoh.symm y.1) = 0
          dsimp only [secB]
          rw [cohomologyMap_comp, LinearMap.comp_apply]
          have hact : cohomologyMap (eB : C(Sphere p × F, ↥B)) r (eCoh.symm y.1) = y.1 :=
            eCoh.apply_symm_apply y.1
          rw [hact]
          exact y.2⟩
        left_inv := fun x => Subtype.ext (eCoh.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eCoh.apply_symm_apply y.1) }
    let eToK := eRel.trans ((LinearEquiv.ofEq _ _ hkerEq).trans eKer)
    rcases prodKernel_equiv hiBundle lesBundle excBundle p F r with ⟨hvan, heq⟩
    constructor
    · intro hle
      haveI := hvan (by omega)
      exact eToK.injective.subsingleton
    · intro hge
      rcases heq (by omega) with ⟨eK⟩
      have hsub : r - p = r + 1 - (p + 1) := by omega
      rw [← hsub]
      exact ⟨eToK.trans eK⟩

/-- An injective `ZMod 2`-linear map between two spaces linearly equivalent to `ZMod 2`
is bijective. -/
private lemma bijective_of_injective_of_equiv_zmod2 {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Injective f)
    (eV : V ≃ₗ[ZMod 2] ZMod 2) (eW : W ≃ₗ[ZMod 2] ZMod 2) :
    Function.Bijective f := by
  refine ⟨hf, fun w => ?_⟩
  let g : ZMod 2 →ₗ[ZMod 2] ZMod 2 := eW.toLinearMap.comp (f.comp eV.symm.toLinearMap)
  have hg_inj : Function.Injective g := eW.injective.comp (hf.comp eV.symm.injective)
  have hg1 : g 1 = 1 := by
    have hne : g 1 ≠ 0 := by
      intro h0
      have := hg_inj (h0.trans (map_zero g).symm)
      exact one_ne_zero this
    have hor : g 1 = 0 ∨ g 1 = 1 := by
      generalize g 1 = z
      fin_cases z <;> simp
    exact hor.resolve_left hne
  refine ⟨eV.symm (eW w), eW.injective ?_⟩
  change g (eW w) = eW w
  have hlin : g (eW w) = eW w • g 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hlin, hg1, smul_eq_mul, mul_one]

/-- Main theorem proving `DiskProductRelCohomologyStatement`. -/
theorem diskProductRelCohomology : DiskProductRelCohomologyStatement := by
  intro p _hp F _ hF q
  dsimp only
  let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
  let hmap := Set.mapsTo_preimage pr₁ (closedBallBoundary p)
  rcases hF.nonempty with ⟨f₀⟩
  let secF : C(ClosedBall (p + 1), ClosedBall (p + 1) × F) :=
    ⟨fun x => (x, f₀), continuous_id.prod_mk continuous_const⟩
  have hsecMap : Set.MapsTo secF (closedBallBoundary p) (pr₁ ⁻¹' closedBallBoundary p) :=
    fun _ hx => hx
  have hinj : Function.Injective (relCohomologyMap pr₁ hmap q) := by
    intro a b hab
    have hcomp : pr₁.comp secF = ContinuousMap.id (ClosedBall (p + 1)) := by ext x; rfl
    have hleft : (relCohomologyMap secF hsecMap q).comp (relCohomologyMap pr₁ hmap q) =
        LinearMap.id := by
      rw [← relCohomologyMap_comp, relCohomologyMap_congr _ (fun _ hx => hx) hcomp q]
      exact relCohomologyMap_id (closedBallBoundary p) q
    have ha := LinearMap.congr_fun hleft a
    have hb := LinearMap.congr_fun hleft b
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  rcases diskProdRelCohomologyEquiv p F q with ⟨hvan, heq⟩
  refine ⟨hinj, ?_, ?_⟩
  · intro hle
    by_cases hlt : q ≤ p
    · haveI := hvan hlt
      exact ⟨hinj, fun w => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hq : q = p + 1 := by omega
      subst hq
      rcases heq le_rfl with ⟨eTgt⟩
      have eTgtZ : RelSingCohomology (ClosedBall (p + 1) × F)
          (pr₁ ⁻¹' closedBallBoundary p) (p + 1) ≃ₗ[ZMod 2] ZMod 2 := by
        have hsub : p + 1 - (p + 1) = 0 := Nat.sub_self (p + 1)
        rw [hsub] at eTgt
        exact eTgt.trans (singCohomologyZeroEquivOfPathConnected f₀)
      let ePUnit : ClosedBall (p + 1) ≃ₜ ClosedBall (p + 1) × PUnit.{1} :=
        { toFun := fun x => (x, PUnit.unit)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_id.prod_mk continuous_const
          continuous_invFun := continuous_fst }
      let eDom1 := relCohomologyEquivOfHomeomorph
        (A := closedBallBoundary p)
        (B := (ContinuousMap.fst : C(ClosedBall (p + 1) × PUnit.{1}, ClosedBall (p + 1))) ⁻¹'
          closedBallBoundary p)
        ePUnit (fun _ hx => hx) (fun _ hx => hx) (p + 1)
      rcases (diskProdRelCohomologyEquiv p PUnit.{1} (p + 1)).2 le_rfl with ⟨eDom2⟩
      have hsub : p + 1 - (p + 1) = 0 := Nat.sub_self (p + 1)
      rw [hsub] at eDom2
      have eDomZ : RelSingCohomology (ClosedBall (p + 1)) (closedBallBoundary p) (p + 1) ≃ₗ[ZMod 2]
          ZMod 2 :=
        eDom1.symm.trans (eDom2.trans singCohomologyPUnitZeroEquiv)
      exact bijective_of_injective_of_equiv_zmod2 (relCohomologyMap pr₁ hmap (p + 1))
        hinj eDomZ eTgtZ
  · intro hgt hsubF
    rcases heq (by omega) with ⟨eTgt⟩
    haveI : Subsingleton (RelSingCohomology (ClosedBall (p + 1) × F)
        (pr₁ ⁻¹' closedBallBoundary p) q) := eTgt.injective.subsingleton
    exact ⟨hinj, fun w => ⟨0, Subsingleton.elim _ _⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.Basic

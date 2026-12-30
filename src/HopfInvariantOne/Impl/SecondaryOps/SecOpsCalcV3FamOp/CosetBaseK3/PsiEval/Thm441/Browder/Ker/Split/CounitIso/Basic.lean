import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.PrismLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform.Basic

/-!
# Reduction for `M10M_BROWDER_KER_SPLIT_COUNIT_ISO`

Proves `CounitFiberCohomIso` from `CounitSphereExtend` and `CounitSimplexDeformOfSphereExtend`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitIso.Basic

open Classical CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact

private def baseProj {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) : C(HomotopyFiber k b₀, B) where
  toFun p := p.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- Strict simplicial section of `counitLiftFiberMap k b₀`. -/
private noncomputable def sSimplex {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (n : ℕ) (σ : SingSimplex (HomotopyFiber k b₀) n) :
    SingSimplex (HomotopyFiber (k.comp (geomRealCounit B)) b₀) n where
  toFun t :=
    ⟨(geomRealCharSimplex n ((baseProj k b₀).comp σ) t, (σ t).1.2), (σ t).2⟩
  continuous_toFun :=
    ((geomRealCharSimplex n ((baseProj k b₀).comp σ)).continuous.prod_mk
      (continuous_snd.comp (continuous_subtype_val.comp σ.continuous))).subtype_mk _

private lemma sSimplex_face {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) {n : ℕ} (i : Fin (n + 2))
    (σ : SingSimplex (HomotopyFiber k b₀) (n + 1)) :
    (sSimplex k b₀ (n + 1) σ).comp (faceMap i) = sSimplex k b₀ n (σ.comp (faceMap i)) := by
  ext t; apply Subtype.ext; apply Prod.ext
  · change geomRealCharSimplex (n + 1) ((baseProj k b₀).comp σ) (faceMap i t) =
      geomRealCharSimplex n ((baseProj k b₀).comp (σ.comp (faceMap i))) t
    have hnat : geomRealCharSimplex n ((baseProj k b₀).comp (σ.comp (faceMap i))) =
        (geomRealCharSimplex (n + 1) ((baseProj k b₀).comp σ)).comp (faceMap i) :=
      (geomRealUnit (singSimpSet B)).naturality (SimplexCategory.δ i) ((baseProj k b₀).comp σ)
    exact (congrFun (congrArg DFunLike.coe hnat) t).symm
  · rfl

private lemma counit_comp_sSimplex {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (n : ℕ) (σ : SingSimplex (HomotopyFiber k b₀) n) :
    (counitLiftFiberMap k b₀).comp (sSimplex k b₀ n σ) = σ := by
  ext t; rfl

private lemma sSimplex_counit_of_unit {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (n : ℕ)
    (τ : SingSimplex (HomotopyFiber (k.comp (geomRealCounit B)) b₀) n)
    (α : SingSimplex B n)
    (hα : (baseProj (k.comp (geomRealCounit B)) b₀).comp τ = geomRealCharSimplex n α) :
    sSimplex k b₀ n ((counitLiftFiberMap k b₀).comp τ) = τ := by
  have hbase : (baseProj k b₀).comp ((counitLiftFiberMap k b₀).comp τ) = α := by
    ext t
    have ht : (τ t).1.1 = geomRealCharSimplex n α t :=
      congrFun (congrArg DFunLike.coe hα) t
    change geomRealCounit B (τ t).1.1 = α t
    rw [ht]; rfl
  ext t; apply Subtype.ext; apply Prod.ext
  · change geomRealCharSimplex n
        ((baseProj k b₀).comp ((counitLiftFiberMap k b₀).comp τ)) t = (τ t).1.1
    rw [hbase]
    exact (congrFun (congrArg DFunLike.coe hα) t).symm
  · rfl

private noncomputable def sCochain {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (n : ℕ) :
    SingCochain (HomotopyFiber (k.comp (geomRealCounit B)) b₀) n →ₗ[ZMod 2]
      SingCochain (HomotopyFiber k b₀) n where
  toFun φ σ := φ (sSimplex k b₀ n σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coboundary_sCochain {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (n : ℕ)
    (φ : SingCochain (HomotopyFiber (k.comp (geomRealCounit B)) b₀) n) :
    coboundary (HomotopyFiber k b₀) n (sCochain k b₀ n φ) =
      sCochain k b₀ (n + 1) (coboundary (HomotopyFiber (k.comp (geomRealCounit B)) b₀) n φ) := by
  ext σ
  simp only [coboundary, sCochain, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sSimplex_face]

private noncomputable def sCohom {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) :
    ∀ q : ℕ, SingCohomology (HomotopyFiber (k.comp (geomRealCounit B)) b₀) q →ₗ[ZMod 2]
      SingCohomology (HomotopyFiber k b₀) q
  | 0 =>
      { toFun := fun φ => ⟨sCochain k b₀ 0 φ.1, by
          change coboundary _ 0 (sCochain k b₀ 0 φ.1) = 0
          rw [coboundary_sCochain, φ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; ext σ; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext σ; rfl }
  | r + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer _ r))
        ((toCohomologyClass (r + 1)).comp
          ({ toFun := fun φ => ⟨sCochain k b₀ (r + 1) φ.1, by
              change coboundary _ (r + 1) (sCochain k b₀ (r + 1) φ.1) = 0
              rw [coboundary_sCochain, φ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; ext σ; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; ext σ; rfl } :
            LinearMap.ker (coboundary _ (r + 1)) →ₗ[ZMod 2]
              LinearMap.ker (coboundary _ (r + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨sCochain k b₀ r ψ, ?_⟩
          apply Subtype.ext; ext σ
          exact congrFun (coboundary_sCochain k b₀ r ψ) σ)

private lemma sCohom_comp_cohomologyMap {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (q : ℕ) (z : SingCohomology (HomotopyFiber k b₀) q) :
    sCohom k b₀ q (cohomologyMap (counitLiftFiberMap k b₀) q z) = z := by
  cases q with
  | zero =>
    apply Subtype.ext; ext σ
    exact congrArg z.1 (counit_comp_sSimplex k b₀ 0 σ)
  | succ r =>
    induction z using Submodule.Quotient.induction_on with
    | H φ =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
      congr 1

private noncomputable def stdSimplexPt (n : ℕ) : StdSimplex n :=
  ⟨fun (i : Fin (n + 1)) => if i = 0 then (1 : NNReal) else 0, by
    change ∑ i : Fin (n + 1), (if i = (0 : Fin (n + 1)) then (1 : NNReal) else 0) = 1
    simp⟩

private lemma not_range_subset_empty {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : SingSimplex X n) : ¬ Set.range σ ⊆ (∅ : Set X) :=
  fun h => h ⟨stdSimplexPt n, rfl⟩

private lemma sphere0_coord_ne_zero (v : Sphere 0) : v.1 0 ≠ 0 := by
  intro hv0
  have hnorm : ‖v.1‖ = 1 := by
    have h := Metric.mem_sphere.mp v.2
    rwa [dist_zero_right] at h
  have h0 : v.1 = 0 := by ext i; fin_cases i; exact hv0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

private noncomputable def sphere0Neg : Sphere 0 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩

private noncomputable def sphere0Pos : Sphere 0 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩

private noncomputable def intervalToBall1 : C(unitInterval, ClosedBall 1) where
  toFun t :=
    ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1), by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |2 * (t : ℝ) - 1| ≤ 1
      rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp ?_
    exact continuous_pi fun _ =>
      (continuous_const.mul continuous_subtype_val).sub continuous_const

private lemma joined_to_unit_of_sphereExtend {B : Type} [TopologicalSpace B]
    (hExt : CounitSphereExtend) (x : GeomReal (singSimpSet B)) :
    let α₀ : SingSimplex B 0 := ContinuousMap.const (StdSimplex 0) (geomRealCounit B x)
    ∃ _γ : Path x (geomRealCharSimplex 0 α₀ stdSimplex0Pt), True := by
  intro α₀
  set y₀ := geomRealCharSimplex 0 α₀ stdSimplex0Pt
  let g : C(Sphere 0, GeomReal (singSimpSet B)) :=
    { toFun := fun v => if v.1 0 ≤ 0 then x else y₀
      continuous_toFun := by
        refine Continuous.if ?_ continuous_const continuous_const
        intro v hv
        have hclopen : IsClopen {w : Sphere 0 | w.1 0 ≤ 0} := by
          have hcont : Continuous (fun w : Sphere 0 => w.1 0) :=
            (continuous_apply (0 : Fin 1)).comp continuous_subtype_val
          have hcl : IsClosed {w : Sphere 0 | w.1 0 ≤ 0} :=
            (isClosed_Iic (a := (0 : ℝ))).preimage hcont
          have hop : IsOpen {w : Sphere 0 | w.1 0 ≤ 0} := by
            have heq : {w : Sphere 0 | w.1 0 ≤ 0} = {w : Sphere 0 | w.1 0 < 0} := by
              ext w; simp only [Set.mem_setOf_eq]
              exact ⟨fun hle => lt_of_le_of_ne hle (sphere0_coord_ne_zero w), le_of_lt⟩
            rw [heq]
            exact (isOpen_Iio (a := (0 : ℝ))).preimage hcont
          exact ⟨hcl, hop⟩
        rw [hclopen.frontier_eq] at hv
        exact hv.elim }
  let G : C(ClosedBall 1, B) := ContinuousMap.const (ClosedBall 1) (geomRealCounit B x)
  have hG : ∀ v : Sphere 0, G (sphereToClosedBall 0 v) = geomRealCounit B (g v) := by
    intro v
    change geomRealCounit B x = geomRealCounit B (if v.1 0 ≤ 0 then x else y₀)
    split_ifs <;> rfl
  obtain ⟨H, hH⟩ := hExt 0 g G hG
  have hneg : intervalToBall1 0 = sphereToClosedBall 0 sphere0Neg := by
    apply Subtype.ext; ext i; fin_cases i; change 2 * (0 : ℝ) - 1 = -1; ring
  have hpos : intervalToBall1 1 = sphereToClosedBall 0 sphere0Pos := by
    apply Subtype.ext; ext i; fin_cases i; change 2 * (1 : ℝ) - 1 = 1; ring
  refine ⟨⟨H.comp intervalToBall1, ?_, ?_⟩, trivial⟩
  · change H (intervalToBall1 0) = x
    rw [hneg, hH sphere0Neg]; change (if (-1 : ℝ) ≤ 0 then x else y₀) = x; norm_num
  · change H (intervalToBall1 1) = y₀
    rw [hpos, hH sphere0Pos]; change (if (1 : ℝ) ≤ 0 then x else y₀) = y₀; norm_num

private lemma counit_surj_zero {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (hExt : CounitSphereExtend) (k : C(B, F)) (b₀ : F)
    (w : SingCohomology (HomotopyFiber (k.comp (geomRealCounit B)) b₀) 0) :
    cohomologyMap (counitLiftFiberMap k b₀) 0 (sCohom k b₀ 0 w) = w := by
  let E' := HomotopyFiber (k.comp (geomRealCounit B)) b₀
  let ψ : LinearMap.ker (coboundary E' 0) :=
    w + cohomologyMap (counitLiftFiberMap k b₀) 0 (sCohom k b₀ 0 w)
  have hψ_unit : ∀ (τ : SingSimplex E' 0) (α : SingSimplex B 0),
      (baseProj (k.comp (geomRealCounit B)) b₀).comp τ = geomRealCharSimplex 0 α →
        ψ.1 τ = 0 := by
    intro τ α hα
    change w.1 τ + w.1 (sSimplex k b₀ 0 ((counitLiftFiberMap k b₀).comp τ)) = 0
    rw [sSimplex_counit_of_unit k b₀ 0 τ α hα]
    exact CharTwo.add_self_eq_zero _
  have hψ0 : ψ = 0 := by
    apply Subtype.ext; ext σ
    obtain ⟨γ, _⟩ := joined_to_unit_of_sphereExtend hExt (σ stdSimplex0Pt).1.1
    let Hbase : C(unitInterval × StdSimplex 0, GeomReal (singSimpSet B)) :=
      γ.toContinuousMap.comp ContinuousMap.fst
    have hH0 : ∀ t : StdSimplex 0, Hbase (0, t) = (σ t).1.1 := by
      intro t; rw [stdSimplex0_eq t]; exact γ.source
    let Hlift := liftHomotopy (k.comp (geomRealCounit B)) b₀ σ Hbase hH0
    let x' : E' := Hlift (1, stdSimplex0Pt)
    let p : Path (σ stdSimplex0Pt) x' :=
      ⟨{ toFun := fun s => Hlift (s, stdSimplex0Pt)
         continuous_toFun := Hlift.continuous.comp (continuous_id.prod_mk continuous_const) },
       liftHomotopy_zero (k.comp (geomRealCounit B)) b₀ σ Hbase hH0 stdSimplex0Pt, rfl⟩
    have hδ : coboundary E' 0 ψ.1 (pathToSimplex1 p) = 0 := congrFun ψ.2 (pathToSimplex1 p)
    change ∑ i : Fin 2, ψ.1 ((pathToSimplex1 p).comp (faceMap i)) = 0 at hδ
    rw [Fin.sum_univ_two, pathToSimplex1_face0, pathToSimplex1_face1] at hδ
    have hσ_eq : ContinuousMap.const (StdSimplex 0) (σ stdSimplex0Pt) = σ := by
      ext t; rw [stdSimplex0_eq t]; rfl
    have hx'_zero : ψ.1 (ContinuousMap.const (StdSimplex 0) x') = 0 := by
      refine hψ_unit (ContinuousMap.const (StdSimplex 0) x')
        (ContinuousMap.const (StdSimplex 0) (geomRealCounit B (σ stdSimplex0Pt).1.1)) ?_
      ext t; rw [stdSimplex0_eq t]; exact γ.target
    rw [hσ_eq, hx'_zero, zero_add] at hδ
    exact hδ
  have hsub : cohomologyMap (counitLiftFiberMap k b₀) 0 (sCohom k b₀ 0 w) = -w :=
    eq_neg_of_add_eq_zero_right hψ0
  rw [hsub]; apply Subtype.ext; ext σ; exact CharTwo.neg_eq _

private lemma counit_surj_succ {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (hDef : CounitSimplexDeform) (k : C(B, F)) (b₀ : F) (r : ℕ)
    (w : SingCohomology (HomotopyFiber (k.comp (geomRealCounit B)) b₀) (r + 1)) :
    cohomologyMap (counitLiftFiberMap k b₀) (r + 1) (sCohom k b₀ (r + 1) w) = w := by
  let E' := HomotopyFiber (k.comp (geomRealCounit B)) b₀
  induction w using Submodule.Quotient.induction_on with
  | H φ =>
    let ψ : LinearMap.ker (coboundary E' (r + 1)) :=
      ⟨φ.1 + cochainPullback (counitLiftFiberMap k b₀) (r + 1) (sCochain k b₀ (r + 1) φ.1), by
        change coboundary E' (r + 1)
            (φ.1 + cochainPullback (counitLiftFiberMap k b₀) (r + 1) (sCochain k b₀ (r + 1) φ.1)) = 0
        rw [map_add, φ.2, zero_add, coboundary_pullback, coboundary_sCochain, φ.2,
          map_zero, map_zero]⟩
    have hψ_unit : ∀ (τ : SingSimplex E' (r + 1)) (α : SingSimplex B (r + 1)),
        (baseProj (k.comp (geomRealCounit B)) b₀).comp τ = geomRealCharSimplex (r + 1) α →
          ψ.1 τ = 0 := by
      intro τ α hα
      change φ.1 τ + φ.1 (sSimplex k b₀ (r + 1) ((counitLiftFiberMap k b₀).comp τ)) = 0
      rw [sSimplex_counit_of_unit k b₀ (r + 1) τ α hα]
      exact CharTwo.add_self_eq_zero _
    have hψ_mem : ψ ∈ LinearMap.range (coboundaryToKer E' r) := by
      by_contra hnot
      let ψ_rel : LinearMap.ker (relCoboundary E' ∅ (r + 1)) :=
        ⟨⟨ψ.1, fun σ hσ => (not_range_subset_empty σ hσ).elim⟩, Subtype.ext ψ.2⟩
      have hnot_rel : ψ_rel ∉ LinearMap.range (relCoboundaryToKer E' ∅ r) := by
        rintro ⟨β, hβ⟩
        exact hnot ⟨β.1, Subtype.ext (congrArg (fun x => x.1.1) hβ)⟩
      obtain ⟨S, hS, hsum⟩ := exists_relMod2Cycle_eval_ne_zero (∅ : Set E') r ψ_rel hnot_rel
      let bp := baseProj (k.comp (geomRealCounit B)) b₀
      let S_base : Finset (SingSimplex (GeomReal (singSimpSet B)) (r + 1)) :=
        S.image (fun σ => bp.comp σ)
      obtain ⟨α_base, H_base, H_face_base, hB0, hB1, hBcompat⟩ := hDef r S_base
      let H_E : SingSimplex E' (r + 1) → C(unitInterval × StdSimplex (r + 1), E') := fun σ =>
        if h : ∀ t, H_base (bp.comp σ) (0, t) = (σ t).1.1 then
          liftHomotopy (k.comp (geomRealCounit B)) b₀ σ (H_base (bp.comp σ)) h
        else σ.comp ContinuousMap.snd
      let H_face_E : SingSimplex E' r → C(unitInterval × StdSimplex r, E') := fun τ =>
        if h : ∀ t, H_face_base (bp.comp τ) (0, t) = (τ t).1.1 then
          liftHomotopy (k.comp (geomRealCounit B)) b₀ τ (H_face_base (bp.comp τ)) h
        else τ.comp ContinuousMap.snd
      let τ_top : SingSimplex E' (r + 1) → SingSimplex E' (r + 1) := fun σ =>
        (H_E σ).comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))
      have hHE0 : ∀ σ ∈ S, ∀ t, H_E σ (0, t) = σ t := by
        intro σ hσ t
        have h0 : ∀ u, H_base (bp.comp σ) (0, u) = (σ u).1.1 :=
          hB0 (bp.comp σ) (Finset.mem_image_of_mem _ hσ)
        simp only [H_E, dif_pos h0]; exact liftHomotopy_zero _ _ _ _ h0 t
      have hHEcompat : ∀ σ ∈ S, ∀ (j : Fin (r + 2)) (s : unitInterval) (t : StdSimplex r),
          H_E σ (s, faceMap j t) = H_face_E (σ.comp (faceMap j)) (s, t) := by
        intro σ hσ j s t
        have hmem := Finset.mem_image_of_mem (fun x => bp.comp x) hσ
        have h0 : ∀ u, H_base (bp.comp σ) (0, u) = (σ u).1.1 := hB0 (bp.comp σ) hmem
        have h0f : ∀ u, H_face_base (bp.comp (σ.comp (faceMap j))) (0, u) =
            ((σ.comp (faceMap j)) u).1.1 := by
          intro u
          have hc := hBcompat (bp.comp σ) hmem j 0 u
          change H_face_base ((bp.comp σ).comp (faceMap j)) (0, u) = (σ (faceMap j u)).1.1
          rw [← hc]; exact h0 (faceMap j u)
        simp only [H_E, dif_pos h0, H_face_E, dif_pos h0f]
        exact liftHomotopy_face (k.comp (geomRealCounit B)) b₀ σ
          (H_base (bp.comp σ)) (H_face_base (bp.comp (σ.comp (faceMap j)))) j h0 h0f
          (fun s' u' => hBcompat (bp.comp σ) hmem j s' u') s t
      have heq := prism_cycle_eval_eq (∅ : Set E') (ContinuousMap.id E') r S hS
        τ_top H_E H_face_E hHE0 (fun _ _ _ => rfl) hHEcompat
        (fun τ hτ => (not_range_subset_empty τ hτ).elim) ψ_rel
      have htop_zero : (∑ σ ∈ S, ψ_rel.1.1 ((ContinuousMap.id E').comp (τ_top σ))) = 0 := by
        apply Finset.sum_eq_zero; intro σ hσ
        have hmem := Finset.mem_image_of_mem (fun x => bp.comp x) hσ
        have h0 : ∀ u, H_base (bp.comp σ) (0, u) = (σ u).1.1 := hB0 (bp.comp σ) hmem
        refine hψ_unit (τ_top σ) (α_base (bp.comp σ)) ?_
        ext t
        change (H_E σ (1, t)).1.1 = geomRealCharSimplex (r + 1) (α_base (bp.comp σ)) t
        simp only [H_E, dif_pos h0, liftHomotopy, ContinuousMap.coe_mk]
        exact hB1 (bp.comp σ) hmem t
      rw [htop_zero] at heq; exact hsum heq.symm
    let w₀ : SingCohomology (HomotopyFiber (k.comp (geomRealCounit B)) b₀) (r + 1) :=
      Submodule.Quotient.mk φ
    have hadd : w₀ + cohomologyMap (counitLiftFiberMap k b₀) (r + 1) (sCohom k b₀ (r + 1) w₀) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hψ_mem
    have hsub : cohomologyMap (counitLiftFiberMap k b₀) (r + 1) (sCohom k b₀ (r + 1) w₀) = -w₀ :=
      eq_neg_of_add_eq_zero_right hadd
    rw [hsub]
    change Submodule.Quotient.mk (-φ) = Submodule.Quotient.mk φ
    congr 1; apply Subtype.ext; ext σ; exact CharTwo.neg_eq _

/-- Main theorem for `M10M_BROWDER_KER_SPLIT_COUNIT_ISO`. -/
theorem counitFiberCohomIso : CounitFiberCohomIso := by
  have hExt : CounitSphereExtend :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Basic.counitSphereExtend
  have hDef : CounitSimplexDeform :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform.Basic.counitSimplexDeformOfSphereExtend hExt
  intro B F _ _ k b₀ q
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ h
    have h' := congrArg (sCohom k b₀ q) h
    rwa [sCohom_comp_cohomologyMap, sCohom_comp_cohomologyMap] at h'
  · intro w
    refine ⟨sCohom k b₀ q w, ?_⟩
    cases q with
    | zero => exact counit_surj_zero hExt k b₀ w
    | succ r => exact counit_surj_succ hDef k b₀ r w

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitIso.Basic

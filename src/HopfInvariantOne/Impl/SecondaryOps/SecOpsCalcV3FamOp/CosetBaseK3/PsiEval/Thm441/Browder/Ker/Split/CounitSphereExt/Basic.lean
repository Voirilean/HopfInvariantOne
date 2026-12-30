import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.FinSubcomplex.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Basic

/-!
# Reduction of `M10M_BROWDER_KER_SPLIT_COUNIT_SPHERE_EXT`

Assembles `CounitSphereExtend` from the three independent child theorems:
1. `compactFactorsThroughFiniteSimpSet`
2. `finiteSimpSetSubdivComplex`
3. `simplicialApproxSphere`
via radial collar pasting and the `|-| ⊣ Sing` adjunction.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

private theorem simpMap_ext {S T : SimpSet} {f g : SimpMap S T}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f
  cases g
  congr 1
  funext n x
  exact h n x

private def simpMapComp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) :
    SimpMap S U where
  toFun n x := g.toFun n (f.toFun n x)
  naturality α x := by
    dsimp only
    rw [f.naturality α x, g.naturality α (f.toFun _ x)]

private theorem geomRealMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T)
    (z : GeomReal S) :
    geomRealMap (simpMapComp g f) z = geomRealMap g (geomRealMap f z) := by
  refine Quot.inductionOn z ?_
  intro p
  simp only [geomRealMap, ContinuousMap.coe_mk, simpMapComp]

private noncomputable def collarPasteFun {Y : Type*} [TopologicalSpace Y] {j : ℕ}
    (inner : C(ClosedBall (j + 1), Y))
    (outer : C(unitInterval × Sphere j, Y))
    (y : ClosedBall (j + 1)) : Y :=
  if h : ‖y.1‖ ≤ (1 / 2 : ℝ) then
    inner ⟨(2 : ℝ) • y.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith⟩
  else
    let r : ℝ := ‖y.1‖
    have hr : (1 / 2 : ℝ) < r := lt_of_not_ge h
    have hr_pos : 0 < r := by linarith
    have hr_le : r ≤ 1 := by
      have hy := y.2
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact hy
    let t : unitInterval := ⟨2 * r - 1, ⟨by linarith, by linarith⟩⟩
    let u : Sphere j := ⟨r⁻¹ • y.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'⟩
    outer (t, u)

private theorem continuous_collarPasteFun {Y : Type*} [TopologicalSpace Y] {j : ℕ}
    (inner : C(ClosedBall (j + 1), Y))
    (outer : C(unitInterval × Sphere j, Y))
    (hmatch : ∀ x : Sphere j, inner (sphereToClosedBall j x) = outer (0, x)) :
    Continuous (collarPasteFun inner outer) := by
  let A : Set (ClosedBall (j + 1)) := {y | ‖y.1‖ ≤ (1 / 2 : ℝ)}
  let B : Set (ClosedBall (j + 1)) := {y | (1 / 2 : ℝ) ≤ ‖y.1‖}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hA_cont : Continuous (A.restrict (collarPasteFun inner outer)) := by
    have hfun : A.restrict (collarPasteFun inner outer) =
        fun y : A => inner ⟨(2 : ℝ) • y.1.1, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
          have hy : ‖y.1.1‖ ≤ (1 / 2 : ℝ) := y.2
          linarith⟩ := by
      funext y
      simp only [Set.restrict_apply, collarPasteFun]
      exact dif_pos y.2
    rw [hfun]
    exact inner.continuous.comp
      ((continuous_const.smul (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hB_cont : Continuous (B.restrict (collarPasteFun inner outer)) := by
    let tB : B → unitInterval := fun y =>
      have hr : (1 / 2 : ℝ) ≤ ‖y.1.1‖ := y.2
      have hr_le : ‖y.1.1‖ ≤ 1 := by
        have hy := y.1.2
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        exact hy
      ⟨2 * ‖y.1.1‖ - 1, ⟨by linarith, by linarith⟩⟩
    let uB : B → Sphere j := fun y =>
      have hr : (1 / 2 : ℝ) ≤ ‖y.1.1‖ := y.2
      have hr_pos : 0 < ‖y.1.1‖ := by linarith
      ⟨‖y.1.1‖⁻¹ • y.1.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact inv_mul_cancel₀ hr_pos.ne'⟩
    have hfun : B.restrict (collarPasteFun inner outer) = fun y : B => outer (tB y, uB y) := by
      funext y
      simp only [Set.restrict_apply, collarPasteFun, tB, uB]
      by_cases h : ‖y.1.1‖ ≤ (1 / 2 : ℝ)
      · rw [dif_pos h]
        have heq : ‖y.1.1‖ = (1 / 2 : ℝ) := le_antisymm h y.2
        let x : Sphere j := ⟨(2 : ℝ) • y.1.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), heq]
          norm_num⟩
        have h1 : (⟨(2 : ℝ) • y.1.1, _⟩ : ClosedBall (j + 1)) = sphereToClosedBall j x := rfl
        rw [h1, hmatch x]
        congr 1
        apply Prod.ext
        · apply Subtype.ext
          change (0 : ℝ) = 2 * ‖y.1.1‖ - 1
          rw [heq]; norm_num
        · apply Subtype.ext
          change (2 : ℝ) • y.1.1 = ‖y.1.1‖⁻¹ • y.1.1
          rw [heq]; norm_num
      · rw [dif_neg h]
    rw [hfun]
    have hnorm : Continuous (fun y : B => ‖y.1.1‖) :=
      continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hnorm_ne : ∀ y : B, ‖y.1.1‖ ≠ 0 := by
      intro y
      have hy : (1 / 2 : ℝ) ≤ ‖y.1.1‖ := y.2
      linarith
    have ht : Continuous tB :=
      ((continuous_const.mul hnorm).sub continuous_const).subtype_mk _
    have hu : Continuous uB :=
      ((hnorm.inv₀ hnorm_ne).smul (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact outer.continuous.comp (ht.prod_mk hu)
  rw [continuous_iff_isClosed]
  intro U hU
  have hpre : collarPasteFun inner outer ⁻¹' U =
      (Subtype.val '' (A.restrict (collarPasteFun inner outer) ⁻¹' U)) ∪
      (Subtype.val '' (B.restrict (collarPasteFun inner outer) ⁻¹' U)) := by
    ext y
    constructor
    · intro hy
      rcases le_total ‖y.1‖ (1 / 2 : ℝ) with hA | hB
      · exact Or.inl ⟨⟨y, hA⟩, hy, rfl⟩
      · exact Or.inr ⟨⟨y, hB⟩, hy, rfl⟩
    · rintro (⟨⟨z, _⟩, hz, rfl⟩ | ⟨⟨z, _⟩, hz, rfl⟩)
      · exact hz
      · exact hz
  rw [hpre]
  exact (hA_closed.isClosedMap_subtype_val _ (hU.preimage hA_cont)).union
    (hB_closed.isClosedMap_subtype_val _ (hU.preimage hB_cont))

private noncomputable def collarPaste {Y : Type*} [TopologicalSpace Y] {j : ℕ}
    (inner : C(ClosedBall (j + 1), Y))
    (outer : C(unitInterval × Sphere j, Y))
    (hmatch : ∀ x : Sphere j, inner (sphereToClosedBall j x) = outer (0, x)) :
    C(ClosedBall (j + 1), Y) :=
  ⟨collarPasteFun inner outer, continuous_collarPasteFun inner outer hmatch⟩

private theorem collarPaste_boundary {Y : Type*} [TopologicalSpace Y] {j : ℕ}
    (inner : C(ClosedBall (j + 1), Y))
    (outer : C(unitInterval × Sphere j, Y))
    (hmatch : ∀ x : Sphere j, inner (sphereToClosedBall j x) = outer (0, x))
    (x : Sphere j) :
    collarPaste inner outer hmatch (sphereToClosedBall j x) = outer (1, x) := by
  have hx : ‖(sphereToClosedBall j x).1‖ = 1 := by
    have h := x.2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hnot : ¬ ‖(sphereToClosedBall j x).1‖ ≤ (1 / 2 : ℝ) := by linarith
  simp only [collarPaste, ContinuousMap.coe_mk, collarPasteFun, dif_neg hnot]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change 2 * ‖(sphereToClosedBall j x).1‖ - 1 = 1
    rw [hx]; norm_num
  · apply Subtype.ext
    change ‖(sphereToClosedBall j x).1‖⁻¹ • x.1 = x.1
    rw [hx, inv_one, one_smul]

theorem counitSphereExtend : CounitSphereExtend := by
  intro B _ j g G hG
  haveI : CompactSpace (Sphere j) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)
  obtain ⟨A, hA_fin, ιA, gA, hgA⟩ :=
    FinSubcomplex.Basic.compactFactorsThroughFiniteSimpSet g
  obtain ⟨K, b, d, ⟨Hdb⟩⟩ :=
    Sd2Complex.Basic.finiteSimpSetSubdivComplex A hA_fin
  obtain ⟨T, L, ι, e, eL, he, ψ, ⟨Hψ⟩⟩ :=
    SimpApprox.Basic.simplicialApproxSphere j K (b.comp gA)
  let φ : SimpMap L (singSimpSet B) := simpMapComp ιA (simpMapComp d ψ)
  have h1 : g.Homotopy (((geomRealMap ιA).comp (geomRealMap d)).comp (b.comp gA)) :=
    { toFun := fun p => geomRealMap ιA (Hdb.symm (p.1, gA p.2))
      continuous_toFun := (geomRealMap ιA).continuous.comp
        (Hdb.symm.continuous.comp (continuous_fst.prod_mk (gA.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        change geomRealMap ιA (Hdb.symm (0, gA x)) = g x
        rw [Hdb.symm.apply_zero, ContinuousMap.id_apply, ← hgA]
        rfl
      map_one_left := fun x => by
        change geomRealMap ιA (Hdb.symm (1, gA x)) = geomRealMap ιA (geomRealMap d (b (gA x)))
        rw [Hdb.symm.apply_one]
        rfl }
  have h2 : (((geomRealMap ιA).comp (geomRealMap d)).comp (b.comp gA)).Homotopy
      ((geomRealMap φ).comp (eL : C(Sphere j, GeomReal L))) :=
    { toFun := fun p => geomRealMap ιA (geomRealMap d (Hψ (p.1, p.2)))
      continuous_toFun := (geomRealMap ιA).continuous.comp
        ((geomRealMap d).continuous.comp Hψ.continuous)
      map_zero_left := fun x => by
        change geomRealMap ιA (geomRealMap d (Hψ (0, x))) =
          geomRealMap ιA (geomRealMap d (b (gA x)))
        rw [Hψ.apply_zero]
        rfl
      map_one_left := fun x => by
        change geomRealMap ιA (geomRealMap d (Hψ (1, x))) = geomRealMap φ (eL x)
        rw [Hψ.apply_one]
        change geomRealMap ιA (geomRealMap d (geomRealMap ψ (eL x))) = geomRealMap φ (eL x)
        rw [← geomRealMap_comp d ψ (eL x), ← geomRealMap_comp ιA (simpMapComp d ψ) (eL x)] }
  let H0 : g.Homotopy ((geomRealMap φ).comp (eL : C(Sphere j, GeomReal L))) := h1.trans h2
  let F : C(ClosedBall (j + 1), B) :=
    collarPaste G ((geomRealCounit B).comp H0.toContinuousMap) (fun x => by
      rw [hG x]
      change geomRealCounit B (g x) = geomRealCounit B (H0 (0, x))
      rw [H0.apply_zero])
  have hF_bdry : ∀ x : Sphere j,
      F (sphereToClosedBall j x) = geomRealCounit B (geomRealMap φ (eL x)) := by
    intro x
    rw [collarPaste_boundary]
    change geomRealCounit B (H0 (1, x)) = geomRealCounit B (geomRealMap φ (eL x))
    rw [H0.apply_one]
    rfl
  let F' : C(GeomReal T, B) := F.comp (e.symm : C(GeomReal T, ClosedBall (j + 1)))
  let Φ : SimpMap T (singSimpSet B) :=
    { toFun := fun k τ => F'.comp ((geomRealUnit T).toFun k τ)
      naturality := fun {m n} α τ => by
        have hnat := (geomRealUnit T).naturality α τ
        show F'.comp ((geomRealUnit T).toFun m (T.map α τ)) =
          (singSimpSet B).map α (F'.comp ((geomRealUnit T).toFun n τ))
        rw [hnat]
        rfl }
  have hΦ_comp : simpMapComp Φ ι = φ := by
    apply simpMap_ext
    intro k σ
    apply ContinuousMap.ext
    intro t
    let s : SingSimplex (GeomReal T) k := (geomRealUnit T).toFun k (ι.toFun k σ)
    let φσ : SingSimplex B k := φ.toFun k σ
    let zL : GeomReal L := Quot.mk (GeomRealRel L) ⟨⟨k, σ⟩, t⟩
    have hzL : s t = geomRealMap ι zL := rfl
    change F (e.symm (s t)) = φσ t
    rw [hzL]
    let x : Sphere j := eL.symm zL
    have hx : eL x = zL := eL.apply_symm_apply zL
    have he' : e.symm (geomRealMap ι zL) = sphereToClosedBall j x := by
      rw [← hx, ← he x, e.symm_apply_apply]
    rw [he', hF_bdry x, hx]
    simp only [geomRealCounit, geomRealMap, ContinuousMap.coe_mk, zL, φσ]
  let H_inner : C(ClosedBall (j + 1), GeomReal (singSimpSet B)) :=
    (geomRealMap Φ).comp (e : C(ClosedBall (j + 1), GeomReal T))
  have hH_inner_bdry : ∀ x : Sphere j,
      H_inner (sphereToClosedBall j x) = H0.symm (0, x) := by
    intro x
    change geomRealMap Φ (e (sphereToClosedBall j x)) = H0.symm (0, x)
    rw [he x, ← geomRealMap_comp Φ ι (eL x), hΦ_comp, H0.symm.apply_zero]
    rfl
  refine ⟨collarPaste H_inner H0.symm.toContinuousMap hH_inner_bdry, ?_⟩
  intro x
  rw [collarPaste_boundary]
  exact H0.symm.apply_one x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Basic

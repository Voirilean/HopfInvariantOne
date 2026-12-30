import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Gluing and Fiber-Path Helpers for `M10M_BROWDER_KER_SPLIT_COUNIT_DEFORM`

Provides:
1. `geomRealCounit_charSimplex` and `geomRealCharSimplex_faceMap`.
2. `gluePrismBoundaryTop`: generalized prism boundary gluing on `∂(Δ^{p+1} × I) ≃ₜ S^{p+1}`
   with an arbitrary top simplex `s1` at `s = 1`.
3. `fiber_path_of_sphereExtend`: joining two points in the same `geomRealCounit` fiber
   by a path using `CounitSphereExtend` at `j = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

lemma geomRealCounit_charSimplex {B : Type} [TopologicalSpace B] (n : ℕ)
    (σ : SingSimplex B n) (t : StdSimplex n) :
    geomRealCounit B (geomRealCharSimplex n σ t) = σ t :=
  rfl

lemma geomRealCharSimplex_faceMap {B : Type} [TopologicalSpace B] {p : ℕ}
    (σ : SingSimplex B (p + 1)) (i : Fin (p + 2)) (u : StdSimplex p) :
    geomRealCharSimplex (p + 1) σ (faceMap i u) =
      geomRealCharSimplex p (σ.comp (faceMap i)) u :=
  (Quot.sound (@GeomRealRel.glue (singSimpSet B) p (p + 1) (SimplexCategory.δ i) σ u)).symm

/-- Generalized prism boundary gluing on `∂(Δ^{p+1} × I) ≃ₜ S^{p+1}` allowing an arbitrary
top simplex `s1` at `s = 1`. -/
noncomputable def gluePrismBoundaryTop {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (s0 s1 : SingSimplex Y (p + 1))
    (H_face : Fin (p + 2) → C(unitInterval × StdSimplex p, Y))
    (h0 : ∀ i u, H_face i (0, u) = s0 (faceMap i u))
    (h1 : ∀ i u, H_face i (1, u) = s1 (faceMap i u))
    (hcompat : ∀ (i j : Fin (p + 2)) (s : unitInterval) (t : StdSimplex (p + 1))
      (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
      H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩)) :
    { G : C(Sphere (p + 1), Y) //
      (∀ t : StdSimplex (p + 1),
        G ⟨(simplexPrismHomeo p (t, 0)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
          exact Or.inr (Or.inl rfl)⟩ = s0 t) ∧
      (∀ t : StdSimplex (p + 1),
        G ⟨(simplexPrismHomeo p (t, 1)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
          exact Or.inr (Or.inr rfl)⟩ = s1 t) ∧
      (∀ (i : Fin (p + 2)) (s : unitInterval) (u : StdSimplex p),
        G ⟨(simplexPrismHomeo p (faceMap i u, s)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
          exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩ = H_face i (s, u)) } := by
  let inv : C(Sphere (p + 1), StdSimplex (p + 1) × unitInterval) :=
    ((simplexPrismHomeo p).symm : C(ClosedBall (p + 2), StdSimplex (p + 1) × unitInterval)).comp
      (sphereToClosedBall (p + 1))
  let C : Option (Option (Fin (p + 2))) → Set (Sphere (p + 1))
    | none => { x | (inv x).2 = 0 }
    | some none => { x | (inv x).2 = 1 }
    | some (some i) => { x | ((inv x).1.1 i : ℝ) = 0 }
  have hcover : ∀ x : Sphere (p + 1), ∃ idx, x ∈ C idx := by
    intro x
    have hnorm : ‖(simplexPrismHomeo p (inv x)).1‖ = 1 := by
      have : simplexPrismHomeo p (inv x) = sphereToClosedBall (p + 1) x :=
        (simplexPrismHomeo p).apply_symm_apply _
      rw [this]
      have hx := Metric.mem_sphere.mp x.2
      rwa [dist_zero_right] at hx
    rcases (simplexPrismHomeo_boundary_iff (inv x)).mp hnorm with ⟨i, hi⟩ | h0' | h1'
    · exact ⟨some (some i), hi⟩
    · exact ⟨none, h0'⟩
    · exact ⟨some none, h1'⟩
  let piece : ∀ idx, C(C idx, Y)
    | none => s0.comp (ContinuousMap.fst.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩))
    | some none => s1.comp (ContinuousMap.fst.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩))
    | some (some i) =>
        (H_face i).comp (ContinuousMap.prodMk
          (ContinuousMap.snd.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩))
          ((faceUnmap i).comp ⟨fun x => ⟨(inv x.1).1, x.2⟩,
            (continuous_fst.comp (inv.continuous.comp continuous_subtype_val)).subtype_mk _⟩))
  have hclosed : ∀ idx, IsClosed (C idx) := by
    rintro (_ | _ | i)
    · exact isClosed_eq (continuous_snd.comp inv.continuous) continuous_const
    · exact isClosed_eq (continuous_snd.comp inv.continuous) continuous_const
    · exact isClosed_eq
        (NNReal.continuous_coe.comp ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_fst.comp inv.continuous))))
        continuous_const
  have hpiece_eq : ∀ idx₁ idx₂ (x : Sphere (p + 1)) (h₁ : x ∈ C idx₁) (h₂ : x ∈ C idx₂),
      piece idx₁ ⟨x, h₁⟩ = piece idx₂ ⟨x, h₂⟩ := by
    rintro (_ | _ | i) (_ | _ | j) x h₁ h₂
    · rfl
    · exfalso; exact zero_ne_one (h₁.symm.trans h₂)
    · change s0 (inv x).1 = H_face j ((inv x).2, faceUnmap j ⟨(inv x).1, h₂⟩)
      rw [h₁, h0, faceMap_faceUnmap]
    · exfalso; exact zero_ne_one (h₂.symm.trans h₁)
    · rfl
    · change s1 (inv x).1 = H_face j ((inv x).2, faceUnmap j ⟨(inv x).1, h₂⟩)
      rw [h₁, h1, faceMap_faceUnmap]
    · change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, h₁⟩) = s0 (inv x).1
      rw [h₂, h0, faceMap_faceUnmap]
    · change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, h₁⟩) = s1 (inv x).1
      rw [h₂, h1, faceMap_faceUnmap]
    · exact hcompat i j (inv x).2 (inv x).1 h₁ h₂
  let res := glueFiniteClosedCover C hclosed hcover piece hpiece_eq
  refine ⟨res.1, ?_, ?_, ?_⟩
  · intro t
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (t, 0)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
      exact Or.inr (Or.inl rfl)⟩
    have hinv : inv x = (t, 0) := (simplexPrismHomeo p).symm_apply_apply (t, 0)
    rw [res.2 none x (by change (inv x).2 = 0; rw [hinv])]
    change s0 (inv x).1 = s0 t; rw [hinv]
  · intro t
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (t, 1)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
      exact Or.inr (Or.inr rfl)⟩
    have hinv : inv x = (t, 1) := (simplexPrismHomeo p).symm_apply_apply (t, 1)
    rw [res.2 (some none) x (by change (inv x).2 = 1; rw [hinv])]
    change s1 (inv x).1 = s1 t; rw [hinv]
  · intro i s u
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (faceMap i u, s)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
      exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩
    have hinv : inv x = (faceMap i u, s) := (simplexPrismHomeo p).symm_apply_apply (faceMap i u, s)
    have hi : ((inv x).1.1 i : ℝ) = 0 := by rw [hinv]; exact faceMap_coord_self i u
    rw [res.2 (some (some i)) x hi]
    change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, hi⟩) = H_face i (s, u)
    have h1' : (inv x).2 = s := by rw [hinv]
    have hsub : (⟨(inv x).1, hi⟩ : { t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }) =
        ⟨faceMap i u, faceMap_coord_self i u⟩ := Subtype.ext (congrArg Prod.fst hinv)
    rw [h1', hsub, faceUnmap_faceMap]

/-- Any two points of `|Sing(B)|` in the same fiber of `geomRealCounit B` are joined by a
continuous path `I → |Sing(B)|`, assuming `CounitSphereExtend`. -/
lemma fiber_path_of_sphereExtend {B : Type} [TopologicalSpace B]
    (hExt : CounitSphereExtend) (x0 x1 : GeomReal (singSimpSet B))
    (hfiber : geomRealCounit B x0 = geomRealCounit B x1) :
    ∃ γ : C(unitInterval, GeomReal (singSimpSet B)), γ 0 = x0 ∧ γ 1 = x1 := by
  let C : Bool → Set (Sphere 0)
    | false => { x | x.1 0 ≤ 0 }
    | true => { x | 0 ≤ x.1 0 }
  have hclosed : ∀ b, IsClosed (C b) := by
    intro b; cases b
    · exact isClosed_le ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
        continuous_const
    · exact isClosed_le continuous_const
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
  have hcover : ∀ x : Sphere 0, ∃ b, x ∈ C b := by
    intro x
    rcases le_total (x.1 0) 0 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hne0 : ∀ x : Sphere 0, x.1 0 ≠ 0 := by
    intro x hx0
    have hnorm : ‖x.1‖ = 1 := by
      have hx := Metric.mem_sphere.mp x.2
      rwa [dist_zero_right] at hx
    have hzero : x.1 = 0 := by
      ext i; fin_cases i; exact hx0
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let piece : ∀ b, C(C b, GeomReal (singSimpSet B))
    | false => ContinuousMap.const _ x0
    | true => ContinuousMap.const _ x1
  have hagree : ∀ b₁ b₂ (x : Sphere 0) (h₁ : x ∈ C b₁) (h₂ : x ∈ C b₂),
      piece b₁ ⟨x, h₁⟩ = piece b₂ ⟨x, h₂⟩ := by
    intro b₁ b₂ x h₁ h₂
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; exact hne0 x (le_antisymm h₁ h₂)
    · exfalso; exact hne0 x (le_antisymm h₂ h₁)
    · rfl
  let g := glueFiniteClosedCover C hclosed hcover piece hagree
  let G : C(ClosedBall 1, B) := ContinuousMap.const _ (geomRealCounit B x0)
  have hcompat : ∀ x : Sphere 0, G (sphereToClosedBall 0 x) = geomRealCounit B (g.1 x) := by
    intro x
    rcases le_total (x.1 0) 0 with h | h
    · rw [g.2 false x h]; rfl
    · rw [g.2 true x h]; exact hfiber
  obtain ⟨H, hH⟩ := hExt 0 g.1 G hcompat
  let toBall : C(unitInterval, ClosedBall 1) :=
    ⟨fun s => ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (s : ℝ) - 1), by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have habs : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        exact habs⟩,
      by
        refine Continuous.subtype_mk ?_ _
        exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ => (continuous_const.mul continuous_subtype_val).sub continuous_const)⟩
  refine ⟨H.comp toBall, ?_, ?_⟩
  · set xL : Sphere 0 := ⟨(toBall 0).1, by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [toBall]⟩
    have hxL : toBall 0 = sphereToClosedBall 0 xL := rfl
    change H (toBall 0) = x0
    rw [hxL, hH xL, g.2 false xL (by change (2 * (0 : ℝ) - 1) ≤ 0; norm_num)]
    rfl
  · set xR : Sphere 0 := ⟨(toBall 1).1, by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [toBall]; norm_num⟩
    have hxR : toBall 1 = sphereToClosedBall 0 xR := rfl
    change H (toBall 1) = x1
    rw [hxR, hH xR, g.2 true xR (by change (0 : ℝ) ≤ 2 * (1 : ℝ) - 1; norm_num)]
    rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform

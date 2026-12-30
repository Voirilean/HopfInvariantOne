import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform.Helpers

/-!
# Face-Compatible Simplex Deformation from `CounitSphereExtend`

Proves `CounitSimplexDeformOfSphereExtend` (`M10M_BROWDER_KER_SPLIT_COUNIT_DEFORM`) by building
a dimension-indexed tower `DeformTower B n` via induction on `n : ℕ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform

/-- Face-compatible deformation tower up to dimension `n`. -/
private structure DeformTower (B : Type) [TopologicalSpace B] (n : ℕ) where
  α : ∀ k : ℕ, k ≤ n → SingSimplex (GeomReal (singSimpSet B)) k → SingSimplex B k
  H : ∀ k : ℕ, k ≤ n → SingSimplex (GeomReal (singSimpSet B)) k →
      C(unitInterval × StdSimplex k, GeomReal (singSimpSet B))
  h0 : ∀ (k : ℕ) (hk : k ≤ n) σ t, H k hk σ (0, t) = σ t
  h1 : ∀ (k : ℕ) (hk : k ≤ n) σ t, H k hk σ (1, t) = geomRealCharSimplex k (α k hk σ) t
  hface : ∀ (k : ℕ) (hk : k + 1 ≤ n) σ (i : Fin (k + 2)) (s : unitInterval) (u : StdSimplex k),
    H (k + 1) hk σ (s, faceMap i u) = H k (Nat.le_of_succ_le hk) (σ.comp (faceMap i)) (s, u)

/-- Base case `n = 0` of `DeformTower`. -/
private noncomputable def deformTowerZero {B : Type} [TopologicalSpace B]
    (hExt : CounitSphereExtend) : DeformTower B 0 := by
  let α0 : SingSimplex (GeomReal (singSimpSet B)) 0 → SingSimplex B 0 := fun σ =>
    ContinuousMap.const (StdSimplex 0) (geomRealCounit B (σ stdSimplex0Pt))
  have hpath : ∀ σ : SingSimplex (GeomReal (singSimpSet B)) 0,
      ∃ γ : C(unitInterval, GeomReal (singSimpSet B)),
        γ 0 = σ stdSimplex0Pt ∧ γ 1 = geomRealCharSimplex 0 (α0 σ) stdSimplex0Pt := fun σ =>
    fiber_path_of_sphereExtend hExt (σ stdSimplex0Pt)
      (geomRealCharSimplex 0 (α0 σ) stdSimplex0Pt) rfl
  let H0 : SingSimplex (GeomReal (singSimpSet B)) 0 →
      C(unitInterval × StdSimplex 0, GeomReal (singSimpSet B)) := fun σ =>
    (Classical.choose (hpath σ)).comp ContinuousMap.fst
  refine
    { α := fun k hk σ =>
        match k, hk, σ with
        | 0, _, σ => α0 σ
      H := fun k hk σ =>
        match k, hk, σ with
        | 0, _, σ => H0 σ
      h0 := fun k hk σ t => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        change Classical.choose (hpath σ) 0 = σ t
        rw [(Classical.choose_spec (hpath σ)).1, stdSimplex0_eq t]
      h1 := fun k hk σ t => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        change Classical.choose (hpath σ) 1 = geomRealCharSimplex 0 (α0 σ) t
        rw [(Classical.choose_spec (hpath σ)).2, stdSimplex0_eq t]
      hface := fun k hk => by omega }

/-- Inductive step `p → p + 1` of `DeformTower`. -/
private noncomputable def deformTowerStep {B : Type} [TopologicalSpace B]
    (hExt : CounitSphereExtend) {p : ℕ} (T : DeformTower B p) : DeformTower B (p + 1) := by
  have hstep : ∀ σ : SingSimplex (GeomReal (singSimpSet B)) (p + 1),
      ∃ (αnew : SingSimplex B (p + 1))
        (Hnew : C(unitInterval × StdSimplex (p + 1), GeomReal (singSimpSet B))),
        (∀ t, Hnew (0, t) = σ t) ∧
        (∀ t, Hnew (1, t) = geomRealCharSimplex (p + 1) αnew t) ∧
        (∀ (i : Fin (p + 2)) (s : unitInterval) (u : StdSimplex p),
          Hnew (s, faceMap i u) = T.H p le_rfl (σ.comp (faceMap i)) (s, u)) := by
    intro σ
    let Hf : Fin (p + 2) → C(unitInterval × StdSimplex p, GeomReal (singSimpSet B)) :=
      fun i => T.H p le_rfl (σ.comp (faceMap i))
    have h0f : ∀ i u, Hf i (0, u) = σ (faceMap i u) := fun i u =>
      T.h0 p le_rfl (σ.comp (faceMap i)) u
    have hcompat : ∀ (i j : Fin (p + 2)) (s : unitInterval) (t : StdSimplex (p + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        Hf i (s, faceUnmap i ⟨t, hi⟩) = Hf j (s, faceUnmap j ⟨t, hj⟩) := by
      intro i j s t hi hj
      exact face_overlap_of_compat (fun k u => Hf k (s, u))
        (fun {r'} hpr a b hab u => by
          subst hpr
          have hfa := T.hface r' le_rfl (σ.comp (faceMap a))
            (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)) s u
          have hfb := T.hface r' le_rfl (σ.comp (faceMap b))
            (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)) s u
          dsimp only [Hf]
          rw [hfa, hfb]
          have hcomp := faceMap_comp_faceMap hab
          have hsim : (σ.comp (faceMap a)).comp
                (faceMap (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab))) =
              (σ.comp (faceMap b)).comp
                (faceMap (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab))) := by
            ext x; exact congrArg σ (congrFun (congrArg DFunLike.coe hcomp) x)
          rw [hsim])
        i j t hi hj
    let K := glueHorn σ Hf h0f hcompat
    let αnew : SingSimplex B (p + 1) :=
      (geomRealCounit B).comp
        (K.1.comp (ContinuousMap.prodMk
          (simplexBallHomeo p : C(StdSimplex (p + 1), ClosedBall (p + 1)))
          (ContinuousMap.const _ 1)))
    have hαface : ∀ i : Fin (p + 2), αnew.comp (faceMap i) = T.α p le_rfl (σ.comp (faceMap i)) := by
      intro i; ext u
      change geomRealCounit B (K.1 (simplexBallHomeo p (faceMap i u), 1)) =
        T.α p le_rfl (σ.comp (faceMap i)) u
      rw [K.2.2 i 1 u]
      change geomRealCounit B (T.H p le_rfl (σ.comp (faceMap i)) (1, u)) = _
      rw [T.h1 p le_rfl (σ.comp (faceMap i)) u]
      exact geomRealCounit_charSimplex p _ u
    have h1f : ∀ i u, Hf i (1, u) = geomRealCharSimplex (p + 1) αnew (faceMap i u) := by
      intro i u
      rw [geomRealCharSimplex_faceMap, hαface i]
      exact T.h1 p le_rfl (σ.comp (faceMap i)) u
    let g := gluePrismBoundaryTop σ (geomRealCharSimplex (p + 1) αnew) Hf h0f h1f hcompat
    let G : C(ClosedBall (p + 2), B) :=
      (geomRealCounit B).comp
        (K.1.comp ((ballProdIntervalHomeo (p + 1)).symm :
          C(ClosedBall (p + 2), ClosedBall (p + 1) × unitInterval)))
    have hGcompat : ∀ x : Sphere (p + 1), G (sphereToClosedBall (p + 1) x) = geomRealCounit B (g.1 x) := by
      intro x
      set ts : StdSimplex (p + 1) × unitInterval :=
        (simplexPrismHomeo p).symm (sphereToClosedBall (p + 1) x)
      have hts : simplexPrismHomeo p ts = sphereToClosedBall (p + 1) x :=
        (simplexPrismHomeo p).apply_symm_apply _
      have hball : (ballProdIntervalHomeo (p + 1)).symm (sphereToClosedBall (p + 1) x) =
          (simplexBallHomeo p ts.1, ts.2) := by
        rw [← hts]
        exact (ballProdIntervalHomeo (p + 1)).symm_apply_apply (simplexBallHomeo p ts.1, ts.2)
      change geomRealCounit B (K.1 ((ballProdIntervalHomeo (p + 1)).symm (sphereToClosedBall (p + 1) x))) = _
      rw [hball]
      have hnorm : ‖(simplexPrismHomeo p ts).1‖ = 1 := by
        rw [hts]
        have hx := Metric.mem_sphere.mp x.2
        rwa [dist_zero_right] at hx
      rcases (simplexPrismHomeo_boundary_iff ts).mp hnorm with ⟨i, hi⟩ | hs0 | hs1
      · let u : StdSimplex p := faceUnmap i ⟨ts.1, hi⟩
        have htu : faceMap i u = ts.1 := faceMap_faceUnmap i ⟨ts.1, hi⟩
        have hx_eq : x = ⟨(simplexPrismHomeo p (faceMap i u, ts.2)).1, by
            rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
            exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩ := by
          apply Subtype.ext
          change (sphereToClosedBall (p + 1) x).1 = (simplexPrismHomeo p (faceMap i u, ts.2)).1
          rw [← hts]
          exact congrArg Subtype.val (congrArg (simplexPrismHomeo p) (Prod.ext htu.symm rfl))
        rw [hx_eq, g.2.2.2 i ts.2 u, ← htu, K.2.2 i ts.2 u]
      · have hx_eq : x = ⟨(simplexPrismHomeo p (ts.1, 0)).1, by
            rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
            exact Or.inr (Or.inl rfl)⟩ := by
          apply Subtype.ext
          change (sphereToClosedBall (p + 1) x).1 = (simplexPrismHomeo p (ts.1, 0)).1
          rw [← hts]
          exact congrArg Subtype.val (congrArg (simplexPrismHomeo p) (Prod.ext rfl hs0))
        rw [hx_eq, g.2.1 ts.1, hs0, K.2.1 ts.1]
      · have hx_eq : x = ⟨(simplexPrismHomeo p (ts.1, 1)).1, by
            rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
            exact Or.inr (Or.inr rfl)⟩ := by
          apply Subtype.ext
          change (sphereToClosedBall (p + 1) x).1 = (simplexPrismHomeo p (ts.1, 1)).1
          rw [← hts]
          exact congrArg Subtype.val (congrArg (simplexPrismHomeo p) (Prod.ext rfl hs1))
        rw [hx_eq, g.2.2.1 ts.1, hs1, geomRealCounit_charSimplex]
        rfl
    obtain ⟨Fext, hFext⟩ := hExt (p + 1) g.1 G hGcompat
    let Hnew : C(unitInterval × StdSimplex (p + 1), GeomReal (singSimpSet B)) :=
      Fext.comp ((simplexPrismHomeo p : C(StdSimplex (p + 1) × unitInterval, ClosedBall (p + 2))).comp
        ContinuousMap.prodSwap)
    refine ⟨αnew, Hnew, ?_, ?_, ?_⟩
    · intro t
      change Fext (simplexPrismHomeo p (t, 0)) = σ t
      have hx := hFext ⟨(simplexPrismHomeo p (t, 0)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
        exact Or.inr (Or.inl rfl)⟩
      exact hx.trans (g.2.1 t)
    · intro t
      change Fext (simplexPrismHomeo p (t, 1)) = geomRealCharSimplex (p + 1) αnew t
      have hx := hFext ⟨(simplexPrismHomeo p (t, 1)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
        exact Or.inr (Or.inr rfl)⟩
      exact hx.trans (g.2.2.1 t)
    · intro i s u
      change Fext (simplexPrismHomeo p (faceMap i u, s)) = Hf i (s, u)
      have hx := hFext ⟨(simplexPrismHomeo p (faceMap i u, s)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
        exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩
      exact hx.trans (g.2.2.2 i s u)
  let αtop : SingSimplex (GeomReal (singSimpSet B)) (p + 1) → SingSimplex B (p + 1) :=
    fun σ => Classical.choose (hstep σ)
  let Htop : SingSimplex (GeomReal (singSimpSet B)) (p + 1) →
      C(unitInterval × StdSimplex (p + 1), GeomReal (singSimpSet B)) :=
    fun σ => Classical.choose (Classical.choose_spec (hstep σ))
  have hspec : ∀ σ,
      (∀ t, Htop σ (0, t) = σ t) ∧
      (∀ t, Htop σ (1, t) = geomRealCharSimplex (p + 1) (αtop σ) t) ∧
      (∀ (i : Fin (p + 2)) (s : unitInterval) (u : StdSimplex p),
        Htop σ (s, faceMap i u) = T.H p le_rfl (σ.comp (faceMap i)) (s, u)) :=
    fun σ => Classical.choose_spec (Classical.choose_spec (hstep σ))
  refine
    { α := fun k hk σ =>
        if h : k = p + 1 then h ▸ αtop (h ▸ σ) else T.α k (by omega) σ
      H := fun k hk σ =>
        if h : k = p + 1 then h ▸ Htop (h ▸ σ) else T.H k (by omega) σ
      h0 := fun k hk σ t => by
        by_cases h : k = p + 1
        · subst h; simp only [dite_true]; exact (hspec σ).1 t
        · simp only [dif_neg h]; exact T.h0 k (by omega) σ t
      h1 := fun k hk σ t => by
        by_cases h : k = p + 1
        · subst h; simp only [dite_true]; exact (hspec σ).2.1 t
        · simp only [dif_neg h]; exact T.h1 k (by omega) σ t
      hface := fun k hk σ i s u => by
        by_cases h : k + 1 = p + 1
        · have hkp : k = p := by omega
          subst hkp
          have hne : k ≠ k + 1 := by omega
          simp only [dite_true, dif_neg hne]
          exact (hspec σ).2.2 i s u
        · have hne : k ≠ p + 1 := by omega
          simp only [dif_neg h, dif_neg hne]
          exact T.hface k (by omega) σ i s u }

/-- Build `DeformTower B n` for every `n : ℕ`. -/
private noncomputable def buildDeformTower {B : Type} [TopologicalSpace B]
    (hExt : CounitSphereExtend) : ∀ n : ℕ, DeformTower B n
  | 0 => deformTowerZero hExt
  | n + 1 => deformTowerStep hExt (buildDeformTower hExt n)

/-- Main theorem (`M10M_BROWDER_KER_SPLIT_COUNIT_DEFORM`): `CounitSphereExtend` implies
`CounitSimplexDeform`. -/
theorem counitSimplexDeformOfSphereExtend : CounitSimplexDeformOfSphereExtend := by
  intro hExt B _ r _S
  let T := buildDeformTower (B := B) hExt (r + 1)
  refine ⟨T.α (r + 1) le_rfl, T.H (r + 1) le_rfl, T.H r (Nat.le_succ r), ?_, ?_, ?_⟩
  · intro σ _ t; exact T.h0 (r + 1) le_rfl σ t
  · intro σ _ t; exact T.h1 (r + 1) le_rfl σ t
  · intro σ _ j s t; exact T.hface r le_rfl σ j s t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitDeform.Basic

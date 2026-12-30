import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat
import Mathlib.Topology.UnitInterval

/-!
# Last-Vertex Map and Convex Combination on Standard Simplices

Defines `levelLastVertexHom`, `chamberLastVertexHom`, `lvPt : StdSimplex d → StdSimplex d`,
proves continuity and naturality of `lvPt` under injective face maps, and defines the
continuous affine straight-line convex combination `cvx` on `StdSimplex d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat

/-- Simplicial operator `[levelDim u] ⟶ [d]` sending `m` to the maximum vertex of `levelSet u m`. -/
noncomputable def levelLastVertexHom {d : ℕ} (u : StdSimplex d) :
    SimplexCategory.mk (levelDim u) ⟶ SimplexCategory.mk d :=
  SimplexCategory.mkHom
    ⟨fun m => (levelSet u m).max' (levelSet_nonempty u m),
     fun _ _ h => Finset.max'_subset _ ((levelSet_strictMono u).monotone h)⟩

/-- Simplicial operator `[d] ⟶ [d]` sending `k` to the maximum vertex of `chamberSet π k`. -/
def chamberLastVertexHom {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) :
    SimplexCategory.mk d ⟶ SimplexCategory.mk d :=
  SimplexCategory.mkHom
    ⟨fun k => (chamberSet π k).max' (chamberSet_nonempty π k),
     fun _ _ h => Finset.max'_subset _ (chamberSet_mono π h)⟩

/-- The image in `StdSimplex d` of `u` under the last-vertex approximation. -/
noncomputable def lvPt {d : ℕ} (u : StdSimplex d) : StdSimplex d :=
  SimplexCategory.toTop.map (levelLastVertexHom u) (levelWeights u)

lemma lvPt_eq_chamber {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) :
    lvPt u = SimplexCategory.toTop.map (chamberLastVertexHom π) (chamberWeights π u hu) := by
  have hcomp : levelIdxHom u ≫ chamberLastVertexHom π = levelLastVertexHom u := by
    apply SimplexCategory.Hom.ext
    ext m
    have hset := chamberSet_levelIdxHom π u hu m
    have hmax : (chamberSet π ((levelIdxHom u).toOrderHom m)).max'
        (chamberSet_nonempty π ((levelIdxHom u).toOrderHom m)) =
        (levelSet u m).max' (levelSet_nonempty u m) := by
      generalize_proofs h1
      revert h1
      rw [hset]
      intro h1
      rfl
    exact congrArg Fin.val hmax
  unfold lvPt
  rw [← hcomp, CategoryTheory.Functor.map_comp]
  change SimplexCategory.toTop.map (chamberLastVertexHom π)
      (SimplexCategory.toTop.map (levelIdxHom u) (levelWeights u)) = _
  rw [toTopMap_levelWeights π u hu]

lemma continuous_lvPt {d : ℕ} : Continuous (lvPt (d := d)) := by
  rw [continuous_iff_isClosed]
  intro F hF
  let gπ : ∀ π : Equiv.Perm (Fin (d + 1)), chamber π → StdSimplex d :=
    fun π u => SimplexCategory.toTop.map (chamberLastVertexHom π) (chamberWeights π u.1 u.2)
  have hcov : lvPt (d := d) ⁻¹' F =
      ⋃ π : Equiv.Perm (Fin (d + 1)), Subtype.val '' (gπ π ⁻¹' F) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro huF
      obtain ⟨π, hπ⟩ := exists_chamber u
      refine ⟨π, ⟨u, hπ⟩, ?_, rfl⟩
      show gπ π ⟨u, hπ⟩ ∈ F
      dsimp only [gπ]
      rw [← lvPt_eq_chamber π u hπ]
      exact huF
    · rintro ⟨π, ⟨v, hv⟩, hvF, rfl⟩
      rw [lvPt_eq_chamber π v hv]
      exact hvF
  rw [hcov]
  refine isClosed_iUnion_of_finite fun π => ?_
  have hgπ_cont : Continuous (gπ π) := by
    have hw : Continuous (fun u : chamber π => chamberWeights π u.1 u.2) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      exact (continuous_chamberWeightFun π k).comp continuous_subtype_val
    exact (SimplexCategory.toTop.map (chamberLastVertexHom π)).continuous.comp hw
  exact (isClosed_chamber π).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hgπ_cont)

lemma lvPt_toTopMap_inj {r d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) :
    lvPt (SimplexCategory.toTop.map ι u) = SimplexCategory.toTop.map ι (lvPt u) := by
  let v := SimplexCategory.toTop.map ι u
  have hd : levelDim v = levelDim u := levelDim_toTopMap_inj ι hι u
  have hw : SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hd)) (levelWeights v) =
      levelWeights u := by
    apply Subtype.ext
    funext m
    have htop_eq : ∀ {a b : ℕ} (h : a = b) (w : StdSimplex a) (j : Fin (b + 1)),
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)) w).1 j =
          w.1 (j.cast (by simp [h])) := by
      intro a b h; subst h; intro w j
      have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk a)) w = w := by
        rw [CategoryTheory.Functor.map_id]; rfl
      simpa [eqToHom_refl] using congrArg (fun p : StdSimplex a => p.1 j) hid
    exact (htop_eq hd (levelWeights v) m).trans (levelWeightFun_toTopMap_inj ι hι u m)
  have hcomp : eqToHom (congrArg SimplexCategory.mk hd) ≫ levelLastVertexHom u ≫ ι =
      levelLastVertexHom v := by
    apply SimplexCategory.Hom.ext
    ext m
    let m' : Fin (levelDim u + 1) := (eqToHom (congrArg SimplexCategory.mk hd)).toOrderHom m
    have hm_cast : m'.cast (by simp [hd]) = m := by
      apply Fin.ext
      have haux : ∀ {a b : ℕ} (h : a = b) (x : Fin (a + 1)),
          ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x).1 = x.1 := by
        intro a b h; subst h; intro x; rfl
      exact haux hd m
    have hset : levelSet v m = (levelSet u m').image ι.toOrderHom := by
      rw [← hm_cast]
      exact levelSet_toTopMap_inj ι hι u m'
    have hmax : ι.toOrderHom ((levelSet u m').max' (levelSet_nonempty u m')) =
        (levelSet v m).max' (levelSet_nonempty v m) := by
      refine le_antisymm ?_ ?_
      · apply Finset.le_max'
        rw [hset]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem _ _)
      · apply Finset.max'_le
        intro a ha
        rw [hset] at ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact ι.toOrderHom.monotone (Finset.le_max' _ _ hb)
    exact congrArg Fin.val hmax
  unfold lvPt
  rw [← hcomp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  change SimplexCategory.toTop.map ι
      (SimplexCategory.toTop.map (levelLastVertexHom u)
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hd)) (levelWeights v))) = _
  rw [hw]

/-- Straight-line convex combination on `StdSimplex d`. -/
def cvx {d : ℕ} (s : unitInterval) (v w : StdSimplex d) : StdSimplex d :=
  ⟨fun i => ⟨1 - s.1, sub_nonneg.mpr s.2.2⟩ * v.1 i + ⟨s.1, s.2.1⟩ * w.1 i, by
    change ∑ i : Fin (d + 1),
        (⟨1 - s.1, sub_nonneg.mpr s.2.2⟩ * v.1 i + ⟨s.1, s.2.1⟩ * w.1 i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hv : ∑ i : Fin (d + 1), v.1 i = 1 := v.2
    have hw : ∑ i : Fin (d + 1), w.1 i = 1 := w.2
    rw [hv, hw, mul_one, mul_one]
    apply NNReal.coe_injective
    simp⟩

lemma cvx_zero {d : ℕ} (v w : StdSimplex d) : cvx 0 v w = v := by
  apply Subtype.ext; funext i; apply NNReal.coe_injective; simp [cvx]

lemma cvx_one {d : ℕ} (v w : StdSimplex d) : cvx 1 v w = w := by
  apply Subtype.ext; funext i; apply NNReal.coe_injective; simp [cvx]

lemma continuous_cvx {d : ℕ} :
    Continuous (fun p : unitInterval × StdSimplex d × StdSimplex d => cvx p.1 p.2.1 p.2.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  rw [continuous_induced_rng]
  change Continuous (fun p : unitInterval × StdSimplex d × StdSimplex d =>
    (1 - p.1.1) * (p.2.1.1 i : ℝ) + p.1.1 * (p.2.2.1 i : ℝ))
  have hs : Continuous (fun p : unitInterval × StdSimplex d × StdSimplex d => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : unitInterval × StdSimplex d × StdSimplex d => (p.2.1.1 i : ℝ)) :=
    continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hw : Continuous (fun p : unitInterval × StdSimplex d × StdSimplex d => (p.2.2.1 i : ℝ)) :=
    continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact ((continuous_const.sub hs).mul hv).add (hs.mul hw)

lemma toTopMap_cvx {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (s : unitInterval) (v w : StdSimplex r) :
    SimplexCategory.toTop.map α (cvx s v w) =
      cvx s (SimplexCategory.toTop.map α v) (SimplexCategory.toTop.map α w) := by
  apply Subtype.ext
  funext j
  rw [toTopMap_apply]
  change ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => α.toOrderHom i = j),
      (⟨1 - s.1, sub_nonneg.mpr s.2.2⟩ * v.1 i + ⟨s.1, s.2.1⟩ * w.1 i) =
    ⟨1 - s.1, sub_nonneg.mpr s.2.2⟩ * (SimplexCategory.toTop.map α v).1 j +
      ⟨s.1, s.2.1⟩ * (SimplexCategory.toTop.map α w).1 j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, toTopMap_apply, toTopMap_apply]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

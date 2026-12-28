import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic.Main
import Mathlib.Topology.Compactness.Compact

/-!
# Geometry of the Thickened Equator Pair `(ℝP^{n+1}, A)` and `ℝP^1 ≃ₜ S^1`

Provides the thickened equator `rpThickEq n`, excised open set `rpOpenEq n`, the
homeomorphism `excisedHomeo n : ↑((rpOpenEq n)ᶜ) ≃ₜ DbSet n (3/4)`, the deformation
retraction `rpFinHomotopyEquivThickEq n : RPFin n ≃ₕ rpThickEq n`, the homotopy
equivalence `rpEquator n ≃ₕ rpThickEq n`, and the homeomorphism `rp1HomeoSphere1 : RPFin 1 ≃ₜ Sphere 1`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic
open scoped Classical

noncomputable section

def hiBundle : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

def lesBundle : PairExactnessBundle :=
  HopfInvariantOne.Impl.Cohomology.PairLES.bundle

def excBundle : ExcisionBundle :=
  HopfInvariantOne.Impl.Cohomology.Excision.bundle

def sphBundle : SphereCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hiBundle lesBundle excBundle

/-! ### 1. Open-map quotient criterion -/

def sphereNeg (n : ℕ) : EucSphere n → EucSphere n :=
  fun x => ⟨-x.1, by
    have hx := x.2
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [norm_neg]
    exact hx⟩

lemma continuous_sphereNeg (n : ℕ) : Continuous (sphereNeg n) :=
  Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

def sphereNegMap (n : ℕ) : C(EucSphere n, EucSphere n) where
  toFun := sphereNeg n
  continuous_toFun := continuous_sphereNeg n

lemma sphereNegMap_comp_self (n : ℕ) :
    (sphereNegMap n).comp (sphereNegMap n) = ContinuousMap.id (EucSphere n) := by
  ext x i
  change -(-x.1 i) = x.1 i
  ring

lemma rpQuot_comp_sphereNegMap (n : ℕ) :
    (rpQuot n).comp (sphereNegMap n) = rpQuot n := by
  ext x
  apply Quotient.sound
  right
  change x.1 = -(-x.1)
  simp

lemma isOpenMap_rpQuot (n : ℕ) : IsOpenMap (rpQuot n) := by
  intro W hW
  rw [isOpen_coinduced]
  have hpre : (rpQuot n) ⁻¹' ((rpQuot n) '' W) = W ∪ (sphereNeg n) ⁻¹' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨y, hyW, hyx⟩
      have hrel : x.1 = y.1 ∨ x.1 = -y.1 := Quotient.exact hyx
      rcases hrel with h | h
      · left
        have hxy : x = y := Subtype.ext h
        rwa [hxy]
      · right
        have hneg : sphereNeg n x = y := by
          apply Subtype.ext
          change -x.1 = y.1
          rw [h, neg_neg]
        rwa [hneg]
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · refine ⟨sphereNeg n x, hx, ?_⟩
        apply Quotient.sound
        right
        change x.1 = -(-x.1)
        simp
  change IsOpen ((rpQuot n) ⁻¹' ((rpQuot n) '' W))
  rw [hpre]
  exact hW.union (hW.preimage (continuous_sphereNeg n))

lemma continuous_of_comp_surj_isOpenMap {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} (hp_surj : Function.Surjective p) (hp_open : IsOpenMap p)
    {f : Y → Z} (hf : Continuous (f ∘ p)) : Continuous f := by
  rw [continuous_def]
  intro V hV
  have h1 : IsOpen ((f ∘ p) ⁻¹' V) := hf.isOpen_preimage V hV
  have h2 : p '' ((f ∘ p) ⁻¹' V) = f ⁻¹' V := by
    ext y
    obtain ⟨x, rfl⟩ := hp_surj y
    constructor
    · rintro ⟨x', hx', hxx'⟩
      simpa [Set.mem_preimage, Function.comp, hxx'] using hx'
    · intro hy
      exact ⟨x, hy, rfl⟩
  rw [← h2]
  exact hp_open _ h1

lemma isOpenMap_restrict_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp_open : IsOpenMap p) (S : Set Y) :
    IsOpenMap (fun x : {x : X // p x ∈ S} => (⟨p x.1, x.2⟩ : S)) := by
  intro W hW
  rcases isOpen_induced_iff.mp hW with ⟨U, hU, rfl⟩
  rw [isOpen_induced_iff]
  refine ⟨p '' U, hp_open U hU, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x, hxU, hxy⟩
    refine ⟨x, ?_, hxU, ?_⟩
    · rw [hxy]; exact y.2
    · apply Subtype.ext; exact hxy
  · rintro ⟨x, _, hxU, hxy⟩
    exact ⟨x, hxU, congrArg Subtype.val hxy⟩

lemma surjective_restrict_preimage {X Y : Type*}
    {p : X → Y} (hp_surj : Function.Surjective p) (S : Set Y) :
    Function.Surjective (fun x : {x : X // p x ∈ S} => (⟨p x.1, x.2⟩ : S)) := by
  intro y
  obtain ⟨x, hx⟩ := hp_surj y.1
  exact ⟨⟨x, by rw [hx]; exact y.2⟩, Subtype.ext hx⟩

/-! ### 2. Initial coordinates, `initNorm`, and thickened equator pair -/

def initVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => v i.castSucc)

@[simp] lemma initVec_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2)))
    (i : Fin (m + 1)) : initVec m v i = v i.castSucc := rfl

lemma initVec_neg (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    initVec m (-v) = -initVec m v := by
  ext i; simp [initVec]

lemma initVec_equatorVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    initVec m (equatorVec m v) = v := by
  ext i; simp [initVec]

lemma continuous_initVec (m : ℕ) : Continuous (initVec m) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 1)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  simpa [initVec] using (EuclideanSpace.proj i.castSucc).continuous

lemma initVec_norm_sq_add_last_sq (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖initVec m v‖ ^ 2 + (v (Fin.last (m + 1))) ^ 2 = ‖v‖ ^ 2 := by
  rw [euclideanSpace_norm_sq', euclideanSpace_norm_sq']
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp [initVec]

lemma initVec_norm_sq_add_last_sq_sphere (m : ℕ) (x : EucSphere (m + 1)) :
    ‖initVec m x.1‖ ^ 2 + (x.1 (Fin.last (m + 1))) ^ 2 = 1 := by
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  rw [initVec_norm_sq_add_last_sq, hx, one_pow]

def initNorm (m : ℕ) : C(RPFin (m + 1), ℝ) where
  toFun := Quotient.lift (fun x : EucSphere (m + 1) => ‖initVec m x.1‖) (by
    intro x y hxy
    dsimp only
    rcases hxy with h | h
    · have h' : y.1 = x.1 := h
      rw [h']
    · have h' : y.1 = -x.1 := h
      rw [h', initVec_neg, norm_neg])
  continuous_toFun :=
    Continuous.quotient_lift
      (continuous_norm.comp ((continuous_initVec m).comp continuous_subtype_val)) _

lemma initNorm_mk (m : ℕ) (x : EucSphere (m + 1)) :
    initNorm m (rpQuot (m + 1) x) = ‖initVec m x.1‖ := rfl

lemma initNorm_rpEquatorEmbedding (m : ℕ) (z : RPFin m) :
    initNorm m (rpEquatorEmbedding m z) = 1 := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change ‖initVec m (equatorVec m x.1)‖ = 1
    rw [initVec_equatorVec]
    have hx := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at hx

def rpThickEq (m : ℕ) : Set (RPFin (m + 1)) :=
  { z : RPFin (m + 1) | (1 / 2 : ℝ) ≤ initNorm m z }

def rpOpenEq (m : ℕ) : Set (RPFin (m + 1)) :=
  { z : RPFin (m + 1) | (3 / 4 : ℝ) < initNorm m z }

lemma closure_rpOpenEq_subset_interior_rpThickEq (m : ℕ) :
    closure (rpOpenEq m) ⊆ interior (rpThickEq m) := by
  have hcl : closure (rpOpenEq m) ⊆ { z : RPFin (m + 1) | (3 / 4 : ℝ) ≤ initNorm m z } := by
    refine closure_minimal (fun z hz => ?_) ?_
    · exact le_of_lt (show (3 / 4 : ℝ) < initNorm m z from hz)
    · exact isClosed_le continuous_const (initNorm m).continuous
  have hop : { z : RPFin (m + 1) | (1 / 2 : ℝ) < initNorm m z } ⊆ interior (rpThickEq m) := by
    refine interior_maximal (fun z hz => ?_) ?_
    · exact le_of_lt (show (1 / 2 : ℝ) < initNorm m z from hz)
    · exact isOpen_lt continuous_const (initNorm m).continuous
  intro z hz
  apply hop
  change (1 / 2 : ℝ) < initNorm m z
  have h34 : (3 / 4 : ℝ) ≤ initNorm m z := hcl hz
  linarith

/-! ### 3. Homeomorphism `(ℝP^{m+1} \ U, A \ U) ≃ₜ (DbSet m (3/4), Ann)` -/

lemma last_ne_zero_of_initNorm_le (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) : x.1 (Fin.last (m + 1)) ≠ 0 := by
  intro h0
  have hsq := initVec_norm_sq_add_last_sq_sphere m x
  rw [h0] at hsq
  nlinarith [norm_nonneg (initVec m x.1)]

def signInitVec (m : ℕ) (x : EucSphere (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (x.1 (Fin.last (m + 1)) / |x.1 (Fin.last (m + 1))|) • initVec m x.1

lemma norm_signInitVec (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) :
    ‖signInitVec m x‖ = ‖initVec m x.1‖ := by
  have hne := last_ne_zero_of_initNorm_le m x hx
  simp only [signInitVec, norm_smul, Real.norm_eq_abs, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr hne), one_mul]

lemma signInitVec_antipodal (m : ℕ) (x y : EucSphere (m + 1))
    (hxy : rpFinSetoid (m + 1) x y) :
    signInitVec m x = signInitVec m y := by
  rcases hxy with h | h
  · have h' : y = x := Subtype.ext h
    rw [h']
  · have h' : y.1 = -x.1 := h
    simp only [signInitVec, h', PiLp.neg_apply, abs_neg, neg_div, initVec_neg,
      neg_smul, smul_neg, neg_neg]

def appendLast (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (Fin.snoc (fun i => v i) t)

@[simp] lemma appendLast_castSucc (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ)
    (j : Fin (m + 1)) : appendLast m v t j.castSucc = v j := by
  simp [appendLast]

@[simp] lemma appendLast_last (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    appendLast m v t (Fin.last (m + 1)) = t := by
  simp [appendLast]

lemma initVec_appendLast (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    initVec m (appendLast m v t) = v := by
  ext i; simp [initVec]

lemma appendLast_norm_sq (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    ‖appendLast m v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [← initVec_norm_sq_add_last_sq, initVec_appendLast, appendLast_last]

lemma continuous_appendLast (m : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => appendLast m p.1 p.2) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 2)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [appendLast] using continuous_snd
  · simpa [appendLast] using (EuclideanSpace.proj j).continuous.comp continuous_fst

def excisedToDbFun (m : ℕ) (z : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))) : DbSet m (3 / 4) :=
  Quotient.liftOn z.1
    (fun x =>
      if hx : ‖initVec m x.1‖ ≤ 3 / 4 then
        ⟨⟨signInitVec m x, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_signInitVec m x hx]
            linarith⟩, by
          change ‖signInitVec m x‖ ≤ 3 / 4
          rw [norm_signInitVec m x hx]
          exact hx⟩
      else
        dbOrigin m (by norm_num))
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : ‖initVec m x.1‖ ≤ 3 / 4
      · have hy : ‖initVec m y.1‖ ≤ 3 / 4 := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Subtype.ext; apply Subtype.ext
        exact signInitVec_antipodal m x y hxy
      · have hy : ¬ ‖initVec m y.1‖ ≤ 3 / 4 := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

lemma excisedToDbFun_mk (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) :
    (excisedToDbFun m ⟨rpQuot (m + 1) x, not_lt.mpr hx⟩).1.1 = signInitVec m x := by
  change (if hx' : ‖initVec m x.1‖ ≤ 3 / 4 then
      (⟨⟨signInitVec m x, _⟩, _⟩ : DbSet m (3 / 4))
    else dbOrigin m _).1.1 = signInitVec m x
  rw [dif_pos hx]

lemma continuous_excisedToDbFun (m : ℕ) : Continuous (excisedToDbFun m) := by
  have hp_surj := surjective_restrict_preimage
    (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep)
    ((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))
  have hp_open := isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) ((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (excisedToDbFun m ∘
        fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
          (⟨rpQuot (m + 1) x.1, x.2⟩ : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))) =
      fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
        ⟨⟨signInitVec m x.1, by
            have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
            rw [Metric.mem_closedBall, dist_zero_right, norm_signInitVec m x.1 hx]
            linarith⟩, by
          have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
          change ‖signInitVec m x.1‖ ≤ 3 / 4
          rw [norm_signInitVec m x.1 hx]
          exact hx⟩ := by
    funext x
    apply Subtype.ext; apply Subtype.ext
    have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
    exact excisedToDbFun_mk m x.1 hx
  rw [hcomp]
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hxval : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} => x.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hlast : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
        x.1.1 (Fin.last (m + 1))) :=
    (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp hxval
  have hne : ∀ x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ},
      |x.1.1 (Fin.last (m + 1))| ≠ 0 := fun x =>
    abs_ne_zero.mpr (last_ne_zero_of_initNorm_le m x.1 (not_lt.mp x.2))
  exact (hlast.div (continuous_abs.comp hlast) hne).smul ((continuous_initVec m).comp hxval)

def dbToSphere (m : ℕ) (v : DbSet m (3 / 4)) : EucSphere (m + 1) :=
  ⟨appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hv : ‖v.1.1‖ ≤ 3 / 4 := v.2
    have hsub : 0 ≤ 1 - ‖v.1.1‖ ^ 2 := by nlinarith [norm_nonneg v.1.1]
    have hsq : ‖appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2))‖ ^ 2 = 1 := by
      rw [appendLast_norm_sq, Real.sq_sqrt hsub]
      ring
    nlinarith [norm_nonneg (appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2)))]⟩

def dbToExcisedFun (m : ℕ) (v : DbSet m (3 / 4)) :
    ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) :=
  ⟨rpQuot (m + 1) (dbToSphere m v), by
    change ¬ (3 / 4 : ℝ) < initNorm m (rpQuot (m + 1) (dbToSphere m v))
    rw [initNorm_mk]
    change ¬ (3 / 4 : ℝ) < ‖initVec m (appendLast m v.1.1 _)‖
    rw [initVec_appendLast]
    exact not_lt.mpr v.2⟩

lemma continuous_dbToExcisedFun (m : ℕ) : Continuous (dbToExcisedFun m) := by
  refine Continuous.subtype_mk ?_ _
  refine (rpQuot (m + 1)).continuous.comp ?_
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous (fun v : DbSet m (3 / 4) => v.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ht : Continuous (fun v : DbSet m (3 / 4) => Real.sqrt (1 - ‖v.1.1‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp hv).pow 2))
  exact (continuous_appendLast m).comp (hv.prod_mk ht)

def excisedHomeo (m : ℕ) :
    ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) ≃ₜ DbSet m (3 / 4) where
  toFun := excisedToDbFun m
  invFun := dbToExcisedFun m
  left_inv := by
    rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with
    | _ x =>
      have hx : ‖initVec m x.1‖ ≤ 3 / 4 := not_lt.mp hz
      have hne := last_ne_zero_of_initNorm_le m x hx
      apply Subtype.ext
      change rpQuot (m + 1) (dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)) =
        rpQuot (m + 1) x
      have hv : (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩).1.1 = signInitVec m x :=
        excisedToDbFun_mk m x hx
      have hsqrt : Real.sqrt (1 - ‖signInitVec m x‖ ^ 2) = |x.1 (Fin.last (m + 1))| := by
        rw [norm_signInitVec m x hx]
        have hsq := initVec_norm_sq_add_last_sq_sphere m x
        have h1 : 1 - ‖initVec m x.1‖ ^ 2 = (x.1 (Fin.last (m + 1))) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      apply Quotient.sound
      change x.1 = (dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)).1 ∨
        x.1 = -(dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)).1
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right
        ext i
        change x.1 i = -(appendLast m _ _ i)
        rw [hv, hsqrt]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [abs_of_neg hneg]
        · simp [signInitVec, abs_of_neg hneg, div_neg, div_self (ne_of_lt hneg)]
      · left
        ext i
        change x.1 i = appendLast m _ _ i
        rw [hv, hsqrt]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [abs_of_pos hpos]
        · simp [signInitVec, abs_of_pos hpos, div_self (ne_of_gt hpos)]
  right_inv := by
    intro v
    apply Subtype.ext; apply Subtype.ext
    have hnorm : ‖initVec m (dbToSphere m v).1‖ ≤ 3 / 4 := by
      change ‖initVec m (appendLast m v.1.1 _)‖ ≤ 3 / 4
      rw [initVec_appendLast]
      exact v.2
    have h1 := excisedToDbFun_mk m (dbToSphere m v) hnorm
    change (excisedToDbFun m ⟨rpQuot (m + 1) (dbToSphere m v), _⟩).1.1 = v.1.1
    rw [h1]
    have hpos : 0 < Real.sqrt (1 - ‖v.1.1‖ ^ 2) := by
      apply Real.sqrt_pos.mpr
      have hv : ‖v.1.1‖ ≤ 3 / 4 := v.2
      nlinarith [norm_nonneg v.1.1]
    simp only [signInitVec, dbToSphere, appendLast_last, initVec_appendLast,
      abs_of_pos hpos, div_self (ne_of_gt hpos), one_smul]
  continuous_toFun := continuous_excisedToDbFun m
  continuous_invFun := continuous_dbToExcisedFun m

lemma excisedHomeo_norm (m : ℕ) (z : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))) :
    ‖(excisedHomeo m z).1.1‖ = initNorm m z.1 := by
  rcases z with ⟨z, hz⟩
  induction z using Quotient.inductionOn with
  | _ x =>
    have hx : ‖initVec m x.1‖ ≤ 3 / 4 := not_lt.mp hz
    change ‖(excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩).1.1‖ = ‖initVec m x.1‖
    rw [excisedToDbFun_mk m x hx, norm_signInitVec m x hx]

/-! ### 4. Relative cohomology vanishing for `(ℝP^{m+1}, A)` -/

def relEquiv_rpThickEq (m k : ℕ) :
    RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet m (3 / 4)) {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} k := by
  have hExc := excBundle.excision (rpOpenEq m) (rpThickEq m)
    (closure_rpOpenEq_subset_interior_rpThickEq m) k
  let e1 : RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k ≃ₗ[ZMod 2]
      RelSingCohomology (↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))
        {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} k :=
    LinearEquiv.ofBijective _ hExc
  have hA : Set.MapsTo (excisedHomeo m : C(_, _))
      {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m}
      {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} := by
    intro z hz
    change (1 / 2 : ℝ) ≤ ‖(excisedHomeo m z).1.1‖
    rw [excisedHomeo_norm]
    exact hz
  have hB : Set.MapsTo ((excisedHomeo m).symm : C(_, _))
      {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖}
      {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} := by
    intro v hv
    change (1 / 2 : ℝ) ≤ initNorm m ((excisedHomeo m).symm v).1
    rw [← excisedHomeo_norm m ((excisedHomeo m).symm v), (excisedHomeo m).apply_symm_apply]
    exact hv
  have hHomeo := bijective_relCohomologyMap_of_homeomorph hiBundle (excisedHomeo m) hA hB k
  let e2 : RelSingCohomology (DbSet m (3 / 4)) {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} k
      ≃ₗ[ZMod 2]
      RelSingCohomology (↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))
        {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} k :=
    LinearEquiv.ofBijective _ hHomeo
  exact e1.trans e2.symm

lemma rel_rpThickEq_subsingleton (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≠ m + 1) :
    Subsingleton (RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  let E := relEquiv_rpThickEq m k
  rcases k with _ | _ | r
  · exact subsingleton_of_linearEquiv (R := ZMod 2) E
      (rel_pair_zero_subsingleton hiBundle lesBundle sphBundle m ha0 hab hb1 hm)
  · exact subsingleton_of_linearEquiv (R := ZMod 2) E
      (rel_pair_one_subsingleton hiBundle lesBundle sphBundle m ha0 hab hb1 hm)
  · have h2 : 2 ≤ r + 2 := by omega
    let E2 := pair_delta_equiv hiBundle lesBundle m ha0 hab hb1 (r + 2) h2
    let E3 := cohomEquiv_sphere_ann hiBundle m ha0 hab hb1 (r + 2 - 1)
    have hSphere : Subsingleton (SingCohomology (Sphere m) (r + 2 - 1)) :=
      (sphBundle.sphere m hm (r + 2 - 1)).2 (by omega) (by omega)
    exact subsingleton_of_linearEquiv (R := ZMod 2) (E.trans (E2.symm.trans E3.symm)) hSphere

/-! ### 5. Homotopy equivalences `ℝP^m ≃ₕ A` and `rpEquator m ≃ₕ A` -/

def inclThickEq (m : ℕ) : C(RPFin m, rpThickEq m) where
  toFun z := ⟨rpEquatorEmbedding m z, by
    change (1 / 2 : ℝ) ≤ initNorm m (rpEquatorEmbedding m z)
    rw [initNorm_rpEquatorEmbedding]
    norm_num⟩
  continuous_toFun :=
    (rpEquatorEmbedding m).continuous.subtype_mk (fun z => by
      change (1 / 2 : ℝ) ≤ initNorm m (rpEquatorEmbedding m z)
      rw [initNorm_rpEquatorEmbedding]
      norm_num)

def normalizeInit (m : ℕ) (x : EucSphere (m + 1))
    (hx : 0 < ‖initVec m x.1‖) : EucSphere m :=
  ⟨(‖initVec m x.1‖)⁻¹ • initVec m x.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ (ne_of_gt hx)]⟩

def retractThickEqFun (m : ℕ) (z : rpThickEq m) : RPFin m :=
  Quotient.liftOn z.1
    (fun x =>
      if hx : 0 < ‖initVec m x.1‖ then rpQuot m (normalizeInit m x hx)
      else rpQuot m ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Pi.single 0 1), by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Pi.single (0 : Fin (m + 1)) (1 : ℝ))‖ ^ 2 = 1 := by
          rw [euclideanSpace_norm_sq']
          simp [Pi.single_apply]
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Pi.single (0 : Fin (m + 1)) (1 : ℝ)))]⟩)
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : 0 < ‖initVec m x.1‖
      · have hy : 0 < ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Quotient.sound
        rcases hxy with h | h
        · left
          have h' : y.1 = x.1 := h
          simp [normalizeInit, h']
        · right
          have h' : y.1 = -x.1 := h
          simp [normalizeInit, h', initVec_neg, norm_neg, smul_neg]
      · have hy : ¬ 0 < ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

lemma retractThickEqFun_mk (m : ℕ) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    retractThickEqFun m ⟨rpQuot (m + 1) x, hx⟩ =
      rpQuot m (normalizeInit m x (by linarith)) := by
  have hpos : 0 < ‖initVec m x.1‖ := by linarith
  change (if h : 0 < ‖initVec m x.1‖ then rpQuot m (normalizeInit m x h) else _) = _
  rw [dif_pos hpos]

lemma continuous_retractThickEqFun (m : ℕ) : Continuous (retractThickEqFun m) := by
  have hp_surj := surjective_restrict_preimage
    (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep) (rpThickEq m)
  have hp_open := isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) (rpThickEq m)
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (retractThickEqFun m ∘
        fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
          (⟨rpQuot (m + 1) x.1, x.2⟩ : rpThickEq m)) =
      fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        rpQuot m (normalizeInit m x.1 (by
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1.1‖ := x.2
          linarith)) := by
    funext x
    exact retractThickEqFun_mk m x.1 x.2
  rw [hcomp]
  refine (rpQuot m).continuous.comp (Continuous.subtype_mk ?_ _)
  have hinit : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        initVec m x.1.1) :=
    (continuous_initVec m).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hnorm_ne : ∀ x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m},
      ‖initVec m x.1.1‖ ≠ 0 := fun x => by
    have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1.1‖ := x.2
    linarith
  exact ((continuous_norm.comp hinit).inv₀ hnorm_ne).smul hinit

def retractThickEq (m : ℕ) : C(rpThickEq m, RPFin m) where
  toFun := retractThickEqFun m
  continuous_toFun := continuous_retractThickEqFun m

def homotRawVec (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  appendLast m (initVec m x.1) ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))

lemma homotRawVec_neg (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    homotRawVec m t (sphereNeg (m + 1) x) = -homotRawVec m t x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [homotRawVec, sphereNeg]
  · simp [homotRawVec, sphereNeg, initVec]

lemma homotRawVec_norm_sq (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    ‖homotRawVec m t x‖ ^ 2 =
      ‖initVec m x.1‖ ^ 2 + ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1))) ^ 2 :=
  appendLast_norm_sq m (initVec m x.1) ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))

lemma homotRawVec_norm_le_one (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    ‖homotRawVec m t x‖ ≤ 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1t : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hsq : ‖homotRawVec m t x‖ ^ 2 ≤ 1 := by
    rw [homotRawVec_norm_sq]
    have hs := initVec_norm_sq_add_last_sq_sphere m x
    nlinarith [sq_nonneg (x.1 (Fin.last (m + 1)))]
  nlinarith [norm_nonneg (homotRawVec m t x)]

lemma homotRawVec_norm_ge (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    ‖initVec m x.1‖ ≤ ‖homotRawVec m t x‖ := by
  have hsq := homotRawVec_norm_sq m t x
  nlinarith [norm_nonneg (initVec m x.1), norm_nonneg (homotRawVec m t x),
    sq_nonneg ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))]

def homotSphere (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : 0 < ‖initVec m x.1‖) : EucSphere (m + 1) :=
  ⟨(‖homotRawVec m t x‖)⁻¹ • homotRawVec m t x, by
    have hpos : 0 < ‖homotRawVec m t x‖ := lt_of_lt_of_le hx (homotRawVec_norm_ge m t x)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]⟩

lemma homotSphere_mem_thickEq (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    rpQuot (m + 1) (homotSphere m t x (by linarith)) ∈ rpThickEq m := by
  change (1 / 2 : ℝ) ≤ ‖initVec m ((‖homotRawVec m t x‖)⁻¹ • homotRawVec m t x)‖
  have hpos : 0 < ‖homotRawVec m t x‖ :=
    lt_of_lt_of_le (by linarith) (homotRawVec_norm_ge m t x)
  have hle : ‖homotRawVec m t x‖ ≤ 1 := homotRawVec_norm_le_one m t x
  have hinit : initVec m ((‖homotRawVec m t x‖)⁻¹ • homotRawVec m t x) =
      (‖homotRawVec m t x‖)⁻¹ • initVec m x.1 := by
    ext i
    simp [initVec, homotRawVec]
  rw [hinit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hinv : 1 ≤ (‖homotRawVec m t x‖)⁻¹ := (one_le_inv₀ hpos).mpr hle
  nlinarith [norm_nonneg (initVec m x.1)]

def thickEqHomotopyFun (m : ℕ) (pt : unitInterval × rpThickEq m) : rpThickEq m :=
  Quotient.liftOn pt.2.1
    (fun x =>
      if hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ then
        ⟨rpQuot (m + 1) (homotSphere m pt.1 x (by linarith)),
          homotSphere_mem_thickEq m pt.1 x hx⟩
      else pt.2)
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖
      · have hy : (1 / 2 : ℝ) ≤ ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Subtype.ext
        apply Quotient.sound
        rcases hxy with h | h
        · left
          have h' : y = x := Subtype.ext h
          change (‖homotRawVec m pt.1 y‖)⁻¹ • homotRawVec m pt.1 y =
            (‖homotRawVec m pt.1 x‖)⁻¹ • homotRawVec m pt.1 x
          rw [h']
        · right
          have h' : y = sphereNeg (m + 1) x := Subtype.ext h
          change (‖homotRawVec m pt.1 y‖)⁻¹ • homotRawVec m pt.1 y =
            -((‖homotRawVec m pt.1 x‖)⁻¹ • homotRawVec m pt.1 x)
          rw [h', homotRawVec_neg, norm_neg, smul_neg]
      · have hy : ¬ (1 / 2 : ℝ) ≤ ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

lemma thickEqHomotopyFun_mk (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    thickEqHomotopyFun m (t, ⟨rpQuot (m + 1) x, hx⟩) =
      ⟨rpQuot (m + 1) (homotSphere m t x (by linarith)),
        homotSphere_mem_thickEq m t x hx⟩ := by
  change (if hx' : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ then _ else _) = _
  rw [dif_pos hx]

lemma continuous_thickEqHomotopyFun (m : ℕ) : Continuous (thickEqHomotopyFun m) := by
  let qA : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} → rpThickEq m :=
    fun x => ⟨rpQuot (m + 1) x.1, x.2⟩
  have hqA_surj : Function.Surjective qA :=
    surjective_restrict_preimage
      (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep) (rpThickEq m)
  have hqA_open : IsOpenMap qA :=
    isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) (rpThickEq m)
  have hp_surj : Function.Surjective (Prod.map (id : unitInterval → unitInterval) qA) :=
    Function.Surjective.prodMap Function.surjective_id hqA_surj
  have hp_open : IsOpenMap (Prod.map (id : unitInterval → unitInterval) qA) :=
    IsOpenMap.id.prodMap hqA_open
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (thickEqHomotopyFun m ∘ Prod.map (id : unitInterval → unitInterval) qA) =
      fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        ⟨rpQuot (m + 1) (homotSphere m pt.1 pt.2.1 (by
            have hx : (1 / 2 : ℝ) ≤ ‖initVec m pt.2.1.1‖ := pt.2.2
            linarith)),
          homotSphere_mem_thickEq m pt.1 pt.2.1 pt.2.2⟩ := by
    funext pt
    exact thickEqHomotopyFun_mk m pt.1 pt.2.1 pt.2.2
  rw [hcomp]
  refine Continuous.subtype_mk ((rpQuot (m + 1)).continuous.comp (Continuous.subtype_mk ?_ _)) _
  have ht : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        (pt.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        pt.2.1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hraw : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        homotRawVec m pt.1 pt.2.1) := by
    have hlast : Continuous
        (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
          (1 - (pt.1 : ℝ)) * pt.2.1.1 (Fin.last (m + 1))) :=
      (continuous_const.sub ht).mul ((EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp hx)
    exact (continuous_appendLast m).comp (((continuous_initVec m).comp hx).prod_mk hlast)
  have hne : ∀ pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m},
      ‖homotRawVec m pt.1 pt.2.1‖ ≠ 0 := fun pt => by
    have hx' : (1 / 2 : ℝ) ≤ ‖initVec m pt.2.1.1‖ := pt.2.2
    have hge := homotRawVec_norm_ge m pt.1 pt.2.1
    linarith
  exact ((continuous_norm.comp hraw).inv₀ hne).smul hraw

def rpFinHomotopyEquivThickEq (m : ℕ) :
    ContinuousMap.HomotopyEquiv (RPFin m) (rpThickEq m) where
  toFun := inclThickEq m
  invFun := retractThickEq m
  left_inv := by
    have heq : (retractThickEq m).comp (inclThickEq m) = ContinuousMap.id (RPFin m) := by
      ext z
      induction z using Quotient.inductionOn with
      | _ x =>
        have hnorm : ‖initVec m (equatorSphereIncl m x).1‖ = 1 := by
          change ‖initVec m (equatorVec m x.1)‖ = 1
          rw [initVec_equatorVec]
          have hx := x.2
          rwa [Metric.mem_sphere, dist_zero_right] at hx
        have hxge : (1 / 2 : ℝ) ≤ ‖initVec m (equatorSphereIncl m x).1‖ := by linarith
        change retractThickEqFun m ⟨rpQuot (m + 1) (equatorSphereIncl m x), hxge⟩ = rpQuot m x
        rw [retractThickEqFun_mk m (equatorSphereIncl m x) hxge]
        congr 1
        apply Subtype.ext
        change (‖initVec m (equatorVec m x.1)‖)⁻¹ • initVec m (equatorVec m x.1) = x.1
        rw [initVec_equatorVec]
        have hx : ‖x.1‖ = 1 := by
          have h := x.2
          rwa [Metric.mem_sphere, dist_zero_right] at h
        rw [hx, inv_one, one_smul]
    rw [heq]
  right_inv := by
    refine ⟨({
      toContinuousMap := ⟨thickEqHomotopyFun m, continuous_thickEqHomotopyFun m⟩
      map_zero_left := fun z => by
        rcases z with ⟨z, hz⟩
        induction z using Quotient.inductionOn with
        | _ x =>
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ := hz
          change thickEqHomotopyFun m (0, ⟨rpQuot (m + 1) x, hx⟩) = ⟨rpQuot (m + 1) x, hx⟩
          rw [thickEqHomotopyFun_mk m 0 x hx]
          apply Subtype.ext
          change rpQuot (m + 1) (homotSphere m 0 x (by linarith)) = rpQuot (m + 1) x
          congr 1
          apply Subtype.ext
          have hraw0 : homotRawVec m 0 x = x.1 := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [homotRawVec]
            · simp [homotRawVec, initVec]
          have hnorm1 : ‖homotRawVec m 0 x‖ = 1 := by
            rw [hraw0]
            have hx2 := x.2
            rwa [Metric.mem_sphere, dist_zero_right] at hx2
          change (‖homotRawVec m 0 x‖)⁻¹ • homotRawVec m 0 x = x.1
          rw [hnorm1, inv_one, one_smul, hraw0]
      map_one_left := fun z => by
        rcases z with ⟨z, hz⟩
        induction z using Quotient.inductionOn with
        | _ x =>
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ := hz
          change thickEqHomotopyFun m (1, ⟨rpQuot (m + 1) x, hx⟩) =
            inclThickEq m (retractThickEqFun m ⟨rpQuot (m + 1) x, hx⟩)
          rw [thickEqHomotopyFun_mk m 1 x hx, retractThickEqFun_mk m x hx]
          apply Subtype.ext
          change rpQuot (m + 1) (homotSphere m 1 x (by linarith)) =
            rpQuot (m + 1) (equatorSphereIncl m (normalizeInit m x (by linarith)))
          congr 1
          apply Subtype.ext
          have hraw1 : homotRawVec m 1 x = equatorVec m (initVec m x.1) := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [homotRawVec]
            · simp [homotRawVec]
          have hnorm1 : ‖homotRawVec m 1 x‖ = ‖initVec m x.1‖ := by
            rw [hraw1]
            have hsq := equatorVec_norm_sq m (initVec m x.1)
            nlinarith [norm_nonneg (equatorVec m (initVec m x.1)), norm_nonneg (initVec m x.1)]
          change (‖homotRawVec m 1 x‖)⁻¹ • homotRawVec m 1 x =
            equatorVec m ((‖initVec m x.1‖)⁻¹ • initVec m x.1)
          rw [hnorm1, hraw1]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    } : ContinuousMap.Homotopy (ContinuousMap.id (rpThickEq m))
          ((inclThickEq m).comp (retractThickEq m))).symm⟩

/-- Inclusion `rpEquator m ↪ rpThickEq m`. -/
def inclEqToThick (m : ℕ) : C(rpEquator m, rpThickEq m) where
  toFun y := ⟨y.1, by
    rcases y.2 with ⟨z, hz⟩
    change (1 / 2 : ℝ) ≤ initNorm m y.1
    rw [← hz, initNorm_rpEquatorEmbedding]
    norm_num⟩
  continuous_toFun :=
    continuous_subtype_val.subtype_mk (fun y => by
      rcases y.2 with ⟨z, hz⟩
      change (1 / 2 : ℝ) ≤ initNorm m y.1
      rw [← hz, initNorm_rpEquatorEmbedding]
      norm_num)

/-- Map `RPFin m → rpEquator m`. -/
def rpFinToEquator (m : ℕ) : C(RPFin m, rpEquator m) where
  toFun z := ⟨rpEquatorEmbedding m z, ⟨z, rfl⟩⟩
  continuous_toFun := (rpEquatorEmbedding m).continuous.subtype_mk (fun z => ⟨z, rfl⟩)

lemma inclEqToThick_comp_rpFinToEquator (m : ℕ) :
    (inclEqToThick m).comp (rpFinToEquator m) = inclThickEq m := by
  ext z; rfl

def rpEquatorHomotopyEquivThickEq (m : ℕ) :
    ContinuousMap.HomotopyEquiv (rpEquator m) (rpThickEq m) where
  toFun := inclEqToThick m
  invFun := (rpFinToEquator m).comp (retractThickEq m)
  left_inv := by
    have heq : ((rpFinToEquator m).comp (retractThickEq m)).comp (inclEqToThick m) =
        ContinuousMap.id (rpEquator m) := by
      ext y
      rcases y with ⟨y, z, rfl⟩
      have hleft : retractThickEq m (inclThickEq m z) = z := by
        have h := (rpFinHomotopyEquivThickEq m).left_inv
        -- direct computation:
        induction z using Quotient.inductionOn with
        | _ x =>
          have hnorm : ‖initVec m (equatorSphereIncl m x).1‖ = 1 := by
            change ‖initVec m (equatorVec m x.1)‖ = 1
            rw [initVec_equatorVec]
            have hx := x.2
            rwa [Metric.mem_sphere, dist_zero_right] at hx
          have hxge : (1 / 2 : ℝ) ≤ ‖initVec m (equatorSphereIncl m x).1‖ := by linarith
          change retractThickEqFun m ⟨rpQuot (m + 1) (equatorSphereIncl m x), hxge⟩ = rpQuot m x
          rw [retractThickEqFun_mk m (equatorSphereIncl m x) hxge]
          congr 1
          apply Subtype.ext
          change (‖initVec m (equatorVec m x.1)‖)⁻¹ • initVec m (equatorVec m x.1) = x.1
          rw [initVec_equatorVec]
          have hx : ‖x.1‖ = 1 := by
            have h' := x.2
            rwa [Metric.mem_sphere, dist_zero_right] at h'
          rw [hx, inv_one, one_smul]
      change rpEquatorEmbedding m (retractThickEq m (inclThickEq m z)) = rpEquatorEmbedding m z
      rw [hleft]
    rw [heq]
  right_inv := by
    have hcomp : (inclEqToThick m).comp ((rpFinToEquator m).comp (retractThickEq m)) =
        (inclThickEq m).comp (retractThickEq m) := by
      ext z; rfl
    rw [hcomp]
    exact (rpFinHomotopyEquivThickEq m).right_inv

/-! ### 6. Homeomorphism `ℝP¹ ≃ₜ S¹` via `(x₀, x₁) ↦ (x₀² - x₁², 2 x₀ x₁)` -/

private def sqSphere1Fun (x : EucSphere 1) : EucSphere 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1 0 ^ 2 - x.1 1 ^ 2, 2 * x.1 0 * x.1 1], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hx : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
      have h1 : ‖x.1‖ = 1 := by
        have h := x.2
        rwa [Metric.mem_sphere, dist_zero_right] at h
      have h2 := euclideanSpace_norm_sq' (d := 2) x.1
      rw [h1, one_pow, Fin.sum_univ_two] at h2
      linarith
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![x.1 0 ^ 2 - x.1 1 ^ 2, 2 * x.1 0 * x.1 1]‖ ^ 2 = 1 := by
      rw [euclideanSpace_norm_sq', Fin.sum_univ_two]
      change (x.1 0 ^ 2 - x.1 1 ^ 2) ^ 2 + (2 * x.1 0 * x.1 1) ^ 2 = 1
      nlinarith
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![x.1 0 ^ 2 - x.1 1 ^ 2, 2 * x.1 0 * x.1 1])]⟩

private lemma continuous_sqSphere1Fun : Continuous sqSphere1Fun := by
  refine Continuous.subtype_mk ?_ _
  rw [← (EuclideanSpace.equiv (Fin 2) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  have h0 : Continuous (fun x : EucSphere 1 => x.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun x : EucSphere 1 => x.1 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  fin_cases i
  · simpa using (h0.pow 2).sub (h1.pow 2)
  · simpa using (continuous_const.mul h0).mul h1

private def rp1ToS1Fun : RPFin 1 → EucSphere 1 :=
  Quotient.lift sqSphere1Fun (by
    intro x y hxy
    apply Subtype.ext
    ext i
    rcases hxy with h | h
    · have h' : y = x := Subtype.ext h
      rw [h']
    · have h' : y.1 = -x.1 := h
      fin_cases i <;> simp [sqSphere1Fun, h'])

private lemma continuous_rp1ToS1Fun : Continuous rp1ToS1Fun :=
  Continuous.quotient_lift continuous_sqSphere1Fun _

private lemma rp1ToS1Fun_bijective : Function.Bijective rp1ToS1Fun := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        have hx : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
          have h1 : ‖x.1‖ = 1 := by have h := x.2; rwa [Metric.mem_sphere, dist_zero_right] at h
          have h2 := euclideanSpace_norm_sq' (d := 2) x.1
          rw [h1, one_pow, Fin.sum_univ_two] at h2; linarith
        have hy : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by
          have h1 : ‖y.1‖ = 1 := by have h := y.2; rwa [Metric.mem_sphere, dist_zero_right] at h
          have h2 := euclideanSpace_norm_sq' (d := 2) y.1
          rw [h1, one_pow, Fin.sum_univ_two] at h2; linarith
        have h0 : x.1 0 ^ 2 - x.1 1 ^ 2 = y.1 0 ^ 2 - y.1 1 ^ 2 := by
          simpa [rp1ToS1Fun, sqSphere1Fun] using congrArg (fun z : EucSphere 1 => z.1 0) hab
        have h1 : 2 * x.1 0 * x.1 1 = 2 * y.1 0 * y.1 1 := by
          simpa [rp1ToS1Fun, sqSphere1Fun] using congrArg (fun z : EucSphere 1 => z.1 1) hab
        have hx0 : x.1 0 ^ 2 = y.1 0 ^ 2 := by linarith
        have hx1 : x.1 1 ^ 2 = y.1 1 ^ 2 := by linarith
        have h0cases : y.1 0 = x.1 0 ∨ y.1 0 = -x.1 0 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0.symm with h | h <;> [exact Or.inl h; exact Or.inr h]
        have h1cases : y.1 1 = x.1 1 ∨ y.1 1 = -x.1 1 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1.symm with h | h <;> [exact Or.inl h; exact Or.inr h]
        apply Quotient.sound
        change y.1 = x.1 ∨ y.1 = -x.1
        rcases h0cases with h0e | h0e <;> rcases h1cases with h1e | h1e
        · left; ext i; fin_cases i <;> simp [h0e, h1e]
        · by_cases hx0z : x.1 0 = 0
          · right; ext i; fin_cases i <;> simp [h0e, h1e, hx0z]
          · have hx1z : x.1 1 = 0 := by
              have : 4 * x.1 0 * x.1 1 = 0 := by rw [h0e, h1e] at h1; linarith
              have hmul : x.1 0 * x.1 1 = 0 := by linarith
              exact (mul_eq_zero.mp hmul).resolve_left hx0z
            left; ext i; fin_cases i <;> simp [h0e, h1e, hx1z]
        · by_cases hx0z : x.1 0 = 0
          · left; ext i; fin_cases i <;> simp [h0e, h1e, hx0z]
          · have hx1z : x.1 1 = 0 := by
              have : 4 * x.1 0 * x.1 1 = 0 := by rw [h0e, h1e] at h1; linarith
              have hmul : x.1 0 * x.1 1 = 0 := by linarith
              exact (mul_eq_zero.mp hmul).resolve_left hx0z
            right; ext i; fin_cases i <;> simp [h0e, h1e, hx1z]
        · right; ext i; fin_cases i <;> simp [h0e, h1e]
  · intro y
    have hy : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by
      have h1 : ‖y.1‖ = 1 := by have h := y.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have h2 := euclideanSpace_norm_sq' (d := 2) y.1
      rw [h1, one_pow, Fin.sum_univ_two] at h2; linarith
    have hu1 : 0 ≤ (1 + y.1 0) / 2 := by nlinarith [sq_nonneg (y.1 1)]
    have hu2 : 0 ≤ (1 - y.1 0) / 2 := by nlinarith [sq_nonneg (y.1 1)]
    let a : ℝ := Real.sqrt ((1 + y.1 0) / 2)
    let b : ℝ := if 0 ≤ y.1 1 then Real.sqrt ((1 - y.1 0) / 2) else -Real.sqrt ((1 - y.1 0) / 2)
    have ha2 : a ^ 2 = (1 + y.1 0) / 2 := Real.sq_sqrt hu1
    have hb2 : b ^ 2 = (1 - y.1 0) / 2 := by
      dsimp only [b]
      split_ifs
      · exact Real.sq_sqrt hu2
      · rw [neg_sq, Real.sq_sqrt hu2]
    have hab : 2 * a * b = y.1 1 := by
      have hprod : a * Real.sqrt ((1 - y.1 0) / 2) = |y.1 1| / 2 := by
        have hmul : ((1 + y.1 0) / 2) * ((1 - y.1 0) / 2) = (y.1 1 / 2) ^ 2 := by nlinarith
        dsimp only [a]
        rw [← Real.sqrt_mul hu1, hmul, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [b]
      split_ifs with hpos
      · rw [mul_assoc, hprod, abs_of_nonneg hpos]; ring
      · push_neg at hpos
        rw [mul_neg, mul_assoc, hprod, abs_of_neg hpos]; ring
    let x : EucSphere 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]‖ ^ 2 = 1 := by
          rw [euclideanSpace_norm_sq', Fin.sum_univ_two]
          change a ^ 2 + b ^ 2 = 1
          linarith
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b])]⟩
    refine ⟨rpQuot 1 x, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change a ^ 2 - b ^ 2 = y.1 0
      linarith
    · change 2 * a * b = y.1 1
      exact hab

def rp1HomeoSphere1 : RPFin 1 ≃ₜ Sphere 1 := by
  haveI : CompactSpace (RPFin 1) := by
    have hcomp : IsCompact (Set.range (rpQuot 1)) :=
      isCompact_range (rpQuot 1).continuous
    have hsurj : Function.Surjective (rpQuot 1) := Quotient.exists_rep
    rw [Set.range_eq_univ.mpr hsurj] at hcomp
    exact isCompact_univ_iff.mp hcomp
  exact continuous_rp1ToS1Fun.homeoOfEquivCompactToT2 (f := Equiv.ofBijective rp1ToS1Fun rp1ToS1Fun_bijective)

end

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj

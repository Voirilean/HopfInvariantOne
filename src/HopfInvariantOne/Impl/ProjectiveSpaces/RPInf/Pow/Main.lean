import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Small

/-!
# Nonzero cup powers in finite real projective spaces `ℝP^n` (`M6C2`)

We prove that for every `n ≥ 1`, `t ≤ n`, and every nonzero class
`y ∈ H¹(ℝP^n; ℤ₂)`, the `t`-fold cup power `y^t ∈ H^t(ℝP^n; ℤ₂)` is nonzero.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow

open CategoryTheory
open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Impl.Cohomology.Main

attribute [local instance] Classical.propDecidable

/-! ### Section 0: Helpers for `StdSimplex` coordinates -/

/-- The `i`-th barycentric coordinate of `t : StdSimplex m`. -/
private def pt {m : ℕ} (t : StdSimplex m) (i : Fin (m + 1)) : NNReal := t.1 i

private lemma pt_sum {m : ℕ} (t : StdSimplex m) :
    ∑ i : Fin (m + 1), pt t i = 1 := t.2

private lemma toTopMap_apply {a b : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (t : StdSimplex a) (j : Fin (b + 1)) :
    pt (SimplexCategory.toTop.map f t) j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => f.toOrderHom i = j), pt t i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter, pt]
  refine Finset.sum_congr rfl fun i _ => ?_
  convert rfl

/-! ### Section 1: Basic geometry of `S^n` and `ℝP^n` -/

/-- The quotient projection `S^n → ℝP^n`. -/
private noncomputable def rpProj (n : ℕ) : C(EucSphere n, RPFin n) where
  toFun := Quotient.mk (rpFinSetoid n)
  continuous_toFun := continuous_quotient_mk'

/-- The antipodal involution `x ↦ -x` on `S^n`. -/
private def negSphere {n : ℕ} (x : EucSphere n) : EucSphere n :=
  ⟨-x.1, by simp [Metric.mem_sphere]⟩

private lemma negSphere_continuous (n : ℕ) : Continuous (negSphere (n := n)) :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _

private lemma negSphere_neg {n : ℕ} (x : EucSphere n) : negSphere (negSphere x) = x :=
  Subtype.ext (neg_neg x.1)

private lemma norm_sphere_eq_one {n : ℕ} (x : EucSphere n) : ‖x.1‖ = 1 := by
  have hx := Metric.mem_sphere.mp x.2
  rwa [dist_zero_right] at hx

private lemma sphere_ne_zero {n : ℕ} (x : EucSphere n) : x.1 ≠ 0 := by
  intro h
  have h1 := norm_sphere_eq_one x
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma negSphere_ne_self {n : ℕ} (x : EucSphere n) : negSphere x ≠ x := by
  intro h
  have hv : -x.1 = x.1 := congrArg Subtype.val h
  have h2 : (2 : ℝ) • x.1 = 0 := by
    calc (2 : ℝ) • x.1 = x.1 + x.1 := two_smul ℝ x.1
      _ = -x.1 + x.1 := by rw [hv]
      _ = 0 := neg_add_cancel x.1
  have hx0 : x.1 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact sphere_ne_zero x hx0

private lemma dist_negSphere {n : ℕ} (x : EucSphere n) : dist (negSphere x) x = 2 := by
  change dist (-x.1) x.1 = 2
  rw [dist_eq_norm]
  have hsub : -x.1 - x.1 = (-2 : ℝ) • x.1 := by
    rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
  rw [hsub, norm_smul, Real.norm_eq_abs, norm_sphere_eq_one]
  norm_num

private lemma rpProj_negSphere {n : ℕ} (x : EucSphere n) :
    rpProj n (negSphere x) = rpProj n x := by
  apply Quotient.sound
  right
  change x.1 = -(-x.1)
  exact (neg_neg x.1).symm

private lemma eq_or_eq_negSphere_of_rpProj_eq {n : ℕ} {x y : EucSphere n}
    (h : rpProj n x = rpProj n y) : y = x ∨ y = negSphere x := by
  have hr : (rpFinSetoid n).r x y := Quotient.exact h
  rcases hr with h1 | h2
  · left; exact Subtype.ext h1
  · right; exact Subtype.ext h2

private lemma eq_of_rpProj_eq_of_dist_lt {n : ℕ} {x y : EucSphere n}
    (hp : rpProj n x = rpProj n y) (hd : dist y x < 2) : y = x := by
  rcases eq_or_eq_negSphere_of_rpProj_eq hp with rfl | rfl
  · rfl
  · rw [dist_negSphere] at hd
    linarith

private lemma isOpenMap_rpProj (n : ℕ) : IsOpenMap (rpProj n) := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen ((rpProj n) ⁻¹' ((rpProj n) '' U))
  have hpre : (rpProj n) ⁻¹' ((rpProj n) '' U) = U ∪ (negSphere ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases eq_or_eq_negSphere_of_rpProj_eq hyx with rfl | rfl
      · left; exact hy
      · right; rwa [negSphere_neg]
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨negSphere x, hx, rpProj_negSphere x⟩
  rw [hpre]
  exact hU.union (hU.preimage (negSphere_continuous n))

/-- Standard basis vector `e_k ∈ S^n`. -/
private noncomputable def stdBasisSphere (n : ℕ) (k : Fin (n + 1)) : EucSphere n :=
  ⟨EuclideanSpace.single k (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]
    norm_num⟩

private lemma stdBasisSphere_apply (n : ℕ) (k j : Fin (n + 1)) :
    (stdBasisSphere n k).1 j = if j = k then 1 else 0 := by
  simp [stdBasisSphere, EuclideanSpace.single_apply]

private lemma rpProj_stdBasisSphere_injective (n : ℕ) :
    Function.Injective (fun k : Fin (n + 1) => rpProj n (stdBasisSphere n k)) := by
  intro j k hjk
  by_contra hne
  rcases eq_or_eq_negSphere_of_rpProj_eq hjk with heq | heq
  · have hval := congrArg (fun v : EucSphere n => v.1 j) heq
    simp [stdBasisSphere_apply, hne] at hval
  · have hval := congrArg (fun v : EucSphere n => v.1 j) heq
    simp [negSphere, stdBasisSphere_apply, hne] at hval

/-! ### Section 2: Coordinate open cover and local continuous sections of `S^n → ℝP^n` -/

/-- The `j`-th coordinate chart `V_j = { [x] ∈ ℝP^n | x_j ≠ 0 }`. -/
private def coordOpen (n : ℕ) (j : Fin (n + 1)) : Set (RPFin n) :=
  { q | ∀ x : EucSphere n, rpProj n x = q → x.1 j ≠ 0 }

private lemma mem_coordOpen_iff {n : ℕ} {j : Fin (n + 1)} {x : EucSphere n} :
    rpProj n x ∈ coordOpen n j ↔ x.1 j ≠ 0 := by
  constructor
  · intro h; exact h x rfl
  · intro hx y hy
    rcases eq_or_eq_negSphere_of_rpProj_eq hy.symm with rfl | rfl
    · exact hx
    · change -x.1 j ≠ 0
      exact neg_ne_zero.mpr hx

private lemma isOpen_coordOpen (n : ℕ) (j : Fin (n + 1)) : IsOpen (coordOpen n j) := by
  rw [isOpen_coinduced]
  change IsOpen ((rpProj n) ⁻¹' coordOpen n j)
  have hpre : (rpProj n) ⁻¹' coordOpen n j = { x : EucSphere n | x.1 j ≠ 0 } := by
    ext x; exact mem_coordOpen_iff
  rw [hpre]
  exact isOpen_ne.preimage ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)

private lemma coordOpen_cover (n : ℕ) : (⋃ j : Fin (n + 1), coordOpen n j) = Set.univ := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  by_contra h
  push_neg at h
  apply sphere_ne_zero x
  ext j
  have hj : rpProj n x ∉ coordOpen n j := h j
  rw [mem_coordOpen_iff] at hj
  push_neg at hj
  exact hj

private lemma existsUnique_pos_rep {n : ℕ} {j : Fin (n + 1)} {q : RPFin n}
    (hq : q ∈ coordOpen n j) :
    ∃! x : EucSphere n, rpProj n x = q ∧ 0 < x.1 j := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  have hne : x.1 j ≠ 0 := mem_coordOpen_iff.mp hq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨negSphere x, ⟨rpProj_negSphere x, by change 0 < -x.1 j; linarith⟩, ?_⟩
    rintro y ⟨hy, hypos⟩
    rcases eq_or_eq_negSphere_of_rpProj_eq hy.symm with rfl | rfl
    · linarith
    · rfl
  · refine ⟨x, ⟨rfl, hgt⟩, ?_⟩
    rintro y ⟨hy, hypos⟩
    rcases eq_or_eq_negSphere_of_rpProj_eq hy.symm with rfl | rfl
    · rfl
    · change 0 < -x.1 j at hypos
      linarith

/-- Local continuous section `V_j → S^n` picking the representative with positive `j`-th coordinate. -/
private noncomputable def coordSecFun (n : ℕ) (j : Fin (n + 1)) (q : coordOpen n j) : EucSphere n :=
  (existsUnique_pos_rep q.2).choose

private lemma coordSecFun_proj {n : ℕ} {j : Fin (n + 1)} (q : coordOpen n j) :
    rpProj n (coordSecFun n j q) = q.1 :=
  (existsUnique_pos_rep q.2).choose_spec.1.1

private lemma coordSecFun_pos {n : ℕ} {j : Fin (n + 1)} (q : coordOpen n j) :
    0 < (coordSecFun n j q).1 j :=
  (existsUnique_pos_rep q.2).choose_spec.1.2

private lemma coordSecFun_continuous (n : ℕ) (j : Fin (n + 1)) :
    Continuous (coordSecFun n j) := by
  rw [continuous_def]
  intro W hW
  have hopen : IsOpen (W ∩ { x : EucSphere n | 0 < x.1 j }) :=
    hW.inter (isOpen_lt continuous_const ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))
  have himg : IsOpen ((rpProj n) '' (W ∩ { x : EucSphere n | 0 < x.1 j })) :=
    isOpenMap_rpProj n _ hopen
  have hpre : coordSecFun n j ⁻¹' W =
      Subtype.val ⁻¹' ((rpProj n) '' (W ∩ { x : EucSphere n | 0 < x.1 j })) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hq
      exact ⟨coordSecFun n j q, ⟨hq, coordSecFun_pos q⟩, coordSecFun_proj q⟩
    · rintro ⟨x, ⟨hxW, hxpos⟩, hxq⟩
      have heq : x = coordSecFun n j q :=
        (existsUnique_pos_rep q.2).choose_spec.2 x ⟨hxq, hxpos⟩
      rwa [← heq]
  rw [hpre]
  exact himg.preimage continuous_subtype_val

/-! ### Section 3: Uniqueness of lifts and radial Lebesgue-number lifting of simplices -/

private lemma lift_unique_of_connected {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {n : ℕ} {g₁ g₂ : C(Y, EucSphere n)}
    (hp : (rpProj n).comp g₁ = (rpProj n).comp g₂)
    {y₀ : Y} (h0 : g₁ y₀ = g₂ y₀) : g₁ = g₂ := by
  let S : Set Y := { y | g₁ y = g₂ y }
  have hS_open : IsOpen S := by
    have heq : S = { y | dist (g₁ y) (g₂ y) < 1 } := by
      ext y
      simp only [S, Set.mem_setOf_eq]
      constructor
      · intro h; rw [h, dist_self]; norm_num
      · intro hd
        have hpy : rpProj n (g₁ y) = rpProj n (g₂ y) :=
          congrArg (fun f : C(Y, RPFin n) => f y) hp
        exact (eq_of_rpProj_eq_of_dist_lt hpy (by rw [dist_comm]; linarith)).symm
    rw [heq]
    exact isOpen_lt (g₁.continuous.dist g₂.continuous) continuous_const
  have hS_closed : IsClosed S := isClosed_eq g₁.continuous g₂.continuous
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨y₀, h0⟩
  apply ContinuousMap.ext
  intro y
  have hy : y ∈ S := by rw [hS_univ]; trivial
  exact hy

/-- The `k`-th vertex of `StdSimplex m`. -/
private noncomputable def stdVertex (m : ℕ) (k : Fin (m + 1)) : StdSimplex m :=
  ⟨fun i : Fin (m + 1) => if i = k then (1 : NNReal) else (0 : NNReal), by
    show ∑ i : Fin (m + 1), (if i = k then (1 : NNReal) else (0 : NNReal)) = 1
    simp⟩

private lemma stdVertex_pt (m : ℕ) (k i : Fin (m + 1)) :
    pt (stdVertex m k) i = if i = k then 1 else 0 := rfl

private lemma stdSimplex_coord_le_one {m : ℕ} (x : StdSimplex m) (i : Fin (m + 1)) :
    (pt x i : ℝ) ≤ 1 := by
  have hle : pt x i ≤ ∑ j : Fin (m + 1), pt x j :=
    Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i)
  rw [pt_sum x] at hle
  exact_mod_cast hle

private lemma stdSimplex_coord_nonneg {m : ℕ} (x : StdSimplex m) (i : Fin (m + 1)) :
    (0 : ℝ) ≤ (pt x i : ℝ) := (pt x i).coe_nonneg

/-- Straight-line segment `(1 - s) u + s v` in `StdSimplex m` for `s ∈ [0, 1]`. -/
private noncomputable def segPt {m : ℕ} (u v : StdSimplex m) (s : Set.Icc (0 : ℝ) 1) :
    StdSimplex m :=
  ⟨fun i : Fin (m + 1) => Real.toNNReal (1 - s.1) * pt u i + Real.toNNReal s.1 * pt v i, by
    show ∑ i : Fin (m + 1), (Real.toNNReal (1 - s.1) * pt u i + Real.toNNReal s.1 * pt v i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pt_sum u, pt_sum v,
      mul_one, mul_one]
    ext
    simp [Real.coe_toNNReal _ (by linarith [s.2.2] : 0 ≤ 1 - s.1),
      Real.coe_toNNReal _ s.2.1]⟩

private lemma segPt_continuous {m : ℕ} (u v : StdSimplex m) :
    Continuous (segPt u v) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h1 : Continuous (fun s : Set.Icc (0 : ℝ) 1 => Real.toNNReal (1 - s.1)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
  have h2 : Continuous (fun s : Set.Icc (0 : ℝ) 1 => Real.toNNReal s.1) :=
    continuous_real_toNNReal.comp continuous_subtype_val
  exact (h1.mul continuous_const).add (h2.mul continuous_const)

private lemma segPt_zero {m : ℕ} (u v : StdSimplex m) :
    segPt u v ⟨0, by norm_num, by norm_num⟩ = u := by
  apply Subtype.ext; funext i; apply NNReal.eq
  change ((Real.toNNReal (1 - 0) * pt u i + Real.toNNReal 0 * pt v i : NNReal) : ℝ) = (pt u i : ℝ)
  simp

private lemma segPt_one {m : ℕ} (u v : StdSimplex m) :
    segPt u v ⟨1, by norm_num, by norm_num⟩ = v := by
  apply Subtype.ext; funext i; apply NNReal.eq
  change ((Real.toNNReal (1 - 1) * pt u i + Real.toNNReal 1 * pt v i : NNReal) : ℝ) = (pt v i : ℝ)
  simp

private lemma dist_segPt_le {m : ℕ} (u v : StdSimplex m) (s : Set.Icc (0 : ℝ) 1) :
    dist (segPt u v s) u ≤ dist v u := by
  change dist (segPt u v s).1 u.1 ≤ dist v.1 u.1
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [NNReal.dist_eq]
  have hdiff : (pt (segPt u v s) i : ℝ) - (pt u i : ℝ) = s.1 * ((pt v i : ℝ) - (pt u i : ℝ)) := by
    have hpt : (pt (segPt u v s) i : ℝ) = (1 - s.1) * (pt u i : ℝ) + s.1 * (pt v i : ℝ) := by
      change ((Real.toNNReal (1 - s.1) * pt u i + Real.toNNReal s.1 * pt v i : NNReal) : ℝ) = _
      simp [Real.coe_toNNReal _ (by linarith [s.2.2] : 0 ≤ 1 - s.1),
        Real.coe_toNNReal _ s.2.1]
    rw [hpt]; ring
  change |(pt (segPt u v s) i : ℝ) - (pt u i : ℝ)| ≤ dist v.1 u.1
  rw [hdiff, abs_mul, abs_of_nonneg s.2.1]
  have hvi : |(pt v i : ℝ) - (pt u i : ℝ)| ≤ dist v.1 u.1 := by
    rw [← NNReal.dist_eq]
    exact dist_le_pi_dist v.1 u.1 i
  calc s.1 * |(pt v i : ℝ) - (pt u i : ℝ)| ≤ 1 * dist v.1 u.1 :=
        mul_le_mul s.2.2 hvi (abs_nonneg _) zero_le_one
    _ = dist v.1 u.1 := one_mul _

/-- Radial interpolation `((N - k)/N) v_0 + (k/N) x` in `StdSimplex m`. -/
private noncomputable def radialPt (m N k : ℕ) (hN : 0 < N) (hk : k ≤ N) (x : StdSimplex m) :
    StdSimplex m :=
  ⟨fun i => (((N - k : ℕ) : NNReal) / (N : NNReal)) * pt (stdVertex m 0) i +
            ((k : NNReal) / (N : NNReal)) * pt x i, by
    change ∑ i : Fin (m + 1),
      ((((N - k : ℕ) : NNReal) / (N : NNReal)) * pt (stdVertex m 0) i +
        ((k : NNReal) / (N : NNReal)) * pt x i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      pt_sum (stdVertex m 0), pt_sum x, mul_one, mul_one, ← add_div]
    have hsum : ((N - k : ℕ) : NNReal) + (k : NNReal) = (N : NNReal) := by
      exact_mod_cast Nat.sub_add_cancel hk
    rw [hsum, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]⟩

private lemma radialPt_continuous (m N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    Continuous (radialPt m N k hN hk) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

private lemma radialPt_zero (m N : ℕ) (hN : 0 < N) (x : StdSimplex m) :
    radialPt m N 0 hN (Nat.zero_le N) x = stdVertex m 0 := by
  ext i
  change (((N - 0 : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
      ((0 : ℕ) : ℝ) / (N : ℝ) * (pt x i : ℝ) = (pt (stdVertex m 0) i : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp [div_self hN0]

private lemma radialPt_top (m N : ℕ) (hN : 0 < N) (x : StdSimplex m) :
    radialPt m N N hN (le_refl N) x = x := by
  ext i
  change (((N - N : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
      ((N : ℕ) : ℝ) / (N : ℝ) * (pt x i : ℝ) = (pt x i : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp [div_self hN0]

private lemma radialPt_vertex0 (m N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    radialPt m N k hN hk (stdVertex m 0) = stdVertex m 0 := by
  ext i
  change (((N - k : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
      ((k : ℕ) : ℝ) / (N : ℝ) * (pt (stdVertex m 0) i : ℝ) = (pt (stdVertex m 0) i : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNk : ((N - k : ℕ) : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  calc (((N - k : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
        ((k : ℕ) : ℝ) / (N : ℝ) * (pt (stdVertex m 0) i : ℝ)
      = ((((N - k : ℕ) : ℝ) + (k : ℝ)) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) := by ring
    _ = ((N : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) := by rw [hNk]
    _ = (pt (stdVertex m 0) i : ℝ) := by rw [div_self hN0, one_mul]

private lemma dist_radialPt_succ_le (m N k : ℕ) (hN : 0 < N) (hk : k + 1 ≤ N) (x : StdSimplex m) :
    dist (radialPt m N (k + 1) hN hk x) (radialPt m N k hN (Nat.le_of_succ_le hk) x) ≤
      (1 : ℝ) / (N : ℝ) := by
  change dist (radialPt m N (k + 1) hN hk x).1
      (radialPt m N k hN (Nat.le_of_succ_le hk) x).1 ≤ (1 : ℝ) / (N : ℝ)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [NNReal.dist_eq]
  have hsub : ((N - k : ℕ) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) + 1 := by
    have : N - k = N - (k + 1) + 1 := by omega
    exact_mod_cast this
  have hdiff : (pt (radialPt m N (k + 1) hN hk x) i : ℝ) -
      (pt (radialPt m N k hN (Nat.le_of_succ_le hk) x) i : ℝ) =
      ((1 : ℝ) / (N : ℝ)) * ((pt x i : ℝ) - (pt (stdVertex m 0) i : ℝ)) := by
    change ((((N - (k + 1) : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
        (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * (pt x i : ℝ)) -
      ((((N - k : ℕ) : ℝ) / (N : ℝ)) * (pt (stdVertex m 0) i : ℝ) +
        ((k : ℝ) / (N : ℝ)) * (pt x i : ℝ)) = _
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring
  change |(pt (radialPt m N (k + 1) hN hk x) i : ℝ) -
      (pt (radialPt m N k hN (Nat.le_of_succ_le hk) x) i : ℝ)| ≤ (1 : ℝ) / (N : ℝ)
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hxi0 := stdSimplex_coord_nonneg x i
  have hxi1 := stdSimplex_coord_le_one x i
  have hv0 := stdSimplex_coord_nonneg (stdVertex m 0) i
  have hv1 := stdSimplex_coord_le_one (stdVertex m 0) i
  have habs : |(pt x i : ℝ) - (pt (stdVertex m 0) i : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc ((1 : ℝ) / (N : ℝ)) * |(pt x i : ℝ) - (pt (stdVertex m 0) i : ℝ)|
      ≤ ((1 : ℝ) / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (1 : ℝ) / (N : ℝ) := mul_one _

/-- Stepping a lift from `u` to `v` inside a chart `V_j` containing the segment `[u, v]`. -/
private noncomputable def stepLift {n : ℕ} (j : Fin (n + 1))
    {q₀ q₁ : RPFin n} (h0 : q₀ ∈ coordOpen n j) (h1 : q₁ ∈ coordOpen n j)
    (y : EucSphere n) : EucSphere n :=
  if coordSecFun n j ⟨q₀, h0⟩ = y then coordSecFun n j ⟨q₁, h1⟩
  else negSphere (coordSecFun n j ⟨q₁, h1⟩)

private lemma stepLift_proj {n : ℕ} (j : Fin (n + 1))
    {q₀ q₁ : RPFin n} (h0 : q₀ ∈ coordOpen n j) (h1 : q₁ ∈ coordOpen n j)
    (y : EucSphere n) :
    rpProj n (stepLift j h0 h1 y) = q₁ := by
  unfold stepLift
  split_ifs
  · exact coordSecFun_proj ⟨q₁, h1⟩
  · rw [rpProj_negSphere]; exact coordSecFun_proj ⟨q₁, h1⟩

private lemma stepLift_indep {n m : ℕ} (f : SingSimplex (RPFin n) m)
    (u v : StdSimplex m) (y : EucSphere n) (hy : rpProj n y = f u)
    {j₁ j₂ : Fin (n + 1)}
    (h1 : ∀ s : Set.Icc (0 : ℝ) 1, f (segPt u v s) ∈ coordOpen n j₁)
    (h2 : ∀ s : Set.Icc (0 : ℝ) 1, f (segPt u v s) ∈ coordOpen n j₂)
    (hu1 : f u ∈ coordOpen n j₁) (hv1 : f v ∈ coordOpen n j₁)
    (hu2 : f u ∈ coordOpen n j₂) (hv2 : f v ∈ coordOpen n j₂) :
    stepLift j₁ hu1 hv1 y = stepLift j₂ hu2 hv2 y := by
  let s0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  haveI : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  let base1 : C(Set.Icc (0 : ℝ) 1, EucSphere n) :=
    ⟨fun s => coordSecFun n j₁ ⟨f (segPt u v s), h1 s⟩,
      (coordSecFun_continuous n j₁).comp
        ((f.continuous.comp (segPt_continuous u v)).subtype_mk h1)⟩
  let base2 : C(Set.Icc (0 : ℝ) 1, EucSphere n) :=
    ⟨fun s => coordSecFun n j₂ ⟨f (segPt u v s), h2 s⟩,
      (coordSecFun_continuous n j₂).comp
        ((f.continuous.comp (segPt_continuous u v)).subtype_mk h2)⟩
  let lift1 : C(Set.Icc (0 : ℝ) 1, EucSphere n) :=
    if coordSecFun n j₁ ⟨f u, hu1⟩ = y then base1
    else ⟨fun s => negSphere (base1 s), (negSphere_continuous n).comp base1.continuous⟩
  let lift2 : C(Set.Icc (0 : ℝ) 1, EucSphere n) :=
    if coordSecFun n j₂ ⟨f u, hu2⟩ = y then base2
    else ⟨fun s => negSphere (base2 s), (negSphere_continuous n).comp base2.continuous⟩
  have hproj1 : ∀ s, rpProj n (lift1 s) = f (segPt u v s) := by
    intro s
    dsimp only [lift1]
    split_ifs
    · exact coordSecFun_proj ⟨f (segPt u v s), h1 s⟩
    · exact (rpProj_negSphere _).trans (coordSecFun_proj ⟨f (segPt u v s), h1 s⟩)
  have hproj2 : ∀ s, rpProj n (lift2 s) = f (segPt u v s) := by
    intro s
    dsimp only [lift2]
    split_ifs
    · exact coordSecFun_proj ⟨f (segPt u v s), h2 s⟩
    · exact (rpProj_negSphere _).trans (coordSecFun_proj ⟨f (segPt u v s), h2 s⟩)
  have h0_1 : lift1 s0 = y := by
    dsimp only [lift1, base1]
    have hseg : segPt u v s0 = u := segPt_zero u v
    have hbase : coordSecFun n j₁ ⟨f (segPt u v s0), h1 s0⟩ = coordSecFun n j₁ ⟨f u, hu1⟩ := by
      congr 1; exact Subtype.ext (congrArg f hseg)
    split_ifs with h
    · exact hbase.trans h
    · change negSphere (coordSecFun n j₁ ⟨f (segPt u v s0), h1 s0⟩) = y
      rw [hbase]
      have hp : rpProj n (coordSecFun n j₁ ⟨f u, hu1⟩) = rpProj n y :=
        (coordSecFun_proj ⟨f u, hu1⟩).trans hy.symm
      rcases eq_or_eq_negSphere_of_rpProj_eq hp with h' | h'
      · exact absurd h'.symm h
      · exact h'.symm
  have h0_2 : lift2 s0 = y := by
    dsimp only [lift2, base2]
    have hseg : segPt u v s0 = u := segPt_zero u v
    have hbase : coordSecFun n j₂ ⟨f (segPt u v s0), h2 s0⟩ = coordSecFun n j₂ ⟨f u, hu2⟩ := by
      congr 1; exact Subtype.ext (congrArg f hseg)
    split_ifs with h
    · exact hbase.trans h
    · change negSphere (coordSecFun n j₂ ⟨f (segPt u v s0), h2 s0⟩) = y
      rw [hbase]
      have hp : rpProj n (coordSecFun n j₂ ⟨f u, hu2⟩) = rpProj n y :=
        (coordSecFun_proj ⟨f u, hu2⟩).trans hy.symm
      rcases eq_or_eq_negSphere_of_rpProj_eq hp with h' | h'
      · exact absurd h'.symm h
      · exact h'.symm
  have heq : lift1 = lift2 :=
    lift_unique_of_connected
      (by ext s; exact (hproj1 s).trans (hproj2 s).symm)
      (h0_1.trans h0_2.symm)
  have h1_1 : lift1 s1 = stepLift j₁ hu1 hv1 y := by
    dsimp only [lift1, base1, stepLift]
    have hseg : segPt u v s1 = v := segPt_one u v
    have hbase : coordSecFun n j₁ ⟨f (segPt u v s1), h1 s1⟩ = coordSecFun n j₁ ⟨f v, hv1⟩ := by
      congr 1; exact Subtype.ext (congrArg f hseg)
    split_ifs
    · exact hbase
    · change negSphere (coordSecFun n j₁ ⟨f (segPt u v s1), h1 s1⟩) = _
      rw [hbase]
  have h1_2 : lift2 s1 = stepLift j₂ hu2 hv2 y := by
    dsimp only [lift2, base2, stepLift]
    have hseg : segPt u v s1 = v := segPt_one u v
    have hbase : coordSecFun n j₂ ⟨f (segPt u v s1), h2 s1⟩ = coordSecFun n j₂ ⟨f v, hv2⟩ := by
      congr 1; exact Subtype.ext (congrArg f hseg)
    split_ifs
    · exact hbase
    · change negSphere (coordSecFun n j₂ ⟨f (segPt u v s1), h2 s1⟩) = _
      rw [hbase]
  rw [← h1_1, ← h1_2, heq]

/-- Every singular `m`-simplex in `ℝP^n` lifts uniquely to `S^n` once its value at vertex `0`
is specified. -/
private theorem lift_simplex {n m : ℕ} (f : SingSimplex (RPFin n) m)
    (y₀ : EucSphere n) (hy₀ : rpProj n y₀ = f (stdVertex m 0)) :
    ∃! g : SingSimplex (EucSphere n) m,
      (rpProj n).comp g = f ∧ g (stdVertex m 0) = y₀ := by
  haveI : CompactSpace (StdSimplex m) :=
    HopfInvariantOne.Impl.Cohomology.Excision.isCompact_stdSimplex m
  haveI : ConnectedSpace (StdSimplex m) := by
    haveI : PathConnectedSpace (StdSimplex m) :=
      ⟨⟨stdVertex m 0⟩, fun x y => ⟨⟨⟨fun t => segPt x y t, segPt_continuous x y⟩,
        segPt_zero x y, segPt_one x y⟩⟩⟩
    exact inferInstance
  have hcov : (Set.univ : Set (StdSimplex m)) ⊆ ⋃ j : Fin (n + 1), f ⁻¹' coordOpen n j := by
    intro x _
    have hx : f x ∈ ⋃ j : Fin (n + 1), coordOpen n j := by rw [coordOpen_cover n]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  rcases lebesgue_number_lemma_of_metric isCompact_univ
      (fun j => (isOpen_coordOpen n j).preimage f.continuous) hcov with ⟨δ, hδ, hleb⟩
  rcases exists_nat_one_div_lt hδ with ⟨M, hM⟩
  let N : ℕ := M + 1
  have hN : 0 < N := Nat.succ_pos M
  have hNδ : (1 : ℝ) / (N : ℝ) < δ := by simpa [N] using hM
  have hstep : ∀ k : ℕ, (hk : k ≤ N) →
      ∃ g : SingSimplex (EucSphere n) m,
        (∀ x, rpProj n (g x) = f (radialPt m N k hN hk x)) ∧
        g (stdVertex m 0) = y₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const _ y₀, fun x => ?_, rfl⟩
      rw [radialPt_zero]
      exact hy₀
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨gk, hgk_proj, hgk_v0⟩
      let u : StdSimplex m → StdSimplex m := radialPt m N k hN (Nat.le_of_succ_le hk)
      let v : StdSimplex m → StdSimplex m := radialPt m N (k + 1) hN hk
      have hdist_uv : ∀ x, dist (v x) (u x) ≤ (1 : ℝ) / (N : ℝ) :=
        dist_radialPt_succ_le m N k hN hk
      have hball : ∀ x, ∃ j : Fin (n + 1), Metric.ball (u x) δ ⊆ f ⁻¹' coordOpen n j :=
        fun x => hleb (u x) (Set.mem_univ _)
      have hseg_mem : ∀ x (j : Fin (n + 1)),
          Metric.ball (u x) δ ⊆ f ⁻¹' coordOpen n j →
          ∀ s : Set.Icc (0 : ℝ) 1, f (segPt (u x) (v x) s) ∈ coordOpen n j := by
        intro x j hj s
        apply hj
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (le_trans (dist_segPt_le (u x) (v x) s) (hdist_uv x)) hNδ
      let nextFun : StdSimplex m → EucSphere n := fun x =>
        let j := (hball x).choose
        have hj := (hball x).choose_spec
        have hu : f (u x) ∈ coordOpen n j := hj (Metric.mem_ball_self hδ)
        have hv : f (v x) ∈ coordOpen n j := hj (by
          rw [Metric.mem_ball]; exact lt_of_le_of_lt (hdist_uv x) hNδ)
        stepLift j hu hv (gk x)
      have hnext_eq : ∀ x (j : Fin (n + 1))
          (hs : ∀ s : Set.Icc (0 : ℝ) 1, f (segPt (u x) (v x) s) ∈ coordOpen n j)
          (hu : f (u x) ∈ coordOpen n j) (hv : f (v x) ∈ coordOpen n j),
          nextFun x = stepLift j hu hv (gk x) := by
        intro x j hs hu hv
        exact stepLift_indep f (u x) (v x) (gk x) (hgk_proj x)
          (hseg_mem x _ (hball x).choose_spec) hs _ _ hu hv
      have hnext_cont : Continuous nextFun := by
        rw [continuous_iff_continuousAt]
        intro x₀
        let j := (hball x₀).choose
        have hj : Metric.ball (u x₀) δ ⊆ f ⁻¹' coordOpen n j := (hball x₀).choose_spec
        let ε : ℝ := δ - (1 : ℝ) / (N : ℝ)
        have hε : 0 < ε := sub_pos.mpr hNδ
        let W : Set (StdSimplex m) := { x | dist (u x) (u x₀) < ε }
        have hW_open : IsOpen W :=
          isOpen_lt ((radialPt_continuous m N k hN _).dist continuous_const) continuous_const
        have hx₀W : x₀ ∈ W := by simp [W, hε]
        have hW_seg : ∀ x ∈ W, ∀ s : Set.Icc (0 : ℝ) 1, f (segPt (u x) (v x) s) ∈ coordOpen n j := by
          intro x hxW s
          apply hj
          rw [Metric.mem_ball]
          calc dist (segPt (u x) (v x) s) (u x₀)
              ≤ dist (segPt (u x) (v x) s) (u x) + dist (u x) (u x₀) := dist_triangle _ _ _
            _ ≤ (1 : ℝ) / (N : ℝ) + dist (u x) (u x₀) :=
                add_le_add_right (le_trans (dist_segPt_le (u x) (v x) s) (hdist_uv x)) _
            _ < (1 : ℝ) / (N : ℝ) + ε := add_lt_add_left hxW _
            _ = δ := by ring
        have hW_u : ∀ x ∈ W, f (u x) ∈ coordOpen n j := fun x hxW => by
          have := hW_seg x hxW ⟨0, by norm_num, by norm_num⟩
          rwa [segPt_zero] at this
        have hW_v : ∀ x ∈ W, f (v x) ∈ coordOpen n j := fun x hxW => by
          have := hW_seg x hxW ⟨1, by norm_num, by norm_num⟩
          rwa [segPt_one] at this
        let secU : W → EucSphere n := fun x => coordSecFun n j ⟨f (u x.1), hW_u x.1 x.2⟩
        let secV : W → EucSphere n := fun x => coordSecFun n j ⟨f (v x.1), hW_v x.1 x.2⟩
        have hsecU_cont : Continuous secU :=
          (coordSecFun_continuous n j).comp
            ((f.continuous.comp ((radialPt_continuous m N k hN _).comp continuous_subtype_val)).subtype_mk
              (fun x => hW_u x.1 x.2))
        have hsecV_cont : Continuous secV :=
          (coordSecFun_continuous n j).comp
            ((f.continuous.comp ((radialPt_continuous m N (k + 1) hN _).comp continuous_subtype_val)).subtype_mk
              (fun x => hW_v x.1 x.2))
        by_cases hsign : coordSecFun n j ⟨f (u x₀), hW_u x₀ hx₀W⟩ = gk x₀
        · let W' : Set (StdSimplex m) :=
            Subtype.val '' { x : W | dist (secU x) (gk x.1) < 1 }
          have hW'_open : IsOpen W' :=
            hW_open.isOpenMap_subtype_val _
              (isOpen_lt (hsecU_cont.dist (gk.continuous.comp continuous_subtype_val)) continuous_const)
          have hx₀W' : x₀ ∈ W' :=
            ⟨⟨x₀, hx₀W⟩, by simp [secU, hsign], rfl⟩
          have hagree : ∀ (x : StdSimplex m) (hx : x ∈ W'),
              ∃ hxW : x ∈ W, nextFun x = secV ⟨x, hxW⟩ := by
            rintro x ⟨⟨x, hxW⟩, hdist, rfl⟩
            refine ⟨hxW, ?_⟩
            rw [hnext_eq x j (hW_seg x hxW) (hW_u x hxW) (hW_v x hxW)]
            have hdist' : dist (coordSecFun n j ⟨f (u x), hW_u x hxW⟩) (gk x) < 1 := hdist
            have heq_u : coordSecFun n j ⟨f (u x), hW_u x hxW⟩ = gk x := by
              have hp : rpProj n (gk x) = rpProj n (coordSecFun n j ⟨f (u x), hW_u x hxW⟩) :=
                (hgk_proj x).trans (coordSecFun_proj ⟨f (u x), hW_u x hxW⟩).symm
              exact eq_of_rpProj_eq_of_dist_lt hp (by linarith)
            simp [stepLift, heq_u, secV]
          have hEv : nextFun =ᶠ[nhds x₀] fun z =>
              if hz : z ∈ W then secV ⟨z, hz⟩ else nextFun z := by
            filter_upwards [hW'_open.mem_nhds hx₀W'] with z hz
            rcases hagree z hz with ⟨hzW, hzEq⟩
            rw [dif_pos hzW]
            exact hzEq
          have hcont_ext : ContinuousAt (fun z => if hz : z ∈ W then secV ⟨z, hz⟩ else nextFun z) x₀ := by
            rw [Metric.continuousAt_iff]
            intro r hr
            have hsec := Metric.continuousAt_iff.mp (hsecV_cont.continuousAt (x := ⟨x₀, hx₀W⟩)) r hr
            rcases hsec with ⟨ρ, hρ, hρspec⟩
            rcases Metric.isOpen_iff.mp hW_open x₀ hx₀W with ⟨ρ₂, hρ₂, hρ₂spec⟩
            refine ⟨min ρ ρ₂, lt_min hρ hρ₂, fun z hz => ?_⟩
            have hzW : z ∈ W := hρ₂spec (lt_of_lt_of_le hz (min_le_right _ _))
            rw [dif_pos hzW, dif_pos hx₀W]
            exact hρspec (lt_of_lt_of_le hz (min_le_left _ _))
          exact hcont_ext.congr hEv.symm
        · have hsign_neg : coordSecFun n j ⟨f (u x₀), hW_u x₀ hx₀W⟩ = negSphere (gk x₀) := by
            have hp : rpProj n (gk x₀) = rpProj n (coordSecFun n j ⟨f (u x₀), hW_u x₀ hx₀W⟩) :=
              (hgk_proj x₀).trans (coordSecFun_proj ⟨f (u x₀), hW_u x₀ hx₀W⟩).symm
            rcases eq_or_eq_negSphere_of_rpProj_eq hp with h | h
            · exact absurd h hsign
            · exact h
          let W' : Set (StdSimplex m) :=
            Subtype.val '' { x : W | 1 < dist (secU x) (gk x.1) }
          have hW'_open : IsOpen W' :=
            hW_open.isOpenMap_subtype_val _
              (isOpen_lt continuous_const (hsecU_cont.dist (gk.continuous.comp continuous_subtype_val)))
          have hx₀W' : x₀ ∈ W' :=
            ⟨⟨x₀, hx₀W⟩, by simp [secU, hsign_neg, dist_negSphere], rfl⟩
          have hagree : ∀ (x : StdSimplex m) (hx : x ∈ W'),
              ∃ hxW : x ∈ W, nextFun x = negSphere (secV ⟨x, hxW⟩) := by
            rintro x ⟨⟨x, hxW⟩, hdist, rfl⟩
            refine ⟨hxW, ?_⟩
            rw [hnext_eq x j (hW_seg x hxW) (hW_u x hxW) (hW_v x hxW)]
            have hdist' : 1 < dist (coordSecFun n j ⟨f (u x), hW_u x hxW⟩) (gk x) := hdist
            have hne_u : coordSecFun n j ⟨f (u x), hW_u x hxW⟩ ≠ gk x := by
              intro h; rw [h, dist_self] at hdist'; norm_num at hdist'
            simp [stepLift, hne_u, secV]
          have hEv : nextFun =ᶠ[nhds x₀] fun z =>
              if hz : z ∈ W then negSphere (secV ⟨z, hz⟩) else nextFun z := by
            filter_upwards [hW'_open.mem_nhds hx₀W'] with z hz
            rcases hagree z hz with ⟨hzW, hzEq⟩
            rw [dif_pos hzW]
            exact hzEq
          have hcont_ext : ContinuousAt (fun z => if hz : z ∈ W then negSphere (secV ⟨z, hz⟩) else nextFun z) x₀ := by
            rw [Metric.continuousAt_iff]
            intro r hr
            have hsec := Metric.continuousAt_iff.mp
              (((negSphere_continuous n).comp hsecV_cont).continuousAt (x := ⟨x₀, hx₀W⟩)) r hr
            rcases hsec with ⟨ρ, hρ, hρspec⟩
            rcases Metric.isOpen_iff.mp hW_open x₀ hx₀W with ⟨ρ₂, hρ₂, hρ₂spec⟩
            refine ⟨min ρ ρ₂, lt_min hρ hρ₂, fun z hz => ?_⟩
            have hzW : z ∈ W := hρ₂spec (lt_of_lt_of_le hz (min_le_right _ _))
            rw [dif_pos hzW, dif_pos hx₀W]
            exact hρspec (lt_of_lt_of_le hz (min_le_left _ _))
          exact hcont_ext.congr hEv.symm
      refine ⟨⟨nextFun, hnext_cont⟩, ?_, ?_⟩
      · intro x
        exact stepLift_proj _ _ _ _
      · have hu0 : u (stdVertex m 0) = stdVertex m 0 := radialPt_vertex0 m N k hN _
        have hv0 : v (stdVertex m 0) = stdVertex m 0 := radialPt_vertex0 m N (k + 1) hN _
        have hj0 := hseg_mem (stdVertex m 0) _ (hball (stdVertex m 0)).choose_spec
        have hu0_mem : f (u (stdVertex m 0)) ∈ coordOpen n (hball (stdVertex m 0)).choose := by
          have h0 := hj0 ⟨0, by norm_num, by norm_num⟩
          rwa [segPt_zero] at h0
        have hv0_mem : f (v (stdVertex m 0)) ∈ coordOpen n (hball (stdVertex m 0)).choose := by
          have h1 := hj0 ⟨1, by norm_num, by norm_num⟩
          rwa [segPt_one] at h1
        have hsec_eq : coordSecFun n (hball (stdVertex m 0)).choose
              ⟨f (v (stdVertex m 0)), hv0_mem⟩ =
            coordSecFun n (hball (stdVertex m 0)).choose
              ⟨f (u (stdVertex m 0)), hu0_mem⟩ := by
          congr 1
          exact Subtype.ext (show f (v (stdVertex m 0)) = f (u (stdVertex m 0)) by rw [hu0, hv0])
        change nextFun (stdVertex m 0) = y₀
        rw [hnext_eq (stdVertex m 0) _ hj0 hu0_mem hv0_mem]
        unfold stepLift
        rw [hsec_eq, hgk_v0]
        split_ifs with h
        · exact h
        · have hp : rpProj n (coordSecFun n (hball (stdVertex m 0)).choose
              ⟨f (u (stdVertex m 0)), hu0_mem⟩) = rpProj n y₀ := by
            rw [coordSecFun_proj]
            change f (u (stdVertex m 0)) = rpProj n y₀
            rw [hu0, hy₀]
          rcases eq_or_eq_negSphere_of_rpProj_eq hp with h' | h'
          · exact absurd h'.symm h
          · exact h'.symm
  rcases hstep N (le_refl N) with ⟨gN, hgN_proj, hgN_v0⟩
  have hgN_proj' : (rpProj n).comp gN = f := by
    ext x
    have := hgN_proj x
    rwa [radialPt_top] at this
  refine ⟨gN, ⟨hgN_proj', hgN_v0⟩, ?_⟩
  rintro g' ⟨hg'_proj, hg'_v0⟩
  exact lift_unique_of_connected (hg'_proj.trans hgN_proj'.symm) (hg'_v0.trans hgN_v0.symm)

/-! ### Section 4: Canonical 1-cocycle `α_n` and uniqueness in `H¹(ℝP^n; ℤ₂)` for `n ≥ 2` -/

/-- Set-theoretic section `s_n : ℝP^n → S^n` with `s_n([e_k]) = +e_k` for every basis vector `e_k`. -/
private noncomputable def canonicalSec (n : ℕ) (q : RPFin n) : EucSphere n :=
  if h : ∃ k : Fin (n + 1), rpProj n (stdBasisSphere n k) = q then
    stdBasisSphere n h.choose
  else
    Quotient.out q

private lemma rpProj_canonicalSec (n : ℕ) (q : RPFin n) :
    rpProj n (canonicalSec n q) = q := by
  unfold canonicalSec
  split_ifs with h
  · exact h.choose_spec
  · exact Quotient.out_eq q

private lemma canonicalSec_stdBasis (n : ℕ) (k : Fin (n + 1)) :
    canonicalSec n (rpProj n (stdBasisSphere n k)) = stdBasisSphere n k := by
  unfold canonicalSec
  have h : ∃ j : Fin (n + 1), rpProj n (stdBasisSphere n j) = rpProj n (stdBasisSphere n k) :=
    ⟨k, rfl⟩
  rw [dif_pos h]
  have hk : h.choose = k := rpProj_stdBasisSphere_injective n h.choose_spec
  rw [hk]

/-- The sign discrepancy in `ℤ₂` between two antipodal-equivalent points on `S^n`. -/
private noncomputable def signDiff {n : ℕ} (x y : EucSphere n) : ZMod 2 :=
  if x = y then 0 else 1

private lemma signDiff_self {n : ℕ} (x : EucSphere n) : signDiff x x = 0 := by
  simp [signDiff]

private lemma signDiff_negSphere_left {n : ℕ} (x : EucSphere n) :
    signDiff (negSphere x) x = 1 := by
  simp [signDiff, negSphere_ne_self]

/-- The canonical 1-cocycle `α_n ∈ C¹(ℝP^n; ℤ₂)` measuring whether the covering lift of a
1-simplex flips sign relative to `canonicalSec n`. -/
private noncomputable def alphaCochain (n : ℕ) : SingCochain (RPFin n) 1 := fun σ =>
  let g := (lift_simplex σ (canonicalSec n (σ (stdVertex 1 0)))
    (rpProj_canonicalSec n _)).choose
  signDiff (g (stdVertex 1 1)) (canonicalSec n (σ (stdVertex 1 1)))

/-- Computing `alphaCochain n` from *any* lift `g` of `σ`. -/
private lemma alphaCochain_of_lift {n : ℕ} {σ : SingSimplex (RPFin n) 1}
    {g : SingSimplex (EucSphere n) 1} (hg : (rpProj n).comp g = σ) :
    alphaCochain n σ =
      signDiff (g (stdVertex 1 0)) (canonicalSec n (σ (stdVertex 1 0))) +
      signDiff (g (stdVertex 1 1)) (canonicalSec n (σ (stdVertex 1 1))) := by
  unfold alphaCochain
  set g₀ := (lift_simplex σ (canonicalSec n (σ (stdVertex 1 0)))
    (rpProj_canonicalSec n _)).choose
  have hg₀_spec := (lift_simplex σ (canonicalSec n (σ (stdVertex 1 0)))
    (rpProj_canonicalSec n _)).choose_spec
  have hp0 : rpProj n (g (stdVertex 1 0)) = rpProj n (canonicalSec n (σ (stdVertex 1 0))) := by
    have h1 : rpProj n (g (stdVertex 1 0)) = σ (stdVertex 1 0) :=
      congrArg (fun f : C(StdSimplex 1, RPFin n) => f (stdVertex 1 0)) hg
    exact h1.trans (rpProj_canonicalSec n _).symm
  rcases eq_or_eq_negSphere_of_rpProj_eq hp0.symm with h0 | h0
  · have hgeq : g = g₀ := hg₀_spec.2 g ⟨hg, h0⟩
    rw [hgeq, hg₀_spec.1.2, signDiff_self, zero_add]
  · let negG : SingSimplex (EucSphere n) 1 :=
      ⟨fun t => negSphere (g t), (negSphere_continuous n).comp g.continuous⟩
    have hneg_proj : (rpProj n).comp negG = σ := by
      ext t
      exact (rpProj_negSphere (g t)).trans
        (congrArg (fun f : C(StdSimplex 1, RPFin n) => f t) hg)
    have hneg_v0 : negG (stdVertex 1 0) = canonicalSec n (σ (stdVertex 1 0)) := by
      change negSphere (g (stdVertex 1 0)) = _
      rw [h0, negSphere_neg]
    have hgeq : negG = g₀ := hg₀_spec.2 negG ⟨hneg_proj, hneg_v0⟩
    have hg0_v1 : g₀ (stdVertex 1 1) = negSphere (g (stdVertex 1 1)) := by
      rw [← hgeq]; rfl
    dsimp only
    rw [h0, signDiff_negSphere_left, hg0_v1]
    have hp1 : rpProj n (canonicalSec n (σ (stdVertex 1 1))) = rpProj n (g (stdVertex 1 1)) := by
      rw [rpProj_canonicalSec]
      exact (congrArg (fun f : C(StdSimplex 1, RPFin n) => f (stdVertex 1 1)) hg).symm
    rcases eq_or_eq_negSphere_of_rpProj_eq hp1 with h1 | h1
    · rw [h1, signDiff_negSphere_left, signDiff_self, add_zero]
    · rw [h1, negSphere_neg, signDiff_self, signDiff_negSphere_left]
      exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm

private lemma faceMap_stdVertex {m : ℕ} (i : Fin (m + 2)) (k : Fin (m + 1)) :
    faceMap i (stdVertex m k) = stdVertex (m + 1) (i.succAbove k) := by
  apply Subtype.ext
  funext (j : Fin (m + 2))
  change pt (faceMap i (stdVertex m k)) j = pt (stdVertex (m + 1) (i.succAbove k)) j
  have h := toTopMap_apply (SimplexCategory.δ i) (stdVertex m k) j
  refine h.trans ?_
  simp only [stdVertex_pt]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => i.succAbove a = j),
      if a = k then (1 : NNReal) else 0) = if j = i.succAbove k then 1 else 0
  by_cases hj : j = i.succAbove k
  · subst hj
    rw [if_pos rfl]
    have hfilt : Finset.univ.filter (fun a : Fin (m + 1) => i.succAbove a = i.succAbove k) = {k} := by
      ext a
      simp [Fin.succAbove_right_injective.eq_iff]
    rw [hfilt, Finset.sum_singleton, if_pos rfl]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_filter] at ha
    have hne : a ≠ k := fun h => hj (by rw [← ha.2, h])
    rw [if_neg hne]

private lemma coboundary_alphaCochain (n : ℕ) :
    coboundary (RPFin n) 1 (alphaCochain n) = 0 := by
  ext τ
  change ∑ j : Fin 3, alphaCochain n (τ.comp (faceMap j)) = 0
  rcases (lift_simplex τ (canonicalSec n (τ (stdVertex 2 0)))
    (rpProj_canonicalSec n _)).exists with ⟨g, hg, _⟩
  have hface : ∀ j : Fin 3,
      alphaCochain n (τ.comp (faceMap j)) =
        signDiff (g (stdVertex 2 (j.succAbove 0)))
          (canonicalSec n (τ (stdVertex 2 (j.succAbove 0)))) +
        signDiff (g (stdVertex 2 (j.succAbove 1)))
          (canonicalSec n (τ (stdVertex 2 (j.succAbove 1)))) := by
    intro j
    have hg' : (rpProj n).comp (g.comp (faceMap j)) = τ.comp (faceMap j) := by
      ext t; exact congrArg (fun f : C(StdSimplex 2, RPFin n) => f (faceMap j t)) hg
    rw [alphaCochain_of_lift hg']
    simp only [ContinuousMap.comp_apply, faceMap_stdVertex]
  rw [Fin.sum_univ_three, hface 0, hface 1, hface 2]
  have h00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  rw [h00, h01, h10, h11, h20, h21]
  set a0 := signDiff (g (stdVertex 2 0)) (canonicalSec n (τ (stdVertex 2 0)))
  set a1 := signDiff (g (stdVertex 2 1)) (canonicalSec n (τ (stdVertex 2 1)))
  set a2 := signDiff (g (stdVertex 2 2)) (canonicalSec n (τ (stdVertex 2 2)))
  have hring : (a1 + a2) + (a0 + a2) + (a0 + a1) = (a0 + a0) + (a1 + a1) + (a2 + a2) := by ring
  rw [hring, CharTwo.add_self_eq_zero a0, CharTwo.add_self_eq_zero a1, CharTwo.add_self_eq_zero a2]
  simp

/-- The canonical cohomology class `[α_n] ∈ H¹(ℝP^n; ℤ₂)`. -/
private noncomputable def alphaClass (n : ℕ) : SingCohomology (RPFin n) 1 :=
  toCohomologyClass 1 ⟨alphaCochain n, coboundary_alphaCochain n⟩

/-- Normalized chord 1-simplex in `S^n` connecting non-antipodal points `x` and `y`. -/
private noncomputable def chordSimplex {n : ℕ} (x y : EucSphere n) (hne : y ≠ negSphere x) :
    SingSimplex (EucSphere n) 1 := by
  let raw : StdSimplex 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t => (pt t 0 : ℝ) • x.1 + (pt t 1 : ℝ) • y.1
  have hraw_ne : ∀ t, raw t ≠ 0 := by
    intro t h0
    have hsum : (pt t 0 : ℝ) + (pt t 1 : ℝ) = 1 := by
      have h := pt_sum t
      rw [Fin.sum_univ_two] at h
      exact_mod_cast h
    have ha : (0 : ℝ) ≤ (pt t 0 : ℝ) := (pt t 0).coe_nonneg
    have hb : (0 : ℝ) ≤ (pt t 1 : ℝ) := (pt t 1).coe_nonneg
    have heq : (pt t 0 : ℝ) • x.1 = (-(pt t 1 : ℝ)) • y.1 := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, norm_sphere_eq_one, norm_sphere_eq_one, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] at hnorm
    have ha_half : (pt t 0 : ℝ) = 1 / 2 := by linarith
    have hb_half : (pt t 1 : ℝ) = 1 / 2 := by linarith
    have hxy : ((1 / 2 : ℝ) • (x.1 + y.1)) = 0 :=
      calc (1 / 2 : ℝ) • (x.1 + y.1)
          = (1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1 := smul_add _ _ _
        _ = (pt t 0 : ℝ) • x.1 + (pt t 1 : ℝ) • y.1 := by rw [ha_half, hb_half]
        _ = 0 := h0
    have hxy0 : x.1 + y.1 = 0 := (smul_eq_zero.mp hxy).resolve_left (by norm_num)
    exact hne (Subtype.ext (eq_neg_of_add_eq_zero_right hxy0))
  have hraw_cont : Continuous raw :=
    ((continuous_subtype_val.comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)).smul
      continuous_const).add
    ((continuous_subtype_val.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).smul
      continuous_const)
  refine ⟨fun t => ⟨(‖raw t‖⁻¹) • raw t, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne t))]
  · refine Continuous.subtype_mk ?_ _
    exact (hraw_cont.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hraw_ne t)).smul hraw_cont

private lemma chordSimplex_zero {n : ℕ} (x y : EucSphere n) (hne : y ≠ negSphere x) :
    chordSimplex x y hne (stdVertex 1 0) = x := by
  apply Subtype.ext
  have h0 : (pt (stdVertex 1 0) 0 : ℝ) = 1 := by simp [stdVertex_pt]
  have h1 : (pt (stdVertex 1 0) 1 : ℝ) = 0 := by simp [stdVertex_pt]
  dsimp only [chordSimplex, ContinuousMap.coe_mk]
  rw [h0, h1]
  simp [norm_sphere_eq_one]

private lemma chordSimplex_one {n : ℕ} (x y : EucSphere n) (hne : y ≠ negSphere x) :
    chordSimplex x y hne (stdVertex 1 1) = y := by
  apply Subtype.ext
  have h0 : (pt (stdVertex 1 1) 0 : ℝ) = 0 := by simp [stdVertex_pt]
  have h1 : (pt (stdVertex 1 1) 1 : ℝ) = 1 := by simp [stdVertex_pt]
  dsimp only [chordSimplex, ContinuousMap.coe_mk]
  rw [h0, h1]
  simp [norm_sphere_eq_one]

private lemma stdSimplex0_eq_const {X : Type*} [TopologicalSpace X] (τ : SingSimplex X 0) :
    τ = ContinuousMap.const (StdSimplex 0) (τ (stdVertex 0 0)) := by
  ext t
  simp only [ContinuousMap.const_apply]
  congr 1
  apply Subtype.ext
  funext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst hi
  have ht : pt t (0 : Fin 1) = 1 := by
    have h := pt_sum t
    simpa using h
  exact ht

/-- For `n ≥ 2`, every nonzero class `y ∈ H¹(ℝP^n; ℤ₂)` equals `alphaClass n`. -/
private lemma eq_alphaClass_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (y : SingCohomology (RPFin n) 1) (hy : y ≠ 0) :
    y = alphaClass n := by
  rcases Submodule.Quotient.mk_surjective _ y with ⟨β, rfl⟩
  have hsub : Subsingleton (SingCohomology (EucSphere n) 1) :=
    (sphere_cohomology n (by omega) 1).2 (by omega) (by omega)
  have hpull_zero : cohomologyMap (rpProj n) 1 (Submodule.Quotient.mk β) = 0 :=
    Subsingleton.elim _ _
  have hmem : (⟨cochainPullback (rpProj n) 1 β.1, by
      rw [LinearMap.mem_ker, coboundary_pullback, β.2, map_zero]⟩ :
      LinearMap.ker (coboundary (EucSphere n) 1)) ∈
      LinearMap.range (coboundaryToKer (EucSphere n) 0) :=
    (Submodule.Quotient.mk_eq_zero _).mp hpull_zero
  rcases hmem with ⟨f, hf⟩
  have hβ_pull : ∀ σ : SingSimplex (EucSphere n) 1,
      β.1 ((rpProj n).comp σ) = coboundary (EucSphere n) 0 f σ := by
    intro σ
    exact (congrArg (fun z : LinearMap.ker (coboundary (EucSphere n) 1) => z.1 σ) hf).symm
  let g : EucSphere n → ZMod 2 := fun x => f (ContinuousMap.const (StdSimplex 0) x)
  have hβ_eval : ∀ σ : SingSimplex (EucSphere n) 1,
      β.1 ((rpProj n).comp σ) = g (σ (stdVertex 1 1)) + g (σ (stdVertex 1 0)) := by
    intro σ
    rw [hβ_pull σ]
    change (∑ j : Fin 2, f (σ.comp (faceMap j))) = _
    rw [Fin.sum_univ_two]
    have h0 : σ.comp (faceMap (0 : Fin 2)) =
        ContinuousMap.const (StdSimplex 0) (σ (stdVertex 1 1)) := by
      rw [stdSimplex0_eq_const (σ.comp (faceMap (0 : Fin 2)))]
      congr 1
      simp only [ContinuousMap.comp_apply, faceMap_stdVertex]
      rfl
    have h1 : σ.comp (faceMap (1 : Fin 2)) =
        ContinuousMap.const (StdSimplex 0) (σ (stdVertex 1 0)) := by
      rw [stdSimplex0_eq_const (σ.comp (faceMap (1 : Fin 2)))]
      congr 1
      simp only [ContinuousMap.comp_apply, faceMap_stdVertex]
      rfl
    rw [h0, h1]
  let h : EucSphere n → ZMod 2 := fun x => g (negSphere x) + g x
  have hh_chord : ∀ x y : EucSphere n, y ≠ negSphere x → h y = h x := by
    intro x y hne
    let σ := chordSimplex x y hne
    let σ' : SingSimplex (EucSphere n) 1 :=
      ⟨fun t => negSphere (σ t), (negSphere_continuous n).comp σ.continuous⟩
    have hproj : (rpProj n).comp σ' = (rpProj n).comp σ := by
      ext t; exact rpProj_negSphere (σ t)
    have h1 := hβ_eval σ
    have h2 := hβ_eval σ'
    rw [hproj] at h2
    have heq := h1.symm.trans h2
    simp only [σ, σ', ContinuousMap.coe_mk, chordSimplex_zero, chordSimplex_one] at heq
    have hadd : (g (negSphere y) + g y) + (g (negSphere x) + g x) = 0 := by
      have hrearr : (g (negSphere y) + g y) + (g (negSphere x) + g x) =
          (g y + g x) + (g (negSphere y) + g (negSphere x)) := by ring
      rw [hrearr, heq, CharTwo.add_self_eq_zero]
    have hsub := congrArg (· + (g (negSphere x) + g x)) hadd
    simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hsub
    exact hsub
  let x₀ : EucSphere n := stdBasisSphere n 0
  let c : ZMod 2 := h x₀
  have hh_const : ∀ x : EucSphere n, h x = c := by
    intro x
    by_cases hne : x ≠ negSphere x₀
    · exact hh_chord x₀ x hne
    · push_neg at hne
      let z : EucSphere n := stdBasisSphere n ⟨1, by omega⟩
      have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have hz1 : z ≠ negSphere x₀ := by
        intro h1
        have hv := congrArg (fun v : EucSphere n => v.1 0) h1
        simp [z, x₀, negSphere, stdBasisSphere_apply, h01] at hv
      have hz2 : x ≠ negSphere z := by
        rw [hne]
        intro h2
        have hv := congrArg (fun v : EucSphere n => v.1 0) h2
        simp [z, x₀, negSphere, stdBasisSphere_apply, h01] at hv
      exact (hh_chord z x hz2).trans (hh_chord x₀ z hz1)
  let f₀ : SingCochain (RPFin n) 0 := fun τ => g (canonicalSec n (τ (stdVertex 0 0)))
  have hdiff : β.1 = c • alphaCochain n + coboundary (RPFin n) 0 f₀ := by
    ext σ
    rcases (lift_simplex σ (canonicalSec n (σ (stdVertex 1 0)))
      (rpProj_canonicalSec n _)).exists with ⟨σL, hσL_proj, hσL_v0⟩
    have hβσ : β.1 σ = g (σL (stdVertex 1 1)) + g (σL (stdVertex 1 0)) := by
      rw [← hσL_proj]; exact hβ_eval σL
    have hασ : alphaCochain n σ =
        signDiff (σL (stdVertex 1 1)) (canonicalSec n (σ (stdVertex 1 1))) := by
      rw [alphaCochain_of_lift hσL_proj, hσL_v0, signDiff_self, zero_add]
    have hδσ : coboundary (RPFin n) 0 f₀ σ =
        g (canonicalSec n (σ (stdVertex 1 1))) + g (canonicalSec n (σ (stdVertex 1 0))) := by
      change ∑ j : Fin 2, f₀ (σ.comp (faceMap j)) = _
      rw [Fin.sum_univ_two]
      simp only [f₀, ContinuousMap.comp_apply, faceMap_stdVertex]
      rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hβσ, hασ, hδσ, hσL_v0]
    have hp1 : rpProj n (canonicalSec n (σ (stdVertex 1 1))) = rpProj n (σL (stdVertex 1 1)) := by
      rw [rpProj_canonicalSec]
      exact (congrArg (fun f : C(StdSimplex 1, RPFin n) => f (stdVertex 1 1)) hσL_proj).symm
    rcases eq_or_eq_negSphere_of_rpProj_eq hp1 with h1 | h1
    · rw [h1, signDiff_self, mul_zero, zero_add]
    · rw [h1, signDiff_negSphere_left, mul_one]
      have hhc : g (negSphere (canonicalSec n (σ (stdVertex 1 1)))) +
          g (canonicalSec n (σ (stdVertex 1 1))) = c := hh_const _
      have hge : g (negSphere (canonicalSec n (σ (stdVertex 1 1)))) =
          c + g (canonicalSec n (σ (stdVertex 1 1))) := by
        have := congrArg (· + g (canonicalSec n (σ (stdVertex 1 1)))) hhc
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
        exact this
      rw [hge, add_assoc]
  have hclass : (Submodule.Quotient.mk β : SingCohomology (RPFin n) 1) = c • alphaClass n := by
    change Submodule.Quotient.mk β =
      Submodule.Quotient.mk (c • (⟨alphaCochain n, coboundary_alphaCochain n⟩ :
        LinearMap.ker (coboundary (RPFin n) 1)))
    rw [Submodule.Quotient.eq]
    refine ⟨f₀, ?_⟩
    apply Subtype.ext
    change coboundary (RPFin n) 0 f₀ = β.1 - c • alphaCochain n
    rw [hdiff]
    ext σ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, CharTwo.sub_eq_add]
    have hrearr : (c * alphaCochain n σ + coboundary (RPFin n) 0 f₀ σ) + c * alphaCochain n σ =
        coboundary (RPFin n) 0 f₀ σ + (c * alphaCochain n σ + c * alphaCochain n σ) := by ring
    rw [hrearr, CharTwo.add_self_eq_zero, add_zero]
  have hc_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hc_cases c with hc0 | hc1
  · rw [hc0, zero_smul] at hclass
    exact absurd hclass hy
  · rwa [hc1, one_smul] at hclass

/-! ### Section 5: The octahedral `n`-cycle `z_n` and `α_n^n(z_n) = 1` -/

/-- Sign function `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- Sign of the `j`-th coordinate for orthant `ε : Fin n → Bool` (with `ε_n = true`). -/
private def orthSign {n : ℕ} (ε : Fin n → Bool) (j : Fin (n + 1)) : Bool :=
  if h : j.1 < n then ε ⟨j.1, h⟩ else true

/-- Raw unnormalized octahedral map `Δ^n → ℝ^{n+1}`. -/
private noncomputable def octRaw {n : ℕ} (ε : Fin n → Bool) (t : StdSimplex n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (fun j => boolSign (orthSign ε j) * (pt t j : ℝ))

private lemma octRaw_apply {n : ℕ} (ε : Fin n → Bool) (t : StdSimplex n) (j : Fin (n + 1)) :
    octRaw ε t j = boolSign (orthSign ε j) * (pt t j : ℝ) := rfl

private lemma octRaw_ne_zero {n : ℕ} (ε : Fin n → Bool) (t : StdSimplex n) :
    octRaw ε t ≠ 0 := by
  intro h0
  have hsum : ∑ j : Fin (n + 1), (pt t j : ℝ) = 1 := by exact_mod_cast pt_sum t
  have hzero : ∀ j : Fin (n + 1), (pt t j : ℝ) = 0 := by
    intro j
    have hj : octRaw ε t j = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h0
    rw [octRaw_apply] at hj
    have hbs : boolSign (orthSign ε j) ≠ 0 := by cases orthSign ε j <;> norm_num [boolSign]
    exact (mul_eq_zero.mp hj).resolve_left hbs
  simp [hzero] at hsum

private lemma octRaw_continuous {n : ℕ} (ε : Fin n → Bool) :
    Continuous (octRaw ε) := by
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun j => continuous_const.mul ?_
  exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_subtype_val)

/-- Lifted octahedral `n`-simplex `σ̃_ε : Δ^n → S^n`. -/
private noncomputable def octLift {n : ℕ} (ε : Fin n → Bool) : SingSimplex (EucSphere n) n :=
  have hmem : ∀ t : StdSimplex n,
      ((‖octRaw ε t‖⁻¹) • octRaw ε t) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun t => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (octRaw_ne_zero ε t))]
  ⟨fun t => ⟨(‖octRaw ε t‖⁻¹) • octRaw ε t, hmem t⟩,
    Continuous.subtype_mk
      (((octRaw_continuous ε).norm.inv₀ fun t => norm_ne_zero_iff.mpr (octRaw_ne_zero ε t)).smul
        (octRaw_continuous ε)) hmem⟩

/-- Projected octahedral `n`-simplex `σ_ε : Δ^n → ℝP^n`. -/
private noncomputable def octSimplex {n : ℕ} (ε : Fin n → Bool) : SingSimplex (RPFin n) n :=
  (rpProj n).comp (octLift ε)

private lemma octLift_vertex {n : ℕ} (ε : Fin n → Bool) (k : Fin (n + 1)) :
    octLift ε (stdVertex n k) =
      if orthSign ε k then stdBasisSphere n k else negSphere (stdBasisSphere n k) := by
  apply Subtype.ext
  have hraw : octRaw ε (stdVertex n k) = boolSign (orthSign ε k) • (stdBasisSphere n k).1 := by
    ext j
    rw [octRaw_apply, stdVertex_pt, PiLp.smul_apply, smul_eq_mul, stdBasisSphere_apply]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  change (‖octRaw ε (stdVertex n k)‖⁻¹) • octRaw ε (stdVertex n k) = _
  rw [hraw, norm_smul, norm_sphere_eq_one, mul_one, Real.norm_eq_abs]
  cases h : orthSign ε k <;> simp [boolSign, negSphere]

private lemma faceMap_coord_zero {m : ℕ} (j : Fin (m + 2)) (t : StdSimplex m) :
    pt (faceMap j t) j = 0 := by
  have h := toTopMap_apply (SimplexCategory.δ j) t j
  refine h.trans ?_
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_filter] at ha
  exact absurd ha.2 (Fin.succAbove_ne j a)

private lemma octSimplex_face_flip_lt {m : ℕ} (ε : Fin (m + 1) → Bool)
    (j : Fin (m + 2)) (hj : j.1 < m + 1) :
    (octSimplex (Function.update ε ⟨j.1, hj⟩ (!ε ⟨j.1, hj⟩))).comp (faceMap j) =
      (octSimplex ε).comp (faceMap j) := by
  apply ContinuousMap.ext
  intro t
  change rpProj (m + 1) (octLift _ (faceMap j t)) = rpProj (m + 1) (octLift ε (faceMap j t))
  congr 1
  apply Subtype.ext
  have hzero : (pt (faceMap j t) j : ℝ) = 0 := by exact_mod_cast faceMap_coord_zero j t
  have hraw : octRaw (Function.update ε ⟨j.1, hj⟩ (!ε ⟨j.1, hj⟩)) (faceMap j t) =
      octRaw ε (faceMap j t) := by
    ext r
    rw [octRaw_apply, octRaw_apply]
    by_cases hr : r = j
    · subst hr; rw [hzero, mul_zero, mul_zero]
    · congr 2
      unfold orthSign
      split_ifs with hrn
      · have hne : (⟨r.1, hrn⟩ : Fin (m + 1)) ≠ ⟨j.1, hj⟩ := fun h =>
          hr (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))
        exact Function.update_of_ne hne _ _
      · rfl
  change (‖octRaw _ (faceMap j t)‖⁻¹) • octRaw _ (faceMap j t) =
    (‖octRaw ε (faceMap j t)‖⁻¹) • octRaw ε (faceMap j t)
  rw [hraw]

private lemma octSimplex_face_last_flip {m : ℕ} (ε : Fin (m + 1) → Bool) :
    (octSimplex (fun k => !ε k)).comp (faceMap (Fin.last (m + 1))) =
      (octSimplex ε).comp (faceMap (Fin.last (m + 1))) := by
  apply ContinuousMap.ext
  intro t
  change rpProj (m + 1) (octLift (fun k => !ε k) (faceMap (Fin.last (m + 1)) t)) =
    rpProj (m + 1) (octLift ε (faceMap (Fin.last (m + 1)) t))
  have hneg : octLift (fun k => !ε k) (faceMap (Fin.last (m + 1)) t) =
      negSphere (octLift ε (faceMap (Fin.last (m + 1)) t)) := by
    apply Subtype.ext
    have hzero : (pt (faceMap (Fin.last (m + 1)) t) (Fin.last (m + 1)) : ℝ) = 0 := by
      exact_mod_cast faceMap_coord_zero (Fin.last (m + 1)) t
    have hraw : octRaw (fun k => !ε k) (faceMap (Fin.last (m + 1)) t) =
        -octRaw ε (faceMap (Fin.last (m + 1)) t) := by
      ext r
      rw [octRaw_apply, PiLp.neg_apply, octRaw_apply]
      by_cases hr : r.1 < m + 1
      · simp [orthSign, hr, boolSign_not]
      · have hrlast : r = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hrlast
        rw [hzero, mul_zero, mul_zero, neg_zero]
    change (‖octRaw (fun k => !ε k) (faceMap (Fin.last (m + 1)) t)‖⁻¹) •
        octRaw (fun k => !ε k) (faceMap (Fin.last (m + 1)) t) =
      -((‖octRaw ε (faceMap (Fin.last (m + 1)) t)‖⁻¹) • octRaw ε (faceMap (Fin.last (m + 1)) t))
    rw [hraw, norm_neg, smul_neg]
  rw [hneg, rpProj_negSphere]

/-- Any `ℤ₂`-sum over `Fin n → Bool` invariant under flipping coordinate `k` is `0`. -/
private lemma sum_bool_eq_zero_of_flip_coord {n : ℕ} (k : Fin n)
    (F : (Fin n → Bool) → ZMod 2)
    (hF : ∀ ε, F (Function.update ε k (!ε k)) = F ε) :
    ∑ ε : Fin n → Bool, F ε = 0 := by
  let S0 : Finset (Fin n → Bool) := Finset.univ.filter (fun ε => ε k = false)
  let S1 : Finset (Fin n → Bool) := Finset.univ.filter (fun ε => ε k = true)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro ε _ h0 h1; rw [h0] at h1; cases h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext ε
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ε k <;> simp
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ ε ∈ S0, F ε = ∑ ε ∈ S1, F ε := by
    refine Finset.sum_nbij (fun ε => Function.update ε k true) ?_ ?_ ?_ ?_
    · intro ε _; simp [S1]
    · intro ε₁ h₁ ε₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      ext i
      by_cases hi : i = k
      · subst hi; exact h₁.2.trans h₂.2.symm
      · have := congrFun heq i
        simpa [Function.update_of_ne hi] using this
    · intro ε hε
      rw [Finset.mem_coe, Finset.mem_filter] at hε
      refine ⟨Function.update ε k false, Finset.mem_coe.mpr (by simp [S0]), ?_⟩
      ext i
      by_cases hi : i = k
      · subst hi; simp [hε.2]
      · simp [Function.update_of_ne hi]
    · intro ε hε
      rw [Finset.mem_filter] at hε
      have hupd : Function.update ε k true = Function.update ε k (!ε k) := by
        rw [hε.2]; rfl
      dsimp only
      rw [hupd, hF ε]
  rw [hbij, CharTwo.add_self_eq_zero]

/-- Any `ℤ₂`-sum over `Fin (m + 1) → Bool` invariant under negating all coordinates is `0`. -/
private lemma sum_bool_eq_zero_of_flip_all {m : ℕ}
    (F : (Fin (m + 1) → Bool) → ZMod 2)
    (hF : ∀ ε, F (fun k => !ε k) = F ε) :
    ∑ ε : Fin (m + 1) → Bool, F ε = 0 := by
  let k0 : Fin (m + 1) := 0
  let S0 : Finset (Fin (m + 1) → Bool) := Finset.univ.filter (fun ε => ε k0 = false)
  let S1 : Finset (Fin (m + 1) → Bool) := Finset.univ.filter (fun ε => ε k0 = true)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro ε _ h0 h1; rw [h0] at h1; cases h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext ε
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ε k0 <;> simp
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ ε ∈ S0, F ε = ∑ ε ∈ S1, F ε := by
    refine Finset.sum_nbij (fun ε k => !ε k) ?_ ?_ ?_ ?_
    · intro ε hε
      rw [Finset.mem_filter] at hε ⊢
      exact ⟨Finset.mem_univ _, by simp [hε.2]⟩
    · intro ε₁ _ ε₂ _ heq
      ext i
      have := congrFun heq i
      exact Bool.not_inj this
    · intro ε hε
      rw [Finset.mem_coe, Finset.mem_filter] at hε
      refine ⟨fun k => !ε k, Finset.mem_coe.mpr (by simp [S0, hε.2]), ?_⟩
      ext i; simp
    · intro ε _
      exact (hF ε).symm
  rw [hbij, CharTwo.add_self_eq_zero]

/-- Cycle property: every coboundary evaluates to `0` on the octahedral `(m + 1)`-cycle `z_{m+1}`. -/
private lemma sum_coboundary_octSimplex (m : ℕ) (β : SingCochain (RPFin (m + 1)) m) :
    ∑ ε : Fin (m + 1) → Bool, coboundary (RPFin (m + 1)) m β (octSimplex ε) = 0 := by
  change ∑ ε : Fin (m + 1) → Bool, ∑ j : Fin (m + 2), β ((octSimplex ε).comp (faceMap j)) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.1 < m + 1
  · refine sum_bool_eq_zero_of_flip_coord ⟨j.1, hj⟩ _ fun ε => ?_
    rw [octSimplex_face_flip_lt ε j hj]
  · have hjl : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    subst hjl
    refine sum_bool_eq_zero_of_flip_all _ fun ε => ?_
    rw [octSimplex_face_last_flip ε]

/-- Edge map `Δ¹ → Δ^m` sending `0 ↦ r` and `1 ↦ r + 1`. -/
private def edgeSimplexHom (m : ℕ) (r : Fin m) :
    SimplexCategory.mk 1 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun a : Fin 2 => if a = 0 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩,
      fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [Fin.le_iff_val_le_val]⟩

private noncomputable def edgeMap (m : ℕ) (r : Fin m) : C(StdSimplex 1, StdSimplex m) :=
  SimplexCategory.toTop.map (edgeSimplexHom m r)

private lemma edgeMap_vertex0 (m : ℕ) (r : Fin m) :
    edgeMap m r (stdVertex 1 0) = stdVertex m ⟨r.1, by omega⟩ := by
  apply Subtype.ext
  funext (j : Fin (m + 1))
  change pt (edgeMap m r (stdVertex 1 0)) j = pt (stdVertex m ⟨r.1, by omega⟩) j
  have h := toTopMap_apply (edgeSimplexHom m r) (stdVertex 1 0) j
  refine h.trans ?_
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [stdVertex_pt, edgeSimplexHom]
  by_cases hj : j = ⟨r.1, by omega⟩
  · subst hj; simp
  · have h0 : (⟨r.1, by omega⟩ : Fin (m + 1)) ≠ j := fun h => hj h.symm
    simp [h0, hj]

private lemma edgeMap_vertex1 (m : ℕ) (r : Fin m) :
    edgeMap m r (stdVertex 1 1) = stdVertex m ⟨r.1 + 1, by omega⟩ := by
  apply Subtype.ext
  funext (j : Fin (m + 1))
  change pt (edgeMap m r (stdVertex 1 1)) j = pt (stdVertex m ⟨r.1 + 1, by omega⟩) j
  have h := toTopMap_apply (edgeSimplexHom m r) (stdVertex 1 1) j
  refine h.trans ?_
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [stdVertex_pt, edgeSimplexHom]
  by_cases hj : j = ⟨r.1 + 1, by omega⟩
  · subst hj; simp
  · have h1 : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) ≠ j := fun h => hj h.symm
    simp [h1, hj]

/-- Iterated cup product of a 1-cochain `φ` at the cochain level. -/
private noncomputable def cupPowCochain {X : Type} [TopologicalSpace X]
    (φ : SingCochain X 1) : ∀ k : ℕ, SingCochain X k
  | 0 => cochainCast (by omega : 0 = 0) (fun _ => 1)
  | k + 1 => cochainCast (by omega : 1 + k = k + 1) (cupCochain 1 k φ (cupPowCochain φ k))

private lemma cupPowCochain_cocycle {X : Type} [TopologicalSpace X]
    (φ : LinearMap.ker (coboundary X 1)) :
    ∀ k : ℕ, coboundary X k (cupPowCochain φ.1 k) = 0
  | 0 => by
      ext σ
      change ∑ j : Fin 2, (1 : ZMod 2) = 0
      rw [Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  | k + 1 => by
      have ih := cupPowCochain_cocycle φ k
      have hcast : ∀ {a b : ℕ} (h : a = b) (ψ : SingCochain X a),
          coboundary X b (cochainCast h ψ) =
            cochainCast (congrArg (· + 1) h) (coboundary X a ψ) := by
        intro a b h ψ; subst h; rfl
      rw [cupPowCochain, hcast, coboundary_cupCochain, φ.2, ih]
      simp

private lemma cupProduct_toCohomologyClass_one {X : Type} [TopologicalSpace X]
    (k : ℕ) (φ : LinearMap.ker (coboundary X 1)) (ψ : LinearMap.ker (coboundary X k)) :
    cupProduct 1 k (toCohomologyClass 1 φ) (toCohomologyClass k ψ) =
      toCohomologyClass (1 + k) ⟨cupCochain 1 k φ.1 ψ.1, by
        change coboundary X (1 + k) (cupCochain 1 k φ.1 ψ.1) = 0
        rw [coboundary_cupCochain, φ.2, ψ.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩ := by
  cases k <;> rfl

private lemma toCohomologyClass_cupPowCochain {X : Type} [TopologicalSpace X]
    (φ : LinearMap.ker (coboundary X 1)) :
    ∀ k : ℕ, toCohomologyClass k ⟨cupPowCochain φ.1 k, cupPowCochain_cocycle φ k⟩ =
      cupPowOdd (toCohomologyClass 1 φ) k
  | 0 => rfl
  | k + 1 => by
      have ih := toCohomologyClass_cupPowCochain φ k
      rw [cupPowOdd, ← ih]
      have hcast_comm : ∀ {a b : ℕ} (h : a = b) (ψ : LinearMap.ker (coboundary X a)),
          cohomologyCast h (toCohomologyClass a ψ) =
            toCohomologyClass b ⟨cochainCast h ψ.1, by subst h; exact ψ.2⟩ := by
        intro a b h ψ; subst h; rfl
      rw [cupProduct_toCohomologyClass_one, hcast_comm]
      rfl

private lemma eqToHom_simplex_val {a b : ℕ} (h : a = b) (x : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x : ℕ) = x.1 := by
  subst h; rfl

private lemma cupPowCochain_apply {X : Type} [TopologicalSpace X]
    (φ : SingCochain X 1) :
    ∀ (k : ℕ) (σ : SingSimplex X k),
      cupPowCochain φ k σ = ∏ r : Fin k, φ (σ.comp (edgeMap k r))
  | 0, σ => by
      simp [cupPowCochain, cochainCast]
  | k + 1, σ => by
      rw [cupPowCochain, cochainCast_apply]
      change φ (((σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 1 + k = k + 1))))).comp (frontFaceMap 1 k))) *
          cupPowCochain φ k (((σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 1 + k = k + 1))))).comp (backFaceMap 1 k))) = _
      rw [cupPowCochain_apply φ k, Fin.prod_univ_succ]
      congr 1
      · congr 1
        have hhom : frontSimplexHom 1 k ≫
            eqToHom (congrArg SimplexCategory.mk (by omega : 1 + k = k + 1)) =
            edgeSimplexHom (k + 1) 0 := by
          ext a
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
          erw [eqToHom_simplex_val (by omega : 1 + k = k + 1)]
          fin_cases a <;> rfl
        have hmap := congrArg SimplexCategory.toTop.map hhom
        rw [Functor.map_comp] at hmap
        ext t
        exact congrArg σ (congrArg (fun f : C(StdSimplex 1, StdSimplex (k + 1)) => f t) hmap)
      · apply Finset.prod_congr rfl
        intro r _
        congr 1
        have hhom : edgeSimplexHom k r ≫ backSimplexHom 1 k ≫
            eqToHom (congrArg SimplexCategory.mk (by omega : 1 + k = k + 1)) =
            edgeSimplexHom (k + 1) r.succ := by
          ext a
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
          erw [eqToHom_simplex_val (by omega : 1 + k = k + 1)]
          fin_cases a <;> simp [edgeSimplexHom, backSimplexHom, Fin.val_succ] <;> omega
        have hmap := congrArg SimplexCategory.toTop.map hhom
        rw [Functor.map_comp, Functor.map_comp] at hmap
        ext t
        exact congrArg σ (congrArg (fun f : C(StdSimplex 1, StdSimplex (k + 1)) => f t) hmap)

private lemma alphaCochain_octSimplex_edge {n : ℕ} (ε : Fin n → Bool) (r : Fin n) :
    alphaCochain n ((octSimplex ε).comp (edgeMap n r)) =
      if orthSign ε ⟨r.1, by omega⟩ = orthSign ε ⟨r.1 + 1, by omega⟩ then 0 else 1 := by
  have hg : (rpProj n).comp ((octLift ε).comp (edgeMap n r)) =
      (octSimplex ε).comp (edgeMap n r) := rfl
  rw [alphaCochain_of_lift hg]
  simp only [ContinuousMap.comp_apply, edgeMap_vertex0, edgeMap_vertex1, octSimplex]
  have hv : ∀ k : Fin (n + 1),
      signDiff (octLift ε (stdVertex n k))
        (canonicalSec n (rpProj n (octLift ε (stdVertex n k)))) =
      if orthSign ε k then 0 else 1 := by
    intro k
    rw [octLift_vertex]
    cases h : orthSign ε k
    · simp only [Bool.false_eq_true, ↓reduceIte, rpProj_negSphere, canonicalSec_stdBasis,
        signDiff_negSphere_left]
    · simp only [↓reduceIte, canonicalSec_stdBasis, signDiff_self]
  rw [hv ⟨r.1, by omega⟩, hv ⟨r.1 + 1, by omega⟩]
  cases orthSign ε ⟨r.1, by omega⟩ <;> cases orthSign ε ⟨r.1 + 1, by omega⟩ <;> decide

/-- The unique alternating-sign orthant `ε*` with `ε*_n = true`. -/
private def altOrth (n : ℕ) : Fin n → Bool :=
  fun r => decide (Even (n - r.1))

private lemma orthSign_altOrth (n : ℕ) (k : Fin (n + 1)) :
    orthSign (altOrth n) k = decide (Even (n - k.1)) := by
  unfold orthSign altOrth
  split_ifs with h
  · rfl
  · have hkn : k.1 = n := by omega
    rw [hkn, Nat.sub_self]
    decide

private lemma sum_cupPowCochain_octSimplex (n : ℕ) :
    ∑ ε : Fin n → Bool, cupPowCochain (alphaCochain n) n (octSimplex ε) = 1 := by
  have hterm : ∀ ε : Fin n → Bool,
      cupPowCochain (alphaCochain n) n (octSimplex ε) = if ε = altOrth n then 1 else 0 := by
    intro ε
    rw [cupPowCochain_apply]
    simp_rw [alphaCochain_octSimplex_edge]
    by_cases hε : ε = altOrth n
    · subst hε
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro r _
      rw [orthSign_altOrth, orthSign_altOrth]
      have hne : Even (n - r.1) ↔ ¬ Even (n - (r.1 + 1)) := by
        have hsub : n - r.1 = n - (r.1 + 1) + 1 := by omega
        rw [hsub, Nat.even_add_one]
      have hb : decide (Even (n - r.1)) ≠ decide (Even (n - (r.1 + 1))) := by
        intro h
        have hiff : Even (n - r.1) ↔ Even (n - (r.1 + 1)) := by
          simpa using congrArg (· = true) h
        tauto
      rw [if_neg hb]
    · rw [if_neg hε]
      have hex : ∃ r : Fin n, orthSign ε ⟨r.1, by omega⟩ = orthSign ε ⟨r.1 + 1, by omega⟩ := by
        by_contra hall
        push_neg at hall
        apply hε
        ext r
        have hback : ∀ d : ℕ, (hd : d ≤ n) →
            orthSign ε ⟨n - d, by omega⟩ = decide (Even d) := by
          intro d
          induction d with
          | zero =>
            intro _
            have : ¬ (n - 0 < n) := by omega
            simp [orthSign, this]
          | succ d ih =>
            intro hd
            have hprev := ih (Nat.le_of_succ_le hd)
            have hstep := hall ⟨n - (d + 1), by omega⟩
            have hidx : (⟨n - (d + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ := by
              ext; dsimp; omega
            rw [hidx, hprev] at hstep
            have hne_dec : decide (Even (d + 1)) ≠ decide (Even d) := by
              intro h
              have hiff : Even (d + 1) ↔ Even d := by simpa using congrArg (· = true) h
              rw [Nat.even_add_one] at hiff
              tauto
            cases hb1 : orthSign ε ⟨n - (d + 1), by omega⟩ <;>
              cases hb2 : decide (Even d) <;>
              cases hb3 : decide (Even (d + 1)) <;> simp_all
        have hr := hback (n - r.1) (Nat.sub_le n r.1)
        have hidx : (⟨n - (n - r.1), by omega⟩ : Fin (n + 1)) = ⟨r.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hr
        simpa [orthSign, r.isLt, altOrth] using hr
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_pos hr)
  simp_rw [hterm]
  simp

private lemma alphaClass_pow_ne_zero (m : ℕ) :
    cupPowOdd (alphaClass (m + 1)) (m + 1) ≠ 0 := by
  intro hzero
  rw [alphaClass, ← toCohomologyClass_cupPowCochain] at hzero
  have hmem : (⟨cupPowCochain (alphaCochain (m + 1)) (m + 1),
      cupPowCochain_cocycle ⟨alphaCochain (m + 1), coboundary_alphaCochain (m + 1)⟩ (m + 1)⟩ :
      LinearMap.ker (coboundary (RPFin (m + 1)) (m + 1))) ∈
      LinearMap.range (coboundaryToKer (RPFin (m + 1)) m) :=
    (Submodule.Quotient.mk_eq_zero _).mp hzero
  rcases hmem with ⟨β, hβ⟩
  have hβ' : cupPowCochain (alphaCochain (m + 1)) (m + 1) = coboundary (RPFin (m + 1)) m β :=
    (congrArg Subtype.val hβ).symm
  have h1 := sum_cupPowCochain_octSimplex (m + 1)
  rw [hβ', sum_coboundary_octSimplex m β] at h1
  exact zero_ne_one h1

/-! ### Section 6: Final theorem `pow_theorem` -/

private lemma cohomologyOne_ne_zero {X : Type} [TopologicalSpace X] (x₀ : X) :
    cohomologyOne X ≠ 0 := by
  intro h
  have h1 : (cohomologyOne X).1 (ContinuousMap.const (StdSimplex 0) x₀) = 0 :=
    congrArg (fun z : LinearMap.ker (coboundary X 0) =>
      z.1 (ContinuousMap.const (StdSimplex 0) x₀)) h
  exact one_ne_zero h1

private lemma cupPowOdd_eq_zero_of_le {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 1) {t n : ℕ} (htn : t ≤ n) (ht : cupPowOdd y t = 0) :
    cupPowOdd y n = 0 := by
  induction htn with
  | refl => exact ht
  | @step m htm ih =>
    rw [cupPowOdd, ih, map_zero, map_zero]

/-- Main deliverable for card `M6C2`: for `n ≥ 1`, `t ≤ n`, and any nonzero
`y ∈ H¹(ℝP^n; ℤ₂)`, the `t`-th cup power `y^t ∈ H^t(ℝP^n; ℤ₂)` is nonzero. -/
theorem pow_theorem :
    ∀ (n t : ℕ), 1 ≤ n → t ≤ n →
      ∀ y : SingCohomology (RPFin n) 1, y ≠ 0 → cupPowOdd y t ≠ 0 := by
  intro n t hn htn y hy
  match t with
  | 0 =>
    rw [cupPowOdd]
    intro h0
    have h1 : cohomologyOne (RPFin n) = 0 :=
      (cohomologyCast (by omega : 0 = 0)).injective (by simpa using h0)
    exact cohomologyOne_ne_zero (rpProj n (stdBasisSphere n 0)) h1
  | 1 =>
    rw [cupPowOdd, cupPowOdd]
    have hcast0 : cohomologyCast (by omega : 0 = 0) (cohomologyOne (RPFin n)) =
        cohomologyOne (RPFin n) := rfl
    rw [hcast0, (cupProduct_one (RPFin n) 1 y).2]
    intro h0
    exact hy ((cohomologyCast (by omega : 1 + 0 = 1)).injective (by simpa using h0))
  | k + 2 =>
    have hn2 : 2 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hy_eq : y = alphaClass (m + 1) := eq_alphaClass_of_ne_zero hn2 y hy
    rw [hy_eq]
    intro hzero
    exact alphaClass_pow_ne_zero m (cupPowOdd_eq_zero_of_le (alphaClass (m + 1)) htn hzero)

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow

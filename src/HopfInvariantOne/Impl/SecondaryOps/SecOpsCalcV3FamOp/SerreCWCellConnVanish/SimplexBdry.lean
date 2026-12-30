import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
import Mathlib.Topology.Compactness.Compact

/-!
# Boundary of the Standard Simplex `∂Δ^{d+1} ≃ₜ S^d`

Defines `SimplexBdry`, `barycenter`, `minCoord`, proves compactness of `StdSimplex n`
and `SimplexBdry n`, and constructs the homeomorphism `bdryHomeoSphere d : SimplexBdry (d + 1) ≃ₜ Sphere d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- The boundary `∂Δⁿ` of the standard `n`-simplex: points with at least one zero coordinate. -/
def SimplexBdry (n : ℕ) : Type :=
  { x : StdSimplex n // ∃ i : Fin (n + 1), x.1 i = 0 }

instance instTopologicalSpaceSimplexBdry (n : ℕ) : TopologicalSpace (SimplexBdry n) :=
  inferInstanceAs (TopologicalSpace { x : StdSimplex n // ∃ i : Fin (n + 1), x.1 i = 0 })

/-- The barycenter `b_n = (1/(n+1), ..., 1/(n+1)) ∈ Δⁿ`. -/
noncomputable def barycenter (n : ℕ) : StdSimplex n :=
  ⟨fun _ => ⟨(1 : ℝ) / ((n + 1 : ℕ) : ℝ), by positivity⟩, by
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mk]
    change (∑ _ : Fin (n + 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hpos]⟩

/-- Sum of real coordinates of a point in `Δⁿ` is `1`. -/
lemma stdSimplex_sum_coe {n : ℕ} (x : StdSimplex n) :
    (∑ i : Fin (n + 1), (x.1 i : ℝ)) = 1 := by
  exact_mod_cast x.2

/-- Minimum coordinate of a point in `Δⁿ`. -/
noncomputable def minCoord {n : ℕ} (x : StdSimplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => (x.1 i : ℝ))

lemma minCoord_nonneg {n : ℕ} (x : StdSimplex n) : 0 ≤ minCoord x := by
  unfold minCoord
  rw [Finset.le_inf'_iff]
  intro i _
  exact NNReal.coe_nonneg (x.1 i)

lemma minCoord_le {n : ℕ} (x : StdSimplex n) (i : Fin (n + 1)) :
    minCoord x ≤ (x.1 i : ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_coord_eq_minCoord {n : ℕ} (x : StdSimplex n) :
    ∃ i : Fin (n + 1), (x.1 i : ℝ) = minCoord x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (n + 1) => (x.1 i : ℝ))
  exact ⟨i, hi.symm⟩

lemma minCoord_mul_le_one {n : ℕ} (x : StdSimplex n) :
    ((n + 1 : ℕ) : ℝ) * minCoord x ≤ 1 := by
  have h1 : (∑ _ : Fin (n + 1), minCoord x) ≤ ∑ i : Fin (n + 1), (x.1 i : ℝ) :=
    Finset.sum_le_sum (fun i _ => minCoord_le x i)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, stdSimplex_sum_coe] at h1
  exact h1

lemma minCoord_eq_zero_iff {n : ℕ} (x : StdSimplex n) :
    minCoord x = 0 ↔ ∃ i : Fin (n + 1), x.1 i = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_coord_eq_minCoord x
    exact ⟨i, NNReal.eq (hi.trans h)⟩
  · rintro ⟨i, hi⟩
    have hle : minCoord x ≤ 0 := by
      calc minCoord x ≤ (x.1 i : ℝ) := minCoord_le x i
      _ = 0 := by simp [hi]
    exact le_antisymm hle (minCoord_nonneg x)

lemma minCoord_mul_eq_one_iff {n : ℕ} (x : StdSimplex n) :
    ((n + 1 : ℕ) : ℝ) * minCoord x = 1 ↔ x = barycenter n := by
  constructor
  · intro h
    have hsum : (∑ i : Fin (n + 1), ((x.1 i : ℝ) - minCoord x)) = 0 := by
      rw [Finset.sum_sub_distrib, stdSimplex_sum_coe, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, h, sub_self]
    have hzero : ∀ i : Fin (n + 1), (x.1 i : ℝ) - minCoord x = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (minCoord_le x j))).mp hsum i (Finset.mem_univ i)
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hmin : minCoord x = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hpos, mul_comm]
      exact h
    ext i
    show (x.1 i : ℝ) = (barycenter n).1 i
    have hi := sub_eq_zero.mp (hzero i)
    rw [hi, hmin]
    rfl
  · rintro rfl
    have hmin : minCoord (barycenter n) = 1 / ((n + 1 : ℕ) : ℝ) := by
      unfold minCoord
      apply le_antisymm
      · exact Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))
      · rw [Finset.le_inf'_iff]
        intro i _
        exact le_refl _
    rw [hmin]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hpos]

lemma continuous_minCoord (n : ℕ) : Continuous (minCoord (n := n)) := by
  have haux : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
      Continuous (fun x : StdSimplex n => s.inf' hs (fun i => (x.1 i : ℝ))) := by
    intro s
    refine Finset.induction_on s (fun h => (Finset.not_nonempty_empty h).elim) ?_
    intro a s ha ih _
    by_cases hs : s.Nonempty
    · have heq : (fun x : StdSimplex n =>
          (insert a s).inf' (Finset.insert_nonempty a s) (fun i => (x.1 i : ℝ))) =
          (fun x : StdSimplex n =>
            min ((x.1 a : ℝ)) (s.inf' hs (fun i => (x.1 i : ℝ)))) := by
        ext x
        exact Finset.inf'_insert hs _
      rw [heq]
      exact (NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)).min
        (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)
  exact haux Finset.univ Finset.univ_nonempty

/-- `StdSimplex n` is compact. -/
lemma compactSpace_stdSimplex (n : ℕ) : CompactSpace (StdSimplex n) := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed { f : Fin (n + 1) → NNReal | ∑ i, f i = 1 } :=
    isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  have hsub : { f : Fin (n + 1) → NNReal | ∑ i, f i = 1 } ⊆
      Set.univ.pi (fun _ : Fin (n + 1) => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    rw [← hf]
    exact Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)
  have hcomp : IsCompact { f : Fin (n + 1) → NNReal | ∑ i, f i = 1 } :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

/-- `SimplexBdry n` is compact. -/
lemma compactSpace_simplexBdry (n : ℕ) : CompactSpace (SimplexBdry n) := by
  haveI : CompactSpace (StdSimplex n) := compactSpace_stdSimplex n
  have hclosed : IsClosed { x : StdSimplex n | ∃ i : Fin (n + 1), x.1 i = 0 } := by
    have heq : { x : StdSimplex n | ∃ i : Fin (n + 1), x.1 i = 0 } =
        ⋃ i : Fin (n + 1), { x : StdSimplex n | x.1 i = 0 } := by
      ext x; simp
    rw [heq]
    exact isClosed_iUnion_of_finite (fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

lemma bdry_ne_barycenter {d : ℕ} (x : SimplexBdry (d + 1)) :
    x.1 ≠ barycenter (d + 1) := by
  intro h
  have hm := (minCoord_eq_zero_iff x.1).mpr x.2
  have h1 := (minCoord_mul_eq_one_iff x.1).mpr h
  rw [hm, mul_zero] at h1
  norm_num at h1

/-- Linear projection from `{ v : Fin (d + 2) → ℝ | ∑ v = 0 }` to `ℝ^{d+1}` dropping the last coordinate. -/
private noncomputable def dropLastCoord (d : ℕ) (x : StdSimplex (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (fun i : Fin (d + 1) => (x.1 i.castSucc : ℝ) - (barycenter (d + 1)).1 i.castSucc)

private lemma continuous_dropLastCoord (d : ℕ) : Continuous (dropLastCoord d) := by
  unfold dropLastCoord
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi (fun i => ?_)
  exact (NNReal.continuous_coe.comp
    ((continuous_apply i.castSucc).comp continuous_subtype_val)).sub continuous_const

private lemma dropLastCoord_ne_zero_of_ne_barycenter {d : ℕ} {x : StdSimplex (d + 1)}
    (hx : x ≠ barycenter (d + 1)) : dropLastCoord d x ≠ 0 := by
  intro h0
  apply hx
  have hcast : ∀ i : Fin (d + 1), (x.1 i.castSucc : ℝ) = (barycenter (d + 1)).1 i.castSucc := by
    intro i
    have hi := congrFun (congrArg (EuclideanSpace.equiv (Fin (d + 1)) ℝ) h0) i
    simp [dropLastCoord] at hi
    linarith
  have hlast : (x.1 (Fin.last (d + 1)) : ℝ) = (barycenter (d + 1)).1 (Fin.last (d + 1)) := by
    have h1 := stdSimplex_sum_coe x
    have h2 := stdSimplex_sum_coe (barycenter (d + 1))
    rw [Fin.sum_univ_castSucc] at h1 h2
    have hsum : (∑ i : Fin (d + 1), (x.1 i.castSucc : ℝ)) =
        ∑ i : Fin (d + 1), ((barycenter (d + 1)).1 i.castSucc : ℝ) :=
      Finset.sum_congr rfl (fun i _ => hcast i)
    linarith
  ext i
  show (x.1 i : ℝ) = (barycenter (d + 1)).1 i
  refine Fin.lastCases hlast hcast i

/-- Continuous bijection `∂Δ^{d+1} → S^d` obtained by normalizing `dropLastCoord`. -/
private noncomputable def bdryToSphereFun (d : ℕ) (x : SimplexBdry (d + 1)) : Sphere d :=
  ⟨‖dropLastCoord d x.1‖⁻¹ • dropLastCoord d x.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (dropLastCoord_ne_zero_of_ne_barycenter (bdry_ne_barycenter x)))⟩

private lemma continuous_bdryToSphereFun (d : ℕ) : Continuous (bdryToSphereFun d) := by
  refine Continuous.subtype_mk ?_ _
  have hcomp : Continuous (fun x : SimplexBdry (d + 1) => dropLastCoord d x.1) :=
    (continuous_dropLastCoord d).comp continuous_subtype_val
  refine Continuous.smul ?_ hcomp
  exact (continuous_norm.comp hcomp).inv₀
    (fun x => norm_ne_zero_iff.mpr (dropLastCoord_ne_zero_of_ne_barycenter (bdry_ne_barycenter x)))

private lemma bdryToSphereFun_injective (d : ℕ) : Function.Injective (bdryToSphereFun d) := by
  intro x y hxy
  have hvec : ‖dropLastCoord d x.1‖⁻¹ • dropLastCoord d x.1 =
      ‖dropLastCoord d y.1‖⁻¹ • dropLastCoord d y.1 := congrArg Subtype.val hxy
  set c : ℝ := ‖dropLastCoord d x.1‖ / ‖dropLastCoord d y.1‖
  have hx_pos : 0 < ‖dropLastCoord d x.1‖ :=
    norm_pos_iff.mpr (dropLastCoord_ne_zero_of_ne_barycenter (bdry_ne_barycenter x))
  have hy_pos : 0 < ‖dropLastCoord d y.1‖ :=
    norm_pos_iff.mpr (dropLastCoord_ne_zero_of_ne_barycenter (bdry_ne_barycenter y))
  have hc_pos : 0 < c := div_pos hx_pos hy_pos
  have hscale : dropLastCoord d x.1 = c • dropLastCoord d y.1 := by
    have h1 := congrArg (fun v => ‖dropLastCoord d x.1‖ • v) hvec
    simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hx_pos), one_smul] at h1
    simpa [c, div_eq_mul_inv] using h1
  have hcoord : ∀ i : Fin (d + 2),
      (x.1.1 i : ℝ) - ((barycenter (d + 1)).1 i : ℝ) =
      c * ((y.1.1 i : ℝ) - ((barycenter (d + 1)).1 i : ℝ)) := by
    have hcast : ∀ i : Fin (d + 1),
        (x.1.1 i.castSucc : ℝ) - ((barycenter (d + 1)).1 i.castSucc : ℝ) =
        c * ((y.1.1 i.castSucc : ℝ) - ((barycenter (d + 1)).1 i.castSucc : ℝ)) := by
      intro i
      have hi := congrFun (congrArg (EuclideanSpace.equiv (Fin (d + 1)) ℝ) hscale) i
      simpa [dropLastCoord] using hi
    have hlast : (x.1.1 (Fin.last (d + 1)) : ℝ) - ((barycenter (d + 1)).1 (Fin.last (d + 1)) : ℝ) =
        c * ((y.1.1 (Fin.last (d + 1)) : ℝ) - ((barycenter (d + 1)).1 (Fin.last (d + 1)) : ℝ)) := by
      have hxsum : (∑ i : Fin (d + 2), ((x.1.1 i : ℝ) - ((barycenter (d + 1)).1 i : ℝ))) = 0 := by
        rw [Finset.sum_sub_distrib, stdSimplex_sum_coe, stdSimplex_sum_coe, sub_self]
      have hysum : (∑ i : Fin (d + 2), ((y.1.1 i : ℝ) - ((barycenter (d + 1)).1 i : ℝ))) = 0 := by
        rw [Finset.sum_sub_distrib, stdSimplex_sum_coe, stdSimplex_sum_coe, sub_self]
      rw [Fin.sum_univ_castSucc] at hxsum hysum
      have hsum_eq : (∑ i : Fin (d + 1), ((x.1.1 i.castSucc : ℝ) - ((barycenter (d + 1)).1 i.castSucc : ℝ))) =
          c * ∑ i : Fin (d + 1), ((y.1.1 i.castSucc : ℝ) - ((barycenter (d + 1)).1 i.castSucc : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => hcast i)
      nlinarith
    exact Fin.lastCases hlast hcast
  have hc_one : c = 1 := by
    have hb_pos : (0 : ℝ) < (1 : ℝ) / ((d + 2 : ℕ) : ℝ) := by positivity
    obtain ⟨ix, hix⟩ := x.2
    obtain ⟨iy, hiy⟩ := y.2
    have h1 := hcoord ix
    have h2 := hcoord iy
    have hbx : ((barycenter (d + 1)).1 ix : ℝ) = 1 / ((d + 2 : ℕ) : ℝ) := rfl
    have hby : ((barycenter (d + 1)).1 iy : ℝ) = 1 / ((d + 2 : ℕ) : ℝ) := rfl
    have hyix : (0 : ℝ) ≤ y.1.1 ix := NNReal.coe_nonneg _
    have hxiy : (0 : ℝ) ≤ x.1.1 iy := NNReal.coe_nonneg _
    rw [hix, hbx] at h1
    rw [hiy, hby] at h2
    simp only [NNReal.coe_zero, zero_sub] at h1 h2
    have hle1 : c ≤ 1 := by nlinarith
    have hge1 : 1 ≤ c := by nlinarith
    linarith
  apply Subtype.ext
  ext i
  show (x.1.1 i : ℝ) = (y.1.1 i : ℝ)
  have hi := hcoord i
  rw [hc_one, one_mul] at hi
  linarith

private lemma bdryToSphereFun_surjective (d : ℕ) : Function.Surjective (bdryToSphereFun d) := by
  intro u
  let v : Fin (d + 2) → ℝ :=
    Fin.lastCases (- ∑ i : Fin (d + 1), (u.1 i : ℝ)) (fun i => (u.1 i : ℝ))
  have hv_sum : (∑ i : Fin (d + 2), v i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [v]
  have hv_ne_zero : ∃ i : Fin (d + 2), v i ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hu0 : u.1 = 0 := by
      ext i
      have hi := hall i.castSucc
      simpa [v] using hi
    have hu1 : ‖u.1‖ = 1 := by
      have h := u.2
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact h
    rw [hu0, norm_zero] at hu1
    norm_num at hu1
  let mv : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  have hmv_neg : mv < 0 := by
    by_contra hge
    push_neg at hge
    have hall_nn : ∀ i : Fin (d + 2), 0 ≤ v i :=
      fun i => le_trans hge (Finset.inf'_le _ (Finset.mem_univ i))
    have hall_z : ∀ i : Fin (d + 2), v i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hall_nn j)).mp hv_sum i (Finset.mem_univ i)
    obtain ⟨i, hi⟩ := hv_ne_zero
    exact hi (hall_z i)
  have hb_pos : (0 : ℝ) < (1 : ℝ) / ((d + 2 : ℕ) : ℝ) := by positivity
  let c : ℝ := (1 / ((d + 2 : ℕ) : ℝ)) / (-mv)
  have hc_pos : 0 < c := div_pos hb_pos (neg_pos.mpr hmv_neg)
  have hcmv : c * mv = -(1 / ((d + 2 : ℕ) : ℝ)) := by
    dsimp [c]
    have hne : -mv ≠ 0 := ne_of_gt (neg_pos.mpr hmv_neg)
    have h1 : mv / -mv = -1 := by rw [div_eq_iff hne]; ring
    rw [div_mul_eq_mul_div, mul_div_assoc, h1]
    ring
  let x : StdSimplex (d + 1) :=
    ⟨fun i => ⟨1 / ((d + 2 : ℕ) : ℝ) + c * v i, by
        have hle : mv ≤ v i := Finset.inf'_le _ (Finset.mem_univ i)
        nlinarith⟩, by
      apply NNReal.eq
      simp only [NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mk]
      change (∑ i : Fin (d + 2), (1 / ((d + 2 : ℕ) : ℝ) + c * v i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hne : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne]⟩
  have hx_bdry : ∃ i : Fin (d + 2), x.1 i = 0 := by
    refine ⟨i0, NNReal.eq ?_⟩
    show 1 / ((d + 2 : ℕ) : ℝ) + c * v i0 = 0
    have hv0 : v i0 = mv := hi0.symm
    rw [hv0, hcmv]
    ring
  refine ⟨⟨x, hx_bdry⟩, ?_⟩
  apply Subtype.ext
  have hdrop : dropLastCoord d x = c • u.1 := by
    ext i
    show (1 / ((d + 2 : ℕ) : ℝ) + c * v i.castSucc) - (1 / ((d + 2 : ℕ) : ℝ)) = c * u.1 i
    simp [v]
  have hu_norm : ‖u.1‖ = 1 := by
    have h := u.2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  show ‖dropLastCoord d x‖⁻¹ • dropLastCoord d x = u.1
  rw [hdrop, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), hu_norm, mul_one,
    smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]

/-- Homeomorphism `∂Δ^{d+1} ≃ₜ S^d`. -/
noncomputable def bdryHomeoSphere (d : ℕ) : SimplexBdry (d + 1) ≃ₜ Sphere d :=
  haveI : CompactSpace (SimplexBdry (d + 1)) := compactSpace_simplexBdry (d + 1)
  (continuous_bdryToSphereFun d).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (bdryToSphereFun d)
      ⟨bdryToSphereFun_injective d, bdryToSphereFun_surjective d⟩)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish

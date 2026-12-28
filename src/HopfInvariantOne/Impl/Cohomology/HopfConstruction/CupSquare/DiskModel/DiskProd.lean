import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# The disk model: `D^n × D^n ≅ D^{n + n}`

The product of two closed unit disks is (radially) homeomorphic to the closed unit disk
of twice the dimension, in such a way that the boundary
`∂(D^n × D^n) = (S^{n-1} × D^n) ∪ (D^n × S^{n-1})` is mapped onto `S^{2n-1}`
(H. Miller, *Vector Fields on Spheres, etc.*, pp. 5–6; the "disk model" of the
mapping cone of the Hopf construction, cf. course notes Lecture 15, `C(X * Y) ≅ C₊X × C₋Y`).

## Construction

Identify `ℝ^n × ℝ^n` with `ℝ^{n+n}` by splicing coordinates (`splice`).  On `ℝ^{n+n}`
consider the two continuous "radius functions"

* `‖z‖` — the Euclidean radius (the disk `D^{n+n}` is `‖z‖ ≤ 1`);
* `sqNorm z = max ‖z₁‖ ‖z₂‖` — the "square" radius (the product `D^n × D^n` is
  `sqNorm ≤ 1`, its boundary is `sqNorm = 1`).

The radial rescaling `radFwd z = (sqNorm z / ‖z‖) • z` keeps the direction of `z` and
changes its Euclidean radius into its square radius.  Its inverse is
`radInv w = (‖w‖ / sqNorm w) • w`.  Both are defined at the origin by the Lean
convention `0 / 0 = 0`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.DiskProd

open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-! ### Splicing `ℝ^n × ℝ^n ≅ ℝ^{n + n}` -/

@[simp] private lemma euclid_symm_apply {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm g i = g i := rfl

/-- Splice `(x, y) ∈ ℝ^n × ℝ^n` into the vector `(x, y) ∈ ℝ^{n+n}`. -/
noncomputable def splice {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm (fun k =>
    if hk : k.val < n then x ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩)

/-- First half of `z ∈ ℝ^{n+n}`. -/
noncomputable def unsplice1 {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => z ⟨i.val, by omega⟩)

/-- Second half of `z ∈ ℝ^{n+n}`. -/
noncomputable def unsplice2 {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => z ⟨n + i.val, by omega⟩)

@[simp] lemma splice_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (k : Fin (n + n)) :
    splice x y k = if hk : k.val < n then x ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩ := rfl

@[simp] lemma unsplice1_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    unsplice1 z i = z ⟨i.val, by omega⟩ := rfl

@[simp] lemma unsplice2_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    unsplice2 z i = z ⟨n + i.val, by omega⟩ := rfl

lemma sq_norm_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs]

private lemma sum_fin_double {n : ℕ} (g : Fin (n + n) → ℝ) :
    ∑ k : Fin (n + n), g k =
      (∑ i : Fin n, g ⟨i.val, by omega⟩) + (∑ j : Fin n, g ⟨n + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.castAdd, Fin.castLE, Fin.natAdd]

lemma splice_norm_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖splice x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [sq_norm_eq, sum_fin_double]
  simp only [splice_apply]
  rw [sq_norm_eq, sq_norm_eq]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [dif_pos (by omega : i.val < n), Fin.eta]
  · exact Finset.sum_congr rfl fun j _ => by
      have hj : (⟨n + j.val - n, by omega⟩ : Fin n) = j :=
        Fin.ext (show (n + j.val - n : ℕ) = j.val by omega)
      rw [dif_neg (by omega : ¬ n + j.val < n), hj]

lemma unsplice1_splice {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    unsplice1 (splice x y) = x := by
  funext i
  simp

lemma unsplice2_splice {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    unsplice2 (splice x y) = y := by
  funext i
  rw [unsplice2_apply, splice_apply, dif_neg (by omega : ¬ n + i.val < n)]
  exact congrArg y (Fin.ext (show (n + i.val - n : ℕ) = i.val by omega))

lemma splice_unsplice {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    splice (unsplice1 z) (unsplice2 z) = z := by
  funext k
  simp only [splice_apply, unsplice2_apply]
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    exact congrArg z (Fin.ext rfl)
  · rw [dif_neg hk]
    exact congrArg z (Fin.ext (show (n + (k.val - n) : ℕ) = k.val by omega))

@[simp] lemma splice_zero {n : ℕ} : splice (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  funext k
  simp

private lemma norm_le_of_sq_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2) :
    a ≤ c := (pow_le_pow_iff_left₀ ha hc (by norm_num)).mp h

lemma norm_unsplice1_le {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖unsplice1 z‖ ≤ ‖z‖ := by
  have h := splice_norm_sq (unsplice1 z) (unsplice2 z)
  rw [splice_unsplice] at h
  refine norm_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
  have h2 : 0 ≤ ‖unsplice2 z‖ ^ 2 := sq_nonneg _
  nlinarith

lemma norm_unsplice2_le {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖unsplice2 z‖ ≤ ‖z‖ := by
  have h := splice_norm_sq (unsplice1 z) (unsplice2 z)
  rw [splice_unsplice] at h
  refine norm_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
  have h1 : 0 ≤ ‖unsplice1 z‖ ^ 2 := sq_nonneg _
  nlinarith

/-! ### Continuity of the splicing maps -/

lemma continuous_splice {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      splice p.1 p.2) := by
  show Continuous ((EuclideanSpace.equiv (Fin (n + n)) ℝ).symm ∘
    fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      fun k => if hk : k.val < n then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - n, by omega⟩)
  refine (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun k => ?_
  by_cases hk : k.val < n
  · simp only [dif_pos hk]
    exact (continuous_apply _).comp continuous_fst
  · simp only [dif_neg hk]
    exact (continuous_apply _).comp continuous_snd

lemma continuous_unsplice1 {n : ℕ} : Continuous (unsplice1 (n := n)) := by
  show Continuous ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘
    fun z : EuclideanSpace ℝ (Fin (n + n)) => fun i : Fin n => z ⟨i.val, by omega⟩)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i => (continuous_apply _))

lemma continuous_unsplice2 {n : ℕ} : Continuous (unsplice2 (n := n)) := by
  show Continuous ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘
    fun z : EuclideanSpace ℝ (Fin (n + n)) => fun i : Fin n => z ⟨n + i.val, by omega⟩)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i => (continuous_apply _))

/-! ### The two radius functions -/

/-- The "square radius" of `z ∈ ℝ^{n+n}`: the product `D^n × D^n` is `sqNorm ≤ 1`. -/
noncomputable def sqNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  max ‖unsplice1 z‖ ‖unsplice2 z‖

lemma sqNorm_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    sqNorm z = max ‖unsplice1 z‖ ‖unsplice2 z‖ := rfl

lemma norm_unsplice1_le_sqNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖unsplice1 z‖ ≤ sqNorm z := le_max_left _ _

lemma norm_unsplice2_le_sqNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖unsplice2 z‖ ≤ sqNorm z := le_max_right _ _

lemma sqNorm_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : sqNorm z ≤ ‖z‖ :=
  max_le (norm_unsplice1_le z) (norm_unsplice2_le z)

lemma sqNorm_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : 0 ≤ sqNorm z :=
  (norm_nonneg _).trans (norm_unsplice1_le_sqNorm z)

@[simp] lemma unsplice1_zero {n : ℕ} : unsplice1 (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by
  funext i
  simp

@[simp] lemma unsplice2_zero {n : ℕ} : unsplice2 (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by
  funext i
  simp

@[simp] lemma sqNorm_zero {n : ℕ} : sqNorm (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by
  simp [sqNorm_apply]

lemma sqNorm_splice {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sqNorm (splice x y) = max ‖x‖ ‖y‖ := by
  rw [sqNorm_apply, unsplice1_splice, unsplice2_splice]

lemma sqNorm_eq_zero_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + n))} :
    sqNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : ‖unsplice1 z‖ = 0 :=
      le_antisymm ((norm_unsplice1_le_sqNorm z).trans_eq h) (norm_nonneg _)
    have h2 : ‖unsplice2 z‖ = 0 :=
      le_antisymm ((norm_unsplice2_le_sqNorm z).trans_eq h) (norm_nonneg _)
    rw [← splice_unsplice z, norm_eq_zero.mp h1, norm_eq_zero.mp h2, splice_zero]
  · rintro rfl
    simp

lemma unsplice1_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    unsplice1 (c • z) = c • unsplice1 z := by
  funext i
  simp

lemma unsplice2_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    unsplice2 (c • z) = c • unsplice2 z := by
  funext i
  simp

private lemma mul_max_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) :
    a * max b c = max (a * b) (a * c) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases le_total b c with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha

lemma sqNorm_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    sqNorm (c • z) = |c| * sqNorm z := by
  rw [sqNorm_apply, sqNorm_apply, unsplice1_smul, unsplice2_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_max_of_nonneg (abs_nonneg c)]

lemma continuous_sqNorm {n : ℕ} : Continuous (sqNorm (n := n)) :=
  (continuous_unsplice1.norm).max (continuous_unsplice2.norm)

/-! ### The radial rescaling and its inverse -/

/-- Radial rescaling: keeps the direction, replaces the Euclidean radius by the square radius. -/
noncomputable def radFwd {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  (sqNorm z / ‖z‖) • z

/-- Inverse radial rescaling: replaces the square radius by the Euclidean radius. -/
noncomputable def radInv {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  (‖w‖ / sqNorm w) • w

lemma norm_radFwd {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : ‖radFwd z‖ = sqNorm z := by
  by_cases h : z = 0
  · subst h
    simp [radFwd]
  · unfold radFwd
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sqNorm_nonneg z) (norm_nonneg z)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

lemma sqNorm_radInv {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) : sqNorm (radInv w) = ‖w‖ := by
  by_cases h : w = 0
  · subst h
    simp [radInv]
  · unfold radInv
    rw [sqNorm_smul, abs_of_nonneg (div_nonneg (norm_nonneg w) (sqNorm_nonneg w)),
      div_mul_cancel₀ _ (fun hc => h (sqNorm_eq_zero_iff.mp hc))]

lemma radFwd_radInv {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) : radFwd (radInv w) = w := by
  by_cases h : w = 0
  · subst h
    simp [radFwd, radInv]
  · have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hs : sqNorm w ≠ 0 := fun hc => h (sqNorm_eq_zero_iff.mp hc)
    have hn : ‖radInv w‖ = ‖w‖ / sqNorm w * ‖w‖ := by
      unfold radInv
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg w) (sqNorm_nonneg w))]
    unfold radFwd
    rw [sqNorm_radInv, hn]
    unfold radInv
    rw [smul_smul]
    have hscal : ‖w‖ / (‖w‖ / sqNorm w * ‖w‖) * (‖w‖ / sqNorm w) = 1 := by
      field_simp
      ring
    rw [hscal, one_smul]

lemma radInv_radFwd {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : radInv (radFwd z) = z := by
  by_cases h : z = 0
  · subst h
    simp [radFwd, radInv]
  · have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hs : sqNorm z ≠ 0 := fun hc => h (sqNorm_eq_zero_iff.mp hc)
    have hn : ‖radFwd z‖ = sqNorm z := norm_radFwd z
    unfold radInv
    rw [hn]
    unfold radFwd
    rw [sqNorm_smul, abs_of_nonneg (div_nonneg (sqNorm_nonneg z) (norm_nonneg z)), smul_smul]
    have hscal : sqNorm z / (sqNorm z / ‖z‖ * sqNorm z) * (sqNorm z / ‖z‖) = 1 := by
      field_simp
      ring
    rw [hscal, one_smul]

/-- A crude bound used to prove continuity of `radInv` at the origin. -/
lemma norm_radInv_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) : ‖radInv w‖ ≤ 2 * ‖w‖ := by
  by_cases h : w = 0
  · subst h
    simp [radInv]
  · have hs : 0 < sqNorm w := by
      rcases eq_or_lt_of_le (sqNorm_nonneg w) with h0 | h0
      · exact absurd (sqNorm_eq_zero_iff.mp h0.symm) h
      · exact h0
    have hsq := sqNorm_le_norm w
    have hsplit : ‖w‖ ^ 2 = ‖unsplice1 w‖ ^ 2 + ‖unsplice2 w‖ ^ 2 := by
      have hq := splice_norm_sq (unsplice1 w) (unsplice2 w)
      rw [splice_unsplice] at hq
      exact hq
    have h1 : 0 ≤ ‖unsplice1 w‖ := norm_nonneg _
    have h2 : 0 ≤ ‖unsplice2 w‖ := norm_nonneg _
    have hn : 0 ≤ ‖w‖ := norm_nonneg _
    have hs0 : 0 ≤ sqNorm w := sqNorm_nonneg w
    have hle1 : ‖unsplice1 w‖ ≤ sqNorm w := norm_unsplice1_le_sqNorm w
    have hle2 : ‖unsplice2 w‖ ≤ sqNorm w := norm_unsplice2_le_sqNorm w
    unfold radInv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hs0),
      div_mul_eq_mul_div, div_le_iff₀ hs]
    have hstep : ‖w‖ * ‖w‖ ≤ (sqNorm w) ^ 2 + (sqNorm w) ^ 2 := by nlinarith
    have hstep2 : 2 * sqNorm w * sqNorm w ≤ 2 * ‖w‖ * sqNorm w := by
      have := mul_le_mul_of_nonneg_left hsq hs0
      nlinarith
    calc ‖w‖ * ‖w‖ ≤ (sqNorm w) ^ 2 + (sqNorm w) ^ 2 := hstep
      _ = 2 * sqNorm w * sqNorm w := by ring
      _ ≤ 2 * ‖w‖ * sqNorm w := hstep2

lemma continuous_radFwd {n : ℕ} : Continuous (radFwd (n := n)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases h : z = 0
  · subst h
    have h0 : radFwd (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by simp [radFwd]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hw' : ‖w‖ < ε := by simpa using hw
    rw [h0]
    calc ‖radFwd w - 0‖ = sqNorm w := by rw [sub_zero, norm_radFwd]
      _ ≤ ‖w‖ := sqNorm_le_norm w
      _ < ε := hw'
  · exact ((continuous_sqNorm.continuousAt).div (continuous_norm.continuousAt)
      (by simpa using norm_ne_zero_iff.mpr h)).smul continuous_id.continuousAt

lemma continuous_radInv {n : ℕ} : Continuous (radInv (n := n)) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  by_cases h : w = 0
  · subst h
    have h0 : radInv (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by simp [radInv]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, fun w hw => ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hw' : ‖w‖ < ε / 2 := by simpa using hw
    rw [h0]
    calc ‖radInv w - 0‖ = ‖radInv w‖ := by rw [sub_zero]
      _ ≤ 2 * ‖w‖ := norm_radInv_le w
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  · exact ((continuous_norm.continuousAt).div (continuous_sqNorm.continuousAt)
      (fun hc => h (sqNorm_eq_zero_iff.mp hc))).smul continuous_id.continuousAt

/-! ### The disk-product homeomorphism -/

private lemma closedBall_norm_le {d : ℕ} (z : ClosedBall d) : ‖(z : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  have h := z.2
  rw [Metric.mem_closedBall] at h
  simpa [dist_zero_right] using h

private lemma continuous_coe_prod {n : ℕ} :
    Continuous (fun p : ClosedBall n × ClosedBall n =>
      ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
  refine Continuous.prod_mk ?_ ?_
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

/-- The characteristic map `D^n × D^n → D^{n+n}`. -/
noncomputable def diskProdMap (n : ℕ) :
    C(ClosedBall n × ClosedBall n, ClosedBall (n + n)) where
  toFun p :=
    ⟨radFwd (splice (p.1 : EuclideanSpace ℝ (Fin n)) (p.2 : EuclideanSpace ℝ (Fin n))), by
      simp only [Metric.mem_closedBall, dist_zero_right]
      rw [norm_radFwd, sqNorm_splice]
      exact max_le (closedBall_norm_le p.1) (closedBall_norm_le p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_radFwd.comp (continuous_splice.comp continuous_coe_prod)

/-- The inverse map `D^{n+n} → D^n × D^n`. -/
noncomputable def diskProdInv (n : ℕ) :
    C(ClosedBall (n + n), ClosedBall n × ClosedBall n) where
  toFun z :=
    (⟨unsplice1 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))), by
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖(unsplice1 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) :
            EuclideanSpace ℝ (Fin n))‖ ≤ sqNorm (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) :=
          norm_unsplice1_le_sqNorm _
        _ = ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ := sqNorm_radInv _
        _ ≤ 1 := closedBall_norm_le z⟩,
     ⟨unsplice2 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))), by
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖(unsplice2 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) :
            EuclideanSpace ℝ (Fin n))‖ ≤ sqNorm (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) :=
          norm_unsplice2_le_sqNorm _
        _ = ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ := sqNorm_radInv _
        _ ≤ 1 := closedBall_norm_le z⟩)
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_unsplice1.comp (continuous_radInv.comp continuous_subtype_val)
    · refine Continuous.subtype_mk ?_ _
      exact continuous_unsplice2.comp (continuous_radInv.comp continuous_subtype_val)

lemma diskProdMap_coe (n : ℕ) (p : ClosedBall n × ClosedBall n) :
    (diskProdMap n p : EuclideanSpace ℝ (Fin (n + n))) =
      radFwd (splice (p.1 : EuclideanSpace ℝ (Fin n)) (p.2 : EuclideanSpace ℝ (Fin n))) := rfl

lemma diskProdMap_norm (n : ℕ) (p : ClosedBall n × ClosedBall n) :
    ‖(diskProdMap n p : EuclideanSpace ℝ (Fin (n + n)))‖ =
      max ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ := by
  rw [diskProdMap_coe, norm_radFwd, sqNorm_splice]

lemma diskProdMap_comp_inv (n : ℕ) (z : ClosedBall (n + n)) :
    diskProdMap n (diskProdInv n z) = z := by
  have h : radFwd (splice (unsplice1 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))))
      (unsplice2 (radInv (z : EuclideanSpace ℝ (Fin (n + n)))))) =
      (z : EuclideanSpace ℝ (Fin (n + n))) := by
    rw [splice_unsplice, radFwd_radInv]
  apply Subtype.ext
  exact h

lemma diskProdInv_comp_map (n : ℕ) (p : ClosedBall n × ClosedBall n) :
    diskProdInv n (diskProdMap n p) = p := by
  have h : radInv (radFwd (splice (p.1 : EuclideanSpace ℝ (Fin n))
      (p.2 : EuclideanSpace ℝ (Fin n)))) =
      splice (p.1 : EuclideanSpace ℝ (Fin n)) (p.2 : EuclideanSpace ℝ (Fin n)) := radInv_radFwd _
  have h1 : unsplice1 (radInv (radFwd (splice (p.1 : EuclideanSpace ℝ (Fin n))
      (p.2 : EuclideanSpace ℝ (Fin n))))) = (p.1 : EuclideanSpace ℝ (Fin n)) := by
    rw [h, unsplice1_splice]
  have h2 : unsplice2 (radInv (radFwd (splice (p.1 : EuclideanSpace ℝ (Fin n))
      (p.2 : EuclideanSpace ℝ (Fin n))))) = (p.2 : EuclideanSpace ℝ (Fin n)) := by
    rw [h, unsplice2_splice]
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

lemma diskProdInv_norm_le (n : ℕ) (z : ClosedBall (n + n)) :
    ‖((diskProdInv n z).1 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ ∧
      ‖((diskProdInv n z).2 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ := by
  refine ⟨?_, ?_⟩
  · calc ‖((diskProdInv n z).1 : EuclideanSpace ℝ (Fin n))‖ =
          ‖unsplice1 (radInv (z : EuclideanSpace ℝ (Fin (n + n))))‖ := rfl
      _ ≤ sqNorm (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) := norm_unsplice1_le_sqNorm _
      _ = ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ := sqNorm_radInv _
  · calc ‖((diskProdInv n z).2 : EuclideanSpace ℝ (Fin n))‖ =
          ‖unsplice2 (radInv (z : EuclideanSpace ℝ (Fin (n + n))))‖ := rfl
      _ ≤ sqNorm (radInv (z : EuclideanSpace ℝ (Fin (n + n)))) := norm_unsplice2_le_sqNorm _
      _ = ‖(z : EuclideanSpace ℝ (Fin (n + n)))‖ := sqNorm_radInv _

/-- The disk model of a product of disks, with arbitrary ambient dimension `d = n + n`. -/
theorem exists_diskProd_pair (n d : ℕ) (hd : d = n + n) :
    ∃ (H : C(ClosedBall n × ClosedBall n, ClosedBall d))
      (G : C(ClosedBall d, ClosedBall n × ClosedBall n)),
      (∀ p : ClosedBall n × ClosedBall n,
          ‖(H p : EuclideanSpace ℝ (Fin d))‖ =
            max ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ‖(p.2 : EuclideanSpace ℝ (Fin n))‖) ∧
      (∀ z : ClosedBall d, H (G z) = z) ∧
      (∀ p : ClosedBall n × ClosedBall n, G (H p) = p) ∧
      (∀ z : ClosedBall d,
          ‖((G z).1 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(z : EuclideanSpace ℝ (Fin d))‖ ∧
            ‖((G z).2 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(z : EuclideanSpace ℝ (Fin d))‖) := by
  subst hd
  exact ⟨diskProdMap n, diskProdInv n, diskProdMap_norm n, diskProdMap_comp_inv n,
    diskProdInv_comp_map n, diskProdInv_norm_le n⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.DiskProd

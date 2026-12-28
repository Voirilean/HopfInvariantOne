import HopfInvariantOne.Impl.Cohomology.TwoCell.Excision
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES

/-!
# Computations for the pair `(DbSet, {a ≤ |x|})` and homotopy equivalences

This file proves:
* `DbSet p b` is contractible;
* the annulus `{x ∈ DbSet p b | a ≤ |x|}` is homotopy equivalent to `S^p`.
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

variable {p : ℕ}

/-! ### Contractibility of `DbSet` -/

noncomputable def dbOrigin (p : ℕ) {b : ℝ} (hb0 : 0 ≤ b) : DbSet p b :=
  ⟨⟨0, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp⟩, by
    change ‖(0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ b
    simp [hb0]⟩

lemma dbScaled_norm_eq (pt : unitInterval × DbSet p b) :
    ‖(1 - (pt.1 : ℝ)) • pt.2.1.1‖ = (1 - (pt.1 : ℝ)) * ‖pt.2.1.1‖ := by
  have hc : 0 ≤ 1 - (pt.1 : ℝ) := by
    have := pt.1.2.2
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

lemma dbScaled_norm_le_one (pt : unitInterval × DbSet p b) :
    ‖(1 - (pt.1 : ℝ)) • pt.2.1.1‖ ≤ 1 := by
  rw [dbScaled_norm_eq]
  have hc : 1 - (pt.1 : ℝ) ≤ 1 := by
    have := pt.1.2.1
    linarith
  have hv := norm_le_one_closedBall pt.2.1
  have hnonneg : 0 ≤ ‖pt.2.1.1‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc hnonneg]

lemma dbScaled_norm_le_b (pt : unitInterval × DbSet p b) :
    ‖(1 - (pt.1 : ℝ)) • pt.2.1.1‖ ≤ b := by
  rw [dbScaled_norm_eq]
  have hc : 1 - (pt.1 : ℝ) ≤ 1 := by
    have := pt.1.2.1
    linarith
  have hc0 : 0 ≤ 1 - (pt.1 : ℝ) := by
    have := pt.1.2.2
    linarith
  have hv : ‖pt.2.1.1‖ ≤ b := pt.2.2
  have hnonneg : 0 ≤ ‖pt.2.1.1‖ := norm_nonneg _
  calc (1 - (pt.1 : ℝ)) * ‖pt.2.1.1‖ ≤ 1 * ‖pt.2.1.1‖ :=
        mul_le_mul_of_nonneg_right hc hnonneg
    _ = ‖pt.2.1.1‖ := one_mul _
    _ ≤ b := hv

noncomputable def dbHomotopy (p : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (DbSet p b))
      (ContinuousMap.const (DbSet p b) (dbOrigin p hb0)) where
  toContinuousMap :=
    { toFun := fun pt =>
        ⟨⟨(1 - (pt.1 : ℝ)) • pt.2.1.1, by
            have hle := dbScaled_norm_le_one pt
            simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩, by
          change ‖(1 - (pt.1 : ℝ)) • pt.2.1.1‖ ≤ b
          exact dbScaled_norm_le_b pt⟩
      continuous_toFun := by
        have hx : Continuous (fun pt : unitInterval × DbSet p b => pt.2.1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
        have ht : Continuous (fun pt : unitInterval × DbSet p b => (pt.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc : Continuous (fun pt : unitInterval × DbSet p b => 1 - (pt.1 : ℝ)) :=
          continuous_const.sub ht
        have hvec : Continuous (fun pt : unitInterval × DbSet p b =>
            (1 - (pt.1 : ℝ)) • pt.2.1.1) := hc.smul hx
        exact Continuous.subtype_mk
          (Continuous.subtype_mk hvec (fun pt => by
            have hle := dbScaled_norm_le_one pt
            simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
          (fun pt => by
            change ‖(1 - (pt.1 : ℝ)) • pt.2.1.1‖ ≤ b
            exact dbScaled_norm_le_b pt) }
  map_zero_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (1 - ((0 : unitInterval) : ℝ)) • x.1.1 = x.1.1
    simp
  map_one_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (1 - ((1 : unitInterval) : ℝ)) • x.1.1 = (0 : EuclideanSpace ℝ (Fin (p + 1)))
    simp

noncomputable def dbHomotopyEquivUnit (p : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ContinuousMap.HomotopyEquiv (DbSet p b) Unit where
  toFun := ContinuousMap.const _ ()
  invFun := ContinuousMap.const _ (dbOrigin p hb0)
  left_inv := ⟨(dbHomotopy p hb0 hb1).symm⟩
  right_inv := by
    have heq : ((ContinuousMap.const (DbSet p b) ()).comp
        (ContinuousMap.const Unit (dbOrigin p hb0))) = ContinuousMap.id Unit := by
      apply ContinuousMap.ext
      intro u
      cases u
      rfl
    rw [heq]

lemma dbContractible (p : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ContractibleSpace (DbSet p b) :=
  ContractibleSpace.mk ⟨dbHomotopyEquivUnit p hb0 hb1⟩

/-! ### The annulus `{a ≤ |x| ≤ b}` is homotopy equivalent to `S^p` -/

/-- The annulus as a subspace of `DbSet`. -/
abbrev AnnSub (p : ℕ) (a b : ℝ) : Type :=
  {x : DbSet p b // a ≤ ‖x.1.1‖}

/-- Normalize a vector of norm `r > 0` to the unit sphere. -/
lemma normalize_norm (v : EuclideanSpace ℝ (Fin (p + 1))) (hv : 0 < ‖v‖) :
    ‖(‖v‖)⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
    inv_mul_cancel₀ (ne_of_gt hv)]

lemma normalize_mem_sphere (v : EuclideanSpace ℝ (Fin (p + 1))) (hv : 0 < ‖v‖) :
    (‖v‖)⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := by
  have h := normalize_norm v hv
  simpa [Metric.mem_sphere, dist_eq_norm] using h

noncomputable def annToSph (p : ℕ) {a b : ℝ} (ha0 : 0 < a) :
    C(AnnSub p a b, Sphere p) where
  toFun x :=
    ⟨(‖x.1.1.1‖)⁻¹ • x.1.1.1, by
      have hpos : 0 < ‖x.1.1.1‖ := lt_of_lt_of_le ha0 x.2
      exact normalize_mem_sphere x.1.1.1 hpos⟩
  continuous_toFun := by
    have h1 : Continuous (fun x : AnnSub p a b => x.1.1.1) :=
      continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hr : Continuous (fun x : AnnSub p a b => ‖x.1.1.1‖) :=
      continuous_norm.comp h1
    have hrinv : Continuous (fun x : AnnSub p a b => (‖x.1.1.1‖)⁻¹) :=
      hr.inv₀ (fun x => ne_of_gt (lt_of_lt_of_le ha0 x.2))
    exact Continuous.subtype_mk (hrinv.smul h1) (fun x => by
      have hpos : 0 < ‖x.1.1.1‖ := lt_of_lt_of_le ha0 x.2
      exact normalize_mem_sphere x.1.1.1 hpos)

lemma norm_const_smul_sphere {b : ℝ} (hb0 : 0 ≤ b) (s : Sphere p) :
    ‖b • s.1‖ = b := by
  have hs : ‖s.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using s.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0, hs, mul_one]

noncomputable def sphToAnn (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    C(Sphere p, AnnSub p a b) where
  toFun s :=
    let hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
    let hcb : b • s.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := by
      have hnorm := norm_const_smul_sphere hb0 s
      have hle : ‖b • s.1‖ ≤ 1 := by rw [hnorm]; exact hb1.le
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle
    let cb : ClosedBall (p + 1) := ⟨b • s.1, hcb⟩
    let hdb : cb.1 ∈ {x : EuclideanSpace ℝ (Fin (p + 1)) | ‖x‖ ≤ b} := by
      change ‖b • s.1‖ ≤ b
      rw [norm_const_smul_sphere hb0 s]
    let db : DbSet p b := ⟨cb, by
      change ‖cb.1‖ ≤ b
      exact hdb⟩
    ⟨db, by
      change a ≤ ‖db.1.1‖
      change a ≤ ‖b • s.1‖
      rw [norm_const_smul_sphere hb0 s]
      exact hab.le⟩
  continuous_toFun := by
    have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
    have hvec : Continuous (fun s : Sphere p => b • s.1) :=
      continuous_const.smul continuous_subtype_val
    -- nested subtype construction
    have hcb : ∀ s : Sphere p, b • s.1 ∈ Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := fun s => by
      have hnorm := norm_const_smul_sphere hb0 s
      have hle : ‖b • s.1‖ ≤ 1 := by rw [hnorm]; exact hb1.le
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle
    have hdb : ∀ s : Sphere p, ‖b • s.1‖ ≤ b := fun s => by
      rw [norm_const_smul_sphere hb0 s]
    have hann : ∀ s : Sphere p, a ≤ ‖b • s.1‖ := fun s => by
      rw [norm_const_smul_sphere hb0 s]
      exact hab.le
    exact Continuous.subtype_mk
      (Continuous.subtype_mk
        (Continuous.subtype_mk hvec (fun s => by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hcb s))
        (fun s => by
          change ‖b • s.1‖ ≤ b
          exact hdb s))
      (fun s => by
        change a ≤ ‖b • s.1‖
        exact hann s)

lemma annToSph_sphToAnn (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (s : Sphere p) : annToSph p ha0 (sphToAnn p ha0 hab hb1 s) = s := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  apply Subtype.ext
  change (‖b • s.1‖)⁻¹ • (b • s.1) = s.1
  rw [norm_const_smul_sphere hb0 s]
  have hbne : b ≠ 0 := ne_of_gt (lt_trans ha0 hab)
  rw [smul_smul, inv_mul_cancel₀ hbne, one_smul]

/-! ### Radial homotopy on the annulus -/

noncomputable def annCoeff (b : ℝ) (t : unitInterval) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) * (b * r⁻¹)

lemma annCoeff_mul (b : ℝ) (t : unitInterval) {r : ℝ} (hr : r ≠ 0) :
    annCoeff b t r * r = (1 - (t : ℝ)) * r + (t : ℝ) * b := by
  unfold annCoeff
  field_simp [hr]

lemma annCoeff_nonneg (hb0 : 0 ≤ b) (t : unitInterval) {r : ℝ} (hr : 0 < r) :
    0 ≤ annCoeff b t r := by
  unfold annCoeff
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hinv : 0 ≤ b * r⁻¹ := mul_nonneg hb0 (inv_nonneg.mpr hr.le)
  exact add_nonneg (by linarith) (mul_nonneg ht0 hinv)

lemma annScaled_bounds {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (t : unitInterval)
    (x : AnnSub p a b) :
    a ≤ annCoeff b t ‖x.1.1.1‖ * ‖x.1.1.1‖ ∧
      annCoeff b t ‖x.1.1.1‖ * ‖x.1.1.1‖ ≤ b := by
  have hr : a ≤ ‖x.1.1.1‖ := x.2
  have hrpos : 0 < ‖x.1.1.1‖ := lt_of_lt_of_le ha0 hr
  have hrle : ‖x.1.1.1‖ ≤ b := x.1.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [annCoeff_mul b t (ne_of_gt hrpos)]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr),
      mul_nonneg ht0 (sub_nonneg.mpr hab.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hrle)]

lemma annScaled_norm (hb0 : 0 ≤ b) {a : ℝ} (ha0 : 0 < a) (hab : a < b)
    (pt : unitInterval × AnnSub p a b) :
    ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ =
      annCoeff b pt.1 ‖pt.2.1.1.1‖ * ‖pt.2.1.1.1‖ := by
  have hrpos : 0 < ‖pt.2.1.1.1‖ := lt_of_lt_of_le ha0 pt.2.2
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (annCoeff_nonneg hb0 pt.1 hrpos)]

lemma annScaled_norm_le_b (ha0 : 0 < a) (hab : a < b) (pt : unitInterval × AnnSub p a b) :
    ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ ≤ b := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  rw [annScaled_norm hb0 ha0 hab pt]
  exact (annScaled_bounds ha0 hab pt.1 pt.2).2

lemma annScaled_norm_ge_a (ha0 : 0 < a) (hab : a < b) (pt : unitInterval × AnnSub p a b) :
    a ≤ ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  rw [annScaled_norm hb0 ha0 hab pt]
  exact (annScaled_bounds ha0 hab pt.1 pt.2).1

noncomputable def annHomotopy (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (AnnSub p a b))
      ((sphToAnn p ha0 hab hb1).comp (annToSph p ha0)) where
  toContinuousMap :=
    { toFun := fun pt =>
        ⟨⟨⟨annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1,
            by
              have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
              have hle : ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ ≤ 1 :=
                le_trans (annScaled_norm_le_b ha0 hab pt) hb1.le
              simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩,
          by
            change ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ ≤ b
            exact annScaled_norm_le_b ha0 hab pt⟩,
        by
          change a ≤ ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖
          exact annScaled_norm_ge_a ha0 hab pt⟩
      continuous_toFun := by
        have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
        have hx : Continuous (fun pt : unitInterval × AnnSub p a b => pt.2.1.1.1) :=
          continuous_subtype_val.comp
            (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))
        have hr : Continuous (fun pt : unitInterval × AnnSub p a b => ‖pt.2.1.1.1‖) :=
          continuous_norm.comp hx
        have hrne : ∀ pt : unitInterval × AnnSub p a b, ‖pt.2.1.1.1‖ ≠ 0 := fun pt =>
          ne_of_gt (lt_of_lt_of_le ha0 pt.2.2)
        have hrinv : Continuous (fun pt : unitInterval × AnnSub p a b =>
            (‖pt.2.1.1.1‖)⁻¹) := hr.inv₀ hrne
        have ht : Continuous (fun pt : unitInterval × AnnSub p a b => (pt.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hcoeff : Continuous (fun pt : unitInterval × AnnSub p a b =>
            annCoeff b pt.1 ‖pt.2.1.1.1‖) := by
          unfold annCoeff
          exact (continuous_const.sub ht).add (ht.mul (continuous_const.mul hrinv))
        have hvec : Continuous (fun pt : unitInterval × AnnSub p a b =>
            annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1) := hcoeff.smul hx
        exact Continuous.subtype_mk
          (Continuous.subtype_mk
            (Continuous.subtype_mk hvec (fun pt => by
              have hle : ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ ≤ 1 :=
                le_trans (annScaled_norm_le_b ha0 hab pt) hb1.le
              simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
            (fun pt => by
              change ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖ ≤ b
              exact annScaled_norm_le_b ha0 hab pt))
          (fun pt => by
            change a ≤ ‖annCoeff b pt.1 ‖pt.2.1.1.1‖ • pt.2.1.1.1‖
            exact annScaled_norm_ge_a ha0 hab pt) }
  map_zero_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change annCoeff b (0 : unitInterval) ‖x.1.1.1‖ • x.1.1.1 = x.1.1.1
    have h0 : annCoeff b (0 : unitInterval) ‖x.1.1.1‖ = 1 := by
      unfold annCoeff; simp
    rw [h0, one_smul]
  map_one_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change annCoeff b (1 : unitInterval) ‖x.1.1.1‖ • x.1.1.1 =
      b • ((‖x.1.1.1‖)⁻¹ • x.1.1.1)
    have h1 : annCoeff b (1 : unitInterval) ‖x.1.1.1‖ =
        b * (‖x.1.1.1‖)⁻¹ := by
      unfold annCoeff; simp
    rw [h1, smul_smul]

noncomputable def annHomotopyEquivSphere (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ContinuousMap.HomotopyEquiv (AnnSub p a b) (Sphere p) where
  toFun := annToSph p ha0
  invFun := sphToAnn p ha0 hab hb1
  left_inv := ⟨(annHomotopy p ha0 hab hb1).symm⟩
  right_inv := by
    have heq : (annToSph p ha0).comp (sphToAnn p ha0 hab hb1) =
        ContinuousMap.id (Sphere p) := by
      apply ContinuousMap.ext
      intro s
      exact annToSph_sphToAnn p ha0 hab hb1 s
    rw [heq]

/-! ### Cohomology of the annulus and of the pair `(DbSet, AnnSub)` -/

open HopfInvariantOne.Specs.CohomologyBundles

lemma sphere_nonempty (p : ℕ) : Nonempty (Sphere p) := by
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (p + 1))) (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨⟨v, ?_⟩⟩
  simpa [Metric.mem_sphere, dist_eq_norm] using hv

lemma annSub_nonempty (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Nonempty (AnnSub p a b) := by
  obtain ⟨s⟩ := sphere_nonempty p
  exact ⟨sphToAnn p ha0 hab hb1 s⟩

noncomputable def cohomEquiv_sphere_ann (hHI : HomotopyInvarianceBundle)
    (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (n : ℕ) :
    SingCohomology (Sphere p) n ≃ₗ[ZMod 2] SingCohomology (AnnSub p a b) n :=
  LinearEquiv.ofBijective (cohomologyMap (annToSph p ha0) n)
    (bijective_cohomologyMap_of_homotopyEquiv hHI
      (annHomotopyEquivSphere p ha0 hab hb1) n)

lemma finrank_annSub_zero (hHI : HomotopyInvarianceBundle)
    (hSPH : SphereCohomologyBundle) (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Module.finrank (ZMod 2) (SingCohomology (AnnSub p a b) 0) = 1 := by
  have hSphere : Module.finrank (ZMod 2) (SingCohomology (Sphere p) 0) = 1 :=
    (hSPH.sphere p hp 0).1 (Or.inl rfl)
  rw [← LinearEquiv.finrank_eq (cohomEquiv_sphere_ann hHI p ha0 hab hb1 0)]
  exact hSphere

lemma annSub_cohom_subsingleton (hHI : HomotopyInvarianceBundle)
    (hSPH : SphereCohomologyBundle) (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) (n : ℕ)
    (hn0 : n ≠ 0) (hnp : n ≠ p) :
    Subsingleton (SingCohomology (AnnSub p a b) n) := by
  have hSphere : Subsingleton (SingCohomology (Sphere p) n) :=
    (hSPH.sphere p hp n).2 hn0 hnp
  let e := cohomEquiv_sphere_ann hHI p ha0 hab hb1 n
  exact subsingleton_of_linearEquiv (R := ZMod 2) (V := SingCohomology (AnnSub p a b) n)
    (W := SingCohomology (Sphere p) n) e.symm hSphere

/-- The inclusion `AnnSub → DbSet` induces an isomorphism in degree zero. -/
lemma incl_DbSet_zero_bijective (hHI : HomotopyInvarianceBundle)
    (hSPH : SphereCohomologyBundle) (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Function.Bijective
      (cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0) := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  haveI : ContractibleSpace (DbSet p b) := dbContractible p hb0 (le_of_lt hb1)
  have hD : Module.finrank (ZMod 2) (SingCohomology (DbSet p b) 0) = 1 :=
    finrank_cohomology_zero_of_contractible hHI (DbSet p b)
  have hA : Module.finrank (ZMod 2)
      (SingCohomology {x : DbSet p b | a ≤ ‖x.1.1‖} 0) = 1 :=
    finrank_annSub_zero hHI hSPH p ha0 hab hb1 hp
  have hne : cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0 ≠ 0 := by
    intro hzero
    haveI : Nonempty ({x : DbSet p b // x ∈ {x : DbSet p b | a ≤ ‖x.1.1‖}} : Type) := by
      obtain ⟨x⟩ := annSub_nonempty p ha0 hab hb1
      exact ⟨x⟩
    have hval := cohomologyMap_zero_cohomologyOne
      (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖})
    rw [hzero] at hval
    have hzero' : cohomologyOne {x : DbSet p b | a ≤ ‖x.1.1‖} = 0 := by
      rw [← hval]
      rfl
    exact cohomologyOne_ne_zero {x : DbSet p b | a ≤ ‖x.1.1‖} hzero'
  exact bijective_of_finrank_one_of_ne_zero
    (cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0) hD hA hne

lemma rel_pair_zero_subsingleton (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hSPH : SphereCohomologyBundle)
    (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Subsingleton
      (RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := by
  have hbij := incl_DbSet_zero_bijective hHI hSPH p ha0 hab hb1 hp
  have hker : LinearMap.ker
      (cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hbij.1
  have hrange : LinearMap.range
      (relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) = ⊥ := by
    rw [les_range_relToAbs hLES]; exact hker
  constructor
  intro x y
  have hx0 : x = 0 := by
    have hjx : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 x = 0 := by
      have hmem : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 x ∈
          LinearMap.range (relToAbsMap (DbSet p b)
            {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := ⟨x, rfl⟩
      rw [hrange] at hmem
      simpa using hmem
    exact les_zero_injective hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖}
      (by rw [hjx, map_zero])
  have hy0 : y = 0 := by
    have hjy : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 y = 0 := by
      have hmem : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 y ∈
          LinearMap.range (relToAbsMap (DbSet p b)
            {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := ⟨y, rfl⟩
      rw [hrange] at hmem
      simpa using hmem
    exact les_zero_injective hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖}
      (by rw [hjy, map_zero])
  rw [hx0, hy0]

lemma rel_pair_one_subsingleton (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hSPH : SphereCohomologyBundle)
    (p : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Subsingleton
      (RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1) := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  haveI : ContractibleSpace (DbSet p b) := dbContractible p hb0 (le_of_lt hb1)
  have hbij0 := incl_DbSet_zero_bijective hHI hSPH p ha0 hab hb1 hp
  have hkerδ : LinearMap.ker
      (lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) = ⊤ := by
    rw [← les_range_incl hLES]
    exact LinearMap.range_eq_top.mpr hbij0.2
  have hδ0 : lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.ker
        (lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := by
      rw [hkerδ]; trivial
    simpa using hx
  have hD1 : Subsingleton (SingCohomology (DbSet p b) 1) :=
    subsingleton_cohomology_of_contractible hHI (DbSet p b) 1 (by omega)
  constructor
  intro x y
  have hx0 : x = 0 := by
    have hjx : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1 x = 0 :=
      Subsingleton.elim _ _
    have hmem : x ∈ LinearMap.ker
        (relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1) := hjx
    rw [← les_range_delta hLES (DbSet p b)
      {x : DbSet p b | a ≤ ‖x.1.1‖} 0] at hmem
    rcases hmem with ⟨z, rfl⟩
    change lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 z = 0
    rw [hδ0]; rfl
  have hy0 : y = 0 := by
    have hjy : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1 y = 0 :=
      Subsingleton.elim _ _
    have hmem : y ∈ LinearMap.ker
        (relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1) := hjy
    rw [← les_range_delta hLES (DbSet p b)
      {x : DbSet p b | a ≤ ‖x.1.1‖} 0] at hmem
    rcases hmem with ⟨z, rfl⟩
    change lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 z = 0
    rw [hδ0]; rfl
  rw [hx0, hy0]

noncomputable def pair_delta_equiv (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (k : ℕ) (hk : 2 ≤ k) :
    SingCohomology {x : DbSet p b | a ≤ ‖x.1.1‖} (k - 1) ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} k := by
  cases k with
  | zero => omega
  | succ r =>
      have hr : 1 ≤ r := by omega
      have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
      haveI : ContractibleSpace (DbSet p b) := dbContractible p hb0 (le_of_lt hb1)
      let δ := lesDelta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} r
      have hDh : Subsingleton (SingCohomology (DbSet p b) r) :=
        subsingleton_cohomology_of_contractible hHI (DbSet p b) r hr
      have hDk : Subsingleton (SingCohomology (DbSet p b) (r + 1)) :=
        subsingleton_cohomology_of_contractible hHI (DbSet p b) (r + 1) (by omega)
      have hinj : Function.Injective δ := by
        have hi0 : cohomologyMap
            (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) r = 0 := by
          apply LinearMap.ext; intro z
          have hz : z = 0 := @Subsingleton.elim _ hDh z 0
          rw [hz, map_zero]
          rfl
        have hker : LinearMap.ker δ = ⊥ := by
          rw [← les_range_incl hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} r]
          rw [hi0]
          exact LinearMap.range_zero
        exact LinearMap.ker_eq_bot.mp hker
      have hsurj : Function.Surjective δ := by
        have hj0 : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} (r + 1) = 0 := by
          apply LinearMap.ext; intro z
          exact @Subsingleton.elim _ hDk _ _
        have hrange : LinearMap.range δ = ⊤ := by
          rw [les_range_delta hLES (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} r,
            hj0]
          exact LinearMap.ker_zero
        exact LinearMap.range_eq_top.mp hrange
      exact LinearEquiv.ofBijective δ ⟨hinj, hsurj⟩

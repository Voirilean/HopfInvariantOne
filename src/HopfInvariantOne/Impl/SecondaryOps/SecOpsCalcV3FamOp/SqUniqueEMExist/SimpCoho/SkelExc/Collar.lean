import Mathlib.Topology.UnitInterval
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-!
# Standard Simplex Collar and Radial Deformation Retraction

For any `k : ℕ`, defines the closed collar
`cellCollar k = { t : StdSimplex k | minCoord t ≤ 1 / (2 * (k + 1)) }`
around `stdSimplexBdry k` and constructs the explicit barycentric radial
deformation retraction `cellCollar k → stdSimplexBdry k`, along with
`closure (stdSimplexBdry k) ⊆ interior (cellCollar k)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-- Minimum barycentric coordinate of `t : StdSimplex k` as a real number. -/
noncomputable def minCoord {k : ℕ} (t : StdSimplex k) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) => (t.1 i : ℝ))

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.inf' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hEq : (fun x => (Finset.cons a t ha).inf' (by simp) (fun b => f b x)) =
        fun x => min (f a x) (t.inf' ht (fun b => f b x)) := by
      funext x
      simp only [Finset.cons_eq_insert, Finset.inf'_insert ht]
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)))

lemma continuous_minCoord (k : ℕ) : Continuous (minCoord (k := k)) := by
  refine continuous_finset_inf' Finset.univ Finset.univ_nonempty
    (fun (i : Fin (k + 1)) (t : StdSimplex k) => (t.1 i : ℝ)) fun i _ => ?_
  exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

lemma minCoord_nonneg {k : ℕ} (t : StdSimplex k) : 0 ≤ minCoord t := by
  rw [minCoord, Finset.le_inf'_iff]
  intro i _
  exact NNReal.coe_nonneg _

lemma minCoord_le_coord {k : ℕ} (t : StdSimplex k) (i : Fin (k + 1)) :
    minCoord t ≤ (t.1 i : ℝ) :=
  Finset.inf'_le (fun j : Fin (k + 1) => (t.1 j : ℝ)) (Finset.mem_univ i)

lemma exists_coord_eq_minCoord {k : ℕ} (t : StdSimplex k) :
    ∃ i : Fin (k + 1), (t.1 i : ℝ) = minCoord t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (k + 1) => (t.1 j : ℝ))
  exact ⟨i, hi.symm⟩

lemma minCoord_eq_zero_iff {k : ℕ} (t : StdSimplex k) :
    minCoord t = 0 ↔ t ∈ stdSimplexBdry k := by
  constructor
  · intro h0
    obtain ⟨i, hi⟩ := exists_coord_eq_minCoord t
    refine ⟨i, ?_⟩
    exact NNReal.coe_eq_zero.mp (hi.trans h0)
  · rintro ⟨i, hi⟩
    have hle : minCoord t ≤ 0 := by
      have h1 := minCoord_le_coord t i
      rw [hi] at h1
      simpa using h1
    exact le_antisymm hle (minCoord_nonneg t)

/-- Collar threshold `1 / (2 * (k + 1))`. -/
noncomputable def collarThresh (k : ℕ) : ℝ :=
  1 / (2 * ((k : ℝ) + 1))

lemma collarThresh_pos (k : ℕ) : 0 < collarThresh k := by
  unfold collarThresh
  positivity

/-- Closed collar around `stdSimplexBdry k` inside `StdSimplex k`. -/
def cellCollar (k : ℕ) : Set (StdSimplex k) :=
  { t | minCoord t ≤ collarThresh k }

/-- Open collar around `stdSimplexBdry k` inside `StdSimplex k`. -/
def cellCollarOpen (k : ℕ) : Set (StdSimplex k) :=
  { t | minCoord t < collarThresh k }

lemma isClosed_cellCollar (k : ℕ) : IsClosed (cellCollar k) :=
  isClosed_le (continuous_minCoord k) continuous_const

lemma isOpen_cellCollarOpen (k : ℕ) : IsOpen (cellCollarOpen k) :=
  isOpen_lt (continuous_minCoord k) continuous_const

lemma stdSimplexBdry_subset_cellCollarOpen (k : ℕ) :
    stdSimplexBdry k ⊆ cellCollarOpen k := by
  intro t ht
  show minCoord t < collarThresh k
  rw [(minCoord_eq_zero_iff t).mpr ht]
  exact collarThresh_pos k

lemma cellCollarOpen_subset_cellCollar (k : ℕ) :
    cellCollarOpen k ⊆ cellCollar k :=
  fun _ ht => show minCoord _ ≤ collarThresh k from le_of_lt ht

lemma stdSimplexBdry_subset_cellCollar (k : ℕ) :
    stdSimplexBdry k ⊆ cellCollar k :=
  (stdSimplexBdry_subset_cellCollarOpen k).trans (cellCollarOpen_subset_cellCollar k)

lemma isClosed_stdSimplexBdry (k : ℕ) : IsClosed (stdSimplexBdry k) := by
  have hEq : stdSimplexBdry k = (minCoord (k := k)) ⁻¹' {0} := by
    ext t; exact (minCoord_eq_zero_iff t).symm
  rw [hEq]
  exact isClosed_singleton.preimage (continuous_minCoord k)

lemma closure_stdSimplexBdry_subset_interior_cellCollar (k : ℕ) :
    closure (stdSimplexBdry k) ⊆ interior (cellCollar k) := by
  rw [(isClosed_stdSimplexBdry k).closure_eq]
  exact (stdSimplexBdry_subset_cellCollarOpen k).trans
    (interior_maximal (cellCollarOpen_subset_cellCollar k) (isOpen_cellCollarOpen k))

lemma radialDenom_pos {k : ℕ} {t : StdSimplex k} (ht : t ∈ cellCollar k) :
    0 < 1 - ((k : ℝ) + 1) * minCoord t := by
  have h1 : ((k : ℝ) + 1) * minCoord t ≤ ((k : ℝ) + 1) * collarThresh k :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : ((k : ℝ) + 1) * collarThresh k = 1 / 2 := by
    unfold collarThresh
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  linarith

/-- Radial projection from the barycenter onto `∂Δ^k`, defined on `cellCollar k`. -/
noncomputable def radialProjVal {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k) :
    StdSimplex k :=
  ⟨fun i => ⟨((t.1 i : ℝ) - minCoord t) / (1 - ((k : ℝ) + 1) * minCoord t),
    div_nonneg (sub_nonneg.mpr (minCoord_le_coord t i)) (le_of_lt (radialDenom_pos ht))⟩, by
    show ∑ i : Fin (k + 1), _ = 1
    apply Subtype.ext
    change ((∑ i : Fin (k + 1), (⟨((t.1 i : ℝ) - minCoord t) /
      (1 - ((k : ℝ) + 1) * minCoord t), _⟩ : NNReal) : NNReal) : ℝ) = (1 : ℝ)
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∑ i : Fin (k + 1), (t.1 i : ℝ) = 1 := by
      rw [← NNReal.coe_sum]
      have ht2 : ∑ i : Fin (k + 1), t.1 i = 1 := t.2
      rw [ht2]; rfl
    rw [hsum, Nat.cast_add, Nat.cast_one]
    exact div_self (ne_of_gt (radialDenom_pos ht))⟩

lemma radialProjVal_mem_bdry {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k) :
    radialProjVal t ht ∈ stdSimplexBdry k := by
  obtain ⟨i, hi⟩ := exists_coord_eq_minCoord t
  refine ⟨i, ?_⟩
  apply Subtype.ext
  change ((t.1 i : ℝ) - minCoord t) / (1 - ((k : ℝ) + 1) * minCoord t) = 0
  rw [hi, sub_self, zero_div]

lemma radialProjVal_of_mem_bdry {k : ℕ} (t : StdSimplex k) (ht : t ∈ stdSimplexBdry k) :
    radialProjVal t (stdSimplexBdry_subset_cellCollar k ht) = t := by
  have h0 : minCoord t = 0 := (minCoord_eq_zero_iff t).mpr ht
  apply Subtype.ext; funext i; apply Subtype.ext
  change ((t.1 i : ℝ) - minCoord t) / (1 - ((k : ℝ) + 1) * minCoord t) = (t.1 i : ℝ)
  rw [h0]; ring

lemma continuous_radialProjVal (k : ℕ) :
    Continuous (fun x : ↥(cellCollar k) => radialProjVal x.1 x.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  refine Continuous.subtype_mk ?_ _
  have hti : Continuous (fun x : ↥(cellCollar k) => (x.1.1 i : ℝ)) :=
    NNReal.continuous_coe.comp (((continuous_apply i).comp continuous_subtype_val).comp
      continuous_subtype_val)
  have hmin : Continuous (fun x : ↥(cellCollar k) => minCoord x.1) :=
    (continuous_minCoord k).comp continuous_subtype_val
  refine (hti.sub hmin).div (continuous_const.sub (continuous_const.mul hmin)) fun x => ?_
  exact ne_of_gt (radialDenom_pos x.2)

/-- Straight-line homotopy on `cellCollar k` from `radialProjVal` (at `s = 0`) to `id` (at `s = 1`). -/
noncomputable def radialHomotopyVal {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k)
    (s : unitInterval) : StdSimplex k :=
  ⟨fun i =>
    ⟨(1 - (s : ℝ)) * ((radialProjVal t ht).1 i : ℝ) + (s : ℝ) * (t.1 i : ℝ),
      add_nonneg
        (mul_nonneg (sub_nonneg.mpr s.2.2) (NNReal.coe_nonneg _))
        (mul_nonneg s.2.1 (NNReal.coe_nonneg _))⟩, by
    show ∑ i : Fin (k + 1), _ = 1
    apply Subtype.ext
    change ((∑ i : Fin (k + 1), (⟨(1 - (s : ℝ)) * ((radialProjVal t ht).1 i : ℝ) +
      (s : ℝ) * (t.1 i : ℝ), _⟩ : NNReal) : NNReal) : ℝ) = (1 : ℝ)
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : ∑ i : Fin (k + 1), ((radialProjVal t ht).1 i : ℝ) = 1 := by
      rw [← NNReal.coe_sum]
      have h : ∑ i : Fin (k + 1), (radialProjVal t ht).1 i = 1 := (radialProjVal t ht).2
      rw [h]; rfl
    have hsum2 : ∑ i : Fin (k + 1), (t.1 i : ℝ) = 1 := by
      rw [← NNReal.coe_sum]
      have h : ∑ i : Fin (k + 1), t.1 i = 1 := t.2
      rw [h]; rfl
    rw [hsum1, hsum2]; ring⟩

lemma radialHomotopyVal_mem_collar {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k)
    (s : unitInterval) : radialHomotopyVal t ht s ∈ cellCollar k := by
  obtain ⟨i, hi⟩ := exists_coord_eq_minCoord t
  have hle : minCoord (radialHomotopyVal t ht s) ≤ ((radialHomotopyVal t ht s).1 i : ℝ) :=
    minCoord_le_coord _ i
  have hpi : ((radialProjVal t ht).1 i : ℝ) = 0 := by
    change ((t.1 i : ℝ) - minCoord t) / (1 - ((k : ℝ) + 1) * minCoord t) = 0
    rw [hi, sub_self, zero_div]
  have hcoord : ((radialHomotopyVal t ht s).1 i : ℝ) = (s : ℝ) * minCoord t := by
    change (1 - (s : ℝ)) * ((radialProjVal t ht).1 i : ℝ) + (s : ℝ) * (t.1 i : ℝ) = _
    rw [hpi, hi]; ring
  have hsm : (s : ℝ) * minCoord t ≤ minCoord t := by
    nlinarith [s.2.2, minCoord_nonneg t]
  exact le_trans hle (by rw [hcoord]; exact le_trans hsm ht)

lemma radialHomotopyVal_zero {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k) :
    radialHomotopyVal t ht 0 = radialProjVal t ht := by
  apply Subtype.ext; funext i; apply Subtype.ext
  change (1 - (0 : ℝ)) * ((radialProjVal t ht).1 i : ℝ) + (0 : ℝ) * (t.1 i : ℝ) = _
  simp

lemma radialHomotopyVal_one {k : ℕ} (t : StdSimplex k) (ht : t ∈ cellCollar k) :
    radialHomotopyVal t ht 1 = t := by
  apply Subtype.ext; funext i; apply Subtype.ext
  change (1 - (1 : ℝ)) * ((radialProjVal t ht).1 i : ℝ) + (1 : ℝ) * (t.1 i : ℝ) = _
  simp

lemma radialHomotopyVal_of_mem_bdry {k : ℕ} (t : StdSimplex k) (ht : t ∈ stdSimplexBdry k)
    (s : unitInterval) :
    radialHomotopyVal t (stdSimplexBdry_subset_cellCollar k ht) s = t := by
  apply Subtype.ext; funext i; apply Subtype.ext
  change (1 - (s : ℝ)) * ((radialProjVal t (stdSimplexBdry_subset_cellCollar k ht)).1 i : ℝ) +
      (s : ℝ) * (t.1 i : ℝ) = (t.1 i : ℝ)
  rw [radialProjVal_of_mem_bdry t ht]
  ring

lemma continuous_radialHomotopyVal (k : ℕ) :
    Continuous (fun p : unitInterval × ↥(cellCollar k) => radialHomotopyVal p.2.1 p.2.2 p.1) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun p : unitInterval × ↥(cellCollar k) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : unitInterval × ↥(cellCollar k) =>
      ((radialProjVal p.2.1 p.2.2).1 i : ℝ)) :=
    NNReal.continuous_coe.comp (((continuous_apply i).comp continuous_subtype_val).comp
      ((continuous_radialProjVal k).comp continuous_snd))
  have ht : Continuous (fun p : unitInterval × ↥(cellCollar k) => (p.2.1.1 i : ℝ)) :=
    NNReal.continuous_coe.comp (((continuous_apply i).comp continuous_subtype_val).comp
      (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub hs).mul hr).add (hs.mul ht)

/-- `stdSimplexBdry k` is a strong deformation retract of `cellCollar k`. -/
theorem isDeformRetract_cellCollar (k : ℕ) :
    IsDeformRetract (stdSimplexBdry k) (cellCollar k) := by
  let r : C(↥(cellCollar k), ↥(stdSimplexBdry k)) :=
    ⟨fun x => ⟨radialProjVal x.1 x.2, radialProjVal_mem_bdry x.1 x.2⟩,
      (continuous_radialProjVal k).subtype_mk _⟩
  refine ⟨stdSimplexBdry_subset_cellCollar k, r, ?_, ⟨?_⟩⟩
  · intro x
    apply Subtype.ext
    exact radialProjVal_of_mem_bdry x.1 x.2
  · exact {
      toFun := fun p => ⟨radialHomotopyVal p.2.1 p.2.2 p.1,
        radialHomotopyVal_mem_collar p.2.1 p.2.2 p.1⟩
      continuous_toFun := (continuous_radialHomotopyVal k).subtype_mk _
      map_zero_left := fun x => Subtype.ext (radialHomotopyVal_zero x.1 x.2)
      map_one_left := fun x => Subtype.ext (radialHomotopyVal_one x.1 x.2)
    }

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

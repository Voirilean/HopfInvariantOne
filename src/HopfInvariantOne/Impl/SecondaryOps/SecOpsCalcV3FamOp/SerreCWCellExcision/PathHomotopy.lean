import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux

/-!
# Parameterized path concatenation and reparametrization homotopies

Provides continuous parameterized path concatenation, truncation, reversal, and
reparametrization homotopies in `PathSpace B b₀`, used both to lift the open-collar
deformation retraction to `PullbackPath b₀ f'` and to construct the radial
trivialization over `ClosedBall (p + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-- Auxiliary clamping of `2 * u` into `unitInterval`. -/
def leftHalfCoord (u : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (u : ℝ)), by
    constructor
    · exact le_min zero_le_one (mul_nonneg (by norm_num) u.2.1)
    · exact min_le_left _ _⟩

/-- Auxiliary clamping of `2 * u - 1` into `unitInterval`. -/
def rightHalfCoord (u : unitInterval) : unitInterval :=
  ⟨max 0 (2 * (u : ℝ) - 1), by
    constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (by linarith [u.2.2])⟩

lemma continuous_leftHalfCoord : Continuous leftHalfCoord := by
  unfold leftHalfCoord
  exact Continuous.subtype_mk
    (continuous_const.min (continuous_const.mul continuous_subtype_val)) _

lemma continuous_rightHalfCoord : Continuous rightHalfCoord := by
  unfold rightHalfCoord
  exact Continuous.subtype_mk
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

lemma leftHalfCoord_zero : leftHalfCoord 0 = 0 := by
  apply Subtype.ext; change min (1 : ℝ) (2 * 0) = 0; norm_num

lemma leftHalfCoord_half : leftHalfCoord ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
  apply Subtype.ext; change min (1 : ℝ) (2 * (1 / 2)) = 1; norm_num

lemma rightHalfCoord_half : rightHalfCoord ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  apply Subtype.ext; change max (0 : ℝ) (2 * (1 / 2) - 1) = 0; norm_num

lemma rightHalfCoord_one : rightHalfCoord 1 = 1 := by
  apply Subtype.ext; change max (0 : ℝ) (2 * 1 - 1) = 1; norm_num

/-- Concatenation of two paths `γ, α : C(unitInterval, B)` with `γ 1 = α 0`. -/
noncomputable def pathConcatFun {B : Type} [TopologicalSpace B]
    (γ α : C(unitInterval, B)) (h : γ 1 = α 0) : C(unitInterval, B) where
  toFun u := if (u : ℝ) ≤ 1 / 2 then γ (leftHalfCoord u) else α (rightHalfCoord u)
  continuous_toFun := by
    refine Continuous.if_le (γ.continuous.comp continuous_leftHalfCoord)
      (α.continuous.comp continuous_rightHalfCoord) continuous_subtype_val continuous_const ?_
    intro u hu
    have hu_eq : u = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hu
    subst hu_eq
    rw [leftHalfCoord_half, rightHalfCoord_half, h]

lemma pathConcatFun_zero {B : Type} [TopologicalSpace B]
    (γ α : C(unitInterval, B)) (h : γ 1 = α 0) :
    pathConcatFun γ α h 0 = γ 0 := by
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then γ (leftHalfCoord 0) else α (rightHalfCoord 0)) = γ 0
  have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_pos h0, leftHalfCoord_zero]

lemma pathConcatFun_one {B : Type} [TopologicalSpace B]
    (γ α : C(unitInterval, B)) (h : γ 1 = α 0) :
    pathConcatFun γ α h 1 = α 1 := by
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then γ (leftHalfCoord 1) else α (rightHalfCoord 1)) = α 1
  have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
  rw [if_neg h1, rightHalfCoord_one]

/-- Continuity of parameterized path concatenation `z ↦ pathConcatFun (γ z) (α z)`. -/
lemma continuous_pathConcatFun {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (γ α : Z → C(unitInterval, B)) (hγ : Continuous γ) (hα : Continuous α)
    (h : ∀ z, γ z 1 = α z 0) :
    Continuous (fun z => pathConcatFun (γ z) (α z) (h z)) := by
  have hcont : Continuous (fun p : Z × unitInterval => pathConcatFun (γ p.1) (α p.1) (h p.1) p.2) := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact continuous_eval.comp ((hγ.comp continuous_fst).prod_mk
        (continuous_leftHalfCoord.comp continuous_snd))
    · exact continuous_eval.comp ((hα.comp continuous_fst).prod_mk
        (continuous_rightHalfCoord.comp continuous_snd))
    · intro p hp
      have hp_eq : p.2 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hp
      rw [hp_eq, leftHalfCoord_half, rightHalfCoord_half, h p.1]
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

/-- Parameterized reparametrization coordinate `min 1 (u * (1 + t))`. -/
def reparamCoord (t u : unitInterval) : unitInterval :=
  ⟨min 1 ((u : ℝ) * (1 + (t : ℝ))), by
    constructor
    · exact le_min zero_le_one (mul_nonneg u.2.1 (by linarith [t.2.1]))
    · exact min_le_left _ _⟩

lemma continuous_reparamCoord : Continuous (fun p : unitInterval × unitInterval => reparamCoord p.1 p.2) := by
  unfold reparamCoord
  exact Continuous.subtype_mk
    (continuous_const.min ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_subtype_val.comp continuous_fst)))) _

/-- Reparametrization homotopy from `γ` (at `t = 0`) to `pathConcatFun γ (const (γ 1))` (at `t = 1`). -/
def pathReparam {B : Type} [TopologicalSpace B]
    (t : unitInterval) (γ : C(unitInterval, B)) : C(unitInterval, B) where
  toFun u := γ (reparamCoord t u)
  continuous_toFun := γ.continuous.comp (continuous_reparamCoord.comp (continuous_const.prod_mk continuous_id))

lemma pathReparam_zero_val {B : Type} [TopologicalSpace B]
    (t : unitInterval) (γ : C(unitInterval, B)) :
    pathReparam t γ 0 = γ 0 := by
  change γ (reparamCoord t 0) = γ 0
  congr 1; apply Subtype.ext
  change min (1 : ℝ) (0 * (1 + (t : ℝ))) = 0
  simp

lemma pathReparam_one_val {B : Type} [TopologicalSpace B]
    (t : unitInterval) (γ : C(unitInterval, B)) :
    pathReparam t γ 1 = γ 1 := by
  change γ (reparamCoord t 1) = γ 1
  congr 1; apply Subtype.ext
  change min (1 : ℝ) (1 * (1 + (t : ℝ))) = 1
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  rw [one_mul, min_eq_left (by linarith)]

lemma pathReparam_at_zero {B : Type} [TopologicalSpace B] (γ : C(unitInterval, B)) :
    pathReparam 0 γ = γ := by
  ext u
  change γ (reparamCoord 0 u) = γ u
  congr 1; apply Subtype.ext
  change min (1 : ℝ) ((u : ℝ) * (1 + 0)) = (u : ℝ)
  rw [add_zero, mul_one, min_eq_right u.2.2]

lemma pathReparam_at_one {B : Type} [TopologicalSpace B] (γ : C(unitInterval, B)) :
    pathReparam 1 γ = pathConcatFun γ (ContinuousMap.const unitInterval (γ 1)) rfl := by
  ext u
  change γ (reparamCoord 1 u) =
    if (u : ℝ) ≤ 1 / 2 then γ (leftHalfCoord u) else γ 1
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rw [if_pos hu]
    congr 1; apply Subtype.ext
    change min (1 : ℝ) ((u : ℝ) * (1 + 1)) = min 1 (2 * (u : ℝ))
    ring_nf
  · rw [if_neg hu]
    congr 1; apply Subtype.ext
    change min (1 : ℝ) ((u : ℝ) * (1 + 1)) = 1
    rw [min_eq_left (by linarith)]

lemma continuous_pathReparam {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (τ : Z → unitInterval) (γ : Z → C(unitInterval, B))
    (hτ : Continuous τ) (hγ : Continuous γ) :
    Continuous (fun z => pathReparam (τ z) (γ z)) := by
  have hcont : Continuous (fun p : Z × unitInterval => pathReparam (τ p.1) (γ p.1) p.2) :=
    continuous_eval.comp ((hγ.comp continuous_fst).prod_mk
      (continuous_reparamCoord.comp ((hτ.comp continuous_fst).prod_mk continuous_snd)))
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

/-- Path truncation `s ↦ α (t * s)`. -/
def pathTrunc {B : Type} [TopologicalSpace B]
    (t : unitInterval) (α : C(unitInterval, B)) : C(unitInterval, B) where
  toFun s := α (t * s)
  continuous_toFun :=
    α.continuous.comp (Continuous.subtype_mk
      (continuous_const.mul continuous_subtype_val) (fun s => (t * s).2))

lemma pathTrunc_zero_val {B : Type} [TopologicalSpace B]
    (t : unitInterval) (α : C(unitInterval, B)) :
    pathTrunc t α 0 = α 0 := by
  change α (t * 0) = α 0
  rw [mul_zero]

lemma pathTrunc_one_val {B : Type} [TopologicalSpace B]
    (t : unitInterval) (α : C(unitInterval, B)) :
    pathTrunc t α 1 = α t := by
  change α (t * 1) = α t
  rw [mul_one]

lemma pathTrunc_at_zero {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) :
    pathTrunc 0 α = ContinuousMap.const unitInterval (α 0) := by
  ext s
  change α (0 * s) = α 0
  rw [zero_mul]

lemma pathTrunc_at_one {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) :
    pathTrunc 1 α = α := by
  ext s
  change α (1 * s) = α s
  rw [one_mul]

lemma continuous_pathTrunc {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (τ : Z → unitInterval) (α : Z → C(unitInterval, B))
    (hτ : Continuous τ) (hα : Continuous α) :
    Continuous (fun z => pathTrunc (τ z) (α z)) := by
  have hmul : Continuous (fun p : Z × unitInterval => τ p.1 * p.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp (hτ.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))
      (fun p => (τ p.1 * p.2).2)
  have hcont : Continuous (fun p : Z × unitInterval => pathTrunc (τ p.1) (α p.1) p.2) :=
    continuous_eval.comp ((hα.comp continuous_fst).prod_mk hmul)
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

/-- Path reversal `s ↦ α (σ s)` using `unitInterval.symm`. -/
def pathRev {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) : C(unitInterval, B) where
  toFun s := α (unitInterval.symm s)
  continuous_toFun := α.continuous.comp unitInterval.continuous_symm

lemma pathRev_zero {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) :
    pathRev α 0 = α 1 := by
  change α (unitInterval.symm 0) = α 1
  simp

lemma pathRev_one {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) :
    pathRev α 1 = α 0 := by
  change α (unitInterval.symm 1) = α 0
  simp

lemma continuous_pathRev {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (α : Z → C(unitInterval, B)) (hα : Continuous α) :
    Continuous (fun z => pathRev (α z)) := by
  have hcont : Continuous (fun p : Z × unitInterval => pathRev (α p.1) p.2) :=
    continuous_eval.comp ((hα.comp continuous_fst).prod_mk
      (unitInterval.continuous_symm.comp continuous_snd))
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.EquivRel

/-!
# Homotopy Equivalence `↥(loopP2OpenThicken Y y₀ V) ≃ₕ ↥V`

Constructs an explicit radial homotopy equivalence between `↥(loopP2OpenThicken Y y₀ V)` and `↥V`
for any open `V ⊆ Suspension (LoopSpace Y y₀)`, yielding `Subsingleton` of `H³` for
`loopP2OpenLower Y y₀` and `loopP2OpenUpper Y y₀`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

noncomputable section

/-- Radial retraction parameter `(t, r) ↦ (1 - t) * min (2r) 1 + t * r`. -/
def p2CollarRadius (t r : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * min (2 * (r : ℝ)) 1 + (t : ℝ) * (r : ℝ), by
    have ht0 := t.2.1; have ht1 := t.2.2; have hr0 := r.2.1; have hr1 := r.2.2
    have hm0 : 0 ≤ min (2 * (r : ℝ)) 1 := le_min (by linarith) zero_le_one
    have hm1 : min (2 * (r : ℝ)) 1 ≤ 1 := min_le_right _ _
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hm0) (mul_nonneg ht0 hr0)
    · nlinarith⟩

lemma continuous_p2CollarRadius :
    Continuous (fun p : unitInterval × unitInterval => p2CollarRadius p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).mul ((continuous_const.mul hr).min continuous_const)).add
    (ht.mul hr)

lemma p2CollarRadius_zero_r (t : unitInterval) : p2CollarRadius t 0 = 0 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * min (2 * (0 : ℝ)) 1 + (t : ℝ) * 0 = 0
  rw [min_eq_left (by norm_num : 2 * (0 : ℝ) ≤ 1)]; ring

lemma p2CollarRadius_one_r (t : unitInterval) : p2CollarRadius t 1 = 1 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * min (2 * (1 : ℝ)) 1 + (t : ℝ) * 1 = 1
  have h : min (2 * (1 : ℝ)) 1 = 1 := min_eq_right (by norm_num : (1 : ℝ) ≤ 2 * 1)
  rw [h]; ring

lemma p2CollarRadius_one_t (r : unitInterval) : p2CollarRadius 1 r = r := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * min (2 * (r : ℝ)) 1 + (1 : ℝ) * (r : ℝ) = (r : ℝ)
  ring

lemma p2CollarRadius_zero_t_of_gt_half {r : unitInterval} (hr : (1 / 2 : ℝ) < (r : ℝ)) :
    p2CollarRadius 0 r = 1 := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * min (2 * (r : ℝ)) 1 + (0 : ℝ) * (r : ℝ) = 1
  rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (r : ℝ))]; ring

lemma p2CollarRadius_gt_half {t r : unitInterval} (hr : (1 / 2 : ℝ) < (r : ℝ)) :
    (1 / 2 : ℝ) < (p2CollarRadius t r : ℝ) := by
  change (1 / 2 : ℝ) < (1 - (t : ℝ)) * min (2 * (r : ℝ)) 1 + (t : ℝ) * (r : ℝ)
  rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (r : ℝ))]
  have ht0 := t.2.1; have ht1 := t.2.2
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith

/-- Curried global radial homotopy on `LoopP2 Y y₀`. -/
def p2CollarHomotopyCurried (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(LoopP2 Y y₀, C(unitInterval, LoopP2 Y y₀)) where
  toFun := Quot.lift
    (Sum.elim
      (fun p => ⟨fun t => loopP2Inl Y y₀ (p.1, p2CollarRadius t p.2),
        (loopP2Inl Y y₀).continuous.comp
          (continuous_const.prod_mk
            (continuous_p2CollarRadius.comp (continuous_id.prod_mk continuous_const)))⟩)
      (fun z => ContinuousMap.const unitInterval (loopP2Inr Y y₀ z)))
    (by
      intro a b hrel
      cases hrel with
      | apex j₁ j₂ =>
          ext t
          change loopP2Inl Y y₀ (j₁, p2CollarRadius t 0) = loopP2Inl Y y₀ (j₂, p2CollarRadius t 0)
          rw [p2CollarRadius_zero_r]
          exact Quot.sound (LoopP2Rel.apex j₁ j₂)
      | attach j =>
          ext t
          change loopP2Inl Y y₀ (j, p2CollarRadius t 1) = loopP2Inr Y y₀ (loopHopfSwap Y y₀ j)
          rw [p2CollarRadius_one_r]
          exact Quot.sound (LoopP2Rel.attach j))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_sum_dom]
    constructor
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (loopP2Inl Y y₀).continuous.comp
        ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_p2CollarRadius.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst))))
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        ((loopP2Inr Y y₀).continuous.comp continuous_fst)

/-- Uncurried global radial homotopy `I × LoopP2 Y y₀ → LoopP2 Y y₀`. -/
def p2CollarHomotopyFun (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (q : unitInterval × LoopP2 Y y₀) : LoopP2 Y y₀ :=
  p2CollarHomotopyCurried Y y₀ q.2 q.1

lemma continuous_p2CollarHomotopyFun (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Continuous (p2CollarHomotopyFun Y y₀) :=
  ContinuousEval.continuous_eval.comp
    (((p2CollarHomotopyCurried Y y₀).continuous.comp continuous_snd).prod_mk continuous_fst)

lemma p2CollarHomotopyFun_inl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (t : unitInterval) (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) (r : unitInterval) :
    p2CollarHomotopyFun Y y₀ (t, loopP2Inl Y y₀ (j, r)) =
      loopP2Inl Y y₀ (j, p2CollarRadius t r) := by
  simp [p2CollarHomotopyFun, p2CollarHomotopyCurried, loopP2Inl]

lemma p2CollarHomotopyFun_inr (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (t : unitInterval) (z : Suspension (LoopSpace Y y₀)) :
    p2CollarHomotopyFun Y y₀ (t, loopP2Inr Y y₀ z) = loopP2Inr Y y₀ z := by
  simp [p2CollarHomotopyFun, p2CollarHomotopyCurried, loopP2Inr]

lemma p2CollarHomotopyFun_one (Y : Type) [TopologicalSpace Y] (y₀ : Y) (x : LoopP2 Y y₀) :
    p2CollarHomotopyFun Y y₀ (1, x) = x := by
  refine Quot.inductionOn x ?_
  intro u
  cases u with
  | inl p =>
      rcases p with ⟨j, r⟩
      change p2CollarHomotopyFun Y y₀ (1, loopP2Inl Y y₀ (j, r)) = loopP2Inl Y y₀ (j, r)
      rw [p2CollarHomotopyFun_inl, p2CollarRadius_one_t]
  | inr z =>
      exact p2CollarHomotopyFun_inr Y y₀ 1 z

/-- Inclusion `↥V → ↥(loopP2OpenThicken Y y₀ V)`. -/
def loopP2ThickenIncl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀))) :
    C(↥V, ↥(loopP2OpenThicken Y y₀ V)) where
  toFun z := ⟨loopP2Inr Y y₀ z.1, Or.inr ⟨z.1, rfl, z.2⟩⟩
  continuous_toFun := ((loopP2Inr Y y₀).continuous.comp continuous_subtype_val).subtype_mk _

private lemma exists_retract_target (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀))) (x : ↥(loopP2OpenThicken Y y₀ V)) :
    ∃ z ∈ V, p2CollarHomotopyFun Y y₀ (0, x.1) = loopP2Inr Y y₀ z := by
  rcases x.2 with ⟨j, r, hx, hr, hj⟩ | ⟨z, hx, hz⟩
  · refine ⟨loopHopfSwap Y y₀ j, hj, ?_⟩
    rw [hx, p2CollarHomotopyFun_inl, p2CollarRadius_zero_t_of_gt_half hr]
    exact Quot.sound (LoopP2Rel.attach j)
  · exact ⟨z, hz, by rw [hx, p2CollarHomotopyFun_inr]⟩

/-- Pointwise retraction `↥(loopP2OpenThicken Y y₀ V) → ↥V`. -/
def loopP2ThickenRetractFun (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀)))
    (x : ↥(loopP2OpenThicken Y y₀ V)) : ↥V :=
  ⟨Classical.choose (exists_retract_target Y y₀ V x),
   (Classical.choose_spec (exists_retract_target Y y₀ V x)).1⟩

lemma loopP2Inr_loopP2ThickenRetractFun (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀))) (x : ↥(loopP2OpenThicken Y y₀ V)) :
    loopP2Inr Y y₀ (loopP2ThickenRetractFun Y y₀ V x).1 = p2CollarHomotopyFun Y y₀ (0, x.1) :=
  (Classical.choose_spec (exists_retract_target Y y₀ V x)).2.symm

lemma loopP2ThickenRetractFun_inl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀)))
    (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) (r : unitInterval)
    (hr : (1 / 2 : ℝ) < (r : ℝ)) (hj : loopHopfSwap Y y₀ j ∈ V) :
    (loopP2ThickenRetractFun Y y₀ V ⟨loopP2Inl Y y₀ (j, r), Or.inl ⟨j, r, rfl, hr, hj⟩⟩).1 =
      loopHopfSwap Y y₀ j := by
  apply loopP2Inr_inj Y y₀
  rw [loopP2Inr_loopP2ThickenRetractFun, p2CollarHomotopyFun_inl,
    p2CollarRadius_zero_t_of_gt_half hr]
  exact Quot.sound (LoopP2Rel.attach j)

lemma loopP2ThickenRetractFun_inr (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀))) (z : Suspension (LoopSpace Y y₀)) (hz : z ∈ V) :
    (loopP2ThickenRetractFun Y y₀ V ⟨loopP2Inr Y y₀ z, Or.inr ⟨z, rfl, hz⟩⟩).1 = z := by
  apply loopP2Inr_inj Y y₀
  rw [loopP2Inr_loopP2ThickenRetractFun, p2CollarHomotopyFun_inr]

/-- Continuous retraction `↥(loopP2OpenThicken Y y₀ V) → ↥V` for open `V`. -/
def loopP2ThickenRetract (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {V : Set (Suspension (LoopSpace Y y₀))} (hV : IsOpen V) :
    C(↥(loopP2OpenThicken Y y₀ V), ↥V) where
  toFun := loopP2ThickenRetractFun Y y₀ V
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_induced_iff] at hW
    rcases hW with ⟨W', hW'open, rfl⟩
    have hpre : loopP2ThickenRetractFun Y y₀ V ⁻¹' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' loopP2OpenThicken Y y₀ (V ∩ W') := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage]
      rcases hx with ⟨j, r, rfl, hr, hj⟩ | ⟨z, rfl, hz⟩
      · rw [loopP2ThickenRetractFun_inl Y y₀ V j r hr hj]
        constructor
        · intro hW'; exact Or.inl ⟨j, r, rfl, hr, ⟨hj, hW'⟩⟩
        · intro hmem
          have hmem' : (j, r) ∈ Sum.inl ⁻¹' (Quot.mk (LoopP2Rel Y y₀) ⁻¹'
              loopP2OpenThicken Y y₀ (V ∩ W')) := hmem
          rw [preimage_loopP2OpenThicken_inl] at hmem'
          exact hmem'.2.2
      · rw [loopP2ThickenRetractFun_inr Y y₀ V z hz]
        constructor
        · intro hW'; exact Or.inr ⟨z, rfl, ⟨hz, hW'⟩⟩
        · intro hmem
          have hmem' : z ∈ Sum.inr ⁻¹' (Quot.mk (LoopP2Rel Y y₀) ⁻¹'
              loopP2OpenThicken Y y₀ (V ∩ W')) := hmem
          rw [preimage_loopP2OpenThicken_inr] at hmem'
          exact hmem'.2
    rw [hpre]
    exact (isOpen_loopP2OpenThicken Y y₀ (hV.inter hW'open)).preimage continuous_subtype_val

lemma loopP2ThickenRetract_comp_incl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {V : Set (Suspension (LoopSpace Y y₀))} (hV : IsOpen V) :
    (loopP2ThickenRetract Y y₀ hV).comp (loopP2ThickenIncl Y y₀ V) = ContinuousMap.id ↥V := by
  ext ⟨z, hz⟩
  exact loopP2ThickenRetractFun_inr Y y₀ V z hz

/-- Homotopy `loopP2ThickenIncl ∘ loopP2ThickenRetract ≃ id` on `↥(loopP2OpenThicken Y y₀ V)`. -/
def loopP2Thicken_homotopy (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {V : Set (Suspension (LoopSpace Y y₀))} (hV : IsOpen V) :
    ContinuousMap.Homotopy
      ((loopP2ThickenIncl Y y₀ V).comp (loopP2ThickenRetract Y y₀ hV))
      (ContinuousMap.id ↥(loopP2OpenThicken Y y₀ V)) where
  toFun q := ⟨p2CollarHomotopyFun Y y₀ (q.1, q.2.1), by
    rcases q with ⟨t, ⟨x, hx⟩⟩
    rcases hx with ⟨j, r, rfl, hr, hj⟩ | ⟨z, rfl, hz⟩
    · exact Or.inl ⟨j, p2CollarRadius t r, p2CollarHomotopyFun_inl Y y₀ t j r,
        p2CollarRadius_gt_half hr, hj⟩
    · exact Or.inr ⟨z, p2CollarHomotopyFun_inr Y y₀ t z, hz⟩⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      ((continuous_p2CollarHomotopyFun Y y₀).comp
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _
  map_zero_left x := by
    apply Subtype.ext
    exact (loopP2Inr_loopP2ThickenRetractFun Y y₀ V x).symm
  map_one_left x := by
    apply Subtype.ext
    exact p2CollarHomotopyFun_one Y y₀ x.1

/-- `loopP2ThickenIncl` induces a cohomology isomorphism for every open `V`. -/
theorem bijective_cohomologyMap_loopP2ThickenIncl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {V : Set (Suspension (LoopSpace Y y₀))} (hV : IsOpen V) (k : ℕ) :
    Function.Bijective (cohomologyMap (loopP2ThickenIncl Y y₀ V) k) := by
  have hHI := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  have h1 : Function.LeftInverse (cohomologyMap (loopP2ThickenRetract Y y₀ hV) k)
      (cohomologyMap (loopP2ThickenIncl Y y₀ V) k) := by
    intro x
    have hc := cohomologyMap_comp (loopP2ThickenIncl Y y₀ V) (loopP2ThickenRetract Y y₀ hV) k
    have hcomp := congrArg (fun L => L x) hc.symm
    dsimp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, hHI.homotopy_invariance (loopP2Thicken_homotopy Y y₀ hV) k, cohomologyMap_id]; rfl
  have h2 : Function.RightInverse (cohomologyMap (loopP2ThickenRetract Y y₀ hV) k)
      (cohomologyMap (loopP2ThickenIncl Y y₀ V) k) := by
    intro x
    have hc := cohomologyMap_comp (loopP2ThickenRetract Y y₀ hV) (loopP2ThickenIncl Y y₀ V) k
    have hcomp := congrArg (fun L => L x) hc.symm
    dsimp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, loopP2ThickenRetract_comp_incl Y y₀ hV, cohomologyMap_id]; rfl
  exact ⟨h1.injective, h2.surjective⟩

/-- `loopP2ThickenRetract` induces a cohomology isomorphism for every open `V`. -/
theorem bijective_cohomologyMap_loopP2ThickenRetract (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {V : Set (Suspension (LoopSpace Y y₀))} (hV : IsOpen V) (k : ℕ) :
    Function.Bijective (cohomologyMap (loopP2ThickenRetract Y y₀ hV) k) := by
  have hHI := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  have h1 : Function.LeftInverse (cohomologyMap (loopP2ThickenIncl Y y₀ V) k)
      (cohomologyMap (loopP2ThickenRetract Y y₀ hV) k) := by
    intro x
    have hc := cohomologyMap_comp (loopP2ThickenRetract Y y₀ hV) (loopP2ThickenIncl Y y₀ V) k
    have hcomp := congrArg (fun L => L x) hc.symm
    dsimp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, loopP2ThickenRetract_comp_incl Y y₀ hV, cohomologyMap_id]; rfl
  have h2 : Function.RightInverse (cohomologyMap (loopP2ThickenIncl Y y₀ V) k)
      (cohomologyMap (loopP2ThickenRetract Y y₀ hV) k) := by
    intro x
    have hc := cohomologyMap_comp (loopP2ThickenIncl Y y₀ V) (loopP2ThickenRetract Y y₀ hV) k
    have hcomp := congrArg (fun L => L x) hc.symm
    dsimp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, hHI.homotopy_invariance (loopP2Thicken_homotopy Y y₀ hV) k, cohomologyMap_id]; rfl
  exact ⟨h1.injective, h2.surjective⟩

/-- Constant loop at `y₀` in `LoopSpace Y y₀`. -/
def constLoop (Y : Type) [TopologicalSpace Y] (y₀ : Y) : LoopSpace Y y₀ :=
  ⟨ContinuousMap.const unitInterval y₀, rfl, rfl⟩

theorem subsingleton_coho_loopP2OpenLower (Y : Type) [TopologicalSpace Y] (y₀ : Y) (k : ℕ) :
    Subsingleton (SingCohomology (↥(loopP2OpenLower Y y₀)) (k + 1)) := by
  have hbij := bijective_cohomologyMap_loopP2ThickenIncl Y y₀
    (V := loopP2SuspOpenLower (LoopSpace Y y₀))
    (by rw [loopP2SuspOpenLower_eq]; exact isOpen_suspOpenLower _) (k + 1)
  haveI : Subsingleton (SingCohomology (↥(loopP2SuspOpenLower (LoopSpace Y y₀))) (k + 1)) := by
    rw [loopP2SuspOpenLower_eq]
    exact subsingleton_coho_suspOpenLower (constLoop Y y₀) k
  exact hbij.1.subsingleton

theorem subsingleton_coho_loopP2OpenUpper (Y : Type) [TopologicalSpace Y] (y₀ : Y) (k : ℕ) :
    Subsingleton (SingCohomology (↥(loopP2OpenUpper Y y₀)) (k + 1)) := by
  have hbij := bijective_cohomologyMap_loopP2ThickenIncl Y y₀
    (V := loopP2SuspOpenUpper (LoopSpace Y y₀))
    (by rw [loopP2SuspOpenUpper_eq]; exact isOpen_suspOpenUpper _) (k + 1)
  haveI : Subsingleton (SingCohomology (↥(loopP2SuspOpenUpper (LoopSpace Y y₀))) (k + 1)) := by
    rw [loopP2SuspOpenUpper_eq]
    exact subsingleton_coho_suspOpenUpper (constLoop Y y₀) k
  exact hbij.1.subsingleton

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel.Topology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.SuspSphereHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.RadialRetract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho

/-!
# Degree-2 Self-Map of `S³` and Non-Nullhomotopy via `Sq¹` on `Σ²ℝP²`

Constructs `deg2Sphere3 : C(Sphere 3, Sphere 3)` as the double suspension of the squaring map
`deg2S1 : S¹ → S¹`, proves:
1. `deg2Sphere3_northPole : deg2Sphere3 (northPole 3) = northPole 3`.
2. `cohomologyMap_deg2Sphere3_eq_zero : cohomologyMap deg2Sphere3 3 = 0` (using `hσ.natural`).
3. `deg2Sphere3_no_extension`: if `S.sq 1 3 u₃ = 0` in `H⁴(B; ℤ₂)` and `g₀^*(u₃) ≠ 0` in `H³(S³; ℤ₂)`,
   then `g₀.comp deg2Sphere3` is not nullhomotopic (any extension over `MappingCone deg2Sphere3`
   pulls back to `Σ²ℝP²` where `Sq¹ ≠ 0` on `H³`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Deg2Sphere

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho (northPole sphere_sum_sq_eq_one)
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel.MappingConePair
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho

noncomputable section

/-! ### Homeomorphism `ℝP¹ ≃ₜ S¹` and `deg2S1 : S¹ → S¹` -/

private def deg2S1Raw (x : EucSphere 1) : Sphere 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i = 0 then (x.1 0) ^ 2 - (x.1 1) ^ 2 else 2 * x.1 0 * x.1 1), by
    rw [mem_sphere_iff_sum_sq, Fin.sum_univ_two]
    have hx := (mem_sphere_iff_sum_sq x.1).mp x.2
    rw [Fin.sum_univ_two] at hx
    simp only [euclid_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    nlinarith⟩

private lemma continuous_deg2S1Raw : Continuous deg2S1Raw := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2).sub
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).pow 2)
  · simp only [hi, ↓reduceIte]
    exact (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).mul
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)

private def eRP1Fun : RPFin 1 → Sphere 1 :=
  Quotient.lift deg2S1Raw (by
    intro x y hxy
    apply Subtype.ext; ext i
    rcases hxy with h | h
    · have h0 : y.1 0 = x.1 0 := congrFun (congrArg (fun v => (v : Fin 2 → ℝ)) h) 0
      have h1 : y.1 1 = x.1 1 := congrFun (congrArg (fun v => (v : Fin 2 → ℝ)) h) 1
      fin_cases i <;> simp [deg2S1Raw, h0, h1]
    · have h0 : y.1 0 = -x.1 0 := congrFun (congrArg (fun v => (v : Fin 2 → ℝ)) h) 0
      have h1 : y.1 1 = -x.1 1 := congrFun (congrArg (fun v => (v : Fin 2 → ℝ)) h) 1
      fin_cases i <;> simp [deg2S1Raw, h0, h1])

private lemma eRP1Fun_bijective : Function.Bijective eRP1Fun := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    rw [quot_mk_eq_iff]
    have h0 : (x.1 0) ^ 2 - (x.1 1) ^ 2 = (y.1 0) ^ 2 - (y.1 1) ^ 2 := by
      simpa [eRP1Fun, deg2S1Raw] using congrFun (congrArg (fun z : Sphere 1 => (z.1 : Fin 2 → ℝ)) hab) 0
    have h1 : 2 * x.1 0 * x.1 1 = 2 * y.1 0 * y.1 1 := by
      simpa [eRP1Fun, deg2S1Raw] using congrFun (congrArg (fun z : Sphere 1 => (z.1 : Fin 2 → ℝ)) hab) 1
    have hx := (mem_sphere_iff_sum_sq x.1).mp x.2
    have hy := (mem_sphere_iff_sum_sq y.1).mp y.2
    rw [Fin.sum_univ_two] at hx hy
    have hx0sq : (y.1 0) ^ 2 = (x.1 0) ^ 2 := by linarith
    have hx1sq : (y.1 1) ^ 2 = (x.1 1) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0sq with hy0 | hy0 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1sq with hy1 | hy1
    · left; ext i; fin_cases i <;> assumption
    · by_cases hxz : x.1 0 = 0
      · right; ext i; fin_cases i <;> simp [hy0, hy1, hxz]
      · have hmul : x.1 0 * x.1 1 = 0 := by rw [hy0, hy1] at h1; linarith
        have hx1z : x.1 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hxz
        left; ext i; fin_cases i <;> simp [hy0, hy1, hx1z]
    · by_cases hxz : x.1 0 = 0
      · left; ext i; fin_cases i <;> simp [hy0, hy1, hxz]
      · have hmul : x.1 0 * x.1 1 = 0 := by rw [hy0, hy1] at h1; linarith
        have hx1z : x.1 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hxz
        right; ext i; fin_cases i <;> simp [hy0, hy1, hx1z]
    · right; ext i; fin_cases i <;> simp [hy0, hy1]
  · intro z
    have hz := (mem_sphere_iff_sum_sq z.1).mp z.2
    rw [Fin.sum_univ_two] at hz
    have ha_le : (z.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.1 1)]
    have ha1 : -1 ≤ z.1 0 := by nlinarith
    have ha2 : z.1 0 ≤ 1 := by nlinarith
    let sgn : ℝ := if 0 ≤ z.1 1 then 1 else -1
    have hsgn2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    let x : EucSphere 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i => if i = 0 then Real.sqrt ((1 + z.1 0) / 2) else sgn * Real.sqrt ((1 - z.1 0) / 2)), by
        rw [mem_sphere_iff_sum_sq, Fin.sum_univ_two]
        simp only [euclid_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
          mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith : 0 ≤ (1 + z.1 0) / 2),
          Real.sq_sqrt (by linarith : 0 ≤ (1 - z.1 0) / 2)]
        ring⟩
    refine ⟨Quotient.mk (rpFinSetoid 1) x, ?_⟩
    apply Subtype.ext; ext i
    fin_cases i
    · change (Real.sqrt ((1 + z.1 0) / 2)) ^ 2 - (sgn * Real.sqrt ((1 - z.1 0) / 2)) ^ 2 = z.1 0
      rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    · change 2 * Real.sqrt ((1 + z.1 0) / 2) * (sgn * Real.sqrt ((1 - z.1 0) / 2)) = z.1 1
      have hprod : Real.sqrt ((1 + z.1 0) / 2) * Real.sqrt ((1 - z.1 0) / 2) = |z.1 1| / 2 := by
        rw [← Real.sqrt_mul (by linarith),
          show (1 + z.1 0) / 2 * ((1 - z.1 0) / 2) = (z.1 1 / 2) ^ 2 by nlinarith,
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * Real.sqrt ((1 + z.1 0) / 2) * (sgn * Real.sqrt ((1 - z.1 0) / 2))
          = 2 * sgn * (Real.sqrt ((1 + z.1 0) / 2) * Real.sqrt ((1 - z.1 0) / 2)) := by ring
        _ = sgn * |z.1 1| := by rw [hprod]; ring
        _ = z.1 1 := by
          dsimp only [sgn]; split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [abs_of_neg (not_le.mp h)]; ring

/-- Homeomorphism `ℝP¹ ≃ₜ S¹`. -/
def eRP1 : RPFin 1 ≃ₜ Sphere 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eRP1Fun eRP1Fun_bijective)
    (Continuous.quotient_lift continuous_deg2S1Raw _)

/-- Degree-2 squaring map `S¹ → S¹`. -/
def deg2S1 : C(Sphere 1, Sphere 1) :=
  (eRP1 : C(RPFin 1, Sphere 1)).comp (rpQuot 1)

/-- Suspension of a map `Sphere m → Sphere m` conjugated via `suspSphereHomeo m`. -/
def suspSphereMap {m : ℕ} (f : C(Sphere m, Sphere m)) : C(Sphere (m + 1), Sphere (m + 1)) :=
  (suspSphereHomeo m : C(Suspension (Sphere m), Sphere (m + 1))).comp
    ((suspMap f).comp (suspSphereHomeo m).symm)

/-- Degree-2 self-map `S² → S²`. -/
def deg2S2 : C(Sphere 2, Sphere 2) := suspSphereMap deg2S1

/-- Degree-2 self-map `S³ → S³`. -/
def deg2Sphere3 : C(Sphere 3, Sphere 3) := suspSphereMap deg2S2

private lemma suspSphereHomeo_north {m : ℕ} (x : Sphere m) :
    suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (x, 1)) = northPole (m + 1) := by
  apply Subtype.ext; ext k
  change (if hk : k.val < m + 1 then
      Real.sqrt (1 - (2 * ((1 : unitInterval) : ℝ) - 1) ^ 2) * x.1 ⟨k.val, hk⟩
    else 2 * ((1 : unitInterval) : ℝ) - 1) = (northPole (m + 1)).1 k
  by_cases hk : k.val < m + 1
  · have hne : k ≠ Fin.last (m + 1) := fun h => by rw [h, Fin.val_last] at hk; exact lt_irrefl _ hk
    simp [hk, northPole, hne]; left; norm_num
  · have heq : k = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
    simp [hk, northPole, heq]; norm_num

lemma deg2Sphere3_northPole : deg2Sphere3 (northPole 3) = northPole 3 := by
  let x₀ : Sphere 2 := northPole 2
  have h1 : (suspSphereHomeo 2).symm (northPole 3) = Quot.mk (SuspRel (X := Sphere 2)) (x₀, 1) := by
    apply (suspSphereHomeo 2).injective
    rw [Homeomorph.apply_symm_apply, suspSphereHomeo_north x₀]
  change suspSphereHomeo 2 (suspMap deg2S2 ((suspSphereHomeo 2).symm (northPole 3))) = northPole 3
  rw [h1]
  exact suspSphereHomeo_north (deg2S2 x₀)

/-! ### `deg2Sphere3^* = 0` on `H³(S³; ℤ₂)` -/

lemma cohomologyMap_rpQuot1_eq_zero : cohomologyMap (rpQuot 1) 1 = 0 := by
  have hsurj : Function.Surjective (cohomologyMap (subtypeIncl (rpEquator 1)) 1) :=
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj.restrict_surjective 1
  haveI : CompactSpace (RPFin 1) := instCompactSpaceRPFin 1
  haveI : T2Space (RPFin 2) := t2Space_rpFin 2
  let iEqFun : RPFin 1 → { x : RPFin 2 // x ∈ rpEquator 1 } := fun y => ⟨rpEquatorFun 1 y, ⟨y, rfl⟩⟩
  have hiEq_bij : Function.Bijective iEqFun := by
    constructor
    · intro a b hab
      exact rpEquatorFun_injective 1 (congrArg Subtype.val hab)
    · rintro ⟨x, ⟨y, rfl⟩⟩
      exact ⟨y, rfl⟩
  let eEq : RPFin 1 ≃ₜ { x : RPFin 2 // x ∈ rpEquator 1 } :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective iEqFun hiEq_bij)
      ((continuous_rpEquatorFun 1).subtype_mk (fun y => ⟨y, rfl⟩))
  have hfac : (subtypeIncl (rpEquator 1)).comp (eEq : C(RPFin 1, _)) = rpEquatorEmbedding 1 :=
    ContinuousMap.ext fun _ => rfl
  have hsurj_emb : Function.Surjective (cohomologyMap (rpEquatorEmbedding 1) 1) := by
    rw [← hfac, cohomologyMap_comp]
    exact (cohomEquivOfHomeo eEq 1).symm.surjective.comp hsurj
  have hcomp_eq : (rpEquatorEmbedding 1).comp (rpQuot 1) =
      (homeoMappingConeRP 1 : C(MappingCone (rpQuot 1), RPFin 2)).comp
        ((mappingConeInr (rpQuot 1)).comp (rpQuot 1)) := by
    apply ContinuousMap.ext; intro s
    change rpEquatorFun 1 (rpQuot 1 s) = forwardMap 1 (mappingConeInr (rpQuot 1) (rpQuot 1 s))
    rw [forwardMap_inr]
  obtain ⟨H⟩ := mappingConeInr_comp_attaching_nullhomotopic (rpQuot 1)
  have hH_rp : ContinuousMap.Homotopic ((rpEquatorEmbedding 1).comp (rpQuot 1))
      (ContinuousMap.const (EucSphere 1)
        (homeoMappingConeRP 1 (Quot.mk (MappingConeRel (rpQuot 1)) (Sum.inl ⟨0, by simp⟩)))) := by
    rw [hcomp_eq]
    exact ⟨{
      toFun := fun ts => homeoMappingConeRP 1 (H ts)
      continuous_toFun := (homeoMappingConeRP 1).continuous.comp H.continuous
      map_zero_left := fun s => congrArg (homeoMappingConeRP 1) (H.map_zero_left s)
      map_one_left := fun s => congrArg (homeoMappingConeRP 1) (H.map_one_left s) }⟩
  apply LinearMap.ext; intro z
  obtain ⟨w, rfl⟩ := hsurj_emb z
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  obtain ⟨Hr⟩ := hH_rp
  rw [homotopy_invariance Hr 1]
  exact cohomologyMap_const_eq_zero_of_pos _ (by decide) w

private lemma cohomologyMap_suspMap_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {n : ℕ} (hn : 1 ≤ n) (hf : cohomologyMap f n = 0) :
    cohomologyMap (suspMap f) (n + 1) = 0 := by
  apply LinearMap.ext; intro y
  have hy : y = σ.susp n hn ((σ.susp n hn).symm y) := ((σ.susp n hn).apply_symm_apply y).symm
  rw [hy, ← hσ.natural f n hn, hf, LinearMap.zero_apply, map_zero]; rfl

private lemma cohomologyMap_suspSphereMap_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    {m : ℕ} (hm : 1 ≤ m) (f : C(Sphere m, Sphere m)) (hf : cohomologyMap f m = 0) :
    cohomologyMap (suspSphereMap f) (m + 1) = 0 := by
  dsimp only [suspSphereMap]
  rw [cohomologyMap_comp, cohomologyMap_comp,
    cohomologyMap_suspMap_eq_zero S σ hσ f hm hf]
  simp

lemma cohomologyMap_deg2Sphere3_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ) :
    cohomologyMap deg2Sphere3 3 = 0 := by
  have h1 : cohomologyMap deg2S1 1 = 0 := by
    dsimp only [deg2S1]
    rw [cohomologyMap_comp, cohomologyMap_rpQuot1_eq_zero, LinearMap.zero_comp]
  have h2 : cohomologyMap deg2S2 2 = 0 :=
    cohomologyMap_suspSphereMap_eq_zero S σ hσ (by decide) deg2S1 h1
  exact cohomologyMap_suspSphereMap_eq_zero S σ hσ (by decide) deg2S2 h2

/-! ### Mapping cone suspension map `Σ(MappingCone f) → MappingCone (suspSphereMap f)` -/

/-- Functorial map `MappingCone f → MappingCone (e ∘ f)` induced by a map `e : Y → Z`. -/
def mapMappingCone {p : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Sphere p, Y)) (e : C(Y, Z)) : C(MappingCone f, MappingCone (e.comp f)) where
  toFun := Quot.lift
    (Sum.elim
      (fun d => Quot.mk (MappingConeRel (e.comp f)) (Sum.inl d))
      (fun y => Quot.mk (MappingConeRel (e.comp f)) (Sum.inr (e y))))
    (by
      intro a b hab
      cases hab with
      | glue s => exact Quot.sound (MappingConeRel.glue s))
  continuous_toFun :=
    continuous_quot_lift _ (Continuous.sum_elim
      (continuous_quot_mk.comp continuous_inl)
      (continuous_quot_mk.comp (continuous_inr.comp e.continuous)))

private noncomputable def suspBall (m : ℕ) (dt : ClosedBall (m + 1) × unitInterval) :
    ClosedBall (m + 2) :=
  ⟨(EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun k =>
      if hk : k.val < m + 1 then
        Real.sqrt (1 - (2 * (dt.2 : ℝ) - 1) ^ 2) * dt.1.1 ⟨k.val, hk⟩
      else 2 * (dt.2 : ℝ) - 1), by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hd : ∑ i : Fin (m + 1), (dt.1.1 i) ^ 2 ≤ 1 := by
      have h1 : ‖dt.1.1‖ ≤ 1 := by
        have h := dt.1.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have h2 : ‖dt.1.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg dt.1.1]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hrad : 0 ≤ 1 - (2 * (dt.2 : ℝ) - 1) ^ 2 := by
      have h0 := dt.2.2.1; have h1 := dt.2.2.2; nlinarith
    have hsum : ∑ k : Fin (m + 2), ‖(if hk : k.val < m + 1 then
        Real.sqrt (1 - (2 * (dt.2 : ℝ) - 1) ^ 2) * dt.1.1 ⟨k.val, hk⟩
        else 2 * (dt.2 : ℝ) - 1)‖ ^ 2 ≤ 1 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin (m + 1), ‖(if hk : (i.castSucc : Fin (m + 2)).val < m + 1 then
          Real.sqrt (1 - (2 * (dt.2 : ℝ) - 1) ^ 2) * dt.1.1 ⟨(i.castSucc : Fin (m + 2)).val, hk⟩
          else 2 * (dt.2 : ℝ) - 1)‖ ^ 2 =
          (1 - (2 * (dt.2 : ℝ) - 1) ^ 2) * ∑ i : Fin (m + 1), (dt.1.1 i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.coe_castSucc, i.isLt, ↓reduceDIte, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt hrad, Fin.eta]
      have h2 : ‖(if hk : (Fin.last (m + 1)).val < m + 1 then
          Real.sqrt (1 - (2 * (dt.2 : ℝ) - 1) ^ 2) * dt.1.1 ⟨(Fin.last (m + 1)).val, hk⟩
          else 2 * (dt.2 : ℝ) - 1)‖ ^ 2 = (2 * (dt.2 : ℝ) - 1) ^ 2 := by
        simp [Fin.val_last, Real.norm_eq_abs, sq_abs]
      rw [h1, h2]; nlinarith
    calc Real.sqrt (∑ k : Fin (m + 2), ‖_‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
      _ = 1 := Real.sqrt_one⟩

private lemma continuous_suspBall (m : ℕ) : Continuous (suspBall m) := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
  by_cases hk : k.val < m + 1
  · simp only [hk, ↓reduceDIte]
    have ht : Continuous (fun dt : ClosedBall (m + 1) × unitInterval => (dt.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (Real.continuous_sqrt.comp (continuous_const.sub (((continuous_const.mul ht).sub continuous_const).pow 2))).mul
      ((EuclideanSpace.proj (⟨k.val, hk⟩ : Fin (m + 1))).continuous.comp (continuous_subtype_val.comp continuous_fst))
  · simp only [hk, ↓reduceDIte]
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const

private noncomputable def suspMappingConeInnerRaw {m : ℕ} (f : C(Sphere m, Sphere m))
    (p : (ClosedBall (m + 1) ⊕ Sphere m) × unitInterval) : MappingCone (suspSphereMap f) :=
  match p.1 with
  | Sum.inl d => Quot.mk (MappingConeRel (suspSphereMap f)) (Sum.inl (suspBall m (d, p.2)))
  | Sum.inr y => mappingConeInr (suspSphereMap f)
      (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (y, p.2)))

private lemma continuous_suspMappingConeInnerRaw {m : ℕ} (f : C(Sphere m, Sphere m)) :
    Continuous (suspMappingConeInnerRaw f) := by
  rw [continuous_def]; intro U hU
  have h1 : IsOpen ((suspMappingConeInnerRaw f ∘ Prod.map Sum.inl id) ⁻¹' U) :=
    hU.preimage ((continuous_quot_mk.comp continuous_inl).comp (continuous_suspBall m))
  have h2 : IsOpen ((suspMappingConeInnerRaw f ∘ Prod.map Sum.inr id) ⁻¹' U) :=
    hU.preimage ((mappingConeInr (suspSphereMap f)).continuous.comp
      ((suspSphereHomeo m).continuous.comp continuous_quot_mk))
  have hsplit : suspMappingConeInnerRaw f ⁻¹' U =
      (Prod.map Sum.inl id) '' ((suspMappingConeInnerRaw f ∘ Prod.map Sum.inl id) ⁻¹' U) ∪
      (Prod.map Sum.inr id) '' ((suspMappingConeInnerRaw f ∘ Prod.map Sum.inr id) ⁻¹' U) := by
    ext ⟨z, t⟩; cases z with
    | inl d => simp [Function.comp]
    | inr y => simp [Function.comp]
  rw [hsplit]
  exact (Topology.IsOpenEmbedding.inl.isOpenMap.prodMap IsOpenMap.id _ h1).union
    (Topology.IsOpenEmbedding.inr.isOpenMap.prodMap IsOpenMap.id _ h2)

private noncomputable def suspMappingConeInner {m : ℕ} (f : C(Sphere m, Sphere m))
    (p : MappingCone f × unitInterval) : MappingCone (suspSphereMap f) :=
  Quot.lift (fun z => suspMappingConeInnerRaw f (z, p.2)) (by
    intro a b hab
    cases hab with
    | glue s =>
      dsimp only [suspMappingConeInnerRaw]
      let s' : Sphere (m + 1) := suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (s, p.2))
      have hsb : suspBall m (sb m s, p.2) = sb (m + 1) s' := by
        apply Subtype.ext; ext k; rfl
      have hmap : suspSphereMap f s' = suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (f s, p.2)) := by
        change suspSphereHomeo m (suspMap f ((suspSphereHomeo m).symm
          (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (s, p.2))))) = _
        rw [Homeomorph.symm_apply_apply]; rfl
      rw [hsb, ← hmap]
      exact Quot.sound (MappingConeRel.glue s')) p.1

private lemma continuous_suspMappingConeInner {m : ℕ} (f : C(Sphere m, Sphere m)) :
    Continuous (suspMappingConeInner f) := by
  have hq_base : Topology.IsQuotientMap (Quot.mk (MappingConeRel f)) :=
    { eq_coinduced := rfl, surjective := Quot.exists_rep }
  have hq_left : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (Quot.mk (MappingConeRel f))) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.isQuotientMap_id_prod_unitInterval hq_base
  have hcomp_cont : Continuous ((fun p : unitInterval × MappingCone f => suspMappingConeInner f (p.2, p.1)) ∘
      Prod.map (id : unitInterval → unitInterval) (Quot.mk (MappingConeRel f))) :=
    ((continuous_suspMappingConeInnerRaw f).comp continuous_swap).congr fun p => by
      dsimp only [Function.comp, Prod.map, id_eq, Prod.swap, suspMappingConeInner]
  have hswap_cont : Continuous (fun p : unitInterval × MappingCone f => suspMappingConeInner f (p.2, p.1)) :=
    hq_left.continuous_iff.mpr hcomp_cont
  exact (hswap_cont.comp continuous_swap).congr fun ⟨_, _⟩ => rfl

/-- Canonical continuous map `Σ(MappingCone f) → MappingCone (suspSphereMap f)` for `f : S^m → S^m`. -/
def suspMappingConeMap {m : ℕ} (f : C(Sphere m, Sphere m)) :
    C(Suspension (MappingCone f), MappingCone (suspSphereMap f)) where
  toFun := Quot.lift (suspMappingConeInner f) (by
    intro a b hab
    cases hab with
    | zero z₁ z₂ =>
      have hpole : ∀ z : MappingCone f, suspMappingConeInner f (z, 0) =
          mappingConeInr (suspSphereMap f) (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 0))) := by
        intro z
        refine Quot.inductionOn z fun w => ?_
        cases w with
        | inl d =>
          dsimp only [suspMappingConeInner, suspMappingConeInnerRaw]
          let s' : Sphere (m + 1) := suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 0))
          have hsb : suspBall m (d, 0) = sb (m + 1) s' := by
            apply Subtype.ext; ext k
            change (if hk : k.val < m + 1 then
                Real.sqrt (1 - (2 * ((0 : unitInterval) : ℝ) - 1) ^ 2) * d.1 ⟨k.val, hk⟩
              else 2 * ((0 : unitInterval) : ℝ) - 1) =
              (if hk : k.val < m + 1 then
                Real.sqrt (1 - (2 * ((0 : unitInterval) : ℝ) - 1) ^ 2) * (northPole m).1 ⟨k.val, hk⟩
              else 2 * ((0 : unitInterval) : ℝ) - 1)
            split_ifs <;> norm_num
          have hmap : suspSphereMap f s' =
              suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 0)) := by
            change suspSphereHomeo m (suspMap f ((suspSphereHomeo m).symm
              (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 0))))) = _
            rw [Homeomorph.symm_apply_apply]
            congr 1; exact Quot.sound (SuspRel.zero (f (northPole m)) (northPole m))
          rw [hsb, ← hmap]; exact Quot.sound (MappingConeRel.glue s')
        | inr y =>
          dsimp only [suspMappingConeInner, suspMappingConeInnerRaw]
          congr 2; exact Quot.sound (SuspRel.zero y (northPole m))
      rw [hpole z₁, hpole z₂]
    | one z₁ z₂ =>
      have hpole : ∀ z : MappingCone f, suspMappingConeInner f (z, 1) =
          mappingConeInr (suspSphereMap f) (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 1))) := by
        intro z
        refine Quot.inductionOn z fun w => ?_
        cases w with
        | inl d =>
          dsimp only [suspMappingConeInner, suspMappingConeInnerRaw]
          let s' : Sphere (m + 1) := suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 1))
          have hsb : suspBall m (d, 1) = sb (m + 1) s' := by
            apply Subtype.ext; ext k
            change (if hk : k.val < m + 1 then
                Real.sqrt (1 - (2 * ((1 : unitInterval) : ℝ) - 1) ^ 2) * d.1 ⟨k.val, hk⟩
              else 2 * ((1 : unitInterval) : ℝ) - 1) =
              (if hk : k.val < m + 1 then
                Real.sqrt (1 - (2 * ((1 : unitInterval) : ℝ) - 1) ^ 2) * (northPole m).1 ⟨k.val, hk⟩
              else 2 * ((1 : unitInterval) : ℝ) - 1)
            split_ifs <;> norm_num
          have hmap : suspSphereMap f s' =
              suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 1)) := by
            change suspSphereHomeo m (suspMap f ((suspSphereHomeo m).symm
              (suspSphereHomeo m (Quot.mk (SuspRel (X := Sphere m)) (northPole m, 1))))) = _
            rw [Homeomorph.symm_apply_apply]
            congr 1; exact Quot.sound (SuspRel.one (f (northPole m)) (northPole m))
          rw [hsb, ← hmap]; exact Quot.sound (MappingConeRel.glue s')
        | inr y =>
          dsimp only [suspMappingConeInner, suspMappingConeInnerRaw]
          congr 2; exact Quot.sound (SuspRel.one y (northPole m))
      rw [hpole z₁, hpole z₂])
  continuous_toFun := continuous_quot_lift _ (continuous_suspMappingConeInner f)

private lemma suspMap_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (suspMap g).comp (suspMap f) = suspMap (g.comp f) := by
  apply ContinuousMap.ext; intro z
  refine Quot.inductionOn z fun p => ?_
  cases p; dsimp [suspMap]

private lemma suspMappingConeMap_inr {m : ℕ} (f : C(Sphere m, Sphere m)) :
    (suspMappingConeMap f).comp (suspMap (mappingConeInr f)) =
      (mappingConeInr (suspSphereMap f)).comp (suspSphereHomeo m : C(Suspension (Sphere m), Sphere (m + 1))) := by
  apply ContinuousMap.ext; intro z
  refine Quot.inductionOn z fun ⟨y, t⟩ => ?_
  dsimp [suspMappingConeMap, suspMap, mappingConeInr]; rfl

private lemma bijective_cohomologyMap_suspMap
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {n : ℕ} (hn : 1 ≤ n) (hf : Function.Bijective (cohomologyMap f n)) :
    Function.Bijective (cohomologyMap (suspMap f) (n + 1)) := by
  have heq : (cohomologyMap (suspMap f) (n + 1) : SingCohomology (Suspension Y) (n + 1) →
      SingCohomology (Suspension X) (n + 1)) =
      (σ.susp n hn) ∘ (cohomologyMap f n) ∘ (σ.susp n hn).symm := by
    funext y
    have hy : y = σ.susp n hn ((σ.susp n hn).symm y) := ((σ.susp n hn).apply_symm_apply y).symm
    conv_lhs => rw [hy]
    exact (hσ.natural f n hn ((σ.susp n hn).symm y)).symm
  rw [heq]
  exact (σ.susp n hn).bijective.comp (hf.comp (σ.susp n hn).symm.bijective)

/-- If `S.sq 1 3 u₃ = 0` in `H⁴(B; ℤ₂)` and `g₀^*(u₃) ≠ 0` in `H³(S³; ℤ₂)`, then
`g₀.comp deg2Sphere3` is not nullhomotopic. -/
lemma deg2Sphere3_no_extension
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {B : Type} [TopologicalSpace B] (b₀ : B) (u₃ : SingCohomology B 3)
    (hSq1 : S.sq 1 3 u₃ = 0) (g₀ : C(Sphere 3, B))
    (hg₀ : cohomologyMap g₀ 3 u₃ ≠ 0) :
    ¬ ContinuousMap.Homotopic (g₀.comp deg2Sphere3) (ContinuousMap.const (Sphere 3) b₀) := by
  rintro ⟨H⟩
  obtain ⟨G, hG⟩ := mappingCone_extend deg2Sphere3 g₀ b₀ H
  let Φ₀ : C(RPFin 2, MappingCone deg2S1) :=
    (mapMappingCone (rpQuot 1) (eRP1 : C(RPFin 1, Sphere 1))).comp (homeoMappingConeRP 1).symm
  let Φ₁ : C(Suspension (RPFin 2), MappingCone deg2S2) :=
    (suspMappingConeMap deg2S1).comp (suspMap Φ₀)
  let Φ₂ : C(Suspension (Suspension (RPFin 2)), MappingCone deg2Sphere3) :=
    (suspMappingConeMap deg2S2).comp (suspMap Φ₁)
  let e1 : C(Suspension (RPFin 1), Sphere 2) :=
    (suspSphereHomeo 1 : C(_, _)).comp (suspMap (eRP1 : C(RPFin 1, Sphere 1)))
  let eS3 : C(Suspension (Suspension (RPFin 1)), Sphere 3) :=
    (suspSphereHomeo 2 : C(_, _)).comp (suspMap e1)
  have hΦ₀_eq : Φ₀.comp (rpEquatorEmbedding 1) =
      (mappingConeInr deg2S1).comp (eRP1 : C(RPFin 1, Sphere 1)) := by
    apply ContinuousMap.ext; intro y
    have hinv : (homeoMappingConeRP 1).symm (rpEquatorEmbedding 1 y) = mappingConeInr (rpQuot 1) y := by
      apply (homeoMappingConeRP 1).injective
      rw [Homeomorph.apply_symm_apply, homeoMappingConeRP_apply, forwardMap_inr]; rfl
    change mapMappingCone (rpQuot 1) (eRP1 : C(RPFin 1, Sphere 1))
      ((homeoMappingConeRP 1).symm (rpEquatorEmbedding 1 y)) = mappingConeInr deg2S1 (eRP1 y)
    rw [hinv]; dsimp only [mapMappingCone, mappingConeInr, deg2S1]; rfl
  have hΦ₁_eq : Φ₁.comp (suspMap (rpEquatorEmbedding 1)) = (mappingConeInr deg2S2).comp e1 := by
    dsimp only [Φ₁, e1]
    rw [ContinuousMap.comp_assoc, suspMap_comp_eq, hΦ₀_eq, ← suspMap_comp_eq,
      ← ContinuousMap.comp_assoc, suspMappingConeMap_inr, ContinuousMap.comp_assoc]
    rfl
  have hΦ₂_eq : Φ₂.comp (suspMap (suspMap (rpEquatorEmbedding 1))) =
      (mappingConeInr deg2Sphere3).comp eS3 := by
    dsimp only [Φ₂, eS3]
    rw [ContinuousMap.comp_assoc, suspMap_comp_eq, hΦ₁_eq, ← suspMap_comp_eq,
      ← ContinuousMap.comp_assoc, suspMappingConeMap_inr, ContinuousMap.comp_assoc]
    rfl
  have heS3_bij : Function.Bijective (cohomologyMap eS3 3) := by
    have hb0 : Function.Bijective (cohomologyMap (eRP1 : C(RPFin 1, Sphere 1)) 1) :=
      (cohomEquivOfHomeo eRP1 1).symm.bijective
    have hb1 : Function.Bijective (cohomologyMap e1 2) := by
      dsimp only [e1]; rw [cohomologyMap_comp]
      exact (bijective_cohomologyMap_suspMap S σ hσ _ (by decide) hb0).comp
        (cohomEquivOfHomeo (suspSphereHomeo 1) 2).symm.bijective
    dsimp only [eS3]; rw [cohomologyMap_comp]
    exact (bijective_cohomologyMap_suspMap S σ hσ _ (by decide) hb1).comp
      (cohomEquivOfHomeo (suspSphereHomeo 2) 3).symm.bijective
  let w : SingCohomology (Suspension (Suspension (RPFin 2))) 3 :=
    cohomologyMap (G.comp Φ₂) 3 u₃
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hpull : cohomologyMap (suspMap (suspMap (rpEquatorEmbedding 1))) 3 w = 0 := by
      rw [hw0, map_zero]
    have hpull' : cohomologyMap (suspMap (suspMap (rpEquatorEmbedding 1))) 3 w =
        cohomologyMap eS3 3 (cohomologyMap g₀ 3 u₃) := by
      dsimp only [w]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ContinuousMap.comp_assoc, hΦ₂_eq,
        ← ContinuousMap.comp_assoc, hG, cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull'] at hpull
    exact hg₀ (heS3_bij.1 (hpull.trans (map_zero _).symm))
  -- Desuspend `w` twice to `x₁ ∈ H¹(RPFin 2; ℤ₂)`
  let x₂ : SingCohomology (Suspension (RPFin 2)) 2 := (σ.susp 2 (by decide)).symm w
  let x₁ : SingCohomology (RPFin 2) 1 := (σ.susp 1 (by decide)).symm x₂
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hx₂_eq : x₂ = 0 := by
      have := congrArg (σ.susp 1 (by decide)) h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this; exact this
    have hw_eq : w = 0 := by
      have := congrArg (σ.susp 2 (by decide)) hx₂_eq
      rw [LinearEquiv.apply_symm_apply, map_zero] at this; exact this
    exact hw_ne hw_eq
  have hcup_ne : cupPowOdd x₁ 2 ≠ 0 :=
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.pow_theorem 2 2 (by decide) (by decide) x₁ hx₁_ne
  have hsq1_x1 : S.sq 1 1 x₁ ≠ 0 := by
    rw [hS.sq_degree_eq_cup 1 x₁]
    intro h0
    apply hcup_ne
    -- `cupPowOdd x₁ 2 = cupProduct 1 1 x₁ (cupProduct 1 0 x₁ (cohomologyOne _))`
    have h1 : cupPowOdd x₁ 1 = x₁ := by
      change cohomologyCast (by omega : 1 + 0 = 1) (cupProduct 1 0 x₁ (cohomologyOne (RPFin 2))) = x₁
      rw [(cupProduct_one (RPFin 2) 1 x₁).2]; rfl
    change cohomologyCast (by omega : 1 + 1 = 2) (cupProduct 1 1 x₁ (cupPowOdd x₁ 1)) = 0
    rw [h1, h0, map_zero]
  have hsq1_x2 : S.sq 1 2 x₂ ≠ 0 := by
    have h := hσ.props.susp_sq 1 1 (by decide) x₁
    have hx₂_eq : σ.susp 1 (by decide) x₁ = x₂ := LinearEquiv.apply_symm_apply _ x₂
    rw [hx₂_eq] at h
    intro h0
    rw [h0] at h
    have h1 : σ.susp 2 (by decide) (S.sq 1 1 x₁) = 0 :=
      (cohomologyCast (by omega : 2 + 1 = 1 + 1 + 1)).injective
        (h.trans (LinearEquiv.map_zero _).symm)
    exact hsq1_x1 ((σ.susp 2 (by decide)).injective (h1.trans (LinearEquiv.map_zero _).symm))
  have hsq1_w : S.sq 1 3 w ≠ 0 := by
    have h := hσ.props.susp_sq 1 2 (by decide) x₂
    have hw_eq : σ.susp 2 (by decide) x₂ = w := LinearEquiv.apply_symm_apply _ w
    rw [hw_eq] at h
    intro h0
    rw [h0] at h
    have h1 : σ.susp 3 (by decide) (S.sq 1 2 x₂) = 0 :=
      (cohomologyCast (by omega : 3 + 1 = 2 + 1 + 1)).injective
        (h.trans (LinearEquiv.map_zero _).symm)
    exact hsq1_x2 ((σ.susp 3 (by decide)).injective (h1.trans (LinearEquiv.map_zero _).symm))
  -- On the other hand, `S.sq 1 3 w = (G ∘ Φ₂)^*(S.sq 1 3 u₃) = 0`
  have hsq1_w0 : S.sq 1 3 w = 0 := by
    dsimp only [w]
    rw [hS.natural 1 (G.comp Φ₂) 3 u₃, hSq1, map_zero]
  exact hsq1_w hsq1_w0

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Deg2Sphere

import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexBdry
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Pair Naturality, Subspace 5-Lemma, Contractibility of `StdSimplex`, and `∂Δ^{n+1} ≃ₜ S^n`

Proves:
1. Naturality of `connectingMap` and `relToAbsMap`, and the 5-lemma for subspace equivalences
   `relCohomologyMap_bijective_of_subspace_equiv`.
2. `ContractibleSpace (StdSimplex d)`.
3. Radial homeomorphism `bdrySimplexHomeoSphere (n : ℕ) : bdrySimplex (n + 1) ≃ₜ Sphere n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter)
open scoped Classical

/-! ### Pair map naturality and subspace 5-lemma -/

/-- Restrict a map of pairs `f : (X, A) → (Y, B)` to `A → B`. -/
def restrictPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) where
  toFun a := ⟨f a.1, hf a.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk (fun a => hf a.2)

lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : RelSingCohomology Y B n) :
    relToAbsMap X A n (relCohomologyMap f hf n x) =
      cohomologyMap f n (relToAbsMap Y B n x) := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ φ => rfl

lemma connectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : SingCohomology B n) :
    relCohomologyMap f hf (n + 1) (connectingMap Y B n x) =
      connectingMap X A n (cohomologyMap (restrictPairMap f hf) n x) := by
  have hstep : ∀ ψ : LinearMap.ker (coboundary B n),
      relCohomologyMap f hf (n + 1) (connectingMap Y B n (toCohomologyClass n ψ)) =
        connectingMap X A n (toCohomologyClass n (cocyclePullback (restrictPairMap f hf) n ψ)) := by
    intro ψ
    let β : SingCochain Y n := extendCochain Y B n ψ.1
    have hβ_pull : cochainPullback (subtypeIncl A) n (cochainPullback f n β) =
        (cocyclePullback (restrictPairMap f hf) n ψ).1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A).comp τ) =
          (subtypeIncl B).comp ((restrictPairMap f hf).comp τ) := by ext t; rfl
      change β (f.comp ((subtypeIncl A).comp τ)) = ψ.1 ((restrictPairMap f hf).comp τ)
      rw [hcomp]
      exact congrFun (pullback_extendCochain Y B n ψ.1) ((restrictPairMap f hf).comp τ)
    have hrel : coboundary X n (cochainPullback f n β) ∈ RelSingCochain X A (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_pull]
      exact (cocyclePullback (restrictPairMap f hf) n ψ).2
    have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n (cochainPullback f n β), hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (cochainPullback f n β) = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [connectingMap_toCohomologyClass_eq_of_lift X A n
      (cocyclePullback (restrictPairMap f hf) n ψ) (cochainPullback f n β) hβ_pull hrel hcocyc]
    have hLHS : connectingMap Y B n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle Y B n ψ) := by cases n <;> rfl
    rw [hLHS]
    change Submodule.Quotient.mk (relCocyclePullback f hf (n + 1) (connectingCocycle Y B n ψ)) = _
    congr 1
  cases n with
  | zero => exact hstep x
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ ψ =>
      have h1 : toCohomologyClass (n + 1) ψ = Submodule.Quotient.mk ψ := rfl
      rw [cohomologyMap_succ_mk, ← h1]
      exact hstep ψ

/-- Five-lemma for subspace equivalences: if `A ⊆ B ⊆ X` and `H*(B) → H*(A)` is bijective in all
degrees, then `H*(X, B) → H*(X, A)` is bijective in all degrees. -/
theorem relCohomologyMap_bijective_of_subspace_equiv {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B)
    (hBij : ∀ q : ℕ, Function.Bijective (cohomologyMap (restrictPairMap (ContinuousMap.id X) hAB) q))
    (q : ℕ) :
    Function.Bijective (relCohomologyMap (A := A) (B := B) (ContinuousMap.id X) hAB q) := by
  let incl : C(A, B) := restrictPairMap (ContinuousMap.id X) hAB
  have hcomp : ∀ n : ℕ, cohomologyMap (subtypeIncl A) n =
      (cohomologyMap incl n).comp (cohomologyMap (subtypeIncl B) n) := by
    intro n; have h : (subtypeIncl B).comp incl = subtypeIncl A := by ext a; rfl
    rw [← cohomologyMap_comp, h]
  have hnat_j : ∀ n x, relToAbsMap X A n (relCohomologyMap (ContinuousMap.id X) hAB n x) =
      relToAbsMap X B n x := by
    intro n x; rw [relToAbsMap_natural, cohomologyMap_id, LinearMap.id_apply]
  cases q with
  | zero =>
    refine ⟨fun x₁ x₂ hx => relToAbsMap_zero_injective X B (by rw [← hnat_j 0 x₁, ← hnat_j 0 x₂, hx]), fun y => ?_⟩
    have hmem : relToAbsMap X A 0 y ∈ LinearMap.ker (cohomologyMap (subtypeIncl B) 0) := by
      rw [LinearMap.mem_ker]; apply (hBij 0).1; rw [map_zero]
      have hker : relToAbsMap X A 0 y ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) 0) := by
        rw [← range_relToAbsMap_eq_ker_pullback]; exact ⟨y, rfl⟩
      rw [LinearMap.mem_ker, hcomp 0, LinearMap.comp_apply] at hker; exact hker
    rw [← range_relToAbsMap_eq_ker_pullback] at hmem
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, relToAbsMap_zero_injective X A (by rw [hnat_j 0 x, hx])⟩
  | succ n =>
    constructor
    · intro x₁ x₂ hx
      have hsub : relCohomologyMap (ContinuousMap.id X) hAB (n + 1) (x₁ - x₂) = 0 := by
        rw [map_sub, hx, sub_self]
      suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
      have hjz : relToAbsMap X B (n + 1) (x₁ - x₂) = 0 := by
        rw [← hnat_j (n + 1) (x₁ - x₂), hsub, map_zero]
      have hz_ker : x₁ - x₂ ∈ LinearMap.ker (relToAbsMap X B (n + 1)) := hjz
      rw [← range_connectingMap_eq_ker_relToAbsMap] at hz_ker
      obtain ⟨u, hu⟩ := hz_ker
      rw [← hu] at hsub ⊢
      have hdu : connectingMap X A n (cohomologyMap incl n u) = 0 := by
        rw [← connectingMap_natural (ContinuousMap.id X) hAB n u, hsub]
      have hu_ker : cohomologyMap incl n u ∈ LinearMap.ker (connectingMap X A n) := hdu
      rw [← range_pullback_eq_ker_connectingMap] at hu_ker
      obtain ⟨w, hw⟩ := hu_ker
      rw [hcomp n, LinearMap.comp_apply] at hw
      rw [(hBij n).1 hw.symm]
      have hmem : cohomologyMap (subtypeIncl B) n w ∈
          LinearMap.range (cohomologyMap (subtypeIncl B) n) := ⟨w, rfl⟩
      rw [range_pullback_eq_ker_connectingMap] at hmem; exact hmem
    · intro y
      have hmem : relToAbsMap X A (n + 1) y ∈ LinearMap.ker (cohomologyMap (subtypeIncl B) (n + 1)) := by
        rw [LinearMap.mem_ker]; apply (hBij (n + 1)).1; rw [map_zero]
        have hker : relToAbsMap X A (n + 1) y ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) (n + 1)) := by
          rw [← range_relToAbsMap_eq_ker_pullback]; exact ⟨y, rfl⟩
        rw [LinearMap.mem_ker, hcomp (n + 1), LinearMap.comp_apply] at hker; exact hker
      rw [← range_relToAbsMap_eq_ker_pullback] at hmem
      obtain ⟨x₀, hx₀⟩ := hmem
      have hdiff_ker : y - relCohomologyMap (ContinuousMap.id X) hAB (n + 1) x₀ ∈
          LinearMap.ker (relToAbsMap X A (n + 1)) := by
        rw [LinearMap.mem_ker, map_sub, hnat_j (n + 1) x₀, hx₀, sub_self]
      rw [← range_connectingMap_eq_ker_relToAbsMap] at hdiff_ker
      obtain ⟨v, hv⟩ := hdiff_ker
      obtain ⟨u, rfl⟩ := (hBij n).2 v
      refine ⟨x₀ + connectingMap X B n u, ?_⟩
      rw [map_add, connectingMap_natural (ContinuousMap.id X) hAB n u, hv]; abel

/-! ### Contractibility of `StdSimplex d` -/

instance instContractibleSpaceStdSimplex (d : ℕ) : ContractibleSpace (StdSimplex d) where
  hequiv_unit' := ⟨{
    toFun := ContinuousMap.const (StdSimplex d) ()
    invFun := ContinuousMap.const Unit (barycenter d)
    left_inv := ⟨{
      toFun := fun p => stdSimplexPath (barycenter d) p.2 p.1
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h1 : Continuous (fun p : unitInterval × StdSimplex d => Real.toNNReal (1 - (p.1 : ℝ))) :=
          continuous_real_toNNReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        have h2 : Continuous (fun p : unitInterval × StdSimplex d => Real.toNNReal (p.1 : ℝ)) :=
          continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
        have ht : Continuous (fun p : unitInterval × StdSimplex d => p.2.1 i) :=
          (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
        exact (h1.mul continuous_const).add (h2.mul ht)
      map_zero_left := fun t => by
        apply Subtype.ext; funext i
        change Real.toNNReal (1 - 0) * (barycenter d).1 i + Real.toNNReal 0 * t.1 i = (barycenter d).1 i; simp
      map_one_left := fun t => by
        apply Subtype.ext; funext i
        change Real.toNNReal (1 - 1) * (barycenter d).1 i + Real.toNNReal 1 * t.1 i = t.1 i; simp
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Unit)⟩
  }⟩

/-! ### Homeomorphism `bdrySimplex (n + 1) ≃ₜ Sphere n` -/

private noncomputable def bdryProj (n : ℕ) (t : StdSimplex (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
    (fun j : Fin (n + 1) => (t.1 j.castSucc : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))

private lemma bdryProj_ne_zero {n : ℕ} (t : bdrySimplex (n + 1)) : bdryProj n t.1 ≠ 0 := by
  intro h0
  have hcoord : ∀ j : Fin (n + 1), (t.1.1 j.castSucc : ℝ) = 1 / ((n + 2 : ℕ) : ℝ) := by
    intro j
    have hj := congrFun (congrArg (WithLp.equiv 2 (Fin (n + 1) → ℝ)) h0) j
    change (t.1.1 j.castSucc : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) = 0 at hj; linarith
  have hlast : (t.1.1 (Fin.last (n + 1)) : ℝ) = 1 / ((n + 2 : ℕ) : ℝ) := by
    have htot : (∑ i : Fin (n + 2), (t.1.1 i : ℝ)) = 1 := by exact_mod_cast t.1.2
    rw [Fin.sum_univ_castSucc] at htot
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hpos : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp at htot ⊢; linarith
  obtain ⟨i, hi⟩ := t.2
  have hi0 : (t.1.1 i : ℝ) = 0 := by exact_mod_cast hi
  revert hi0
  refine Fin.lastCases ?_ ?_ i
  · intro h; rw [hlast] at h; exact absurd h (by positivity)
  · intro j h; rw [hcoord j] at h; exact absurd h (by positivity)

private noncomputable def liftZeroSum (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Fin (n + 2) → ℝ :=
  Fin.lastCases (- ∑ j : Fin (n + 1), v j) (fun j => v j)

private lemma sum_liftZeroSum (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i : Fin (n + 2), liftZeroSum n v i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [liftZeroSum]

private noncomputable def negMinLift (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  - (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 2) => liftZeroSum n v i))

private lemma negMinLift_pos {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    0 < negMinLift n v := by
  unfold negMinLift; rw [neg_pos]
  by_contra hge; push_neg at hge
  have hall : ∀ i : Fin (n + 2), 0 ≤ liftZeroSum n v i := fun i =>
    le_trans hge (Finset.inf'_le _ (Finset.mem_univ i))
  have hzero : ∀ i : Fin (n + 2), liftZeroSum n v i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hall j)).mp (sum_liftZeroSum n v) i (Finset.mem_univ i)
  apply hv; ext j; simpa [liftZeroSum] using hzero j.castSucc

private lemma continuous_liftZeroSum (n : ℕ) (i : Fin (n + 2)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) => liftZeroSum n v i) := by
  have hproj : ∀ j : Fin (n + 1), Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) :=
    fun j => (continuous_apply j).comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous
  refine Fin.lastCases ?_ ?_ i
  · simp only [liftZeroSum, Fin.lastCases_last]
    exact Continuous.neg (continuous_finset_sum _ fun j _ => hproj j)
  · intro j; simp only [liftZeroSum, Fin.lastCases_castSucc]; exact hproj j

private lemma continuous_negMinLift (n : ℕ) : Continuous (negMinLift n) := by
  unfold negMinLift; refine Continuous.neg ?_
  have hfin : ∀ (S : Finset (Fin (n + 2))) (hS : S.Nonempty),
      Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) => S.inf' hS (fun i => liftZeroSum n v i)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hS
      by_cases hs : s.Nonempty
      · have heq : (fun v => (insert a s).inf' hS (fun i => liftZeroSum n v i)) =
            fun v => min (liftZeroSum n v a) (s.inf' hs (fun i => liftZeroSum n v i)) := by
          funext v; exact Finset.inf'_insert hs _
        rw [heq]; exact (continuous_liftZeroSum n a).min (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        have heq : (fun v => (insert a (∅ : Finset (Fin (n + 2)))).inf' hS (fun i => liftZeroSum n v i)) =
            fun v => liftZeroSum n v a := by
          funext v; exact Finset.inf'_singleton (f := fun i => liftZeroSum n v i)
        rw [heq]; exact continuous_liftZeroSum n a
  exact hfin Finset.univ Finset.univ_nonempty

private lemma sphere_val_ne_zero {n : ℕ} (v : Sphere n) : v.1 ≠ 0 := by
  intro h; have h1 : ‖v.1‖ = 1 := by simp [Metric.mem_sphere.mp v.2]
  rw [h, norm_zero] at h1; norm_num at h1

private lemma inv_coord_nonneg {n : ℕ} (v : Sphere n) (i : Fin (n + 2)) :
    0 ≤ 1 / ((n + 2 : ℕ) : ℝ) + ((1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1) * liftZeroSum n v.1 i := by
  have hmpos : 0 < negMinLift n v.1 := negMinLift_pos (sphere_val_ne_zero v)
  have hspos : 0 < (1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1 := div_pos (by positivity) hmpos
  have hle : - negMinLift n v.1 ≤ liftZeroSum n v.1 i := by
    unfold negMinLift; rw [neg_neg]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hspos)
  have hcancel : ((1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1) * (- negMinLift n v.1) =
      - (1 / ((n + 2 : ℕ) : ℝ)) := by rw [mul_neg, div_mul_cancel₀ _ (ne_of_gt hmpos)]
  linarith

private lemma inv_coord_sum {n : ℕ} (v : Sphere n) :
    ∑ i : Fin (n + 2),
      Real.toNNReal (1 / ((n + 2 : ℕ) : ℝ) +
        ((1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1) * liftZeroSum n v.1 i) = 1 := by
  apply NNReal.eq
  rw [NNReal.coe_sum, NNReal.coe_one]
  simp_rw [Real.coe_toNNReal _ (inv_coord_nonneg v _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_liftZeroSum, mul_zero, add_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- Homeomorphism `bdrySimplex (n + 1) ≃ₜ Sphere n` via radial normalization from `barycenter (n + 1)`. -/
noncomputable def bdrySimplexHomeoSphere (n : ℕ) : bdrySimplex (n + 1) ≃ₜ Sphere n where
  toFun t := ⟨‖bdryProj n t.1‖⁻¹ • bdryProj n t.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (bdryProj_ne_zero t))⟩
  invFun v :=
    ⟨⟨fun i => Real.toNNReal (1 / ((n + 2 : ℕ) : ℝ) +
        ((1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1) * liftZeroSum n v.1 i), inv_coord_sum v⟩, by
      have hmpos : 0 < negMinLift n v.1 := negMinLift_pos (sphere_val_ne_zero v)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : Fin (n + 2) => liftZeroSum n v.1 j)
      refine ⟨i, ?_⟩
      apply NNReal.eq; rw [NNReal.coe_zero, Real.coe_toNNReal _ (inv_coord_nonneg v i)]
      have hwi : liftZeroSum n v.1 i = - negMinLift n v.1 := by unfold negMinLift; linarith
      rw [hwi, mul_neg, div_mul_cancel₀ _ (ne_of_gt hmpos), add_neg_cancel]⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; funext i
    set v := ‖bdryProj n t.1‖⁻¹ • bdryProj n t.1
    have hnorm : 0 < ‖bdryProj n t.1‖ := norm_pos_iff.mpr (bdryProj_ne_zero t)
    have hlift : ∀ j : Fin (n + 2), liftZeroSum n v j =
        ‖bdryProj n t.1‖⁻¹ * ((t.1.1 j : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
      intro j; refine Fin.lastCases ?_ ?_ j
      · simp only [liftZeroSum, Fin.lastCases_last, v, PiLp.smul_apply, smul_eq_mul]
        have hv_eval : ∀ k : Fin (n + 1), (bdryProj n t.1) k = (t.1.1 k.castSucc : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) :=
          fun _ => rfl
        simp_rw [hv_eval, ← Finset.mul_sum, ← mul_neg]; congr 1
        have htot : (∑ k : Fin (n + 2), (t.1.1 k : ℝ)) = 1 := by exact_mod_cast t.1.2
        rw [Fin.sum_univ_castSucc] at htot
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp at htot ⊢; nlinarith
      · intro k; simp only [liftZeroSum, Fin.lastCases_castSucc, v, PiLp.smul_apply, smul_eq_mul]; rfl
    have hmin : negMinLift n v = ‖bdryProj n t.1‖⁻¹ * (1 / ((n + 2 : ℕ) : ℝ)) := by
      unfold negMinLift
      have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 2) => liftZeroSum n v j) =
          - (‖bdryProj n t.1‖⁻¹ * (1 / ((n + 2 : ℕ) : ℝ))) := by
        apply le_antisymm
        · obtain ⟨i0, hi0⟩ := t.2
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ i0)) ?_
          rw [hlift i0, show (t.1.1 i0 : ℝ) = 0 by exact_mod_cast hi0]; ring_nf; exact le_rfl
        · rw [Finset.le_inf'_iff]; intro j _; rw [hlift j]
          have h0 : (0 : ℝ) ≤ (t.1.1 j : ℝ) := (t.1.1 j).2
          nlinarith [inv_pos.mpr hnorm]
      linarith
    have hs : (1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v = ‖bdryProj n t.1‖ := by
      rw [hmin]
      have h1 : (1 / ((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hn0 : ‖bdryProj n t.1‖ ≠ 0 := ne_of_gt hnorm
      field_simp [h1, hn0]
    apply NNReal.eq
    change (Real.toNNReal (1 / ((n + 2 : ℕ) : ℝ) +
      ((1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v) * liftZeroSum n v i) : ℝ) = (t.1.1 i : ℝ)
    rw [hs, hlift i, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm), one_mul, add_sub_cancel]
    exact Real.coe_toNNReal _ (t.1.1 i).2
  right_inv v := by
    apply Subtype.ext
    have hv1 : ‖v.1‖ = 1 := by simp [Metric.mem_sphere.mp v.2]
    have hmpos : 0 < negMinLift n v.1 := negMinLift_pos (sphere_val_ne_zero v)
    set s : ℝ := (1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1
    have hspos : 0 < s := div_pos (by positivity) hmpos
    have hbdry : bdryProj n ⟨fun i => Real.toNNReal (1 / ((n + 2 : ℕ) : ℝ) + s * liftZeroSum n v.1 i),
        inv_coord_sum v⟩ = s • v.1 := by
      ext j
      change (Real.toNNReal (1 / ((n + 2 : ℕ) : ℝ) + s * liftZeroSum n v.1 j.castSucc) : ℝ) -
        1 / ((n + 2 : ℕ) : ℝ) = s * v.1 j
      rw [Real.coe_toNNReal _ (inv_coord_nonneg v _)]
      simp only [liftZeroSum, Fin.lastCases_castSucc, add_sub_cancel_left]; rfl
    change ‖_‖⁻¹ • _ = v.1
    rw [hbdry, norm_smul, Real.norm_of_nonneg (le_of_lt hspos), hv1, mul_one,
      smul_smul, inv_mul_cancel₀ (ne_of_gt hspos), one_smul]
  continuous_toFun := by
    have hproj : Continuous (fun t : bdrySimplex (n + 1) => bdryProj n t.1) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun j =>
        (NNReal.continuous_coe.comp ((continuous_apply j.castSucc).comp
          (continuous_subtype_val.comp continuous_subtype_val))).sub continuous_const)
    exact Continuous.subtype_mk ((hproj.norm.inv₀ fun t => norm_ne_zero_iff.mpr (bdryProj_ne_zero t)).smul hproj) _
  continuous_invFun := by
    have hs : Continuous (fun v : Sphere n => (1 / ((n + 2 : ℕ) : ℝ)) / negMinLift n v.1) :=
      continuous_const.div ((continuous_negMinLift n).comp continuous_subtype_val)
        (fun v => ne_of_gt (negMinLift_pos (sphere_val_ne_zero v)))
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    exact continuous_real_toNNReal.comp
      (continuous_const.add (hs.mul ((continuous_liftZeroSum n i).comp continuous_subtype_val)))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

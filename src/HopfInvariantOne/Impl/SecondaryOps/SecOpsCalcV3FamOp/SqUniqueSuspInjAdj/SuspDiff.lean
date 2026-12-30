import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SuspABigContract

/-!
# Suspension Excision Difference Lemma

Proves `susp_diff_ne_zero_of_disk_modification`: modifying a map
`Suspension (Sphere (m + 1)) → B` on an interior disk in the lower hemisphere by a map `G`
with `G^* ξ ≠ 0` strictly changes the cohomology pullback `F^* ξ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

noncomputable section

private lemma subsingleton_cohomology_punit_succ (n : ℕ) :
    Subsingleton (SingCohomology PUnit.{1} (n + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      have hzero : ∀ z : LinearMap.ker (coboundary PUnit.{1} (n + 1)),
          Submodule.Quotient.mk (p := LinearMap.range (coboundaryToKer PUnit.{1} n)) z = 0 := by
        intro z
        rw [Submodule.Quotient.mk_eq_zero]
        have hconst : ∀ (k : ℕ) (σ : SingSimplex PUnit.{1} k),
            σ = ContinuousMap.const (StdSimplex k) PUnit.unit := fun _ _ => by ext _
        by_cases he : Even n
        · refine ⟨0, ?_⟩
          apply Subtype.ext; ext σ
          rw [map_zero, hconst (n + 1) σ]
          have hd := congrFun z.2 (ContinuousMap.const (StdSimplex (n + 2)) PUnit.unit)
          change ∑ i : Fin (n + 3),
            z.1 ((ContinuousMap.const (StdSimplex (n + 2)) PUnit.unit).comp (faceMap i)) = 0 at hd
          have hterm : ∀ i : Fin (n + 3),
              (ContinuousMap.const (StdSimplex (n + 2)) PUnit.unit).comp (faceMap i) =
              ContinuousMap.const (StdSimplex (n + 1)) PUnit.unit := fun _ => by ext _
          have hsum : ∑ i : Fin (n + 3),
              z.1 ((ContinuousMap.const (StdSimplex (n + 2)) PUnit.unit).comp (faceMap i)) =
              ∑ _ : Fin (n + 3), z.1 (ContinuousMap.const (StdSimplex (n + 1)) PUnit.unit) :=
            Finset.sum_congr rfl fun i _ => congrArg z.1 (hterm i)
          rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
          have hodd : ((n + 3 : ℕ) : ZMod 2) = 1 := by
            rcases he with ⟨r, rfl⟩
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : r + r + 3 = 2 * (r + 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
          rw [hodd, one_mul] at hd
          exact hd.symm
        · refine ⟨fun _ => z.1 (ContinuousMap.const (StdSimplex (n + 1)) PUnit.unit), ?_⟩
          apply Subtype.ext; ext σ
          rw [hconst (n + 1) σ]
          change ∑ i : Fin (n + 2), z.1 (ContinuousMap.const (StdSimplex (n + 1)) PUnit.unit) = _
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hodd : ((n + 2 : ℕ) : ZMod 2) = 1 := by
            rw [Nat.not_even_iff_odd] at he
            rcases he with ⟨r, rfl⟩
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
          rw [hodd, one_mul]
      exact (hzero x).trans (hzero y).symm

private lemma subsingleton_cohomology_of_contractible_aux {X : Type} [TopologicalSpace X]
    (hX : ContractibleSpace X) (n : ℕ) :
    Subsingleton (SingCohomology X (n + 1)) := by
  rcases hX.hequiv_unit with ⟨e⟩
  haveI : Subsingleton (SingCohomology PUnit.{1} (n + 1)) := subsingleton_cohomology_punit_succ n
  refine ⟨fun a b => ?_⟩
  have hL : ContinuousMap.Homotopy (e.invFun.comp e.toFun) (ContinuousMap.id X) :=
    e.left_inv.some
  have hid : cohomologyMap (ContinuousMap.id X) (n + 1) =
      (cohomologyMap e.toFun (n + 1)).comp (cohomologyMap e.invFun (n + 1)) := by
    rw [← cohomologyMap_comp, ← homotopy_invariance hL (n + 1)]
  have hEq : ∀ u : SingCohomology X (n + 1), u = 0 := fun u => by
    have hu : u = cohomologyMap (ContinuousMap.id X) (n + 1) u := by
      rw [cohomologyMap_id]; rfl
    rw [hu, hid, LinearMap.comp_apply]
    rw [Subsingleton.elim (cohomologyMap e.invFun (n + 1) u) 0, map_zero]
  exact (hEq a).trans (hEq b).symm

private lemma relToAbsMap_injective_of_contractible {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : ContractibleSpace A) (k : ℕ) :
    Function.Injective (relToAbsMap X A (k + 2)) := by
  haveI : Subsingleton (SingCohomology A (k + 1)) :=
    subsingleton_cohomology_of_contractible_aux hA k
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ LinearMap.ker (relToAbsMap X A (k + 2)) := hx
  rw [← range_connectingMap_eq_ker_relToAbsMap X A (k + 1)] at hmem
  rcases hmem with ⟨y, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]

private def relDiffClass {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (f₀ f₁ : C(X, B)) (A : Set X) (h : ∀ x ∈ A, f₀ x = f₁ x)
    (k : ℕ) (φ : LinearMap.ker (coboundary B (k + 1))) :
    RelSingCohomology X A (k + 1) :=
  Submodule.Quotient.mk ⟨⟨cochainPullback f₁ (k + 1) φ.1 - cochainPullback f₀ (k + 1) φ.1, by
    intro σ hσ
    change φ.1 (f₁.comp σ) - φ.1 (f₀.comp σ) = 0
    have hcomp : f₁.comp σ = f₀.comp σ := by
      ext t; exact (h (σ t) (hσ ⟨t, rfl⟩)).symm
    rw [hcomp, sub_self]⟩, by
    apply Subtype.ext
    change coboundary X (k + 1) (cochainPullback f₁ (k + 1) φ.1 - cochainPullback f₀ (k + 1) φ.1) = 0
    rw [map_sub, coboundary_pullback, coboundary_pullback, φ.2, map_zero, map_zero, sub_self]⟩

private lemma relToAbsMap_relDiffClass {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (f₀ f₁ : C(X, B)) (A : Set X) (h : ∀ x ∈ A, f₀ x = f₁ x)
    (k : ℕ) (φ : LinearMap.ker (coboundary B (k + 1))) :
    relToAbsMap X A (k + 1) (relDiffClass f₀ f₁ A h k φ) =
      cohomologyMap f₁ (k + 1) (toCohomologyClass (k + 1) φ) -
      cohomologyMap f₀ (k + 1) (toCohomologyClass (k + 1) φ) := by
  change toCohomologyClass (k + 1) _ = toCohomologyClass (k + 1) _ - toCohomologyClass (k + 1) _
  rw [← map_sub]; congr 1

private lemma relCohomologyMap_relDiffClass {X Y B : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (f₀ f₁ : C(Y, B)) (A : Set X) (A' : Set Y) (h : ∀ y ∈ A', f₀ y = f₁ y)
    (g : C(X, Y)) (hg : Set.MapsTo g A A')
    (k : ℕ) (φ : LinearMap.ker (coboundary B (k + 1))) :
    relCohomologyMap g hg (k + 1) (relDiffClass f₀ f₁ A' h k φ) =
      relDiffClass (f₀.comp g) (f₁.comp g) A (fun x hx => h (g x) (hg hx)) k φ := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1

private def ballToSphereInvClamped (m : ℕ) : C(Sphere (m + 1), ClosedBall (m + 1)) where
  toFun x :=
    let denom := max (7 / 4 : ℝ) (2 * (1 - x.1 (Fin.last (m + 1))))
    ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i =>
      x.1 i.castSucc / Real.sqrt denom), by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdenom_pos : 0 < denom := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
      rw [Fin.sum_univ_castSucc] at hsum
      have hxy : ∑ i : Fin (m + 1), (x.1 i.castSucc) ^ 2 = 1 - (x.1 (Fin.last (m + 1))) ^ 2 := by
        linarith
      have hnsq : ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (fun i => x.1 i.castSucc / Real.sqrt denom)‖ ^ 2 =
          (1 - (x.1 (Fin.last (m + 1))) ^ 2) / denom := by
        rw [← sum_sq_eq_norm_sq]
        have hterm : ∀ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (fun j => x.1 j.castSucc / Real.sqrt denom)) i) ^ 2 =
            (x.1 i.castSucc) ^ 2 / denom := fun i => by
          simp only [euclid_symm_apply, div_pow, Real.sq_sqrt hdenom_pos.le]
        simp_rw [hterm, ← Finset.sum_div, hxy]
      have hle1 : (1 - (x.1 (Fin.last (m + 1))) ^ 2) / denom ≤ 1 := by
        rw [div_le_one hdenom_pos]
        by_cases hx : x.1 (Fin.last (m + 1)) ≤ 1 / 8
        · have hge : 2 * (1 - x.1 (Fin.last (m + 1))) ≤ denom := le_max_right _ _
          nlinarith [sq_nonneg (x.1 (Fin.last (m + 1)) - 1)]
        · have hge : (7 / 4 : ℝ) ≤ denom := le_max_left _ _
          nlinarith [sq_nonneg (x.1 (Fin.last (m + 1)))]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (fun i => x.1 i.castSucc / Real.sqrt denom))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i => ?_)) _
    refine ((EuclideanSpace.proj i.castSucc).continuous.comp continuous_subtype_val).div ?_ ?_
    · exact Real.continuous_sqrt.comp (continuous_const.max (continuous_const.mul
        (continuous_const.sub ((EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp
          continuous_subtype_val))))
    · intro x; exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))

private lemma norm_sq_ballToSphereInvClamped {m : ℕ} (x : Sphere (m + 1))
    (hx : x.1 (Fin.last (m + 1)) ≤ 1 / 8) :
    ‖(ballToSphereInvClamped m x).1‖ ^ 2 = (1 + x.1 (Fin.last (m + 1))) / 2 := by
  have hdenom : max (7 / 4 : ℝ) (2 * (1 - x.1 (Fin.last (m + 1)))) =
      2 * (1 - x.1 (Fin.last (m + 1))) := max_eq_right (by linarith)
  have hpos : 0 < 2 * (1 - x.1 (Fin.last (m + 1))) := by linarith
  have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
  rw [Fin.sum_univ_castSucc] at hsum
  have hxy : ∑ i : Fin (m + 1), (x.1 i.castSucc) ^ 2 = 1 - (x.1 (Fin.last (m + 1))) ^ 2 := by
    linarith
  rw [← sum_sq_eq_norm_sq]
  have hterm : ∀ i : Fin (m + 1), ((ballToSphereInvClamped m x).1 i) ^ 2 =
      (x.1 i.castSucc) ^ 2 / (2 * (1 - x.1 (Fin.last (m + 1)))) := fun i => by
    change ((x.1 i.castSucc / Real.sqrt (max (7 / 4 : ℝ) (2 * (1 - x.1 (Fin.last (m + 1)))))) ^ 2) = _
    rw [hdenom, div_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm, ← Finset.sum_div, hxy]
  have hne : 1 - x.1 (Fin.last (m + 1)) ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma ballToSphere_ballToSphereInvClamped {m : ℕ} (x : Sphere (m + 1))
    (hx : x.1 (Fin.last (m + 1)) ≤ 1 / 8) :
    ballToSphere m (ballToSphereInvClamped m x) = x := by
  have hnsq := norm_sq_ballToSphereInvClamped x hx
  have hdenom : max (7 / 4 : ℝ) (2 * (1 - x.1 (Fin.last (m + 1)))) =
      2 * (1 - x.1 (Fin.last (m + 1))) := max_eq_right (by linarith)
  have hpos : 0 < 2 * (1 - x.1 (Fin.last (m + 1))) := by linarith
  apply Subtype.ext; ext i
  change (if hi : i.val < m + 1 then
      2 * Real.sqrt (1 - ‖(ballToSphereInvClamped m x).1‖ ^ 2) *
        (ballToSphereInvClamped m x).1 ⟨i.val, hi⟩
    else 2 * ‖(ballToSphereInvClamped m x).1‖ ^ 2 - 1) = x.1 i
  by_cases hi : i.val < m + 1
  · simp only [hi, ↓reduceDIte, hnsq]
    change 2 * Real.sqrt (1 - (1 + x.1 (Fin.last (m + 1))) / 2) *
      (x.1 (⟨i.val, hi⟩ : Fin (m + 1)).castSucc /
        Real.sqrt (max (7 / 4 : ℝ) (2 * (1 - x.1 (Fin.last (m + 1)))))) = x.1 i
    rw [hdenom]
    have hrad : 2 * Real.sqrt (1 - (1 + x.1 (Fin.last (m + 1))) / 2) =
        Real.sqrt (2 * (1 - x.1 (Fin.last (m + 1)))) := by
      have hnn : 0 ≤ 2 * Real.sqrt (1 - (1 + x.1 (Fin.last (m + 1))) / 2) := by positivity
      rw [← Real.sqrt_sq hnn, mul_pow, Real.sq_sqrt (by linarith)]
      congr 1; ring
    have hne : Real.sqrt (2 * (1 - x.1 (Fin.last (m + 1)))) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [hrad, mul_div_cancel₀ _ hne]; rfl
  · simp only [hi, ↓reduceDIte, hnsq]
    have hi_eq : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hi_eq]; ring

private def suspAS (m : ℕ) : Set (Suspension (Sphere (m + 1))) :=
  { z | ∃ x t, z = Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t) ∧
      (-(1 / 2 : ℝ) ≤ x.1 (Fin.last (m + 1)) ∨ (t : ℝ) ≤ 1 / 4 ∨ (3 / 4 : ℝ) ≤ (t : ℝ)) }

private def suspUS (m : ℕ) : Set (Suspension (Sphere (m + 1))) :=
  { z | ∃ x t, z = Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t) ∧
      ((1 / 8 : ℝ) < x.1 (Fin.last (m + 1)) ∨ (t : ℝ) < 1 / 8 ∨ (7 / 8 : ℝ) < (t : ℝ)) }

private lemma suspRel_eq_iff {X : Type} [TopologicalSpace X] {x x' : X} {t t' : unitInterval} :
    Quot.mk (SuspRel (X := X)) (x, t) = Quot.mk (SuspRel (X := X)) (x', t') →
      (x = x' ∧ t = t') ∨ (t = 0 ∧ t' = 0) ∨ (t = 1 ∧ t' = 1) := by
  intro h
  have hrel : Relation.EqvGen (SuspRel (X := X)) (x, t) (x', t') := Quot.eqvGen_exact h
  have hgen : ∀ p q : X × unitInterval, Relation.EqvGen (SuspRel (X := X)) p q →
      (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.2 = 0 ∧ q.2 = 0) ∨ (p.2 = 1 ∧ q.2 = 1) := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      cases hab with
      | zero _ _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | one _ _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | refl _ => exact Or.inl ⟨rfl, rfl⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
      · exact Or.inr (Or.inl ⟨h2.trans h3, h4⟩)
      · exact Or.inr (Or.inr ⟨h2.trans h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h4.symm.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h4⟩)
      · exfalso; exact absurd (congrArg Subtype.val (h2.symm.trans h3)) (by norm_num)
      · exact Or.inr (Or.inr ⟨h1, h4.symm.trans h2⟩)
      · exfalso; exact absurd (congrArg Subtype.val (h2.symm.trans h3)) (by norm_num)
      · exact Or.inr (Or.inr ⟨h1, h4⟩)
  exact hgen (x, t) (x', t') hrel

private def suspFun {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Suspension X, Suspension Y) :=
  ⟨Quot.lift (fun p : X × unitInterval => Quot.mk (SuspRel (X := Y)) (f p.1, p.2))
    (fun _ _ h => by
      cases h with
      | zero _ _ => exact Quot.sound (SuspRel.zero _ _)
      | one _ _ => exact Quot.sound (SuspRel.one _ _)),
    continuous_quot_lift _ (continuous_quot_mk.comp ((f.continuous.comp continuous_fst).prod_mk continuous_snd))⟩

private def suspFun_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) :
    ContinuousMap.Homotopy (suspFun f) (suspFun g) := by
  let raw : C((X × unitInterval) × unitInterval, Suspension Y) :=
    ⟨fun q => Quot.mk (SuspRel (X := Y)) (H (q.2, q.1.1), q.1.2),
      continuous_quot_mk.comp ((H.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))).prod_mk
        (continuous_snd.comp continuous_fst))⟩
  let F : C(Suspension X, C(unitInterval, Suspension Y)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) fun _ _ h => by
      cases h with
      | zero _ _ => ext s; exact Quot.sound (SuspRel.zero _ _)
      | one _ _ => ext s; exact Quot.sound (SuspRel.one _ _),
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  exact
    { toFun := fun p => F p.2 p.1
      continuous_toFun := continuous_eval.comp ((F.continuous.comp continuous_snd).prod_mk continuous_fst)
      map_zero_left := fun z => Quot.inductionOn z fun ⟨x, t⟩ => by
        dsimp only [F, raw, suspFun, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
        rw [H.apply_zero]
      map_one_left := fun z => Quot.inductionOn z fun ⟨x, t⟩ => by
        dsimp only [F, raw, suspFun, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
        rw [H.apply_one] }

private lemma closure_suspUS_subset_interior_suspAS (m : ℕ) :
    closure (suspUS m) ⊆ interior (suspAS m) := by
  let C : Set (Suspension (Sphere (m + 1))) :=
    { z | ∃ x t, z = Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t) ∧
        ((1 / 8 : ℝ) ≤ x.1 (Fin.last (m + 1)) ∨ (t : ℝ) ≤ 1 / 8 ∨ (7 / 8 : ℝ) ≤ (t : ℝ)) }
  let O : Set (Suspension (Sphere (m + 1))) :=
    { z | ∃ x t, z = Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t) ∧
        (-(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)) ∨ (t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < (t : ℝ)) }
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_coinduced]
    have hpre : (Quot.mk (SuspRel (X := Sphere (m + 1)))) ⁻¹' Cᶜ =
        { p : Sphere (m + 1) × unitInterval |
          p.1.1 (Fin.last (m + 1)) < 1 / 8 ∧ 1 / 8 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 7 / 8 } := by
      ext ⟨x, t⟩; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, C]
      constructor
      · intro h; by_contra hnot; apply h; refine ⟨x, t, rfl, ?_⟩; push_neg at hnot
        by_cases h1 : (1 / 8 : ℝ) ≤ x.1 (Fin.last (m + 1))
        · exact Or.inl h1
        · by_cases h2 : (t : ℝ) ≤ 1 / 8
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hnot (lt_of_not_ge h1) (lt_of_not_ge h2)))
      · rintro ⟨h1, h2, h3⟩ ⟨x', t', heq, hc⟩
        rcases suspRel_eq_iff heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hc with hc | hc | hc <;> linarith
        · rw [Set.Icc.coe_zero] at h2; linarith
        · rw [Set.Icc.coe_one] at h3; linarith
    rw [hpre]
    have hlat : Continuous (fun p : Sphere (m + 1) × unitInterval => p.1.1 (Fin.last (m + 1))) :=
      (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun p : Sphere (m + 1) × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (isOpen_lt hlat continuous_const).inter
      ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const))
  have hO_open : IsOpen O := by
    rw [isOpen_coinduced]
    have hpre : (Quot.mk (SuspRel (X := Sphere (m + 1)))) ⁻¹' O =
        { p : Sphere (m + 1) × unitInterval |
          -(1 / 2 : ℝ) < p.1.1 (Fin.last (m + 1)) ∨ (p.2 : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < (p.2 : ℝ) } := by
      ext ⟨x, t⟩; simp only [Set.mem_preimage, Set.mem_setOf_eq, O]
      constructor
      · rintro ⟨x', t', heq, hc⟩
        rcases suspRel_eq_iff heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact Or.inr (Or.inl (by rw [Set.Icc.coe_zero]; norm_num))
        · exact Or.inr (Or.inr (by rw [Set.Icc.coe_one]; norm_num))
      · intro hc; exact ⟨x, t, rfl, hc⟩
    rw [hpre]
    have hlat : Continuous (fun p : Sphere (m + 1) × unitInterval => p.1.1 (Fin.last (m + 1))) :=
      (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun p : Sphere (m + 1) × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (isOpen_lt continuous_const hlat).union
      ((isOpen_lt ht continuous_const).union (isOpen_lt continuous_const ht))
  have hUC : suspUS m ⊆ C := by
    rintro z ⟨x, t, rfl, h⟩
    exact ⟨x, t, rfl, by rcases h with h | h | h; exact Or.inl h.le; exact Or.inr (Or.inl h.le); exact Or.inr (Or.inr h.le)⟩
  have hCO : C ⊆ O := by
    rintro z ⟨x, t, rfl, h⟩
    exact ⟨x, t, rfl, by rcases h with h | h | h; exact Or.inl (by linarith); exact Or.inr (Or.inl (by linarith)); exact Or.inr (Or.inr (by linarith))⟩
  have hOA : O ⊆ suspAS m := by
    rintro z ⟨x, t, rfl, h⟩
    exact ⟨x, t, rfl, by rcases h with h | h | h; exact Or.inl h.le; exact Or.inr (Or.inl h.le); exact Or.inr (Or.inr h.le)⟩
  exact (closure_minimal hUC hC_closed).trans (hCO.trans (interior_maximal hOA hO_open))

/-- Modifying a map `Suspension (Sphere (m + 1)) → B` on the interior disk `lowerDiskEmbed m`
by a map `G` with `G^* ξ ≠ 0` strictly changes its cohomology pullback `F^* ξ`. -/
theorem susp_diff_ne_zero_of_disk_modification {m : ℕ} {B : Type} [TopologicalSpace B]
    (F₀ F₁ G : C(Suspension (Sphere (m + 1)), B))
    (γ : C(Suspension Unit, B))
    (ξ : SingCohomology B (m + 2))
    (hagree : ∀ (x : Sphere (m + 1)) (t : unitInterval),
      (0 ≤ x.1 (Fin.last (m + 1)) ∨ (1 / 2 : ℝ) ≤ ‖(sphereToBall x).1‖) →
        F₀ (Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t)) =
        F₁ (Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t)))
    (hF₀_disk : ∀ (w : ClosedBall (m + 1)) (t : unitInterval),
      F₀ (Quot.mk (SuspRel (X := Sphere (m + 1))) (lowerDiskEmbed m w, t)) =
      γ (Quot.mk (SuspRel (X := Unit)) ((), t)))
    (hF₁_disk : ∀ (w : ClosedBall (m + 1)) (t : unitInterval),
      F₁ (Quot.mk (SuspRel (X := Sphere (m + 1))) (lowerDiskEmbed m w, t)) =
      G (Quot.mk (SuspRel (X := Sphere (m + 1))) (pinchCap m (ballToSphere m w), t)))
    (hG_np : ∀ (t : unitInterval),
      G (Quot.mk (SuspRel (X := Sphere (m + 1))) (northPole (m + 1), t)) =
      γ (Quot.mk (SuspRel (X := Unit)) ((), t)))
    (hG_ne : cohomologyMap G (m + 2) ξ ≠ 0) :
    cohomologyMap F₁ (m + 2) ξ ≠ cohomologyMap F₀ (m + 2) ξ := by
  intro hFeq
  obtain ⟨φ, rfl⟩ : ∃ φ : LinearMap.ker (coboundary B (m + 2)), toCohomologyClass (m + 2) φ = ξ :=
    Quot.exists_rep ξ
  let R := suspReparam (Sphere (m + 1))
  let F₀' : C(Suspension (Sphere (m + 1)), B) := F₀.comp R
  let F₁' : C(Suspension (Sphere (m + 1)), B) := F₁.comp R
  let G' : C(Suspension (Sphere (m + 1)), B) := (G.comp R).comp (suspFun (pinchCap m))
  let γ' : C(Suspension (Sphere (m + 1)), B) :=
    (γ.comp (suspReparam Unit)).comp (suspFun (ContinuousMap.const (Sphere (m + 1)) ()))
  have hF_agree_big : ∀ z ∈ suspABig m, F₀' z = F₁' z := by
    rintro z ⟨x, t, rfl, hx⟩
    change F₀ (Quot.mk (SuspRel (X := Sphere (m + 1))) (x, clamp01 (2 * (t : ℝ) - 1 / 2))) =
      F₁ (Quot.mk (SuspRel (X := Sphere (m + 1))) (x, clamp01 (2 * (t : ℝ) - 1 / 2)))
    rcases hx with h | h | h | h
    · exact hagree x _ (Or.inl h)
    · by_cases h12 : (1 / 2 : ℝ) ≤ ‖(sphereToBall x).1‖
      · exact hagree x _ (Or.inr h12)
      · by_cases hz0 : 0 ≤ x.1 (Fin.last (m + 1))
        · exact hagree x _ (Or.inl hz0)
        · let w : ClosedBall (m + 1) := ⟨(2 : ℝ) • (sphereToBall x).1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith⟩
          have hw_embed : lowerDiskEmbed m w = x := by
            apply Subtype.ext; ext i
            change (if hi : i.val < m + 1 then (1 / 2 : ℝ) * w.1 ⟨i.val, hi⟩
              else -Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2)) = x.1 i
            by_cases hi : i.val < m + 1
            · simp only [hi, ↓reduceDIte, w, PiLp.smul_apply, smul_eq_mul, sphereToBall, euclid_symm_apply]
              rw [show (1 / 2 : ℝ) * (2 * x.1 (⟨i.val, hi⟩ : Fin (m + 1)).castSucc) =
                x.1 (⟨i.val, hi⟩ : Fin (m + 1)).castSucc by ring]
              congr 1
            · simp only [hi, ↓reduceDIte]
              have hi_eq : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
              rw [hi_eq]
              have hnw : ‖w.1‖ ^ 2 = 4 * (1 - (x.1 (Fin.last (m + 1))) ^ 2) := by
                change ‖(2 : ℝ) • (sphereToBall x).1‖ ^ 2 = _
                rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
                have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
                rw [Fin.sum_univ_castSucc] at hsum
                have hsb : ‖(sphereToBall x).1‖ ^ 2 = 1 - (x.1 (Fin.last (m + 1))) ^ 2 := by
                  rw [← sum_sq_eq_norm_sq]
                  have ht : ∀ j : Fin (m + 1), ((sphereToBall x).1 j) ^ 2 = (x.1 j.castSucc) ^ 2 := fun j => by
                    simp [sphereToBall, euclid_symm_apply]
                  simp_rw [ht]; linarith
                rw [hsb]; ring
              rw [hnw, show 1 - (1 / 4 : ℝ) * (4 * (1 - (x.1 (Fin.last (m + 1))) ^ 2)) =
                (x.1 (Fin.last (m + 1))) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hz0), neg_neg]
          rw [← hw_embed, hF₀_disk, hF₁_disk]
          have hlat_ge : -(1 / 2 : ℝ) ≤ (ballToSphere m w).1 (Fin.last (m + 1)) := by
            simp only [ballToSphere, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
              lt_self_iff_false, ↓reduceDIte]
            have hnw : ‖w.1‖ = 2 * ‖(sphereToBall x).1‖ := by
              change ‖(2 : ℝ) • (sphereToBall x).1‖ = _
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith [norm_nonneg (sphereToBall x).1]
          rw [pinchCap_eq_northPole _ hlat_ge, hG_np]
    · rw [clamp01_zero (by linarith), Quot.sound (SuspRel.zero x (northPole (m + 1)))]
      exact hagree (northPole (m + 1)) 0 (Or.inl (by simp [northPole, euclid_symm_apply]))
    · rw [clamp01_one (by linarith), Quot.sound (SuspRel.one x (northPole (m + 1)))]
      exact hagree (northPole (m + 1)) 1 (Or.inl (by simp [northPole, euclid_symm_apply]))
  have hG_agree_AS : ∀ z ∈ suspAS m, γ' z = G' z := by
    rintro z ⟨x, t, rfl, hx⟩
    dsimp only [γ', G', R, suspFun, suspReparam, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.const_apply]
    rcases hx with h | h | h
    · rw [pinchCap_eq_northPole x h, hG_np]
    · rw [clamp01_zero (by linarith), Quot.sound (SuspRel.zero (pinchCap m x) (northPole (m + 1))), hG_np]
    · rw [clamp01_one (by linarith), Quot.sound (SuspRel.one (pinchCap m x) (northPole (m + 1))), hG_np]
  have hδF_zero : relDiffClass F₀' F₁' (suspABig m) hF_agree_big (m + 1) φ = 0 := by
    apply relToAbsMap_injective_of_contractible (contractibleSpace_suspABig m) m
    rw [map_zero, relToAbsMap_relDiffClass]
    have hR : cohomologyMap R (m + 2) = LinearMap.id := by
      rw [← homotopy_invariance (suspReparam_homotopic_id (Sphere (m + 1))).some (m + 2), cohomologyMap_id]
    have hF1' : cohomologyMap F₁' (m + 2) (toCohomologyClass (m + 2) φ) =
        cohomologyMap F₁ (m + 2) (toCohomologyClass (m + 2) φ) := by
      change cohomologyMap (F₁.comp R) (m + 2) _ = _
      rw [cohomologyMap_comp, LinearMap.comp_apply, hR]; rfl
    have hF0' : cohomologyMap F₀' (m + 2) (toCohomologyClass (m + 2) φ) =
        cohomologyMap F₀ (m + 2) (toCohomologyClass (m + 2) φ) := by
      change cohomologyMap (F₀.comp R) (m + 2) _ = _
      rw [cohomologyMap_comp, LinearMap.comp_apply, hR]; rfl
    rw [hF1', hF0', hFeq, sub_self]
  let e_glob : C(Suspension (Sphere (m + 1)), Suspension (Sphere (m + 1))) :=
    suspFun ((lowerDiskEmbed m).comp (ballToSphereInvClamped m))
  let e_loc : C(↑((suspUS m)ᶜ : Set (Suspension (Sphere (m + 1)))), Suspension (Sphere (m + 1))) :=
    e_glob.comp (subtypeIncl ((suspUS m)ᶜ))
  have he_maps : Set.MapsTo e_loc { z : ↑((suspUS m)ᶜ) | (z : Suspension (Sphere (m + 1))) ∈ suspAS m }
      (suspABig m) := by
    rintro ⟨z, hzU⟩ ⟨x, t, rfl, hxA⟩
    have hx_le : x.1 (Fin.last (m + 1)) ≤ 1 / 8 := by
      by_contra hgt; exact hzU ⟨x, t, rfl, Or.inl (lt_of_not_ge hgt)⟩
    refine ⟨lowerDiskEmbed m (ballToSphereInvClamped m x), t, rfl, ?_⟩
    rcases hxA with hlat | ht1 | ht2
    · right; left
      have hnsq := norm_sq_ballToSphereInvClamped x hx_le
      have hsb : ‖(sphereToBall (lowerDiskEmbed m (ballToSphereInvClamped m x))).1‖ ^ 2 =
          (1 / 4 : ℝ) * ‖(ballToSphereInvClamped m x).1‖ ^ 2 := by
        rw [← sum_sq_eq_norm_sq, ← sum_sq_eq_norm_sq]
        have ht : ∀ i : Fin (m + 1),
            ((sphereToBall (lowerDiskEmbed m (ballToSphereInvClamped m x))).1 i) ^ 2 =
            (1 / 4 : ℝ) * ((ballToSphereInvClamped m x).1 i) ^ 2 := fun i => by
          simp only [sphereToBall, lowerDiskEmbed, ContinuousMap.coe_mk, euclid_symm_apply,
            Fin.coe_castSucc, i.isLt, ↓reduceDIte, Fin.eta]; ring
        simp_rw [ht, ← Finset.mul_sum]
      nlinarith [norm_nonneg (sphereToBall (lowerDiskEmbed m (ballToSphereInvClamped m x))).1]
    · exact Or.inr (Or.inr (Or.inl ht1))
    · exact Or.inr (Or.inr (Or.inr ht2))
  have hcomp0 : F₀'.comp e_loc = γ'.comp (subtypeIncl ((suspUS m)ᶜ)) := by
    ext ⟨z, hzU⟩
    rcases Quot.exists_rep z with ⟨⟨x, t⟩, rfl⟩
    dsimp only [F₀', γ', R, e_loc, e_glob, suspFun, suspReparam, subtypeIncl,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    exact hF₀_disk _ _
  have hcomp1 : F₁'.comp e_loc = G'.comp (subtypeIncl ((suspUS m)ᶜ)) := by
    ext ⟨z, hzU⟩
    rcases Quot.exists_rep z with ⟨⟨x, t⟩, rfl⟩
    have hx_le : x.1 (Fin.last (m + 1)) ≤ 1 / 8 := by
      by_contra hgt; exact hzU ⟨x, t, rfl, Or.inl (lt_of_not_ge hgt)⟩
    dsimp only [F₁', G', R, e_loc, e_glob, suspFun, suspReparam, subtypeIncl,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hF₁_disk, ballToSphere_ballToSphereInvClamped x hx_le]
  have hδG_zero : relDiffClass γ' G' (suspAS m) hG_agree_AS (m + 1) φ = 0 := by
    have hexc := (excision (suspUS m) (suspAS m) (closure_suspUS_subset_interior_suspAS m) (m + 2)).1
    apply hexc
    rw [map_zero, relCohomologyMap_relDiffClass]
    have hpull := congrArg (relCohomologyMap e_loc he_maps (m + 2)) hδF_zero
    rw [map_zero, relCohomologyMap_relDiffClass] at hpull
    simpa only [hcomp0, hcomp1] using hpull
  have hG'_eq_γ' : cohomologyMap G' (m + 2) (toCohomologyClass (m + 2) φ) =
      cohomologyMap γ' (m + 2) (toCohomologyClass (m + 2) φ) := by
    have h := congrArg (relToAbsMap (Suspension (Sphere (m + 1))) (suspAS m) (m + 2)) hδG_zero
    rw [map_zero, relToAbsMap_relDiffClass, sub_eq_zero] at h
    exact h
  have hγ'_zero : cohomologyMap γ' (m + 2) (toCohomologyClass (m + 2) φ) = 0 := by
    haveI : Subsingleton (SingCohomology (Suspension Unit) (m + 2)) :=
      subsingleton_cohomology_of_contractible_aux contractibleSpace_suspension_unit (m + 1)
    change cohomologyMap ((γ.comp (suspReparam Unit)).comp _) (m + 2) _ = 0
    rw [cohomologyMap_comp, LinearMap.comp_apply, Subsingleton.elim (cohomologyMap (γ.comp _) _ _) 0, map_zero]
  have hG'_eq_G : cohomologyMap G' (m + 2) (toCohomologyClass (m + 2) φ) =
      cohomologyMap G (m + 2) (toCohomologyClass (m + 2) φ) := by
    have hR : cohomologyMap R (m + 2) = LinearMap.id := by
      rw [← homotopy_invariance (suspReparam_homotopic_id (Sphere (m + 1))).some (m + 2), cohomologyMap_id]
    have hP : cohomologyMap (suspFun (pinchCap m)) (m + 2) = LinearMap.id := by
      have hH := suspFun_homotopy (pinchCap_homotopic_id m).some
      have hid_s : suspFun (ContinuousMap.id (Sphere (m + 1))) = ContinuousMap.id (Suspension (Sphere (m + 1))) := by
        ext z; rcases Quot.exists_rep z with ⟨⟨x, t⟩, rfl⟩; rfl
      rw [← homotopy_invariance hH (m + 2), hid_s, cohomologyMap_id]
    change cohomologyMap ((G.comp R).comp (suspFun (pinchCap m))) (m + 2) _ = _
    rw [cohomologyMap_comp, cohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply, hP, hR]; rfl
  exact hG_ne (by rw [← hG'_eq_G, hG'_eq_γ', hγ'_zero])

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

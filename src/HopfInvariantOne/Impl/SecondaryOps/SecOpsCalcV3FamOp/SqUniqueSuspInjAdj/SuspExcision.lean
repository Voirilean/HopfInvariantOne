import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.HemiAdj
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Suspension Excision Helpers: Disk Embedding, Cap Pinching, and Time Reparametrization

Provides `lowerDiskEmbed`, `pinchCap`, `suspReparam`, and `contractibleSpace_suspension_unit`
for the interior-disk suspension modification lemma.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

noncomputable section

/-- Embed `ClosedBall (m + 1)` onto the lower-hemisphere disk `‖u‖ ≤ 1/2, z ≤ 0` of `Sphere (m + 1)`. -/
def lowerDiskEmbed (m : ℕ) : C(ClosedBall (m + 1), Sphere (m + 1)) where
  toFun w :=
    ⟨(EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun i =>
      if hi : i.val < m + 1 then (1 / 2 : ℝ) * w.1 ⟨i.val, hi⟩
      else -Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2)), by
      rw [mem_sphere_iff_sum_sq, Fin.sum_univ_castSucc]
      have hrad : 0 ≤ 1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2 := by
        nlinarith [norm_le_one_closedBall w, norm_nonneg w.1]
      have h1 : ∑ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
          (fun j => if hj : j.val < m + 1 then (1 / 2 : ℝ) * w.1 ⟨j.val, hj⟩
          else -Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2))) i.castSucc) ^ 2 =
          (1 / 4 : ℝ) * ‖w.1‖ ^ 2 := by
        have hterm : ∀ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
            (fun j => if hj : j.val < m + 1 then (1 / 2 : ℝ) * w.1 ⟨j.val, hj⟩
            else -Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2))) i.castSucc) ^ 2 =
            (1 / 4 : ℝ) * (w.1 i) ^ 2 := fun i => by
          simp only [euclid_symm_apply, Fin.coe_castSucc, i.isLt, ↓reduceDIte, Fin.eta]; ring
        simp_rw [hterm, ← Finset.mul_sum, sum_sq_eq_norm_sq]
      have h2 : (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
          (fun j => if hj : j.val < m + 1 then (1 / 2 : ℝ) * w.1 ⟨j.val, hj⟩
          else -Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2))) (Fin.last (m + 1))) ^ 2 =
          1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2 := by
        simp only [euclid_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, neg_sq,
          Real.sq_sqrt hrad]
      rw [h1, h2]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp
      (continuous_pi fun i => ?_)) _
    by_cases hi : i.val < m + 1
    · simp only [hi, ↓reduceDIte]
      exact continuous_const.mul ((EuclideanSpace.proj (⟨i.val, hi⟩ : Fin (m + 1))).continuous.comp
        continuous_subtype_val)
    · simp only [hi, ↓reduceDIte]
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)))).neg

private def pinchLat (s : unitInterval) (z : ℝ) : ℝ :=
  (1 - (s : ℝ)) * z + (s : ℝ) * min 1 (4 * z + 3)

private def pinchScaleSq (s : unitInterval) (z : ℝ) : ℝ :=
  if z ≤ -(1 / 2 : ℝ) then
    (1 + 3 * (s : ℝ)) * (1 - pinchLat s z) / (1 - z)
  else
    (1 - (s : ℝ)) * (1 + pinchLat s z) / (1 + z)

private lemma continuous_pinchLat : Continuous (fun p : unitInterval × ℝ => pinchLat p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min ((continuous_const.mul continuous_snd).add continuous_const)))

private lemma continuous_pinchScaleSq :
    Continuous (fun p : unitInterval × ℝ => pinchScaleSq p.1 p.2) := by
  refine continuous_piecewise_le continuous_snd continuous_const ?_ ?_ ?_
  · refine ContinuousOn.div ?_ (continuous_const.sub continuous_snd).continuousOn fun p hp => ?_
    · exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousOn.mul
        (continuous_const.sub continuous_pinchLat).continuousOn
    · change p.2 ≤ -(1 / 2 : ℝ) at hp; linarith
  · refine ContinuousOn.div ?_ (continuous_const.add continuous_snd).continuousOn fun p hp => ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.mul
        (continuous_const.add continuous_pinchLat).continuousOn
    · change -(1 / 2 : ℝ) ≤ p.2 at hp; linarith
  · intro ⟨s, z⟩ hz
    dsimp only [Function.comp_apply] at hz
    have hmin : min (1 : ℝ) (4 * z + 3) = 1 := by rw [hz]; norm_num
    dsimp only [pinchLat]
    rw [hmin, hz]; ring

private lemma pinchScaleSq_nonneg (s : unitInterval) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    0 ≤ pinchScaleSq s z := by
  have hs0 := s.2.1; have hs1 := s.2.2
  dsimp only [pinchScaleSq, pinchLat]
  by_cases h : z ≤ -(1 / 2 : ℝ)
  · rw [if_pos h, min_eq_right (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  · rw [if_neg h, min_eq_left (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)

private lemma pinchScaleSq_mul_one_sub_sq (s : unitInterval) (z : ℝ) :
    pinchScaleSq s z * (1 - z ^ 2) = 1 - (pinchLat s z) ^ 2 := by
  dsimp only [pinchScaleSq, pinchLat]
  by_cases h : z ≤ -(1 / 2 : ℝ)
  · rw [if_pos h, min_eq_right (by linarith)]
    have hne : 1 - z ≠ 0 := by linarith
    field_simp [hne]; ring
  · rw [if_neg h, min_eq_left (by linarith)]
    have hne : 1 + z ≠ 0 := by linarith
    field_simp [hne]; ring

private def pinchHomotopyFun (m : ℕ) (p : unitInterval × Sphere (m + 1)) : Sphere (m + 1) :=
  let z := p.2.1 (Fin.last (m + 1))
  ⟨(EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun i =>
    if i.val < m + 1 then
      Real.sqrt (pinchScaleSq p.1 z) * p.2.1 i
    else pinchLat p.1 z), by
    rw [mem_sphere_iff_sum_sq, Fin.sum_univ_castSucc]
    have hsum := (mem_sphere_iff_sum_sq p.2.1).mp p.2.2
    rw [Fin.sum_univ_castSucc] at hsum
    have hxy : ∑ i : Fin (m + 1), (p.2.1 i.castSucc) ^ 2 = 1 - z ^ 2 := by linarith
    have hz_sq : z ^ 2 ≤ 1 := by
      have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1))))
        (fun i _ => sq_nonneg (p.2.1 i.castSucc))
      linarith
    have hz1 : -1 ≤ z := by nlinarith
    have hz2 : z ≤ 1 := by nlinarith
    have h1 : ∑ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
        (fun j => if j.val < m + 1 then
          Real.sqrt (pinchScaleSq p.1 z) * p.2.1 j else pinchLat p.1 z)) i.castSucc) ^ 2 =
        pinchScaleSq p.1 z * (1 - z ^ 2) := by
      have hterm : ∀ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
          (fun j => if j.val < m + 1 then
            Real.sqrt (pinchScaleSq p.1 z) * p.2.1 j else pinchLat p.1 z)) i.castSucc) ^ 2 =
          pinchScaleSq p.1 z * (p.2.1 i.castSucc) ^ 2 := fun i => by
        simp only [euclid_symm_apply, Fin.coe_castSucc, i.isLt, ↓reduceIte, mul_pow,
          Real.sq_sqrt (pinchScaleSq_nonneg p.1 hz1 hz2)]
      simp_rw [hterm, ← Finset.mul_sum, hxy]
    have h2 : (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
        (fun j => if j.val < m + 1 then
          Real.sqrt (pinchScaleSq p.1 z) * p.2.1 j else pinchLat p.1 z)) (Fin.last (m + 1))) ^ 2 =
        (pinchLat p.1 z) ^ 2 := by simp [euclid_symm_apply, Fin.val_last]
    rw [h1, h2, pinchScaleSq_mul_one_sub_sq p.1 z]; ring⟩

private lemma continuous_pinchHomotopyFun (m : ℕ) : Continuous (pinchHomotopyFun m) := by
  refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) _
  have hz : Continuous (fun p : unitInterval × Sphere (m + 1) => p.2.1 (Fin.last (m + 1))) :=
    (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp (continuous_subtype_val.comp continuous_snd)
  by_cases hi : i.val < m + 1
  · simp only [hi, ↓reduceIte]
    exact (Real.continuous_sqrt.comp (continuous_pinchScaleSq.comp (continuous_fst.prod_mk hz))).mul
      ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd))
  · simp only [hi, ↓reduceIte]
    exact continuous_pinchLat.comp (continuous_fst.prod_mk hz)

/-- Cap-pinching map `S^{m+1} → S^{m+1}` collapsing `{x | -1/2 ≤ x_last}` to `northPole`,
homotopic to `id`. -/
def pinchCap (m : ℕ) : C(Sphere (m + 1), Sphere (m + 1)) :=
  ⟨fun x => pinchHomotopyFun m (1, x), (continuous_pinchHomotopyFun m).comp (continuous_const.prod_mk continuous_id)⟩

lemma pinchCap_homotopic_id (m : ℕ) :
    ContinuousMap.Homotopic (ContinuousMap.id (Sphere (m + 1))) (pinchCap m) :=
  ⟨{ toFun := pinchHomotopyFun m
     continuous_toFun := continuous_pinchHomotopyFun m
     map_zero_left := fun x => by
       apply Subtype.ext; ext i
       change (if i.val < m + 1 then
         Real.sqrt (pinchScaleSq 0 (x.1 (Fin.last (m + 1)))) * x.1 i
         else pinchLat 0 (x.1 (Fin.last (m + 1)))) = x.1 i
       have hlat : pinchLat 0 (x.1 (Fin.last (m + 1))) = x.1 (Fin.last (m + 1)) := by
         simp [pinchLat]
       have hsc : pinchScaleSq 0 (x.1 (Fin.last (m + 1))) = 1 := by
         dsimp only [pinchScaleSq]; rw [hlat, Set.Icc.coe_zero]
         split_ifs with h
         · have hne : 1 - x.1 (Fin.last (m + 1)) ≠ 0 := by linarith
           field_simp [hne]
         · have hne : 1 + x.1 (Fin.last (m + 1)) ≠ 0 := by linarith
           field_simp [hne]
       by_cases hi : i.val < m + 1
       · simp only [hi, ↓reduceIte, hsc, Real.sqrt_one, one_mul]
       · simp only [hi, ↓reduceIte, hlat]
         have hi_eq : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
         rw [hi_eq]
     map_one_left := fun _ => rfl }⟩

lemma pinchCap_eq_northPole {m : ℕ} (x : Sphere (m + 1))
    (hx : -(1 / 2 : ℝ) ≤ x.1 (Fin.last (m + 1))) :
    pinchCap m x = northPole (m + 1) := by
  apply Subtype.ext; ext i
  change (if i.val < m + 1 then
    Real.sqrt (pinchScaleSq 1 (x.1 (Fin.last (m + 1)))) * x.1 i
    else pinchLat 1 (x.1 (Fin.last (m + 1)))) = (if i.val < m + 1 then 0 else 1)
  have hlat : pinchLat 1 (x.1 (Fin.last (m + 1))) = 1 := by
    simp [pinchLat, min_eq_left (by linarith : (1 : ℝ) ≤ 4 * x.1 (Fin.last (m + 1)) + 3)]
  have hsc : pinchScaleSq 1 (x.1 (Fin.last (m + 1))) = 0 := by
    dsimp only [pinchScaleSq]; rw [hlat, Set.Icc.coe_one]; split_ifs <;> simp
  by_cases hi : i.val < m + 1 <;> simp [hi, hsc, hlat]

/-- Suspension time-reparametrization `t ↦ clamp01 (2t - 1/2)`, homotopic to `id`. -/
def suspReparam (X : Type) [TopologicalSpace X] : C(Suspension X, Suspension X) :=
  ⟨Quot.lift (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, clamp01 (2 * (p.2 : ℝ) - 1 / 2)))
    (fun _ _ h => by
      cases h with
      | zero x x' =>
        dsimp only
        rw [Set.Icc.coe_zero, show 2 * (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num, clamp01_zero (by norm_num)]
        exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
        dsimp only
        rw [Set.Icc.coe_one, show 2 * (1 : ℝ) - 1 / 2 = 3 / 2 by norm_num, clamp01_one (by norm_num)]
        exact Quot.sound (SuspRel.one x x')),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_fst.prod_mk
      (continuous_clamp01.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))⟩

lemma suspReparam_homotopic_id (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopic (ContinuousMap.id (Suspension X)) (suspReparam X) := by
  let raw : C((X × unitInterval) × unitInterval, Suspension X) :=
    ⟨fun q => Quot.mk (SuspRel (X := X))
      (q.1.1, clamp01 ((1 - (q.2 : ℝ)) * (q.1.2 : ℝ) + (q.2 : ℝ) * (clamp01 (2 * (q.1.2 : ℝ) - 1 / 2) : ℝ))),
      continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_clamp01.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).add
            ((continuous_subtype_val.comp continuous_snd).mul
              (continuous_subtype_val.comp (continuous_clamp01.comp
                ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
                  continuous_const)))))))⟩
  let F : C(Suspension X, C(unitInterval, Suspension X)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) fun _ _ h => by
      cases h with
      | zero x x' =>
        ext s
        change Quot.mk (SuspRel (X := X)) (x, _) = Quot.mk (SuspRel (X := X)) (x', _)
        rw [Set.Icc.coe_zero, show clamp01 (2 * (0 : ℝ) - 1 / 2) = 0 by exact clamp01_zero (by norm_num),
          Set.Icc.coe_zero, mul_zero, mul_zero, add_zero, clamp01_zero le_rfl]
        exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
        ext s
        change Quot.mk (SuspRel (X := X)) (x, _) = Quot.mk (SuspRel (X := X)) (x', _)
        rw [Set.Icc.coe_one, show clamp01 (2 * (1 : ℝ) - 1 / 2) = 1 by exact clamp01_one (by norm_num),
          Set.Icc.coe_one, mul_one, mul_one, show (1 - (s : ℝ)) + (s : ℝ) = 1 by ring, clamp01_one le_rfl]
        exact Quot.sound (SuspRel.one x x'),
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  refine ⟨{ toFun := fun p => F p.2 p.1
            continuous_toFun := continuous_eval.comp ((F.continuous.comp continuous_snd).prod_mk continuous_fst)
            map_zero_left := fun z => Quot.inductionOn z fun ⟨x, t⟩ => by
              dsimp only [F, raw, ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.id_apply]
              rw [Set.Icc.coe_zero]
              congr 2; apply Subtype.ext
              rw [show (1 - (0 : ℝ)) * (t : ℝ) + 0 * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) = (t : ℝ) by ring]
              exact clamp01_of_mem t.2.1 t.2.2
            map_one_left := fun z => Quot.inductionOn z fun ⟨x, t⟩ => by
              dsimp only [F, raw, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
              rw [Set.Icc.coe_one]
              congr 2; apply Subtype.ext
              rw [show (1 - (1 : ℝ)) * (t : ℝ) + 1 * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) =
                (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) by ring]
              exact clamp01_of_mem (clamp01 _).2.1 (clamp01 _).2.2 }⟩

lemma contractibleSpace_suspension_unit : ContractibleSpace (Suspension Unit) := by
  let s0 : Suspension Unit := Quot.mk (SuspRel (X := Unit)) ((), 0)
  let raw : C((Unit × unitInterval) × unitInterval, Suspension Unit) :=
    ⟨fun q => Quot.mk (SuspRel (X := Unit)) ((), clamp01 ((q.2 : ℝ) * (q.1.2 : ℝ))),
      continuous_quot_mk.comp (continuous_const.prod_mk
        (continuous_clamp01.comp ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))⟩
  let F : C(Suspension Unit, C(unitInterval, Suspension Unit)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) fun _ _ h => by
      cases h with
      | zero _ _ => ext s; rfl
      | one _ _ => ext s; rfl,
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  refine ⟨⟨{ toFun := ContinuousMap.const (Suspension Unit) ()
             invFun := ContinuousMap.const Unit s0
             left_inv := ⟨{ toFun := fun p => F p.2 p.1
                            continuous_toFun := continuous_eval.comp
                              ((F.continuous.comp continuous_snd).prod_mk continuous_fst)
                            map_zero_left := fun z => Quot.inductionOn z fun ⟨_, t⟩ => by
                              dsimp only [F, raw, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
                                ContinuousMap.comp_apply, ContinuousMap.const_apply]
                              rw [Set.Icc.coe_zero, zero_mul, clamp01_zero le_rfl]
                            map_one_left := fun z => Quot.inductionOn z fun ⟨u, t⟩ => by
                              cases u
                              dsimp only [F, raw, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
                                ContinuousMap.id_apply]
                              rw [Set.Icc.coe_one, one_mul]
                              congr 2; apply Subtype.ext; exact clamp01_of_mem t.2.1 t.2.2 }⟩
             right_inv := by
               have hEq : (ContinuousMap.const (Suspension Unit) ()).comp (ContinuousMap.const Unit s0) =
                   ContinuousMap.id Unit := by ext _
               rw [hEq] }⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

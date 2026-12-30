import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SuspExcision

/-!
# Contractibility of `suspABig m`

Proves `contractibleSpace_suspABig` via a 3-stage homotopy inside `suspABig m`:
1. Time reparametrization `suspReparam` pushing `t ≤ 1/4` and `t ≥ 3/4` to the poles;
2. Latitude contraction `pushNP` collapsing `{x | -31/32 ≤ x_last}` to `northPole (m + 1)`;
3. Polar segment contraction `[northPole, t] ↦ [northPole, 0]`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

noncomputable section

def suspABig (m : ℕ) : Set (Suspension (Sphere (m + 1))) :=
  { z | ∃ x t, z = Quot.mk (SuspRel (X := Sphere (m + 1))) (x, t) ∧
      (0 ≤ x.1 (Fin.last (m + 1)) ∨ (1 / 4 : ℝ) ≤ ‖(sphereToBall x).1‖ ∨
       (t : ℝ) ≤ 1 / 4 ∨ (3 / 4 : ℝ) ≤ (t : ℝ)) }

private def lat64 (s : unitInterval) (z : ℝ) : ℝ :=
  (1 - (s : ℝ)) * z + (s : ℝ) * min 1 (64 * z + 63)

private def sc64 (s : unitInterval) (z : ℝ) : ℝ :=
  if z ≤ -(31 / 32 : ℝ) then
    (1 + 63 * (s : ℝ)) * (1 - lat64 s z) / (1 - z)
  else
    (1 - (s : ℝ)) * (1 + lat64 s z) / (1 + z)

private lemma continuous_lat64 : Continuous (fun p : unitInterval × ℝ => lat64 p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min ((continuous_const.mul continuous_snd).add continuous_const)))

private lemma continuous_sc64 : Continuous (fun p : unitInterval × ℝ => sc64 p.1 p.2) := by
  refine continuous_piecewise_le continuous_snd continuous_const ?_ ?_ ?_
  · refine ContinuousOn.div ?_ (continuous_const.sub continuous_snd).continuousOn fun p hp => ?_
    · exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousOn.mul
        (continuous_const.sub continuous_lat64).continuousOn
    · change p.2 ≤ -(31 / 32 : ℝ) at hp; linarith
  · refine ContinuousOn.div ?_ (continuous_const.add continuous_snd).continuousOn fun p hp => ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.mul
        (continuous_const.add continuous_lat64).continuousOn
    · change -(31 / 32 : ℝ) ≤ p.2 at hp; linarith
  · intro ⟨s, z⟩ hz
    dsimp only [Function.comp_apply] at hz
    have hmin : min (1 : ℝ) (64 * z + 63) = 1 := by rw [hz]; norm_num
    dsimp only [lat64]; rw [hmin, hz]; ring

private lemma sc64_nonneg (s : unitInterval) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    0 ≤ sc64 s z := by
  have hs0 := s.2.1; have hs1 := s.2.2
  dsimp only [sc64, lat64]
  by_cases h : z ≤ -(31 / 32 : ℝ)
  · rw [if_pos h, min_eq_right (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  · rw [if_neg h, min_eq_left (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)

private lemma sc64_mul_one_sub_sq (s : unitInterval) (z : ℝ) :
    sc64 s z * (1 - z ^ 2) = 1 - (lat64 s z) ^ 2 := by
  dsimp only [sc64, lat64]
  by_cases h : z ≤ -(31 / 32 : ℝ)
  · rw [if_pos h, min_eq_right (by linarith)]
    have hne : 1 - z ≠ 0 := by linarith
    field_simp [hne]; ring
  · rw [if_neg h, min_eq_left (by linarith)]
    have hne : 1 + z ≠ 0 := by linarith
    field_simp [hne]; ring

private def pushNPFun (m : ℕ) (p : unitInterval × Sphere (m + 1)) : Sphere (m + 1) :=
  let z := p.2.1 (Fin.last (m + 1))
  ⟨(EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun i =>
    if i.val < m + 1 then Real.sqrt (sc64 p.1 z) * p.2.1 i else lat64 p.1 z), by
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
        (fun j => if j.val < m + 1 then Real.sqrt (sc64 p.1 z) * p.2.1 j else lat64 p.1 z)) i.castSucc) ^ 2 =
        sc64 p.1 z * (1 - z ^ 2) := by
      have hterm : ∀ i : Fin (m + 1), (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
          (fun j => if j.val < m + 1 then Real.sqrt (sc64 p.1 z) * p.2.1 j else lat64 p.1 z)) i.castSucc) ^ 2 =
          sc64 p.1 z * (p.2.1 i.castSucc) ^ 2 := fun i => by
        simp only [euclid_symm_apply, Fin.coe_castSucc, i.isLt, ↓reduceIte, mul_pow,
          Real.sq_sqrt (sc64_nonneg p.1 hz1 hz2)]
      simp_rw [hterm, ← Finset.mul_sum, hxy]
    have h2 : (((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm
        (fun j => if j.val < m + 1 then Real.sqrt (sc64 p.1 z) * p.2.1 j else lat64 p.1 z)) (Fin.last (m + 1))) ^ 2 =
        (lat64 p.1 z) ^ 2 := by simp [euclid_symm_apply, Fin.val_last]
    rw [h1, h2, sc64_mul_one_sub_sq p.1 z]; ring⟩

private lemma continuous_pushNPFun (m : ℕ) : Continuous (pushNPFun m) := by
  refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) _
  have hz : Continuous (fun p : unitInterval × Sphere (m + 1) => p.2.1 (Fin.last (m + 1))) :=
    (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp (continuous_subtype_val.comp continuous_snd)
  by_cases hi : i.val < m + 1
  · simp only [hi, ↓reduceIte]
    exact (Real.continuous_sqrt.comp (continuous_sc64.comp (continuous_fst.prod_mk hz))).mul
      ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd))
  · simp only [hi, ↓reduceIte]
    exact continuous_lat64.comp (continuous_fst.prod_mk hz)

private lemma norm_sq_sphereToBall {m : ℕ} (x : Sphere (m + 1)) :
    ‖(sphereToBall x).1‖ ^ 2 = 1 - (x.1 (Fin.last (m + 1))) ^ 2 := by
  have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
  rw [Fin.sum_univ_castSucc] at hsum
  rw [← sum_sq_eq_norm_sq]
  have hterm : ∀ i : Fin (m + 1), ((sphereToBall x).1 i) ^ 2 = (x.1 i.castSucc) ^ 2 := fun i => by
    simp [sphereToBall, euclid_symm_apply]
  simp_rw [hterm]; linarith

private lemma pushNPFun_zero {m : ℕ} (x : Sphere (m + 1)) : pushNPFun m (0, x) = x := by
  apply Subtype.ext; ext i
  change (if i.val < m + 1 then Real.sqrt (sc64 0 (x.1 (Fin.last (m + 1)))) * x.1 i
    else lat64 0 (x.1 (Fin.last (m + 1)))) = x.1 i
  have hlat : lat64 0 (x.1 (Fin.last (m + 1))) = x.1 (Fin.last (m + 1)) := by simp [lat64]
  have hsc : sc64 0 (x.1 (Fin.last (m + 1))) = 1 := by
    dsimp only [sc64]; rw [hlat, Set.Icc.coe_zero]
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

private lemma pushNPFun_one_of_ge {m : ℕ} (x : Sphere (m + 1))
    (hx : -(31 / 32 : ℝ) ≤ x.1 (Fin.last (m + 1))) :
    pushNPFun m (1, x) = northPole (m + 1) := by
  apply Subtype.ext; ext i
  change (if i.val < m + 1 then Real.sqrt (sc64 1 (x.1 (Fin.last (m + 1)))) * x.1 i
    else lat64 1 (x.1 (Fin.last (m + 1)))) = (if i.val < m + 1 then 0 else 1)
  have hlat : lat64 1 (x.1 (Fin.last (m + 1))) = 1 := by
    simp [lat64, min_eq_left (by linarith : (1 : ℝ) ≤ 64 * x.1 (Fin.last (m + 1)) + 63)]
  have hsc : sc64 1 (x.1 (Fin.last (m + 1))) = 0 := by
    dsimp only [sc64]; rw [hlat, Set.Icc.coe_one]; split_ifs <;> simp
  by_cases hi : i.val < m + 1 <;> simp [hi, hsc, hlat]

private lemma pushNPFun_preserves_big {m : ℕ} (s : unitInterval) (x : Sphere (m + 1))
    (hx : 0 ≤ x.1 (Fin.last (m + 1)) ∨ (1 / 4 : ℝ) ≤ ‖(sphereToBall x).1‖) :
    0 ≤ (pushNPFun m (s, x)).1 (Fin.last (m + 1)) ∨
      (1 / 4 : ℝ) ≤ ‖(sphereToBall (pushNPFun m (s, x))).1‖ := by
  have hlat_eq : (pushNPFun m (s, x)).1 (Fin.last (m + 1)) = lat64 s (x.1 (Fin.last (m + 1))) := by
    simp [pushNPFun, euclid_symm_apply, Fin.val_last]
  have hge31 : -(31 / 32 : ℝ) ≤ x.1 (Fin.last (m + 1)) := by
    rcases hx with h | h
    · linarith
    · have hsq := norm_sq_sphereToBall x
      nlinarith [norm_nonneg (sphereToBall x).1]
  have hlat_val : lat64 s (x.1 (Fin.last (m + 1))) = (1 - (s : ℝ)) * x.1 (Fin.last (m + 1)) + (s : ℝ) := by
    dsimp only [lat64]; rw [min_eq_left (by linarith), mul_one]
  by_cases h0 : 0 ≤ (pushNPFun m (s, x)).1 (Fin.last (m + 1))
  · exact Or.inl h0
  · right
    have hneg : lat64 s (x.1 (Fin.last (m + 1))) < 0 := by linarith
    have hge_x : x.1 (Fin.last (m + 1)) ≤ lat64 s (x.1 (Fin.last (m + 1))) := by
      rw [hlat_val]; have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
      rw [Fin.sum_univ_castSucc] at hsum
      have hx_le1 : x.1 (Fin.last (m + 1)) ≤ 1 := by
        have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1))))
          (fun i _ => sq_nonneg (x.1 i.castSucc))
        nlinarith
      nlinarith [s.2.1]
    have hx_neg : x.1 (Fin.last (m + 1)) < 0 := by linarith
    have h14 : (1 / 4 : ℝ) ≤ ‖(sphereToBall x).1‖ := hx.resolve_left (not_le.mpr hx_neg)
    have hsq1 := norm_sq_sphereToBall x
    have hsq2 := norm_sq_sphereToBall (pushNPFun m (s, x))
    rw [hlat_eq] at hsq2
    nlinarith [norm_nonneg (sphereToBall (pushNPFun m (s, x))).1]

lemma contractibleSpace_suspABig (m : ℕ) : ContractibleSpace (suspABig m) := by
  let a0 : suspABig m := ⟨Quot.mk (SuspRel (X := Sphere (m + 1))) (northPole (m + 1), 0),
    ⟨northPole (m + 1), 0, rfl, Or.inl (by simp [northPole, euclid_symm_apply])⟩⟩
  -- Stage 1: suspReparam homotopic to id inside suspABig m
  let raw1 : C((Sphere (m + 1) × unitInterval) × unitInterval, Suspension (Sphere (m + 1))) :=
    ⟨fun q => Quot.mk (SuspRel (X := Sphere (m + 1)))
      (q.1.1, clamp01 ((1 - (q.2 : ℝ)) * (q.1.2 : ℝ) + (q.2 : ℝ) * (clamp01 (2 * (q.1.2 : ℝ) - 1 / 2) : ℝ))),
      continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_clamp01.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).add
            ((continuous_subtype_val.comp continuous_snd).mul
              (continuous_subtype_val.comp (continuous_clamp01.comp
                ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
                  continuous_const)))))))⟩
  let F1 : C(Suspension (Sphere (m + 1)), C(unitInterval, Suspension (Sphere (m + 1)))) :=
    ⟨Quot.lift (ContinuousMap.curry raw1) fun _ _ h => by
      cases h with
      | zero x x' =>
        ext s; change Quot.mk (SuspRel (X := Sphere (m + 1))) (x, _) = Quot.mk (SuspRel (X := Sphere (m + 1))) (x', _)
        rw [Set.Icc.coe_zero, show clamp01 (2 * (0 : ℝ) - 1 / 2) = 0 by exact clamp01_zero (by norm_num),
          Set.Icc.coe_zero, mul_zero, mul_zero, add_zero, clamp01_zero le_rfl]
        exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
        ext s; change Quot.mk (SuspRel (X := Sphere (m + 1))) (x, _) = Quot.mk (SuspRel (X := Sphere (m + 1))) (x', _)
        rw [Set.Icc.coe_one, show clamp01 (2 * (1 : ℝ) - 1 / 2) = 1 by exact clamp01_one (by norm_num),
          Set.Icc.coe_one, mul_one, mul_one, show (1 - (s : ℝ)) + (s : ℝ) = 1 by ring, clamp01_one le_rfl]
        exact Quot.sound (SuspRel.one x x'),
      continuous_quot_lift _ (ContinuousMap.curry raw1).continuous⟩
  have h1_mem : ∀ (s : unitInterval) (a : suspABig m), F1 a.1 s ∈ suspABig m := by
    intro s ⟨z, x, t, hz, hx⟩
    subst hz
    dsimp only [F1, raw1, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
    refine ⟨x, clamp01 ((1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ)), rfl, ?_⟩
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · right; right; left
      have hc : clamp01 (2 * (t : ℝ) - 1 / 2) = 0 := clamp01_zero (by linarith)
      rw [hc, Set.Icc.coe_zero, mul_zero, add_zero]
      have hle : (1 - (s : ℝ)) * (t : ℝ) ≤ 1 / 4 := by nlinarith [s.2.1, s.2.2, t.2.1]
      have hge : 0 ≤ (1 - (s : ℝ)) * (t : ℝ) := mul_nonneg (by linarith [s.2.2]) t.2.1
      rw [clamp01_of_mem hge (by linarith)]; exact hle
    · right; right; right
      have hc : clamp01 (2 * (t : ℝ) - 1 / 2) = 1 := clamp01_one (by linarith)
      rw [hc, Set.Icc.coe_one, mul_one]
      have hge : 3 / 4 ≤ (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) := by nlinarith [s.2.1, s.2.2, t.2.2]
      have hle : (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) ≤ 1 := by nlinarith [s.2.1, s.2.2, t.2.2]
      rw [clamp01_of_mem (by linarith) hle]; exact hge
  -- Stage 2: pushNPFun on suspension
  let raw2 : C((Sphere (m + 1) × unitInterval) × unitInterval, Suspension (Sphere (m + 1))) :=
    ⟨fun q => Quot.mk (SuspRel (X := Sphere (m + 1))) (pushNPFun m (q.2, q.1.1), q.1.2),
      continuous_quot_mk.comp (((continuous_pushNPFun m).comp
        (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))).prod_mk
        (continuous_snd.comp continuous_fst))⟩
  let F2 : C(Suspension (Sphere (m + 1)), C(unitInterval, Suspension (Sphere (m + 1)))) :=
    ⟨Quot.lift (ContinuousMap.curry raw2) fun _ _ h => by
      cases h with
      | zero x x' => ext s; exact Quot.sound (SuspRel.zero _ _)
      | one x x' => ext s; exact Quot.sound (SuspRel.one _ _),
      continuous_quot_lift _ (ContinuousMap.curry raw2).continuous⟩
  have h2_mem : ∀ (s : unitInterval) (a : suspABig m), F2 (suspReparam (Sphere (m + 1)) a.1) s ∈ suspABig m := by
    intro s ⟨z, x, t, hz, hx⟩
    subst hz
    dsimp only [F2, raw2, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
    refine ⟨pushNPFun m (s, x), clamp01 (2 * (t : ℝ) - 1 / 2), rfl, ?_⟩
    rcases hx with hx | hx | hx | hx
    · rcases pushNPFun_preserves_big s x (Or.inl hx) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases pushNPFun_preserves_big s x (Or.inr hx) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · right; right; left; rw [clamp01_zero (by linarith)]; norm_num
    · right; right; right; rw [clamp01_one (by linarith)]; norm_num
  -- Stage 3: contract polar segment [northPole, t] to a0
  let raw3 : C((Sphere (m + 1) × unitInterval) × unitInterval, Suspension (Sphere (m + 1))) :=
    ⟨fun q => Quot.mk (SuspRel (X := Sphere (m + 1)))
      (northPole (m + 1), clamp01 ((1 - (q.2 : ℝ)) * (q.1.2 : ℝ))),
      continuous_quot_mk.comp (continuous_const.prod_mk
        (continuous_clamp01.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))⟩
  let F3 : C(Suspension (Sphere (m + 1)), C(unitInterval, Suspension (Sphere (m + 1)))) :=
    ⟨Quot.lift (ContinuousMap.curry raw3) fun _ _ h => by
      cases h with
      | zero _ _ => ext s; rfl
      | one _ _ => ext s; rfl,
      continuous_quot_lift _ (ContinuousMap.curry raw3).continuous⟩
  have h3_mem : ∀ (s : unitInterval) (a : suspABig m), F3 (suspReparam (Sphere (m + 1)) a.1) s ∈ suspABig m := by
    intro s ⟨z, x, t, hz, _⟩; subst hz
    dsimp only [F3, raw3, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
    exact ⟨northPole (m + 1), _, rfl, Or.inl (by simp [northPole, euclid_symm_apply])⟩
  have hF1_one : ∀ a : suspABig m, F1 a.1 1 = suspReparam (Sphere (m + 1)) a.1 := by
    rintro ⟨z, x, t, rfl, _⟩
    dsimp only [F1, raw1, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
    rw [Set.Icc.coe_one]; congr 2; apply Subtype.ext
    rw [show (1 - (1 : ℝ)) * (t : ℝ) + 1 * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) =
      (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) by ring]
    exact clamp01_of_mem (clamp01 _).2.1 (clamp01 _).2.2
  let g1 : C(suspABig m, suspABig m) :=
    ⟨fun a => ⟨suspReparam (Sphere (m + 1)) a.1, hF1_one a ▸ h1_mem 1 a⟩,
      Continuous.subtype_mk ((suspReparam (Sphere (m + 1))).continuous.comp continuous_subtype_val) _⟩
  let g2 : C(suspABig m, suspABig m) :=
    ⟨fun a => ⟨F2 (suspReparam (Sphere (m + 1)) a.1) 1, h2_mem 1 a⟩,
      Continuous.subtype_mk ((continuous_eval.comp
        ((F2.continuous.comp ((suspReparam (Sphere (m + 1))).continuous.comp continuous_subtype_val)).prod_mk
          continuous_const))) _⟩
  have hH1 : ContinuousMap.Homotopic (ContinuousMap.id (suspABig m)) g1 :=
    ⟨{ toFun := fun p => ⟨F1 p.2.1 p.1, h1_mem p.1 p.2⟩
       continuous_toFun := Continuous.subtype_mk
         (continuous_eval.comp ((F1.continuous.comp (continuous_subtype_val.comp continuous_snd)).prod_mk continuous_fst)) _
       map_zero_left := fun ⟨z, hz⟩ => by
         rcases hz with ⟨x, t, rfl, _⟩
         apply Subtype.ext
         dsimp only [F1, raw1, ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.id_apply]
         rw [Set.Icc.coe_zero]; congr 2; apply Subtype.ext
         rw [show (1 - (0 : ℝ)) * (t : ℝ) + 0 * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) = (t : ℝ) by ring]
         exact clamp01_of_mem t.2.1 t.2.2
       map_one_left := fun ⟨z, hz⟩ => by
         rcases hz with ⟨x, t, rfl, _⟩
         apply Subtype.ext
         dsimp only [g1, F1, raw1, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
         rw [Set.Icc.coe_one]; congr 2; apply Subtype.ext
         rw [show (1 - (1 : ℝ)) * (t : ℝ) + 1 * (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) =
           (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) by ring]
         exact clamp01_of_mem (clamp01 _).2.1 (clamp01 _).2.2 }⟩
  have hH2 : ContinuousMap.Homotopic g1 g2 :=
    ⟨{ toFun := fun p => ⟨F2 (suspReparam (Sphere (m + 1)) p.2.1) p.1, h2_mem p.1 p.2⟩
       continuous_toFun := Continuous.subtype_mk
         (continuous_eval.comp ((F2.continuous.comp ((suspReparam (Sphere (m + 1))).continuous.comp
           (continuous_subtype_val.comp continuous_snd))).prod_mk continuous_fst)) _
       map_zero_left := fun ⟨z, hz⟩ => by
         rcases hz with ⟨x, t, rfl, _⟩
         apply Subtype.ext
         dsimp only [g1, F2, raw2, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
         rw [pushNPFun_zero]
       map_one_left := fun _ => rfl }⟩
  have hH3 : ContinuousMap.Homotopic g2 (ContinuousMap.const (suspABig m) a0) :=
    ⟨{ toFun := fun p => ⟨F3 (suspReparam (Sphere (m + 1)) p.2.1) p.1, h3_mem p.1 p.2⟩
       continuous_toFun := Continuous.subtype_mk
         (continuous_eval.comp ((F3.continuous.comp ((suspReparam (Sphere (m + 1))).continuous.comp
           (continuous_subtype_val.comp continuous_snd))).prod_mk continuous_fst)) _
       map_zero_left := fun ⟨z, hz⟩ => by
         rcases hz with ⟨x, t, rfl, hx⟩
         apply Subtype.ext
         dsimp only [g2, F2, raw2, F3, raw3, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
         rw [Set.Icc.coe_zero, sub_zero, one_mul]
         have hcl : clamp01 (clamp01 (2 * (t : ℝ) - 1 / 2) : ℝ) = clamp01 (2 * (t : ℝ) - 1 / 2) :=
           Subtype.ext (clamp01_of_mem (clamp01 _).2.1 (clamp01 _).2.2)
         rw [hcl]
         rcases hx with h | h | h | h
         · rw [pushNPFun_one_of_ge x (by linarith)]
         · have hsq := norm_sq_sphereToBall x
           rw [pushNPFun_one_of_ge x (by nlinarith [norm_nonneg (sphereToBall x).1])]
         · rw [clamp01_zero (by linarith)]; exact Quot.sound (SuspRel.zero _ _)
         · rw [clamp01_one (by linarith)]; exact Quot.sound (SuspRel.one _ _)
       map_one_left := fun ⟨z, hz⟩ => by
         rcases hz with ⟨x, t, rfl, _⟩
         apply Subtype.ext
         dsimp only [a0, F3, raw3, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
           ContinuousMap.const_apply]
         rw [Set.Icc.coe_one, sub_self, zero_mul, clamp01_zero le_rfl] }⟩
  refine ⟨⟨{ toFun := ContinuousMap.const (suspABig m) ()
             invFun := ContinuousMap.const Unit a0
             left_inv := (hH1.trans (hH2.trans hH3)).symm
             right_inv := by
               have hEq : (ContinuousMap.const (suspABig m) ()).comp (ContinuousMap.const Unit a0) =
                   ContinuousMap.id Unit := by ext _
               rw [hEq] }⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

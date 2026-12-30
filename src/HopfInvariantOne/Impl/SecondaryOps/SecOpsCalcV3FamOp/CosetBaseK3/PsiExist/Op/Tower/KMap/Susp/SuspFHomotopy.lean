import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj

/-!
# Homotopy factorization of `suspF` via basepoint-change conjugation

Given `epsK : Σ K → K'` sending poles and the basepoint arc over `e₀` to `e₁`, a family of
connecting paths `Q(s, ·)` from `b₁` to `epsK [b₀, s]`, and a basepoint path `α : Path e₀ b₀`,
proves that the 3-segment suspension map `suspF_map : Σ Ω(K, b₀) → Ω(K', b₁)` is homotopic to
`(loopConj R₀) ∘ suspF_base ∘ suspMap (loopConj α)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspFHomotopy

open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj

/-- Two-segment path join on `unitInterval`. -/
noncomputable def pathJoin {Y : Type*} (p q : unitInterval → Y) (u : unitInterval) : Y :=
  if (u : ℝ) ≤ 1 / 2 then p (clamp01 (2 * (u : ℝ)))
  else q (clamp01 (2 * (u : ℝ) - 1))

lemma pathJoin_zero {Y : Type*} (p q : unitInterval → Y) : pathJoin p q 0 = p 0 := by
  unfold pathJoin
  rw [if_pos (by change (0 : ℝ) ≤ 1 / 2; norm_num)]
  congr 1; apply Subtype.ext; simp [clamp01]

lemma pathJoin_one {Y : Type*} (p q : unitInterval → Y) : pathJoin p q 1 = q 1 := by
  unfold pathJoin
  rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
  congr 1; apply Subtype.ext; simp [clamp01]; norm_num

lemma continuous_pathJoin {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {p q : Z × unitInterval → Y}
    (hp : Continuous p) (hq : Continuous q)
    (hmatch : ∀ z, p (z, 1) = q (z, 0)) :
    Continuous (fun z : Z × unitInterval => pathJoin (fun u => p (z.1, u)) (fun u => q (z.1, u)) z.2) := by
  unfold pathJoin
  have ht : Continuous (fun z : Z × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le
    (hp.comp (continuous_fst.prod_mk (continuous_clamp01.comp (continuous_const.mul ht))))
    (hq.comp (continuous_fst.prod_mk
      (continuous_clamp01.comp ((continuous_const.mul ht).sub continuous_const))))
    ht continuous_const ?_
  intro z hz
  have h1 : clamp01 (2 * (z.2 : ℝ)) = 1 := clamp01_eq_one_of_ge (by linarith)
  have h0 : clamp01 (2 * (z.2 : ℝ) - 1) = 0 := clamp01_eq_zero_of_le (by linarith)
  dsimp only
  rw [h1, h0, hmatch]

/-- Helper constructing a continuous map `Σ Ω(K, b₀) → Ω(K', b₁)` from a symmetric 3-segment
connecting family `A : unitInterval × unitInterval → K'`. -/
noncomputable def seg3SymmMap {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    {b₀ : K} {b₁ e₁ : K'} (epsK : C(Suspension K, K'))
    (heps0 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 0)) = e₁)
    (heps1 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 1)) = e₁)
    (A : unitInterval × unitInterval → K') (hA_cont : Continuous A)
    (hA0 : ∀ s, A (s, 0) = b₁)
    (hA1 : ∀ s, A (s, 1) = epsK (Quot.mk (SuspRel (X := K)) (b₀, s))) :
    C(Suspension (BasedLoop K b₀), BasedLoop K' b₁) :=
  { toFun := Quot.lift
      (fun p : BasedLoop K b₀ × unitInterval =>
        (⟨⟨fun t => seg3 (fun u => A (p.2, u))
            (fun u => epsK (Quot.mk (SuspRel (X := K)) (p.1.1 u, p.2)))
            (fun u => A (p.2, unitInterval.symm u)) t, by
          have hc := continuous_seg3 (A := Unit)
            (f₁ := fun q => A (p.2, q.2))
            (f₂ := fun q => epsK (Quot.mk (SuspRel (X := K)) (p.1.1 q.2, p.2)))
            (f₃ := fun q => A (p.2, unitInterval.symm q.2))
            (hA_cont.comp (continuous_const.prod_mk continuous_snd))
            (epsK.continuous.comp (continuous_quot_mk.comp
              ((p.1.1.continuous.comp continuous_snd).prod_mk continuous_const)))
            (hA_cont.comp (continuous_const.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))
            (fun _ => by dsimp only; rw [hA1, p.1.2.1])
            (fun _ => by dsimp only; rw [p.1.2.2, unitInterval.symm_zero, hA1])
          exact hc.comp ((continuous_const (y := ())).prod_mk continuous_id)⟩,
         ⟨by simp only [ContinuousMap.coe_mk, seg3_zero, hA0],
          by simp only [ContinuousMap.coe_mk, seg3_one, unitInterval.symm_one, hA0]⟩⟩ : BasedLoop K' b₁))
      (by
        intro a b hab
        cases hab with
        | zero γ₁ γ₂ =>
          apply Subtype.ext; apply ContinuousMap.ext; intro t
          simp only [ContinuousMap.coe_mk]
          congr 1; funext u; rw [heps0, heps0]
        | one γ₁ γ₂ =>
          apply Subtype.ext; apply ContinuousMap.ext; intro t
          simp only [ContinuousMap.coe_mk]
          congr 1; funext u; rw [heps1, heps1])
    continuous_toFun := by
      apply continuous_quot_lift
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact continuous_seg3 (A := BasedLoop K b₀ × unitInterval)
        (f₁ := fun q => A (q.1.2, q.2))
        (f₂ := fun q => epsK (Quot.mk (SuspRel (X := K)) (q.1.1.1 q.2, q.1.2)))
        (f₃ := fun q => A (q.1.2, unitInterval.symm q.2))
        (hA_cont.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))
        (epsK.continuous.comp (continuous_quot_mk.comp
          ((ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)).prod_mk
            (continuous_snd.comp continuous_fst))))
        (hA_cont.comp ((continuous_snd.comp continuous_fst).prod_mk
          (unitInterval.continuous_symm.comp continuous_snd)))
        (fun z => by dsimp only; rw [hA1, z.1.2.1])
        (fun z => by dsimp only; rw [z.1.2.2, unitInterval.symm_zero, hA1]) }

/-- A continuous 1-parameter family of symmetric connecting paths induces a homotopy between
the `0`-slice and `1`-slice `seg3SymmMap`s. -/
noncomputable def seg3SymmHomotopy {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    {b₀ : K} {b₁ e₁ : K'} (epsK : C(Suspension K, K'))
    (heps0 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 0)) = e₁)
    (heps1 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 1)) = e₁)
    (A : unitInterval × unitInterval × unitInterval → K') (hA_cont : Continuous A)
    (hA0 : ∀ lam s, A (lam, s, 0) = b₁)
    (hA1 : ∀ lam s, A (lam, s, 1) = epsK (Quot.mk (SuspRel (X := K)) (b₀, s))) :
    ContinuousMap.Homotopy
      (seg3SymmMap epsK heps0 heps1 (fun q => A (0, q))
        (hA_cont.comp (continuous_const.prod_mk continuous_id)) (hA0 0) (hA1 0))
      (seg3SymmMap epsK heps0 heps1 (fun q => A (1, q))
        (hA_cont.comp (continuous_const.prod_mk continuous_id)) (hA0 1) (hA1 1)) :=
  { toFun := fun q =>
      seg3SymmMap epsK heps0 heps1 (fun r => A (q.1, r))
        (hA_cont.comp (continuous_const.prod_mk continuous_id)) (hA0 q.1) (hA1 q.1) q.2
    continuous_toFun := by
      have hswap : Continuous (fun q : Suspension (BasedLoop K b₀) × unitInterval =>
          seg3SymmMap epsK heps0 heps1 (fun r => A (q.2, r))
            (hA_cont.comp (continuous_const.prod_mk continuous_id)) (hA0 q.2) (hA1 q.2) q.1) := by
        apply SqUniqueEMExist.Susp.continuous_of_quot_prod_id
        refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
        exact continuous_seg3 (A := (BasedLoop K b₀ × unitInterval) × unitInterval)
          (f₁ := fun q => A (q.1.2, q.1.1.2, q.2))
          (f₂ := fun q => epsK (Quot.mk (SuspRel (X := K)) (q.1.1.1.1 q.2, q.1.1.2)))
          (f₃ := fun q => A (q.1.2, q.1.1.2, unitInterval.symm q.2))
          (hA_cont.comp ((continuous_snd.comp continuous_fst).prod_mk
            ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)))
          (epsK.continuous.comp (continuous_quot_mk.comp
            ((ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prod_mk
                continuous_snd)).prod_mk
              (continuous_snd.comp (continuous_fst.comp continuous_fst)))))
          (hA_cont.comp ((continuous_snd.comp continuous_fst).prod_mk
            ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk
              (unitInterval.continuous_symm.comp continuous_snd))))
          (fun z => by dsimp only; rw [hA1, z.1.1.2.1])
          (fun z => by dsimp only; rw [z.1.1.2.2, unitInterval.symm_zero, hA1])
      exact hswap.comp continuous_swap
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }

/-- Piecewise-linear reparametrization matching the 5-segment breakpoints
`0, 1/6, 1/3, 2/3, 5/6, 1` to `0, 1/3, 4/9, 5/9, 2/3, 1`. -/
private noncomputable def reparam5 (t : unitInterval) : unitInterval :=
  if (t : ℝ) ≤ 1 / 6 then clamp01 (2 * (t : ℝ))
  else if (t : ℝ) ≤ 1 / 3 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 2 / 9)
  else if (t : ℝ) ≤ 2 / 3 then clamp01 ((1 / 3 : ℝ) * (t : ℝ) + 1 / 3)
  else if (t : ℝ) ≤ 5 / 6 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 1 / 9)
  else clamp01 (2 * (t : ℝ) - 1)

private lemma reparam5_zero : reparam5 0 = 0 := by
  unfold reparam5
  rw [if_pos (by change (0 : ℝ) ≤ 1 / 6; norm_num)]
  apply Subtype.ext; simp [clamp01]

private lemma reparam5_one : reparam5 1 = 1 := by
  unfold reparam5
  rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 6); norm_num),
      if_neg (by change ¬((1 : ℝ) ≤ 1 / 3); norm_num),
      if_neg (by change ¬((1 : ℝ) ≤ 2 / 3); norm_num),
      if_neg (by change ¬((1 : ℝ) ≤ 5 / 6); norm_num)]
  apply Subtype.ext; simp [clamp01]; norm_num

private lemma continuous_reparam5 : Continuous reparam5 := by
  unfold reparam5
  have ht : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have h4 : Continuous (fun t : unitInterval =>
      if (t : ℝ) ≤ 5 / 6 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 1 / 9)
      else clamp01 (2 * (t : ℝ) - 1)) :=
    Continuous.if_le
      (continuous_clamp01.comp ((continuous_const.mul ht).add continuous_const))
      (continuous_clamp01.comp ((continuous_const.mul ht).sub continuous_const))
      ht continuous_const (fun t h => by congr 1; linarith)
  have h3 : Continuous (fun t : unitInterval =>
      if (t : ℝ) ≤ 2 / 3 then clamp01 ((1 / 3 : ℝ) * (t : ℝ) + 1 / 3)
      else if (t : ℝ) ≤ 5 / 6 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 1 / 9)
      else clamp01 (2 * (t : ℝ) - 1)) :=
    Continuous.if_le
      (continuous_clamp01.comp ((continuous_const.mul ht).add continuous_const))
      h4 ht continuous_const (fun t h => by rw [if_pos (by linarith)]; congr 1; linarith)
  have h2 : Continuous (fun t : unitInterval =>
      if (t : ℝ) ≤ 1 / 3 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 2 / 9)
      else if (t : ℝ) ≤ 2 / 3 then clamp01 ((1 / 3 : ℝ) * (t : ℝ) + 1 / 3)
      else if (t : ℝ) ≤ 5 / 6 then clamp01 ((2 / 3 : ℝ) * (t : ℝ) + 1 / 9)
      else clamp01 (2 * (t : ℝ) - 1)) :=
    Continuous.if_le
      (continuous_clamp01.comp ((continuous_const.mul ht).add continuous_const))
      h3 ht continuous_const (fun t h => by rw [if_pos (by linarith)]; congr 1; linarith)
  exact Continuous.if_le
    (continuous_clamp01.comp (continuous_const.mul ht))
    h2 ht continuous_const (fun t h => by rw [if_pos (by linarith)]; congr 1; linarith)

private lemma reparam5_seg3_eq {Y : Type*} (p q r : unitInterval → Y) (hpq : p 1 = q 0)
    (t : unitInterval) :
    seg3 (pathJoin p q) r (fun u => pathJoin p q (unitInterval.symm u)) t =
      seg3 p (seg3 q r (fun u => q (unitInterval.symm u))) (fun u => p (unitInterval.symm u))
        (reparam5 t) := by
  by_cases h1 : (t : ℝ) ≤ 1 / 6
  · have hφ : (reparam5 t : ℝ) = 2 * (t : ℝ) := by
      unfold reparam5; rw [if_pos h1]
      change max 0 (min 1 (2 * (t : ℝ))) = 2 * (t : ℝ)
      rw [min_eq_right (by linarith [t.2.1]), max_eq_right (by linarith [t.2.1])]
    have h3t : (clamp01 (3 * (t : ℝ)) : ℝ) = 3 * (t : ℝ) := by
      change max 0 (min 1 (3 * (t : ℝ))) = 3 * (t : ℝ)
      rw [min_eq_right (by linarith [t.2.1]), max_eq_right (by linarith [t.2.1])]
    unfold seg3 pathJoin; dsimp only
    rw [if_pos (by linarith : (t : ℝ) ≤ 1 / 3),
        if_pos (by rw [h3t]; linarith),
        if_pos (by rw [hφ]; linarith)]
    congr 1; apply Subtype.ext; rw [h3t, hφ]; congr 1; ring
  · by_cases h2 : (t : ℝ) ≤ 1 / 3
    · have hφ : (reparam5 t : ℝ) = (2 / 3 : ℝ) * (t : ℝ) + 2 / 9 := by
        unfold reparam5; rw [if_neg h1, if_pos h2]
        change max 0 (min 1 _) = _
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have h3t : (clamp01 (3 * (t : ℝ)) : ℝ) = 3 * (t : ℝ) := by
        change max 0 (min 1 (3 * (t : ℝ))) = 3 * (t : ℝ)
        rw [min_eq_right (by linarith [t.2.1]), max_eq_right (by linarith [t.2.1])]
      have hmid : (clamp01 (3 * (reparam5 t : ℝ) - 1) : ℝ) = 2 * (t : ℝ) - 1 / 3 := by
        rw [hφ]; change max 0 (min 1 _) = _
        have heq : 3 * ((2 / 3 : ℝ) * (t : ℝ) + 2 / 9) - 1 = 2 * (t : ℝ) - 1 / 3 := by ring
        rw [heq, min_eq_right (by linarith), max_eq_right (by linarith)]
      unfold seg3 pathJoin; dsimp only
      rw [if_pos h2, if_neg (by rw [h3t]; linarith),
          if_neg (by rw [hφ]; linarith), if_pos (by rw [hφ]; linarith),
          if_pos (by rw [hmid]; linarith)]
      congr 1; apply Subtype.ext; rw [h3t, hmid]; congr 1; ring
    · by_cases h3 : (t : ℝ) ≤ 2 / 3
      · have hφ : (reparam5 t : ℝ) = (1 / 3 : ℝ) * (t : ℝ) + 1 / 3 := by
          unfold reparam5; rw [if_neg h1, if_neg h2, if_pos h3]
          change max 0 (min 1 _) = _
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hmid : (clamp01 (3 * (reparam5 t : ℝ) - 1) : ℝ) = (t : ℝ) := by
          rw [hφ]; change max 0 (min 1 _) = _
          have heq : 3 * ((1 / 3 : ℝ) * (t : ℝ) + 1 / 3) - 1 = (t : ℝ) := by ring
          rw [heq, min_eq_right t.2.2, max_eq_right t.2.1]
        unfold seg3; dsimp only
        rw [if_neg h2, if_pos h3,
            if_neg (by rw [hφ]; linarith), if_pos (by rw [hφ]; linarith),
            if_neg (by rw [hmid]; linarith), if_pos (by rw [hmid]; linarith)]
        congr 1; apply Subtype.ext; rw [hmid]
      · by_cases h4 : (t : ℝ) ≤ 5 / 6
        · have hφ : (reparam5 t : ℝ) = (2 / 3 : ℝ) * (t : ℝ) + 1 / 9 := by
            unfold reparam5; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            change max 0 (min 1 _) = _
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have hmid : (clamp01 (3 * (reparam5 t : ℝ) - 1) : ℝ) = 2 * (t : ℝ) - 2 / 3 := by
            rw [hφ]; change max 0 (min 1 _) = _
            have heq : 3 * ((2 / 3 : ℝ) * (t : ℝ) + 1 / 9) - 1 = 2 * (t : ℝ) - 2 / 3 := by ring
            rw [heq, min_eq_right (by linarith), max_eq_right (by linarith)]
          have h3t2 : (clamp01 (3 * (t : ℝ) - 2) : ℝ) = 3 * (t : ℝ) - 2 := by
            change max 0 (min 1 _) = _
            rw [min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]
          have hsym : ((unitInterval.symm (clamp01 (3 * (t : ℝ) - 2)) : unitInterval) : ℝ) =
              3 - 3 * (t : ℝ) := by
            change 1 - (clamp01 (3 * (t : ℝ) - 2) : ℝ) = _; rw [h3t2]; ring
          unfold seg3 pathJoin; dsimp only
          rw [if_neg h2, if_neg h3]
          by_cases h56 : (t : ℝ) = 5 / 6
          · rw [if_pos (by rw [hsym]; linarith),
                if_neg (by rw [hφ]; linarith), if_pos (by rw [hφ]; linarith),
                if_neg (by rw [hmid]; linarith), if_neg (by rw [hmid]; linarith)]
            have hL : clamp01 (2 * ((unitInterval.symm (clamp01 (3 * (t : ℝ) - 2)) : unitInterval) : ℝ)) = 1 :=
              clamp01_eq_one_of_ge (by rw [hsym]; linarith)
            have hR : clamp01 (3 * (clamp01 (3 * (reparam5 t : ℝ) - 1) : ℝ) - 2) = 1 :=
              clamp01_eq_one_of_ge (by rw [hmid]; linarith)
            rw [hL, hR, unitInterval.symm_one]
            exact hpq
          · rw [if_neg (by rw [hsym]; linarith [lt_of_le_of_ne h4 h56]),
                if_neg (by rw [hφ]; linarith), if_pos (by rw [hφ]; linarith),
                if_neg (by rw [hmid]; linarith), if_neg (by rw [hmid]; linarith)]
            congr 1; apply Subtype.ext
            change (clamp01 _ : ℝ) = 1 - (clamp01 _ : ℝ)
            rw [hsym, hmid]
            have hA : (clamp01 (2 * (3 - 3 * (t : ℝ)) - 1) : ℝ) = 5 - 6 * (t : ℝ) := by
              change max 0 (min 1 _) = _
              have heq : 2 * (3 - 3 * (t : ℝ)) - 1 = 5 - 6 * (t : ℝ) := by ring
              rw [heq, min_eq_right (by linarith), max_eq_right (by linarith)]
            have hB : (clamp01 (3 * (2 * (t : ℝ) - 2 / 3) - 2) : ℝ) = 6 * (t : ℝ) - 4 := by
              change max 0 (min 1 _) = _
              have heq : 3 * (2 * (t : ℝ) - 2 / 3) - 2 = 6 * (t : ℝ) - 4 := by ring
              rw [heq, min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hA, hB]; ring
        · have hφ : (reparam5 t : ℝ) = 2 * (t : ℝ) - 1 := by
            unfold reparam5; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
            change max 0 (min 1 _) = _
            rw [min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]
          have h3t2 : (clamp01 (3 * (t : ℝ) - 2) : ℝ) = 3 * (t : ℝ) - 2 := by
            change max 0 (min 1 _) = _
            rw [min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]
          have hsym : ((unitInterval.symm (clamp01 (3 * (t : ℝ) - 2)) : unitInterval) : ℝ) =
              3 - 3 * (t : ℝ) := by
            change 1 - (clamp01 (3 * (t : ℝ) - 2) : ℝ) = _; rw [h3t2]; ring
          unfold seg3 pathJoin; dsimp only
          rw [if_neg h2, if_neg h3, if_pos (by rw [hsym]; linarith),
              if_neg (by rw [hφ]; linarith), if_neg (by rw [hφ]; linarith)]
          congr 1; apply Subtype.ext
          change (clamp01 _ : ℝ) = 1 - (clamp01 _ : ℝ)
          rw [hsym, hφ]
          have hA : (clamp01 (2 * (3 - 3 * (t : ℝ))) : ℝ) = 6 - 6 * (t : ℝ) := by
            change max 0 (min 1 _) = _
            have heq : 2 * (3 - 3 * (t : ℝ)) = 6 - 6 * (t : ℝ) := by ring
            rw [heq, min_eq_right (by linarith), max_eq_right (by linarith [t.2.2])]
          have hB : (clamp01 (3 * (2 * (t : ℝ) - 1) - 2) : ℝ) = 6 * (t : ℝ) - 5 := by
            change max 0 (min 1 _) = _
            have heq : 3 * (2 * (t : ℝ) - 1) - 2 = 6 * (t : ℝ) - 5 := by ring
            rw [heq, min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]
          rw [hA, hB]; ring

/-- Main factorization homotopy: `seg3SymmMap ... Q` is homotopic to
`(loopConj R₀).comp (suspF_base.comp (suspMap (loopConj α)))`. -/
theorem suspF_homotopic_conj {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    {b₀ e₀ : K} {b₁ e₁ : K'} (epsK : C(Suspension K, K'))
    (heps0 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 0)) = e₁)
    (heps1 : ∀ y, epsK (Quot.mk (SuspRel (X := K)) (y, 1)) = e₁)
    (heps_base : ∀ s, epsK (Quot.mk (SuspRel (X := K)) (e₀, s)) = e₁)
    (Q : unitInterval × unitInterval → K') (hQ_cont : Continuous Q)
    (hQ0 : ∀ s, Q (s, 0) = b₁)
    (hQ1 : ∀ s, Q (s, 1) = epsK (Quot.mk (SuspRel (X := K)) (b₀, s)))
    (α : Path e₀ b₀)
    (suspF_base : C(Suspension (BasedLoop K e₀), BasedLoop K' e₁))
    (hsuspF_base : ∀ (δ : BasedLoop K e₀) (s t : unitInterval),
      (suspF_base (Quot.mk (SuspRel (X := BasedLoop K e₀)) (δ, s))).1 t =
        epsK (Quot.mk (SuspRel (X := K)) (δ.1 t, s))) :
    let R₀ : Path b₁ e₁ :=
      { toFun := fun u => Q (0, u)
        continuous_toFun := hQ_cont.comp (continuous_const.prod_mk continuous_id)
        source' := hQ0 0
        target' := (hQ1 0).trans (heps0 b₀) }
    ContinuousMap.Homotopic
      (seg3SymmMap epsK heps0 heps1 Q hQ_cont hQ0 hQ1)
      ((loopConj R₀).comp (suspF_base.comp (suspMap (loopConj α)))) := by
  intro R₀
  have hlam : Continuous (fun q : unitInterval × unitInterval × unitInterval => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun q : unitInterval × unitInterval × unitInterval => (q.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  -- Step 1a: Q(s, u) ≃ Q(s, clamp01 (2u))
  let H1a := seg3SymmHomotopy (b₀ := b₀) epsK heps0 heps1
    (fun q => Q (q.2.1, clamp01 ((1 + (q.1 : ℝ)) * (q.2.2 : ℝ))))
    (hQ_cont.comp ((continuous_fst.comp continuous_snd).prod_mk
      (continuous_clamp01.comp ((continuous_const.add hlam).mul hu))))
    (fun lam s => by
      dsimp only
      have h0 : clamp01 ((1 + (lam : ℝ)) * ((0 : unitInterval) : ℝ)) = 0 := by
        apply Subtype.ext; simp [clamp01]
      rw [h0, hQ0])
    (fun lam s => by
      dsimp only
      have h1 : clamp01 ((1 + (lam : ℝ)) * ((1 : unitInterval) : ℝ)) = 1 :=
        clamp01_eq_one_of_ge (by change 1 ≤ (1 + (lam : ℝ)) * 1; linarith [lam.2.1])
      rw [h1, hQ1])
  -- Step 1b: Q(s, clamp01 (2u)) ≃ pathJoin R₀ (fun v => epsK [b₀, v * s])
  let H1b := seg3SymmHomotopy (b₀ := b₀) epsK heps0 heps1
    (fun q => pathJoin
      (fun v => Q (clamp01 ((1 - (q.1 : ℝ)) * (q.2.1 : ℝ)), v))
      (fun v => epsK (Quot.mk (SuspRel (X := K))
        (b₀, clamp01 (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (v : ℝ)) * (q.2.1 : ℝ))))) q.2.2)
    (by
      have hc := continuous_pathJoin (Z := unitInterval × unitInterval)
        (p := fun q => Q (clamp01 ((1 - (q.1.1 : ℝ)) * (q.1.2 : ℝ)), q.2))
        (q := fun q => epsK (Quot.mk (SuspRel (X := K))
          (b₀, clamp01 (((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) * (q.2 : ℝ)) * (q.1.2 : ℝ)))))
        (hQ_cont.comp ((continuous_clamp01.comp
          ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prod_mk continuous_snd))
        (epsK.continuous.comp (continuous_quot_mk.comp (continuous_const.prod_mk
          (continuous_clamp01.comp
            (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                (continuous_subtype_val.comp continuous_snd))).mul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))))
        (fun z => by
          dsimp only; rw [hQ1]; congr 3; apply Subtype.ext; simp [clamp01])
      exact hc.comp ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
        (continuous_snd.comp continuous_snd)))
    (fun lam s => by dsimp only; rw [pathJoin_zero, hQ0])
    (fun lam s => by
      dsimp only; rw [pathJoin_one]; congr 3; apply Subtype.ext
      change max 0 (min 1 (((1 - (lam : ℝ)) + (lam : ℝ) * 1) * (s : ℝ))) = (s : ℝ)
      have heq : ((1 - (lam : ℝ)) + (lam : ℝ) * 1) * (s : ℝ) = (s : ℝ) := by ring
      rw [heq, min_eq_right s.2.2, max_eq_right s.2.1])
  -- Step 2a: pathJoin R₀ (fun v => epsK [b₀, v * s]) ≃ pathJoin R₀ (fun v => epsK [α v, v * s])
  let H2a := seg3SymmHomotopy (b₀ := b₀) epsK heps0 heps1
    (fun q => pathJoin R₀
      (fun v => epsK (Quot.mk (SuspRel (X := K))
        (α (clamp01 ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (v : ℝ))),
         clamp01 ((v : ℝ) * (q.2.1 : ℝ))))) q.2.2)
    (by
      have hc := continuous_pathJoin (Z := unitInterval × unitInterval)
        (p := fun q => R₀ q.2)
        (q := fun q => epsK (Quot.mk (SuspRel (X := K))
          (α (clamp01 ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) * (q.2 : ℝ))),
           clamp01 ((q.2 : ℝ) * (q.1.2 : ℝ)))))
        (R₀.continuous.comp continuous_snd)
        (epsK.continuous.comp (continuous_quot_mk.comp
          ((α.continuous.comp (continuous_clamp01.comp
            ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                (continuous_subtype_val.comp continuous_snd))))).prod_mk
            (continuous_clamp01.comp
              ((continuous_subtype_val.comp continuous_snd).mul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))))
        (fun z => by
          dsimp only
          have h0 : clamp01 (((0 : unitInterval) : ℝ) * (z.2 : ℝ)) = 0 := by
            apply Subtype.ext; simp [clamp01]
          rw [R₀.target, h0, heps0])
      exact hc.comp ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
        (continuous_snd.comp continuous_snd)))
    (fun lam s => by dsimp only; rw [pathJoin_zero, R₀.source])
    (fun lam s => by
      dsimp only; rw [pathJoin_one]
      have h1 : clamp01 ((1 - (lam : ℝ)) + (lam : ℝ) * ((1 : unitInterval) : ℝ)) = 1 :=
        clamp01_eq_one_of_ge (by change 1 ≤ (1 - (lam : ℝ)) + (lam : ℝ) * 1; linarith)
      have hs1 : clamp01 (((1 : unitInterval) : ℝ) * (s : ℝ)) = s := by
        apply Subtype.ext; change max 0 (min 1 (1 * (s : ℝ))) = (s : ℝ)
        rw [one_mul, min_eq_right s.2.2, max_eq_right s.2.1]
      rw [h1, α.target, hs1])
  -- Step 2b: pathJoin R₀ (fun v => epsK [α v, v * s]) ≃ pathJoin R₀ (fun v => epsK [α v, s])
  let H2b := seg3SymmHomotopy (b₀ := b₀) epsK heps0 heps1
    (fun q => pathJoin R₀
      (fun v => epsK (Quot.mk (SuspRel (X := K))
        (α v, clamp01 (((1 - (q.1 : ℝ)) * (v : ℝ) + (q.1 : ℝ)) * (q.2.1 : ℝ))))) q.2.2)
    (by
      have hc := continuous_pathJoin (Z := unitInterval × unitInterval)
        (p := fun q => R₀ q.2)
        (q := fun q => epsK (Quot.mk (SuspRel (X := K))
          (α q.2, clamp01 (((1 - (q.1.1 : ℝ)) * (q.2 : ℝ) + (q.1.1 : ℝ)) * (q.1.2 : ℝ)))))
        (R₀.continuous.comp continuous_snd)
        (epsK.continuous.comp (continuous_quot_mk.comp
          ((α.continuous.comp continuous_snd).prod_mk
            (continuous_clamp01.comp
              ((((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                (continuous_subtype_val.comp continuous_snd)).add
                (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))))
        (fun z => by dsimp only; rw [R₀.target, α.source, heps_base])
      exact hc.comp ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
        (continuous_snd.comp continuous_snd)))
    (fun lam s => by dsimp only; rw [pathJoin_zero, R₀.source])
    (fun lam s => by
      dsimp only; rw [pathJoin_one, α.target]
      have hs1 : clamp01 (((1 - (lam : ℝ)) * ((1 : unitInterval) : ℝ) + (lam : ℝ)) * (s : ℝ)) = s := by
        apply Subtype.ext; change max 0 (min 1 (((1 - (lam : ℝ)) * 1 + (lam : ℝ)) * (s : ℝ))) = (s : ℝ)
        have heq : ((1 - (lam : ℝ)) * 1 + (lam : ℝ)) * (s : ℝ) = (s : ℝ) := by ring
        rw [heq, min_eq_right s.2.2, max_eq_right s.2.1]
      rw [hs1])
  -- Step 3: reparametrize the 5-segment loop via `reparam5`
  let fH3_0 : C(Suspension (BasedLoop K b₀), BasedLoop K' b₁) :=
    seg3SymmMap epsK heps0 heps1
      (fun q => pathJoin R₀ (fun v => epsK (Quot.mk (SuspRel (X := K)) (α v, q.1))) q.2)
      (continuous_pathJoin (Z := unitInterval)
        (p := fun q => R₀ q.2)
        (q := fun q => epsK (Quot.mk (SuspRel (X := K)) (α q.2, q.1)))
        (R₀.continuous.comp continuous_snd)
        (epsK.continuous.comp (continuous_quot_mk.comp
          ((α.continuous.comp continuous_snd).prod_mk continuous_fst)))
        (fun s => by dsimp only; rw [R₀.target, α.source, heps_base]))
      (fun s => by dsimp only; rw [pathJoin_zero, R₀.source])
      (fun s => by dsimp only; rw [pathJoin_one, α.target])
  let fRhs : C(Suspension (BasedLoop K b₀), BasedLoop K' b₁) :=
    (loopConj R₀).comp (suspF_base.comp (suspMap (loopConj α)))
  let H3 : ContinuousMap.Homotopy fH3_0 fRhs :=
    { toFun := fun q =>
        ⟨⟨fun t => (fRhs q.2).1 (clamp01 ((1 - (q.1 : ℝ)) * (reparam5 t : ℝ) + (q.1 : ℝ) * (t : ℝ))),
          (fRhs q.2).1.continuous.comp (continuous_clamp01.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_reparam5)).add
              (continuous_const.mul continuous_subtype_val)))⟩,
         ⟨by
            have h0 : clamp01 ((1 - (q.1 : ℝ)) * (reparam5 0 : ℝ) + (q.1 : ℝ) * ((0 : unitInterval) : ℝ)) = 0 := by
              rw [reparam5_zero]; apply Subtype.ext; simp [clamp01]
            change (fRhs q.2).1 _ = b₁; rw [h0, (fRhs q.2).2.1],
          by
            have h1 : clamp01 ((1 - (q.1 : ℝ)) * (reparam5 1 : ℝ) + (q.1 : ℝ) * ((1 : unitInterval) : ℝ)) = 1 := by
              rw [reparam5_one]; apply Subtype.ext
              change max 0 (min 1 ((1 - (q.1 : ℝ)) * 1 + (q.1 : ℝ) * 1)) = 1
              have heq : (1 - (q.1 : ℝ)) * 1 + (q.1 : ℝ) * 1 = 1 := by ring
              rw [heq]; norm_num
            change (fRhs q.2).1 _ = b₁; rw [h1, (fRhs q.2).2.2]⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (fRhs.continuous.comp (continuous_snd.comp continuous_fst))).prod_mk
            (continuous_clamp01.comp
              (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                (continuous_subtype_val.comp (continuous_reparam5.comp continuous_snd))).add
                ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                  (continuous_subtype_val.comp continuous_snd)))))
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, s⟩ => ?_
        apply Subtype.ext; ext t; dsimp only [fH3_0, fRhs, ContinuousMap.comp_apply]
        have hc : clamp01 ((1 - ((0 : unitInterval) : ℝ)) * (reparam5 t : ℝ) +
            ((0 : unitInterval) : ℝ) * (t : ℝ)) = reparam5 t := by
          apply Subtype.ext; change max 0 (min 1 ((1 - 0) * (reparam5 t : ℝ) + 0 * (t : ℝ))) = _
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [min_eq_right (reparam5 t).2.2, max_eq_right (reparam5 t).2.1]
        change ((loopConj R₀) (suspF_base ((suspMap (loopConj α)) (Quot.mk SuspRel (γ, s))))).1
            (clamp01 ((1 - ((0 : unitInterval) : ℝ)) * (reparam5 t : ℝ) +
              ((0 : unitInterval) : ℝ) * (t : ℝ))) = _
        rw [hc]
        symm
        dsimp only [seg3SymmMap, suspMap, ContinuousMap.coe_mk]
        change seg3 (fun u => pathJoin R₀ (fun v => epsK (Quot.mk (SuspRel (X := K)) (α v, s))) u)
            (fun u => epsK (Quot.mk (SuspRel (X := K)) (γ.1 u, s)))
            (fun u => pathJoin R₀ (fun v => epsK (Quot.mk (SuspRel (X := K)) (α v, s))) (unitInterval.symm u)) t =
          seg3 (fun u => R₀ u) (fun u => (suspF_base (Quot.mk _ (loopConj α γ, s))).1 u)
            (fun u => R₀ (unitInterval.symm u)) (reparam5 t)
        have hmid : (fun u : unitInterval => (suspF_base (Quot.mk _ (loopConj α γ, s))).1 u) =
            seg3 (fun v => epsK (Quot.mk (SuspRel (X := K)) (α v, s)))
              (fun v => epsK (Quot.mk (SuspRel (X := K)) (γ.1 v, s)))
              (fun v => epsK (Quot.mk (SuspRel (X := K)) (α (unitInterval.symm v), s))) := by
          funext u; rw [hsuspF_base]
          change epsK (Quot.mk _ (seg3 α γ.1 (fun v => α (unitInterval.symm v)) u, s)) = _
          unfold seg3; split_ifs <;> rfl
        rw [hmid]
        exact reparam5_seg3_eq R₀ (fun v => epsK (Quot.mk (SuspRel (X := K)) (α v, s)))
          (fun v => epsK (Quot.mk (SuspRel (X := K)) (γ.1 v, s)))
          (by dsimp only; rw [R₀.target, α.source, heps_base]) t
      map_one_left := fun z => by
        apply Subtype.ext; ext t; dsimp only
        have hc : clamp01 ((1 - ((1 : unitInterval) : ℝ)) * (reparam5 t : ℝ) +
            ((1 : unitInterval) : ℝ) * (t : ℝ)) = t := by
          apply Subtype.ext; change max 0 (min 1 ((1 - 1) * (reparam5 t : ℝ) + 1 * (t : ℝ))) = (t : ℝ)
          simp only [sub_self, zero_mul, one_mul, zero_add]
          rw [min_eq_right t.2.2, max_eq_right t.2.1]
        change (fRhs z).1 (clamp01 ((1 - ((1 : unitInterval) : ℝ)) * (reparam5 t : ℝ) +
          ((1 : unitInterval) : ℝ) * (t : ℝ))) = (fRhs z).1 t
        rw [hc] }
  -- Stitch H1a, H1b, H2a, H2b, H3 via exact endpoint equalities
  have seg3_eq : ∀ {A B : unitInterval × unitInterval → K'}
      {hAc : Continuous A} {hA0 : ∀ s, A (s, 0) = b₁}
      {hA1 : ∀ s, A (s, 1) = epsK (Quot.mk (SuspRel (X := K)) (b₀, s))}
      {hBc : Continuous B} {hB0 : ∀ s, B (s, 0) = b₁}
      {hB1 : ∀ s, B (s, 1) = epsK (Quot.mk (SuspRel (X := K)) (b₀, s))},
      (∀ s u, A (s, u) = B (s, u)) →
      seg3SymmMap epsK heps0 heps1 A hAc hA0 hA1 =
        seg3SymmMap epsK heps0 heps1 B hBc hB0 hB1 := by
    intro A B hAc hA0 hA1 hBc hB0 hB1 hAB
    apply ContinuousMap.ext; intro z; refine Quot.inductionOn z fun ⟨γ, s⟩ => ?_
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    dsimp only [seg3SymmMap, ContinuousMap.coe_mk]
    congr 1 <;> (funext u; exact hAB s _)
  have glue : ∀ {f g h : C(Suspension (BasedLoop K b₀), BasedLoop K' b₁)},
      f = g → ContinuousMap.Homotopy g h → ContinuousMap.Homotopic f h :=
    fun hfg H => hfg ▸ ⟨H⟩
  have hcl : ∀ x : unitInterval, clamp01 (x : ℝ) = x :=
    fun x => Subtype.ext (by simp [clamp01, min_eq_right x.2.2, max_eq_right x.2.1])
  have h1a := glue (seg3_eq (hAc := hQ_cont) (hA0 := hQ0) (hA1 := hQ1) (fun s u => by
    dsimp only; congr 2; apply Subtype.ext; simp [clamp01, min_eq_right u.2.2, max_eq_right u.2.1])) H1a
  have h1b := h1a.trans (glue (seg3_eq (fun s u => by
    dsimp only; unfold pathJoin
    have hs0 : clamp01 ((1 - ((0 : unitInterval) : ℝ)) * (s : ℝ)) = s := by
      apply Subtype.ext; simp [clamp01, min_eq_right s.2.2, max_eq_right s.2.1]
    split_ifs with h
    · rw [hs0]; congr 2; apply Subtype.ext
      change (clamp01 ((1 + 1) * (u : ℝ)) : ℝ) = (clamp01 (2 * (u : ℝ)) : ℝ)
      congr 1; ring
    · have h1 : clamp01 ((1 + ((1 : unitInterval) : ℝ)) * (u : ℝ)) = 1 :=
        clamp01_eq_one_of_ge (by change 1 ≤ (1 + 1) * (u : ℝ); linarith)
      have hs' : ∀ x : ℝ, clamp01 (((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * x) * (s : ℝ)) = s :=
        fun x => Subtype.ext (by simp [clamp01, min_eq_right s.2.2, max_eq_right s.2.1])
      dsimp only; rw [h1, hQ1, hs'])) H1b)
  have h2a := h1b.trans (glue (seg3_eq (fun s u => by
    dsimp only; unfold pathJoin; split_ifs
    · have h0 : clamp01 ((1 - ((1 : unitInterval) : ℝ)) * (s : ℝ)) = 0 := by
        apply Subtype.ext; simp [clamp01]
      dsimp only; rw [h0]; rfl
    · have h1 : ∀ x : ℝ, clamp01 ((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * x) = 1 :=
        fun x => Subtype.ext (by simp [clamp01])
      dsimp only; rw [h1, α.target]; congr 3; apply Subtype.ext; simp [clamp01])) H2a)
  have h2b := h2a.trans (glue (seg3_eq (fun s u => by
    dsimp only; unfold pathJoin; split_ifs
    · rfl
    · dsimp only; congr 3
      · congr 1; apply Subtype.ext
        simp [clamp01, min_eq_right (clamp01 (2 * (u : ℝ) - 1)).2.2, max_eq_right (clamp01 (2 * (u : ℝ) - 1)).2.1]
      · apply Subtype.ext; simp [clamp01])) H2b)
  exact h2b.trans (glue (seg3_eq (fun s u => by
    dsimp only; unfold pathJoin; split_ifs
    · rfl
    · dsimp only; congr 3; apply Subtype.ext
      simp [clamp01, min_eq_right s.2.2, max_eq_right s.2.1])) H3)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspFHomotopy

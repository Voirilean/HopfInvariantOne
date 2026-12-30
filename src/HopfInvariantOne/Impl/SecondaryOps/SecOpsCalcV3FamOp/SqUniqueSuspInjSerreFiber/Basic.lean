import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.SuspSphereHomeo

/-!
# Path-Loop Fiber Connectivity (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_FIBER`)

Proves `PathFiberConnectedStatement`: if `B` is `n`-connected (`n ≥ 1`), then
`PathFiber B b₀ b₁` is `(n - 1)`-connected for all `b₀, b₁ : B`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

private noncomputable def clamp01 (r : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one r

private lemma continuous_clamp01 : Continuous clamp01 :=
  @continuous_projIcc ℝ _ 0 1 zero_le_one _ _

private lemma clamp01_eq_zero {r : ℝ} (hr : r ≤ 0) : clamp01 r = 0 :=
  Set.projIcc_of_le_left zero_le_one hr

private lemma clamp01_eq_one {r : ℝ} (hr : 1 ≤ r) : clamp01 r = 1 :=
  Set.projIcc_of_right_le zero_le_one hr

private lemma clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    clamp01 r = ⟨r, ⟨h0, h1⟩⟩ :=
  Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩

/-- Reparametrization of `PathFiber B b₀ b₁` pausing on `[0, 1/3]` and `[2/3, 1]`. -/
private noncomputable def reparamPath {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    (α : PathFiber B b₀ b₁) : PathFiber B b₀ b₁ :=
  ⟨⟨⟨fun u : unitInterval => α.1.1 (clamp01 (3 * (u : ℝ) - 1)),
     α.1.1.continuous.comp (continuous_clamp01.comp
       ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
    by
      change α.1.1 (clamp01 (3 * (0 : ℝ) - 1)) = b₀
      rw [clamp01_eq_zero (by norm_num)]
      exact α.1.2⟩,
   by
     change α.1.1 (clamp01 (3 * (1 : ℝ) - 1)) = b₁
     rw [clamp01_eq_one (by norm_num)]
     exact α.2⟩

private noncomputable def reparamMap {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    {m : ℕ} (f : C(Sphere m, PathFiber B b₀ b₁)) : C(Sphere m, PathFiber B b₀ b₁) where
  toFun x := reparamPath (f x)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    let F : C(Sphere m × unitInterval, B) :=
      ⟨fun p => (f p.1).1.1 (clamp01 (3 * (p.2 : ℝ) - 1)), by
        have hev : Continuous (fun q : C(unitInterval, B) × unitInterval => q.1 q.2) :=
          continuous_eval
        have h1 : Continuous (fun p : Sphere m × unitInterval => (f p.1).1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp (f.continuous.comp continuous_fst))
        have h2 : Continuous (fun p : Sphere m × unitInterval => clamp01 (3 * (p.2 : ℝ) - 1)) :=
          continuous_clamp01.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
        exact hev.comp (h1.prod_mk h2)⟩
    exact (ContinuousMap.curry F).continuous

/-- Any continuous map `f : Sphere m → PathFiber B b₀ b₁` is homotopic to `reparamMap f`. -/
private noncomputable def homotopyToReparam {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    {m : ℕ} (f : C(Sphere m, PathFiber B b₀ b₁)) :
    ContinuousMap.Homotopy f (reparamMap f) where
  toFun := fun p =>
    ⟨⟨⟨fun u : unitInterval =>
        (f p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * (u : ℝ) + (p.1 : ℝ) * (3 * (u : ℝ) - 1))),
       (f p.2).1.1.continuous.comp (continuous_clamp01.comp
         ((continuous_const.mul continuous_subtype_val).add
           (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))))⟩,
      by
        change (f p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * 0 + (p.1 : ℝ) * (3 * 0 - 1))) = b₀
        have hp : 0 ≤ (p.1 : ℝ) := p.1.2.1
        rw [clamp01_eq_zero (by linarith)]
        exact (f p.2).1.2⟩,
     by
       change (f p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * (3 * 1 - 1))) = b₁
       have hp : 0 ≤ (p.1 : ℝ) := p.1.2.1
       rw [clamp01_eq_one (by linarith)]
       exact (f p.2).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    let F : C((unitInterval × Sphere m) × unitInterval, B) :=
      ⟨fun q => (f q.1.2).1.1
          (clamp01 ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ) + (q.1.1 : ℝ) * (3 * (q.2 : ℝ) - 1))), by
        have hev : Continuous (fun r : C(unitInterval, B) × unitInterval => r.1 r.2) :=
          continuous_eval
        have h1 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval => (f q.1.2).1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp
            (f.continuous.comp (continuous_snd.comp continuous_fst)))
        have hs : Continuous (fun q : (unitInterval × Sphere m) × unitInterval => (q.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hu : Continuous (fun q : (unitInterval × Sphere m) × unitInterval => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        have h2 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval =>
            clamp01 ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ) + (q.1.1 : ℝ) * (3 * (q.2 : ℝ) - 1))) :=
          continuous_clamp01.comp
            (((continuous_const.sub hs).mul hu).add
              (hs.mul ((continuous_const.mul hu).sub continuous_const)))
        exact hev.comp (h1.prod_mk h2)⟩
    exact (ContinuousMap.curry F).continuous
  map_zero_left := fun x => by
    apply Subtype.ext; apply Subtype.ext; ext u
    change (f x).1.1 (clamp01 ((1 - (0 : ℝ)) * (u : ℝ) + (0 : ℝ) * (3 * (u : ℝ) - 1))) = (f x).1.1 u
    have hval : (1 - (0 : ℝ)) * (u : ℝ) + (0 : ℝ) * (3 * (u : ℝ) - 1) = (u : ℝ) := by ring
    rw [hval, clamp01_of_mem u.2.1 u.2.2]
  map_one_left := fun x => by
    apply Subtype.ext; apply Subtype.ext; ext u
    change (f x).1.1 (clamp01 ((1 - (1 : ℝ)) * (u : ℝ) + (1 : ℝ) * (3 * (u : ℝ) - 1))) =
      (f x).1.1 (clamp01 (3 * (u : ℝ) - 1))
    congr 2; ring

/-- Core unified lemma: if `B` is `n`-connected and `m + 1 ≤ n`, then every continuous map
`f : C(Sphere m, PathFiber B b₀ b₁)` is homotopic to a constant map. -/
private lemma sphere_map_pathFiber_homotopic_const {n m : ℕ} (hmn : m + 1 ≤ n)
    {B : Type} [TopologicalSpace B] (hB : IsNConnected n B)
    (b₀ b₁ : B) (f : C(Sphere m, PathFiber B b₀ b₁)) :
    ∃ c : PathFiber B b₀ b₁, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) c) := by
  let F : C(Suspension (Sphere m), B) :=
    ⟨Quot.lift (fun p : Sphere m × unitInterval => (f p.1).1.1 p.2) (by
      intro a b h
      cases h with
      | zero x x' => exact ((f x).1.2).trans ((f x').1.2).symm
      | one x x' => exact ((f x).2).trans ((f x').2).symm), by
      refine continuous_quot_lift _ ?_
      have hev : Continuous (fun q : C(unitInterval, B) × unitInterval => q.1 q.2) :=
        continuous_eval
      have h1 : Continuous (fun p : Sphere m × unitInterval => (f p.1).1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp (f.continuous.comp continuous_fst))
      exact hev.comp (h1.prod_mk continuous_snd)⟩
  let e : Suspension (Sphere m) ≃ₜ Sphere (m + 1) := suspSphereHomeo m
  have hF_hom : ContinuousMap.Homotopic (F.comp (e.symm : C(Sphere (m + 1), Suspension (Sphere m))))
      (ContinuousMap.const (Sphere (m + 1)) b₀) :=
    hB.2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hmn _ _
  obtain ⟨H'⟩ := hF_hom
  let H : ContinuousMap.Homotopy F (ContinuousMap.const (Suspension (Sphere m)) b₀) :=
    { toFun := fun p => H' (p.1, e p.2)
      continuous_toFun := H'.continuous.comp (continuous_fst.prod_mk (e.continuous.comp continuous_snd))
      map_zero_left := fun z => by
        change H' (0, e z) = F z
        rw [H'.apply_zero]
        simp
      map_one_left := fun z => by
        change H' (1, e z) = b₀
        rw [H'.apply_one]
        rfl }
  let x₀ : Sphere m := sphereBasepoint m
  let p₀ : unitInterval → B := fun s => H (s, Quot.mk (SuspRel (X := Sphere m)) (x₀, 0))
  let p₁ : unitInterval → B := fun s => H (s, Quot.mk (SuspRel (X := Sphere m)) (x₀, 1))
  have hp₀_cont : Continuous p₀ :=
    H.continuous.comp (continuous_id.prod_mk continuous_const)
  have hp₁_cont : Continuous p₁ :=
    H.continuous.comp (continuous_id.prod_mk continuous_const)
  have hp₀_zero : p₀ 0 = b₀ := by
    change H (0, Quot.mk (SuspRel (X := Sphere m)) (x₀, 0)) = b₀
    rw [H.apply_zero]
    exact (f x₀).1.2
  have hp₁_zero : p₁ 0 = b₁ := by
    change H (0, Quot.mk (SuspRel (X := Sphere m)) (x₀, 1)) = b₁
    rw [H.apply_zero]
    exact (f x₀).2
  have hH_south : ∀ (s : unitInterval) (x : Sphere m),
      H (s, Quot.mk (SuspRel (X := Sphere m)) (x, 0)) = p₀ s := fun s x => by
    change H (s, Quot.mk (SuspRel (X := Sphere m)) (x, 0)) =
      H (s, Quot.mk (SuspRel (X := Sphere m)) (x₀, 0))
    rw [Quot.sound (SuspRel.zero x x₀)]
  have hH_north : ∀ (s : unitInterval) (x : Sphere m),
      H (s, Quot.mk (SuspRel (X := Sphere m)) (x, 1)) = p₁ s := fun s x => by
    change H (s, Quot.mk (SuspRel (X := Sphere m)) (x, 1)) =
      H (s, Quot.mk (SuspRel (X := Sphere m)) (x₀, 1))
    rw [Quot.sound (SuspRel.one x x₀)]
  let pieceFun : (unitInterval × Sphere m) × unitInterval → B := fun q =>
    if (q.2 : ℝ) ≤ (1 / 3 : ℝ) then
      p₀ (clamp01 ((q.1.1 : ℝ) * (3 * (q.2 : ℝ))))
    else if (q.2 : ℝ) ≤ (2 / 3 : ℝ) then
      H (q.1.1, Quot.mk (SuspRel (X := Sphere m)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))
    else
      p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))
  have hpiece_cont : Continuous pieceFun := by
    have hs : Continuous (fun q : (unitInterval × Sphere m) × unitInterval => (q.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hu : Continuous (fun q : (unitInterval × Sphere m) × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval =>
        p₀ (clamp01 ((q.1.1 : ℝ) * (3 * (q.2 : ℝ))))) :=
      hp₀_cont.comp (continuous_clamp01.comp (hs.mul (continuous_const.mul hu)))
    have hc2 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval =>
        H (q.1.1, Quot.mk (SuspRel (X := Sphere m)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))) :=
      H.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk
          (continuous_clamp01.comp ((continuous_const.mul hu).sub continuous_const)))))
    have hc3 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval =>
        p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))) :=
      hp₁_cont.comp (continuous_clamp01.comp
        (hs.mul (continuous_const.sub (continuous_const.mul hu))))
    have hc23 : Continuous (fun q : (unitInterval × Sphere m) × unitInterval =>
        if (q.2 : ℝ) ≤ (2 / 3 : ℝ) then
          H (q.1.1, Quot.mk (SuspRel (X := Sphere m)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))
        else
          p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))) := by
      refine Continuous.if_le hc2 hc3 hu continuous_const ?_
      intro q hq
      have h3 : 3 * (q.2 : ℝ) - 1 = 1 := by linarith
      have h3' : (q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ)) = (q.1.1 : ℝ) := by rw [hq]; ring
      rw [h3, clamp01_eq_one le_rfl, hH_north, h3', clamp01_of_mem q.1.1.2.1 q.1.1.2.2]
    refine Continuous.if_le hc1 hc23 hu continuous_const ?_
    intro q hq
    have hle23 : (q.2 : ℝ) ≤ (2 / 3 : ℝ) := by linarith
    simp only [hle23, ↓reduceIte]
    have h1 : (q.1.1 : ℝ) * (3 * (q.2 : ℝ)) = (q.1.1 : ℝ) := by rw [hq]; ring
    have h2 : 3 * (q.2 : ℝ) - 1 = 0 := by linarith
    rw [h1, clamp01_of_mem q.1.1.2.1 q.1.1.2.2, h2, clamp01_eq_zero le_rfl, hH_south]
  let pieceMap : unitInterval × Sphere m → PathFiber B b₀ b₁ := fun p =>
    ⟨⟨⟨fun u => pieceFun (p, u), hpiece_cont.comp (continuous_const.prod_mk continuous_id)⟩, by
      change pieceFun (p, 0) = b₀
      dsimp only [pieceFun]
      rw [if_pos (by change (0 : ℝ) ≤ 1 / 3; norm_num)]
      have hzero : (p.1 : ℝ) * (3 * ((0 : unitInterval) : ℝ)) = 0 := by simp
      rw [hzero, clamp01_eq_zero le_rfl, hp₀_zero]⟩,
     by
      change pieceFun (p, 1) = b₁
      dsimp only [pieceFun]
      rw [if_neg (by change ¬ ((1 : ℝ) ≤ 1 / 3); norm_num)]
      rw [if_neg (by change ¬ ((1 : ℝ) ≤ 2 / 3); norm_num)]
      have hzero : (p.1 : ℝ) * (3 - 3 * ((1 : unitInterval) : ℝ)) = 0 := by simp
      rw [hzero, clamp01_eq_zero le_rfl, hp₁_zero]⟩
  have hpieceMap_cont : Continuous pieceMap := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (ContinuousMap.curry (⟨pieceFun, hpiece_cont⟩ :
      C((unitInterval × Sphere m) × unitInterval, B))).continuous
  let c : PathFiber B b₀ b₁ := pieceMap (1, x₀)
  refine ⟨c, ?_⟩
  have h1 : ContinuousMap.Homotopic f (reparamMap f) := ⟨homotopyToReparam f⟩
  have h2 : ContinuousMap.Homotopic (reparamMap f) (ContinuousMap.const (Sphere m) c) :=
    ⟨{ toFun := pieceMap
       continuous_toFun := hpieceMap_cont
       map_zero_left := fun x => by
         apply Subtype.ext; apply Subtype.ext; ext u
         change pieceFun ((0, x), u) = (f x).1.1 (clamp01 (3 * (u : ℝ) - 1))
         by_cases hu1 : (u : ℝ) ≤ (1 / 3 : ℝ)
         · simp only [pieceFun, hu1, ↓reduceIte, Set.Icc.coe_zero, zero_mul,
             clamp01_eq_zero le_rfl, hp₀_zero]
           rw [clamp01_eq_zero (by linarith), (f x).1.2]
         · by_cases hu2 : (u : ℝ) ≤ (2 / 3 : ℝ)
           · simp only [pieceFun, hu1, hu2, ↓reduceIte]
             rw [H.apply_zero]
             rfl
           · simp only [pieceFun, hu1, hu2, ↓reduceIte, Set.Icc.coe_zero, zero_mul,
               clamp01_eq_zero le_rfl, hp₁_zero]
             rw [clamp01_eq_one (by linarith), (f x).2]
       map_one_left := fun x => by
         apply Subtype.ext; apply Subtype.ext; ext u
         change pieceFun ((1, x), u) = pieceFun ((1, x₀), u)
         by_cases hu1 : (u : ℝ) ≤ (1 / 3 : ℝ)
         · simp only [pieceFun, hu1, ↓reduceIte]
         · by_cases hu2 : (u : ℝ) ≤ (2 / 3 : ℝ)
           · simp only [pieceFun, hu1, hu2, ↓reduceIte]
             rw [H.apply_one, H.apply_one]; rfl
           · simp only [pieceFun, hu1, hu2, ↓reduceIte] }⟩
  exact h1.trans h2

/-- Any two points in `PathFiber B b₀ b₁` are joined by a path when `B` is `n`-connected (`n ≥ 1`). -/
private lemma pathConnected_pathFiber {n : ℕ} (hn : 1 ≤ n)
    {B : Type} [TopologicalSpace B] (hB : IsNConnected n B) (b₀ b₁ : B) :
    PathConnectedSpace (PathFiber B b₀ b₁) := by
  haveI : PathConnectedSpace B := hB.1
  have hnonempty : Nonempty (PathFiber B b₀ b₁) := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined b₀ b₁
    exact ⟨⟨⟨⟨γ, γ.continuous⟩, γ.source⟩, γ.target⟩⟩
  refine ⟨hnonempty, fun α β => ?_⟩
  have hcoord_cont : Continuous (fun x : Sphere 0 => x.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val
  let f : C(Sphere 0, PathFiber B b₀ b₁) :=
    ⟨fun x => if (0 : ℝ) ≤ x.1 0 then α else β, by
      refine Continuous.if_le continuous_const continuous_const continuous_const hcoord_cont ?_
      intro x hx
      exfalso
      have hsq : (x.1 0) ^ 2 = 1 := by
        have h := (mem_sphere_iff_sum_sq x.1).mp x.2
        simpa using h
      rw [← hx] at hsq
      norm_num at hsq⟩
  obtain ⟨c, ⟨H⟩⟩ := sphere_map_pathFiber_homotopic_const hn hB b₀ b₁ f
  have hfe1 : f (sphereBasepoint 0) = α := by
    change (if (0 : ℝ) ≤ (sphereBasepoint 0).1 0 then α else β) = α
    have hval : (sphereBasepoint 0).1 0 = 1 := by simp [sphereBasepoint, euclid_symm_apply]
    rw [hval]; norm_num
  have hfe2 : f (sphereNegBasepoint 0) = β := by
    change (if (0 : ℝ) ≤ (sphereNegBasepoint 0).1 0 then α else β) = β
    have hval : (sphereNegBasepoint 0).1 0 = -1 := by simp [sphereNegBasepoint, euclid_symm_apply]
    rw [hval]; norm_num
  have hjoin1 : Joined α c := ⟨{
    toFun := fun t => H (t, sphereBasepoint 0)
    continuous_toFun := H.continuous.comp (continuous_id.prod_mk continuous_const)
    source' := by change H (0, sphereBasepoint 0) = α; rw [H.apply_zero, hfe1]
    target' := by change H (1, sphereBasepoint 0) = c; rw [H.apply_one]; rfl }⟩
  have hjoin2 : Joined β c := ⟨{
    toFun := fun t => H (t, sphereNegBasepoint 0)
    continuous_toFun := H.continuous.comp (continuous_id.prod_mk continuous_const)
    source' := by change H (0, sphereNegBasepoint 0) = β; rw [H.apply_zero, hfe2]
    target' := by change H (1, sphereNegBasepoint 0) = c; rw [H.apply_one]; rfl }⟩
  exact hjoin1.trans hjoin2.symm

/-- Main theorem for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_FIBER`. -/
theorem pathFiberConnected : PathFiberConnectedStatement := by
  intro n hn B _ hB b₀ b₁
  have hpc : PathConnectedSpace (PathFiber B b₀ b₁) := pathConnected_pathFiber hn hB b₀ b₁
  refine ⟨hpc, ?_⟩
  intro m hm1 hmn f g
  have hmn' : m + 1 ≤ n := by omega
  obtain ⟨c₁, hf⟩ := sphere_map_pathFiber_homotopic_const hmn' hB b₀ b₁ f
  obtain ⟨c₂, hg⟩ := sphere_map_pathFiber_homotopic_const hmn' hB b₀ b₁ g
  obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ hpc c₁ c₂
  have hc : ContinuousMap.Homotopic
      (ContinuousMap.const (Sphere m) c₁) (ContinuousMap.const (Sphere m) c₂) :=
    ⟨{ toFun := fun p => γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ => γ.source
       map_one_left := fun _ => γ.target }⟩
  exact hf.trans (hc.trans hg.symm)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.Basic

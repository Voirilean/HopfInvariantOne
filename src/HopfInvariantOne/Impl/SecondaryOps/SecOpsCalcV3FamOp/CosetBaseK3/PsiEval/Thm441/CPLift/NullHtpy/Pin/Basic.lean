import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.HemiAdj

/-!
# Proof of `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_PIN`

Proves `SphereNullhomotopicInLoopEM`: for every `q ≥ 2`, `b₀ : emSpace q`, and continuous map
`g : S^{q-1} → Ω(emSpace q, b₀)` whose suspension adjoint `evalLoop ∘ Σg` pulls back `ι_q` to `0`,
`g` is homotopic to the constant map at `constLoop b₀`.

Proof outline:
1. Identify `LoopSpace (emSpace q) b₀ ≃ₜ PathFiber (emSpace q) b₀ b₀` and transport `g` to `Φ`.
2. Its adjoint `pathFiberAdj Φ : S^q → emSpace q` equals `(evalLoop ∘ Σg) ∘ (suspSphereHomeo (q-1))⁻¹`,
   hence pulls back `ι_q` to `0` by functoriality of `cohomologyMap`.
3. By `CosetCartanLift.Pin.Basic.sphereNullhomotopicInEM`, `pathFiberAdj Φ` is nullhomotopic.
4. By `SqUniqueSuspInjAdj.sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic`, `Φ` (and hence `g`)
   is homotopic to a constant map `const γ₀`.
5. Since `q ≥ 2`, `π₁(emSpace q) = 0` (`emSpacePiVanish` for `m = 1 ≠ q`), so
   `SqUniqueSuspInjAdj.hemisphere_rel_boundary_homotopy` at `k = 0` contracts `γ₀` rel endpoints to
   `constLoop b₀`, giving a path in `LoopSpace (emSpace q) b₀` from `γ₀` to `constLoop b₀`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Pin.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

noncomputable section

private abbrev BasedLoop (Y : Type) [TopologicalSpace Y] (b₀ : Y) : Type :=
  HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y b₀

/-- Homeomorphism identifying `BasedLoop Y b₀` with `PathFiber Y b₀ b₀`. -/
private def loopToPathFiber {Y : Type} [TopologicalSpace Y] (b₀ : Y) :
    BasedLoop Y b₀ ≃ₜ PathFiber Y b₀ b₀ where
  toFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

/-- The suspension adjoint `pathFiberAdj` of `g` matches `(evalLoop ∘ Σg) ∘ (suspSphereHomeo k)⁻¹`. -/
private lemma pathFiberAdj_loopToPathFiber {k : ℕ} {Y : Type} [TopologicalSpace Y] (b₀ : Y)
    (g : C(Sphere k, BasedLoop Y b₀)) :
    pathFiberAdj ((⟨loopToPathFiber b₀, (loopToPathFiber b₀).continuous⟩ :
        C(BasedLoop Y b₀, PathFiber Y b₀ b₀)).comp g) =
      ((evalLoop Y b₀).comp (suspMap g)).comp
        ⟨(suspSphereHomeo k).symm, (suspSphereHomeo k).symm.continuous⟩ := by
  ext x
  change Quot.lift _ _ ((suspSphereHomeo k).symm x) =
    evalLoop Y b₀ (suspMap g ((suspSphereHomeo k).symm x))
  refine Quot.inductionOn ((suspSphereHomeo k).symm x) fun p => ?_
  simp [evalLoop, suspMap, loopToPathFiber]

/-- Map `ClosedBall 1 → unitInterval` via `w ↦ (w₀ + 1) / 2`. -/
private def ball1ToI : C(ClosedBall 1, unitInterval) where
  toFun w :=
    ⟨(w.1 0 + 1) / 2, by
      have hle : ‖w.1‖ ≤ 1 := by
        have h := w.2
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact h
      have hsq : (w.1 0) ^ 2 = ‖w.1‖ ^ 2 := by
        have h := sum_sq_eq_norm_sq w.1
        simpa using h
      constructor <;> nlinarith [norm_nonneg w.1]⟩
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).add
        continuous_const).div_const 2)

/-- Map `unitInterval → ClosedBall 1` via `t ↦ (2t - 1)`. -/
private def iToBall1 : C(unitInterval, ClosedBall 1) where
  toFun t :=
    ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1), by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq := sum_sq_eq_norm_sq ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1))
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        euclid_symm_apply] at hsq
      nlinarith [t.2.1, t.2.2, norm_nonneg ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1))]⟩
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ => (continuous_const.mul continuous_subtype_val).sub continuous_const))

private lemma ball1ToI_iToBall1 (t : unitInterval) : ball1ToI (iToBall1 t) = t := by
  apply Subtype.ext
  change (((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1)) 0 + 1) / 2 = (t : ℝ)
  rw [euclid_symm_apply]
  ring

private lemma norm_iToBall1_zero : ‖(iToBall1 0).1‖ = 1 := by
  have hsq : ‖(iToBall1 0).1‖ ^ 2 = 1 := by
    rw [← sum_sq_eq_norm_sq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, iToBall1,
      ContinuousMap.coe_mk, euclid_symm_apply, Set.Icc.coe_zero]
    norm_num
  nlinarith [norm_nonneg (iToBall1 0).1]

private lemma norm_iToBall1_one : ‖(iToBall1 1).1‖ = 1 := by
  have hsq : ‖(iToBall1 1).1‖ ^ 2 = 1 := by
    rw [← sum_sq_eq_norm_sq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, iToBall1,
      ContinuousMap.coe_mk, euclid_symm_apply, Set.Icc.coe_one]
    norm_num
  nlinarith [norm_nonneg (iToBall1 1).1]

/-- For `q ≥ 2`, every loop `γ₀ ∈ Ω(emSpace q, b₀)` is connected by a path in `Ω(emSpace q, b₀)`
to `constLoop b₀`. -/
private lemma loop_homotopic_constLoop {q : ℕ} (hq : 2 ≤ q) (b₀ : emSpace q)
    (γ₀ : BasedLoop (emSpace q) b₀) :
    ∃ P : C(unitInterval, BasedLoop (emSpace q) b₀),
      P 0 = γ₀ ∧ P 1 = constLoop b₀ := by
  let D₁ : C(ClosedBall 1, emSpace q) := γ₀.1.comp ball1ToI
  let D₂ : C(ClosedBall 1, emSpace q) := ContinuousMap.const (ClosedBall 1) b₀
  have hbd : ∀ w : ClosedBall 1, ‖w.1‖ = 1 → D₁ w = D₂ w := by
    intro w hw
    have hsq : (w.1 0) ^ 2 = 1 := by
      have h := sum_sq_eq_norm_sq w.1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
      rw [h, hw, one_pow]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · have hb : ball1ToI w = 1 := by
        apply Subtype.ext; change (w.1 0 + 1) / 2 = 1; linarith
      change γ₀.1 (ball1ToI w) = b₀
      rw [hb, γ₀.2.2]
    · have hb : ball1ToI w = 0 := by
        apply Subtype.ext; change (w.1 0 + 1) / 2 = 0; linarith
      change γ₀.1 (ball1ToI w) = b₀
      rw [hb, γ₀.2.1]
  have hnull : ∃ c : emSpace q, ContinuousMap.Homotopic (glueHemispheres D₁ D₂ hbd)
      (ContinuousMap.const (Sphere 1) c) :=
    ⟨b₀, HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic.emSpacePiVanish
      q (by omega) 1 (by omega) (glueHemispheres D₁ D₂ hbd) (ContinuousMap.const (Sphere 1) b₀)⟩
  obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy (k := 0) D₁ D₂ hbd hnull
  let G : C(unitInterval × unitInterval, emSpace q) :=
    ⟨fun p => K (p.1, iToBall1 p.2),
     K.continuous.comp (continuous_fst.prod_mk (iToBall1.continuous.comp continuous_snd))⟩
  let P : C(unitInterval, BasedLoop (emSpace q) b₀) :=
    ⟨fun s => ⟨ContinuousMap.curry G s,
       ⟨hKbd s (iToBall1 0) norm_iToBall1_zero, hKbd s (iToBall1 1) norm_iToBall1_one⟩⟩,
     Continuous.subtype_mk (ContinuousMap.curry G).continuous _⟩
  refine ⟨P, ?_, ?_⟩
  · apply Subtype.ext; ext t
    change K (0, iToBall1 t) = γ₀.1 t
    rw [hK0 (iToBall1 t)]
    change γ₀.1 (ball1ToI (iToBall1 t)) = γ₀.1 t
    rw [ball1ToI_iToBall1]
  · apply Subtype.ext; ext t
    change K (1, iToBall1 t) = b₀
    exact hK1 (iToBall1 t)

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_PIN`. -/
theorem sphereNullhomotopicInLoopEM : SphereNullhomotopicInLoopEM := by
  intro ι q hq b₀ g hzero
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  change ContinuousMap.Homotopic g (ContinuousMap.const (Sphere k) (constLoop b₀))
  let Φ : C(Sphere k, PathFiber (emSpace (k + 1)) b₀ b₀) :=
    (⟨loopToPathFiber b₀, (loopToPathFiber b₀).continuous⟩ :
      C(BasedLoop (emSpace (k + 1)) b₀, PathFiber (emSpace (k + 1)) b₀ b₀)).comp g
  have hadj_zero : cohomologyMap (pathFiberAdj Φ) (k + 1) (ι.ι (k + 1)) = 0 := by
    rw [pathFiberAdj_loopToPathFiber b₀ g,
      HopfInvariantOne.Specs.ConeRelAux.cohomologyMap_comp, LinearMap.comp_apply,
      hzero, map_zero]
  have hadj_null : ContinuousMap.Homotopic (pathFiberAdj Φ)
      (ContinuousMap.const (Sphere (k + 1)) (emBasepoint (k + 1))) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic.sphereNullhomotopicInEM
      (k + 1) (by omega) (ι.ι (k + 1)) (ι.hι (k + 1)) (pathFiberAdj Φ) hadj_zero
  obtain ⟨c', hΦ_null⟩ :=
    sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ ⟨emBasepoint (k + 1), hadj_null⟩
  let γ₀ : BasedLoop (emSpace (k + 1)) b₀ := (loopToPathFiber b₀).symm c'
  have hg_const : ContinuousMap.Homotopic g (ContinuousMap.const (Sphere k) γ₀) := by
    obtain ⟨H⟩ := hΦ_null
    exact ⟨{
      toFun := fun p => (loopToPathFiber b₀).symm (H p)
      continuous_toFun := (loopToPathFiber b₀).symm.continuous.comp H.continuous
      map_zero_left := fun x => by
        change (loopToPathFiber b₀).symm (H (0, x)) = g x
        rw [H.apply_zero]
        exact (loopToPathFiber b₀).left_inv (g x)
      map_one_left := fun x => by
        change (loopToPathFiber b₀).symm (H (1, x)) = γ₀
        rw [H.apply_one]; rfl }⟩
  obtain ⟨P, hP0, hP1⟩ := loop_homotopic_constLoop hq b₀ γ₀
  have hconst_htpy : ContinuousMap.Homotopic
      (ContinuousMap.const (Sphere k) γ₀)
      (ContinuousMap.const (Sphere k) (constLoop b₀)) :=
    ⟨{
      toFun := fun p => P p.1
      continuous_toFun := P.continuous.comp continuous_fst
      map_zero_left := fun _ => hP0
      map_one_left := fun _ => hP1 }⟩
  exact hg_const.trans hconst_htpy

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Pin.Basic

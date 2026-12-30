import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj

/-!
# Stable EM Span Descent

1. `act_zero'`: `α.act d 0 m u = 0`.
2. `susp_act`: suspension `σ.susp` commutes with the homogeneous Steenrod algebra action `α.act`.
3. `emSpace_stable_span`: transfers `AuxStableEMSpan` down via `suspEps` / `etaEMBase` /
   `evalSuspLoop` to any `emSpace m` (`m ≥ 2`) and `1 ≤ d ≤ m - 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj

noncomputable section

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cast' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (u : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h u) = cohomologyCast h (cohomologyMap f a u) := by
  subst h; rfl

private lemma act_cast' {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : SingCohomology X m₁) :
    α.act d a m₂ (cohomologyCast h u) =
      cohomologyCast (by omega : m₁ + d = m₂ + d) (α.act d a m₁ u) := by
  subst h; rfl

private lemma susp_cast' {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h u) =
      cohomologyCast (by omega : a + 1 = b + 1) (σ.susp a ha u) := by
  subst h; rfl

lemma act_zero' {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) :
    α.act d 0 m u = 0 := by
  have h := hα.act_add d 0 0 m u
  rw [add_zero] at h
  exact self_eq_add_right.mp h

/-- Suspension `σ.susp` commutes with the homogeneous Steenrod algebra action `α.act`. -/
lemma susp_act {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
    (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m) :
    α.act d a (m + 1) (σ.susp m hm u) =
      cohomologyCast (by omega : (m + d) + 1 = (m + 1) + d)
        (σ.susp (m + d) (by omega) (α.act d a m u)) := by
  rcases a with ⟨x, hx⟩
  refine Submodule.span_induction (p := fun y hy =>
    α.act d ⟨y, hy⟩ (m + 1) (σ.susp m hm u) =
      cohomologyCast (by omega : (m + d) + 1 = (m + 1) + d)
        (σ.susp (m + d) (by omega) (α.act d ⟨y, hy⟩ m u)))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨l, hl, rfl⟩
    clear hx x
    induction l generalizing d with
    | nil =>
      have hd0 : d = 0 := hl.symm
      subst hd0
      have h1 : (⟨sqMonomial [], Submodule.subset_span ⟨[], rfl, rfl⟩⟩ :
          ↥(steenrodDegreePiece 0)) = ⟨Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
        ext; exact sq_zero.symm
      rw [h1, hα.act_sq, hα.act_sq, hS.sq_zero, hS.sq_zero]
      rfl
    | cons k rest ih_l =>
      have hdeg : k + rest.sum = d := hl
      let d' := rest.sum
      have hd' : k + d' = d := hdeg
      have hmon : sqMonomial (k :: rest) = Specs.SteenrodAlgebra.sq k * sqMonomial rest := by
        simp [sqMonomial]
      have hk_mem : Specs.SteenrodAlgebra.sq k ∈ steenrodDegreePiece k := sq_mem_degreePiece k
      have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece d' :=
        Submodule.subset_span ⟨rest, rfl, rfl⟩
      have hmul_mem : Specs.SteenrodAlgebra.sq k * sqMonomial rest ∈ steenrodDegreePiece (k + d') :=
        steenrodDegreePiece_mul_mem k d' hk_mem hrest_mem
      have hstep1 : α.act d ⟨sqMonomial (k :: rest), Submodule.subset_span ⟨k :: rest, hl, rfl⟩⟩
          (m + 1) (σ.susp m hm u) =
          cohomologyCast (by omega : (m + 1) + d' + k = (m + 1) + d)
            (α.act k ⟨Specs.SteenrodAlgebra.sq k, hk_mem⟩ ((m + 1) + d')
              (α.act d' ⟨sqMonomial rest, hrest_mem⟩ (m + 1) (σ.susp m hm u))) := by
        have hm1 := hα.act_mul k d' ⟨Specs.SteenrodAlgebra.sq k, hk_mem⟩
          ⟨sqMonomial rest, hrest_mem⟩ (m + 1) (σ.susp m hm u) hmul_mem
        subst hd'
        have hsub : (⟨sqMonomial (k :: rest), Submodule.subset_span ⟨k :: rest, hl, rfl⟩⟩ :
            ↥(steenrodDegreePiece (k + d'))) =
            ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmul_mem⟩ := Subtype.ext hmon
        rw [hsub]
        have h2 := congrArg (cohomologyCast (by omega : (m + 1) + d' + k = (m + 1) + (k + d'))) hm1
        rw [cohomologyCast_trans'] at h2
        exact h2
      have hstep2 : α.act d ⟨sqMonomial (k :: rest), Submodule.subset_span ⟨k :: rest, hl, rfl⟩⟩
          m u =
          cohomologyCast (by omega : m + d' + k = m + d)
            (α.act k ⟨Specs.SteenrodAlgebra.sq k, hk_mem⟩ (m + d')
              (α.act d' ⟨sqMonomial rest, hrest_mem⟩ m u)) := by
        have hm2 := hα.act_mul k d' ⟨Specs.SteenrodAlgebra.sq k, hk_mem⟩
          ⟨sqMonomial rest, hrest_mem⟩ m u hmul_mem
        subst hd'
        have hsub : (⟨sqMonomial (k :: rest), Submodule.subset_span ⟨k :: rest, hl, rfl⟩⟩ :
            ↥(steenrodDegreePiece (k + d'))) =
            ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmul_mem⟩ := Subtype.ext hmon
        rw [hsub]
        have h2 := congrArg (cohomologyCast (by omega : m + d' + k = m + (k + d'))) hm2
        rw [cohomologyCast_trans'] at h2
        exact h2
      rw [hstep1, hstep2]
      have hrest_eq : α.act d' ⟨sqMonomial rest, hrest_mem⟩ (m + 1) (σ.susp m hm u) =
          cohomologyCast (by omega : (m + d') + 1 = (m + 1) + d')
            (σ.susp (m + d') (by omega) (α.act d' ⟨sqMonomial rest, hrest_mem⟩ m u)) :=
        ih_l d' rfl
      rw [hrest_eq, act_cast', hα.act_sq, hα.act_sq, cohomologyCast_trans']
      have hsq := hσ.susp_sq k (m + d') (by omega) (α.act d' ⟨sqMonomial rest, hrest_mem⟩ m u)
      rw [← hsq, cohomologyCast_trans',
        susp_cast' (by omega : m + d' + k = m + d) (by omega) (by omega),
        cohomologyCast_trans']
  · change α.act d 0 (m + 1) (σ.susp m hm u) =
      cohomologyCast (by omega) (σ.susp (m + d) (by omega) (α.act d 0 m u))
    rw [act_zero' hα, act_zero' hα, map_zero, map_zero]
  · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
    have hadd : (⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂⟩ : ↥(steenrodDegreePiece d)) =
        ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := rfl
    rw [hadd, hα.act_add, hα.act_add, map_add, map_add, ih₁, ih₂]
  · intro c x₁ hx₁ ih₁
    fin_cases c
    · have hz : (⟨(0 : ZMod 2) • x₁, Submodule.smul_mem _ (0 : ZMod 2) hx₁⟩ :
          ↥(steenrodDegreePiece d)) = 0 := by ext; simp
      change α.act d ⟨(0 : ZMod 2) • x₁, Submodule.smul_mem _ (0 : ZMod 2) hx₁⟩ (m + 1) (σ.susp m hm u) =
        cohomologyCast (by omega) (σ.susp (m + d) (by omega)
          (α.act d ⟨(0 : ZMod 2) • x₁, Submodule.smul_mem _ (0 : ZMod 2) hx₁⟩ m u))
      rw [hz, act_zero' hα, act_zero' hα, map_zero, map_zero]
    · simpa using ih₁

/-- One-step descent of `A_d`-span from `emSpace (m + 1)` to `emSpace m` when `1 ≤ d ≤ m - 1`. -/
private lemma emSpace_span_step
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) {m d : ℕ} (hm : 2 ≤ m) (hd_lo : 1 ≤ d) (hd_hi : d ≤ m - 1)
    (hnext : ∀ v : SingCohomology (emSpace (m + 1)) ((m + 1) + d),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
        v = α.act d ⟨a, ha⟩ (m + 1) (ι.ι (m + 1)))
    (u : SingCohomology (emSpace m) (m + d)) :
    ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
      u = α.act d ⟨a, ha⟩ m (ι.ι m) := by
  have hK : IsNConnected m (emSpace (m + 1)) :=
    isNConnected_emSpace (m + 1) (by omega)
  have heval_bij := evalSuspLoop_bijective S σ hS hσ m (by omega) hK
    (emBasepoint (m + 1)) (q := m + d) (by omega) (by omega)
  have heta_bij := etaEMBase_cohomology_bijective m (by omega) (m + d) (by omega)
  obtain ⟨y, hy⟩ := heta_bij.2 u
  obtain ⟨v_raw, hv_raw⟩ := heval_bij.2 y
  let v : SingCohomology (emSpace (m + 1)) ((m + 1) + d) :=
    cohomologyCast (by omega : (m + d) + 1 = (m + 1) + d) v_raw
  obtain ⟨a, ha, hv⟩ := hnext v
  refine ⟨a, ha, ?_⟩
  have hnat_susp :
      σ.susp (m + d) (by omega) u =
        cohomologyMap (suspEps m) ((m + d) + 1) v_raw := by
    rw [← hy, ← hv_raw]
    have hnat := hσ.natural (etaEMBase m) (m + d) (by omega)
      (evalSuspLoop S σ (emBasepoint (m + 1)) (m + d) (by omega) v_raw)
    rw [hnat]
    change cohomologyMap (suspMap (etaEMBase m)) ((m + d) + 1)
        (σ.susp (m + d) (by omega) ((σ.susp (m + d) (by omega)).symm
          (cohomologyMap (evalLoop (emSpace (m + 1)) (emBasepoint (m + 1))) ((m + d) + 1) v_raw))) = _
    rw [(σ.susp (m + d) (by omega)).apply_symm_apply]
    rw [← LinearMap.comp_apply, ← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp,
      evalLoop_comp_suspMap_etaEMBase m]
  apply (σ.susp (m + d) (by omega)).injective
  rw [hnat_susp]
  have hv_raw_eq : v_raw = cohomologyCast (by omega : (m + 1) + d = (m + d) + 1) v := by
    dsimp only [v]; rw [cohomologyCast_trans']; rfl
  rw [hv_raw_eq, hv, cohomologyMap_cast', ← hα.act_natural,
    suspEps_pullback_eq_susp S σ ι m (by omega),
    susp_act hS hα hσ.props d ⟨a, ha⟩ m (by omega) (ι.ι m),
    cohomologyCast_trans']
  rfl

private lemma span_transport {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (ι : EMFundClasses) {m₁ m₂ d : ℕ} (h : m₁ = m₂)
    (h1 : ∀ v : SingCohomology (emSpace m₁) (m₁ + d),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
        v = α.act d ⟨a, ha⟩ m₁ (ι.ι m₁)) :
    ∀ v : SingCohomology (emSpace m₂) (m₂ + d),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
        v = α.act d ⟨a, ha⟩ m₂ (ι.ι m₂) := by
  subst h; exact h1

/-- Stable-range EM span: from `AuxStableEMSpan`, `H^{m + d}(emSpace m) = A_d · ι_m` for all
`m ≥ 2` and `1 ≤ d ≤ m - 1`. -/
theorem emSpace_stable_span
    (hEM : AuxStableEMSpan)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) {m d : ℕ} (hm : 2 ≤ m) (hd_lo : 1 ≤ d) (hd_hi : d ≤ m - 1)
    (u : SingCohomology (emSpace m) (m + d)) :
    ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
      u = α.act d ⟨a, ha⟩ m (ι.ι m) := by
  have hdesc : ∀ (t : ℕ) (m₀ : ℕ), 2 ≤ m₀ → d ≤ m₀ - 1 →
      (∀ v : SingCohomology (emSpace (m₀ + t)) ((m₀ + t) + d),
        ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
          v = α.act d ⟨a, ha⟩ (m₀ + t) (ι.ι (m₀ + t))) →
      ∀ u₀ : SingCohomology (emSpace m₀) (m₀ + d),
        ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d),
          u₀ = α.act d ⟨a, ha⟩ m₀ (ι.ι m₀) := by
    intro t
    induction t with
    | zero => intro m₀ _ _ h u₀; exact h u₀
    | succ t ih =>
      intro m₀ hm₀ hd₀ htop u₀
      refine emSpace_span_step hS hα hσ ι hm₀ hd_lo hd₀ (fun v => ?_) u₀
      exact ih (m₀ + 1) (by omega) (by omega)
        (span_transport ι (by omega : m₀ + (t + 1) = (m₀ + 1) + t) htop) v
  let k := max 3 m
  have hk3 : 3 ≤ k := le_max_left 3 m
  have hmk : m ≤ k := le_max_right 3 m
  have hpow_ge : k < 2 ^ k := Nat.lt_two_pow_self
  have h3pow : m ≤ 3 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; omega
  have hd_le_k : d ≤ 2 ^ (k + 2) - 1 := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  refine hdesc (3 * 2 ^ (k + 1) - m) m hm hd_hi
    (span_transport ι (by omega : 3 * 2 ^ (k + 1) = m + (3 * 2 ^ (k + 1) - m))
      (fun v => hEM S α σ hS hα hσ ι k hk3 d hd_lo hd_le_k v)) u

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan

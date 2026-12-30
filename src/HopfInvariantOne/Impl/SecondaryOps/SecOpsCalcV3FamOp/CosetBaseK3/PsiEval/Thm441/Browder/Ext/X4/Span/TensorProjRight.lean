import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.AlgKunneth

/-!
# Right-Factor Chain-Split Projection and Contracting Homotopy

Dualizes the left-factor `ChainSplit.tensorProjH` / `ChainSplit.tensorHomotopy` from
`AlgKunneth.lean` to the right factor of `TensorChain X Y n`, so that a tensor cocycle
`Ψ : TensorChain X Y (m + 1) →ₗ[ZMod 2] ZMod 2` can be projected onto the homology
summands of both factors up to coboundaries.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

noncomputable section

/-- Lift `S.projH` to the right factor of `TensorChain X Y n`. -/
def tensorProjHRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ChainSplit Y) (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] TensorChain X Y n :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    pureTensor (by omega : s.1.1 + (n - s.1.1) = n)
      (Finsupp.single s.2.1 1) (S.projH (n - s.1.1) (Finsupp.single s.2.2 1))

lemma tensorProjHRight_pureTensor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ChainSplit Y) {p q n : ℕ} (hpq : p + q = n)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorProjHRight S n (pureTensor hpq c₁ c₂) = pureTensor hpq c₁ (S.projH q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1; congr 1
      rw [pureTensor_single]
      simp only [tensorProjHRight, Finsupp.linearCombination_single, one_smul]
      have hq : q = n - p := by omega
      subst hq
      have hcast : simplexCast (rfl : n - p = n - p) η = η := by
        ext x
        change η (SimplexCategory.toTop.map (CategoryTheory.CategoryStruct.id (SimplexCategory.mk (n - p))) x) = η x
        rw [CategoryTheory.Functor.map_id]; rfl
      rw [hcast]

/-- Lift `S.homotopy` to the right factor of `TensorChain X Y n`. -/
def tensorHomotopyRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ChainSplit Y) (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] TensorChain X Y (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    pureTensor (by omega : s.1.1 + ((n - s.1.1) + 1) = n + 1)
      (Finsupp.single s.2.1 1) (S.homotopy (n - s.1.1) (Finsupp.single s.2.2 1))

lemma tensorHomotopyRight_pureTensor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ChainSplit Y) {p q n : ℕ} (hpq : p + q = n)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorHomotopyRight S n (pureTensor hpq c₁ c₂) =
      pureTensor (by omega : p + (q + 1) = n + 1) c₁ (S.homotopy q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1; congr 1
      rw [pureTensor_single]
      simp only [tensorHomotopyRight, Finsupp.linearCombination_single, one_smul]
      have hq : q = n - p := by omega
      subst hq
      have hcast : simplexCast (rfl : n - p = n - p) η = η := by
        ext x
        change η (SimplexCategory.toTop.map (CategoryTheory.CategoryStruct.id (SimplexCategory.mk (n - p))) x) = η x
        rw [CategoryTheory.Functor.map_id]; rfl
      rw [hcast]

private lemma tensorBoundary_tensorHomotopyRight_succ_pureTensor
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit Y)
    {p q m : ℕ} (hpq : p + q = m + 1) (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) (pureTensor hpq c₁ c₂)) +
      tensorHomotopyRight S m (tensorBoundary X Y m (pureTensor hpq c₁ c₂)) =
      pureTensor hpq c₁ c₂ + tensorProjHRight S (m + 1) (pureTensor hpq c₁ c₂) := by
  rw [tensorHomotopyRight_pureTensor, tensorProjHRight_pureTensor]
  cases q with
  | zero =>
    have hp : p = m + 1 := by omega
    subst hp
    rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_succ_zero,
      tensorHomotopyRight_pureTensor, S.boundary_homotopy_zero, map_add]
    calc pureTensor (by omega : m + 1 = m + 1) (boundary X m c₁) (S.homotopy 0 c₂) +
          (pureTensor (Nat.add_zero (m + 1)) c₁ c₂ +
            pureTensor (Nat.add_zero (m + 1)) c₁ (S.projH 0 c₂)) +
          pureTensor (by omega : m + 1 = m + 1) (boundary X m c₁) (S.homotopy 0 c₂)
        = (pureTensor (by omega : m + 1 = m + 1) (boundary X m c₁) (S.homotopy 0 c₂) +
            pureTensor (by omega : m + 1 = m + 1) (boundary X m c₁) (S.homotopy 0 c₂)) +
          (pureTensor (Nat.add_zero (m + 1)) c₁ c₂ +
            pureTensor (Nat.add_zero (m + 1)) c₁ (S.projH 0 c₂)) := by abel
      _ = _ := by rw [add_self_eq_zero_mod2, zero_add]
  | succ q' =>
    cases p with
    | zero =>
      have hq' : q' = m := by omega
      subst hq'
      rw [tensorBoundary_pureTensor_zero_succ, tensorBoundary_pureTensor_zero_succ,
        tensorHomotopyRight_pureTensor]
      rw [← map_add, S.boundary_homotopy_succ, map_add]
    | succ p' =>
      rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_succ_succ,
        map_add, tensorHomotopyRight_pureTensor, tensorHomotopyRight_pureTensor]
      have hcancel :
          pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂) +
            pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂) = 0 :=
        add_self_eq_zero_mod2 _
      have hrearr :
          (pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂) +
            pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) c₁ (boundary Y (q' + 1) (S.homotopy (q' + 1) c₂))) +
          (pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂) +
            pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) c₁ (S.homotopy q' (boundary Y q' c₂))) =
          pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) c₁
            (boundary Y (q' + 1) (S.homotopy (q' + 1) c₂) + S.homotopy q' (boundary Y q' c₂)) := by
        rw [map_add]
        calc _ = (pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂) +
                    pureTensor (by omega : p' + (q' + 2) = m + 1) (boundary X p' c₁) (S.homotopy (q' + 1) c₂)) +
                  (pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) c₁ (boundary Y (q' + 1) (S.homotopy (q' + 1) c₂)) +
                    pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) c₁ (S.homotopy q' (boundary Y q' c₂))) := by abel
          _ = _ := by rw [hcancel, zero_add]
      rw [hrearr, S.boundary_homotopy_succ, map_add]

lemma tensorBoundary_tensorHomotopyRight_succ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit Y) (m : ℕ)
    (c : TensorChain X Y (m + 1)) :
    tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) c) +
      tensorHomotopyRight S m (tensorBoundary X Y m c) =
      c + tensorProjHRight S (m + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add]
    calc (tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) a) +
            tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) b)) +
          (tensorHomotopyRight S m (tensorBoundary X Y m a) +
            tensorHomotopyRight S m (tensorBoundary X Y m b))
        = (tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) a) +
            tensorHomotopyRight S m (tensorBoundary X Y m a)) +
          (tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) b) +
            tensorHomotopyRight S m (tensorBoundary X Y m b)) := by abel
      _ = (a + tensorProjHRight S (m + 1) a) + (b + tensorProjHRight S (m + 1) b) := by rw [ha, hb]
      _ = (a + b) + (tensorProjHRight S (m + 1) a + tensorProjHRight S (m + 1) b) := by abel
  | hsingle s r =>
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, ← smul_add]
    congr 1
    have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (m + 1)) (1 : ZMod 2) =
        pureTensor (by omega : p + (m + 1 - p) = m + 1)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt]
    exact tensorBoundary_tensorHomotopyRight_succ_pureTensor S _ _ _

lemma tensorBoundary_pureTensor_of_cycle_right
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : (p + 1) + q = n + 1)
    (c₁ : SingChain X (p + 1)) (z : cyclesSub Y q) :
    tensorBoundary X Y n (pureTensor hpq c₁ z.1) =
      pureTensor (by omega : p + q = n) (boundary X p c₁) z.1 := by
  cases q with
  | zero =>
    have hp : p = n := by omega
    subst hp
    exact tensorBoundary_pureTensor_succ_zero p c₁ z.1
  | succ q' =>
    rw [tensorBoundary_pureTensor_succ_succ]
    have hz : boundary Y q' z.1 = 0 := z.2
    rw [hz, map_zero, add_zero]

private lemma tensorCocycle_comp_tensorProjHRight_pureTensor
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit Y)
    {p q n : ℕ} (hpq : p + q = n + 1)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0)
    (τ : SingSimplex X p) (η : SingSimplex Y q) :
    Ψ (tensorProjHRight S n (tensorBoundary X Y n
      (pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1)))) = 0 := by
  cases q with
  | zero =>
    have hp' : p = n + 1 := by omega
    subst hp'
    rw [tensorBoundary_pureTensor_succ_zero, tensorProjHRight_pureTensor]
    have hcycle : S.projH 0 (Finsupp.single η 1) = (S.toH 0 (Finsupp.single η 1)).1.1 := rfl
    rw [hcycle, ← tensorBoundary_pureTensor_of_cycle_right (by omega : (n + 1) + 0 = n + 1)]
    exact LinearMap.congr_fun hΨ _
  | succ q' =>
    cases p with
    | zero =>
      have hq' : q' = n := by omega
      subst hq'
      rw [tensorBoundary_pureTensor_zero_succ, tensorProjHRight_pureTensor, S.projH_boundary]
      simp
    | succ p' =>
      rw [tensorBoundary_pureTensor_succ_succ, map_add, tensorProjHRight_pureTensor,
        tensorProjHRight_pureTensor, S.projH_boundary]
      simp only [map_zero, add_zero]
      have hcycle : S.projH (q' + 1) (Finsupp.single η 1) = (S.toH (q' + 1) (Finsupp.single η 1)).1.1 := rfl
      rw [hcycle, ← tensorBoundary_pureTensor_of_cycle_right (by omega : (p' + 1) + (q' + 1) = n + 1)]
      exact LinearMap.congr_fun hΨ _

lemma tensorCocycle_comp_tensorProjHRight
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit Y) (n : ℕ)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0) :
    (Ψ.comp (tensorProjHRight S n)).comp (tensorBoundary X Y n) = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (n + 1)) (1 : ZMod 2) =
      pureTensor (by omega : p + (n + 1 - p) = n + 1)
        (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
  rw [hpt]
  exact tensorCocycle_comp_tensorProjHRight_pureTensor S _ Ψ hΨ τ η

lemma cohomologous_awPullback_tensorProjH_succ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit X) (m : ℕ)
    (Ψ : TensorChain X Y (m + 1) →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y (m + 1)) = 0) :
    toCohomologyClass (m + 1) ⟨awPullback (m + 1) Ψ, by
      change coboundary (X × Y) (m + 1) (awPullback (m + 1) Ψ) = 0
      rw [coboundary_awPullback, hΨ, awPullback_zero]⟩ =
    toCohomologyClass (m + 1) ⟨awPullback (m + 1) (Ψ.comp (S.tensorProjH Y (m + 1))), by
      change coboundary (X × Y) (m + 1) (awPullback (m + 1) (Ψ.comp (S.tensorProjH Y (m + 1)))) = 0
      rw [coboundary_awPullback, S.tensorCocycle_comp_tensorProjH (m + 1) Ψ hΨ, awPullback_zero]⟩ := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  refine ⟨awPullback m (Ψ.comp (S.tensorHomotopy Y m)), ?_⟩
  apply Subtype.ext; ext σ
  change coboundary (X × Y) m (awPullback m (Ψ.comp (S.tensorHomotopy Y m))) σ =
    awPullback (m + 1) Ψ σ - awPullback (m + 1) (Ψ.comp (S.tensorProjH Y (m + 1))) σ
  rw [coboundary_awPullback]
  change Ψ (S.tensorHomotopy Y m (tensorBoundary X Y m (awMap X Y (m + 1) (Finsupp.single σ 1)))) =
    Ψ (awMap X Y (m + 1) (Finsupp.single σ 1)) -
    Ψ (S.tensorProjH Y (m + 1) (awMap X Y (m + 1) (Finsupp.single σ 1)))
  have hhom := congrArg Ψ
    (S.tensorBoundary_tensorHomotopy_succ m (awMap X Y (m + 1) (Finsupp.single σ 1)))
  have hΨ0 : Ψ (tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) (awMap X Y (m + 1) (Finsupp.single σ 1)))) = 0 :=
    LinearMap.congr_fun hΨ _
  simp only [map_add, hΨ0, zero_add] at hhom
  rw [hhom, sub_eq_add_neg, CharTwo.neg_eq]

lemma cohomologous_awPullback_tensorProjHRight_succ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : ChainSplit Y) (m : ℕ)
    (Ψ : TensorChain X Y (m + 1) →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y (m + 1)) = 0) :
    toCohomologyClass (m + 1) ⟨awPullback (m + 1) Ψ, by
      change coboundary (X × Y) (m + 1) (awPullback (m + 1) Ψ) = 0
      rw [coboundary_awPullback, hΨ, awPullback_zero]⟩ =
    toCohomologyClass (m + 1) ⟨awPullback (m + 1) (Ψ.comp (tensorProjHRight S (m + 1))), by
      change coboundary (X × Y) (m + 1) (awPullback (m + 1) (Ψ.comp (tensorProjHRight S (m + 1)))) = 0
      rw [coboundary_awPullback, tensorCocycle_comp_tensorProjHRight S (m + 1) Ψ hΨ, awPullback_zero]⟩ := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  refine ⟨awPullback m (Ψ.comp (tensorHomotopyRight S m)), ?_⟩
  apply Subtype.ext; ext σ
  change coboundary (X × Y) m (awPullback m (Ψ.comp (tensorHomotopyRight S m))) σ =
    awPullback (m + 1) Ψ σ - awPullback (m + 1) (Ψ.comp (tensorProjHRight S (m + 1))) σ
  rw [coboundary_awPullback]
  change Ψ (tensorHomotopyRight S m (tensorBoundary X Y m (awMap X Y (m + 1) (Finsupp.single σ 1)))) =
    Ψ (awMap X Y (m + 1) (Finsupp.single σ 1)) -
    Ψ (tensorProjHRight S (m + 1) (awMap X Y (m + 1) (Finsupp.single σ 1)))
  have hhom := congrArg Ψ
    (tensorBoundary_tensorHomotopyRight_succ S m (awMap X Y (m + 1) (Finsupp.single σ 1)))
  have hΨ0 : Ψ (tensorBoundary X Y (m + 1) (tensorHomotopyRight S (m + 1) (awMap X Y (m + 1) (Finsupp.single σ 1)))) = 0 :=
    LinearMap.congr_fun hΨ _
  simp only [map_add, hΨ0, zero_add] at hhom
  rw [hhom, sub_eq_add_neg, CharTwo.neg_eq]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

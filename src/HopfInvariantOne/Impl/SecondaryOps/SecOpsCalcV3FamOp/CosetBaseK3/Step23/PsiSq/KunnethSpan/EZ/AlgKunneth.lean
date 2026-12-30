import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.ChainSplit
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraic Künneth Spanning over `ZMod 2`

Uses `ChainSplit X` to lift the projection `projH` and contracting homotopy `s` to
`TensorChain X Y`, showing that every tensor cocycle `Ψ` is cohomologous (after `awPullback`)
to a finite sum of `tensorEval φ_i ψ_i` when `SingCohomology X p` is finite for all `p ≤ n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

namespace ChainSplit

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Lift `S.projH` to the left factor of `TensorChain X Y n`. -/
noncomputable def tensorProjH (S : ChainSplit X) (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] TensorChain X Y n :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    pureTensor (by omega : s.1.1 + (n - s.1.1) = n)
      (S.projH s.1.1 (Finsupp.single s.2.1 1)) (Finsupp.single s.2.2 1)

lemma tensorProjH_pureTensor (S : ChainSplit X) {p q n : ℕ} (hpq : p + q = n)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    S.tensorProjH Y n (pureTensor hpq c₁ c₂) = pureTensor hpq (S.projH p c₁) c₂ := by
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
      simp only [tensorProjH, Finsupp.linearCombination_single, one_smul]
      exact pureTensor_cast_right (by omega : q = n - p) _ _ _

/-- Lift `S.homotopy` to the left factor of `TensorChain X Y n`. -/
noncomputable def tensorHomotopy (S : ChainSplit X) (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] TensorChain X Y (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    pureTensor (by omega : (s.1.1 + 1) + (n - s.1.1) = n + 1)
      (S.homotopy s.1.1 (Finsupp.single s.2.1 1)) (Finsupp.single s.2.2 1)

lemma tensorHomotopy_pureTensor (S : ChainSplit X) {p q n : ℕ} (hpq : p + q = n)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    S.tensorHomotopy Y n (pureTensor hpq c₁ c₂) =
      pureTensor (by omega : (p + 1) + q = n + 1) (S.homotopy p c₁) c₂ := by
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
      simp only [tensorHomotopy, Finsupp.linearCombination_single, one_smul]
      exact pureTensor_cast_right (by omega : q = n - p) _ _ _

lemma tensorBoundary_tensorHomotopy_zero (S : ChainSplit X) (c : TensorChain X Y 0) :
    tensorBoundary X Y 0 (S.tensorHomotopy Y 0 c) = c + S.tensorProjH Y 0 c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle s r =>
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    have hp0 : p = 0 := by omega
    subst hp0
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, ← smul_add]
    congr 1
    have hpt : Finsupp.single (⟨⟨0, hp⟩, (τ, η)⟩ : TensorSimplex X Y 0) (1 : ZMod 2) =
        pureTensor (Nat.zero_add 0) (Finsupp.single τ 1) (Finsupp.single η 1) := by
      rw [pureTensor_single]; simp
    rw [hpt, S.tensorHomotopy_pureTensor, S.tensorProjH_pureTensor,
      tensorBoundary_pureTensor_succ_zero, S.boundary_homotopy_zero, map_add, LinearMap.add_apply]

lemma tensorBoundary_tensorHomotopy_succ_pureTensor (S : ChainSplit X)
    {p q m : ℕ} (hpq : p + q = m + 1) (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) (pureTensor hpq c₁ c₂)) +
      S.tensorHomotopy Y m (tensorBoundary X Y m (pureTensor hpq c₁ c₂)) =
      pureTensor hpq c₁ c₂ + S.tensorProjH Y (m + 1) (pureTensor hpq c₁ c₂) := by
  rw [S.tensorHomotopy_pureTensor, S.tensorProjH_pureTensor]
  cases p with
  | zero =>
    have hq : q = m + 1 := by omega
    subst hq
    rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_zero_succ,
      S.tensorHomotopy_pureTensor, S.boundary_homotopy_zero, map_add, LinearMap.add_apply]
    rw [add_assoc, add_self_eq_zero_mod2, add_zero]
  | succ p' =>
    cases q with
    | zero =>
      have hp' : p' = m := by omega
      subst hp'
      rw [tensorBoundary_pureTensor_succ_zero, tensorBoundary_pureTensor_succ_zero,
        S.tensorHomotopy_pureTensor]
      rw [← LinearMap.add_apply, ← map_add, S.boundary_homotopy_succ, map_add, LinearMap.add_apply]
    | succ q' =>
      rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_succ_succ,
        map_add, S.tensorHomotopy_pureTensor, S.tensorHomotopy_pureTensor]
      have hrearr :
          pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) (boundary X (p' + 1) (S.homotopy (p' + 1) c₁)) c₂ +
            pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂) +
            (pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) (S.homotopy p' (boundary X p' c₁)) c₂ +
              pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂)) =
          pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1)
            (boundary X (p' + 1) (S.homotopy (p' + 1) c₁) + S.homotopy p' (boundary X p' c₁)) c₂ := by
        rw [map_add, LinearMap.add_apply]
        have hcancel :
            pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂) +
              pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂) = 0 :=
          add_self_eq_zero_mod2 _
        calc _ = (pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) (boundary X (p' + 1) (S.homotopy (p' + 1) c₁)) c₂ +
                  pureTensor (by omega : (p' + 1) + (q' + 1) = m + 1) (S.homotopy p' (boundary X p' c₁)) c₂) +
                 (pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂) +
                  pureTensor (by omega : (p' + 2) + q' = m + 1) (S.homotopy (p' + 1) c₁) (boundary Y q' c₂)) := by abel
          _ = _ := by rw [hcancel, add_zero]
      rw [hrearr, S.boundary_homotopy_succ, map_add, LinearMap.add_apply]

lemma tensorBoundary_tensorHomotopy_succ (S : ChainSplit X) (m : ℕ)
    (c : TensorChain X Y (m + 1)) :
    tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) c) +
      S.tensorHomotopy Y m (tensorBoundary X Y m c) =
      c + S.tensorProjH Y (m + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add]
    calc (tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) a) +
            tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) b)) +
          (S.tensorHomotopy Y m (tensorBoundary X Y m a) +
            S.tensorHomotopy Y m (tensorBoundary X Y m b))
        = (tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) a) +
            S.tensorHomotopy Y m (tensorBoundary X Y m a)) +
          (tensorBoundary X Y (m + 1) (S.tensorHomotopy Y (m + 1) b) +
            S.tensorHomotopy Y m (tensorBoundary X Y m b)) := by abel
      _ = (a + S.tensorProjH Y (m + 1) a) + (b + S.tensorProjH Y (m + 1) b) := by rw [ha, hb]
      _ = (a + b) + (S.tensorProjH Y (m + 1) a + S.tensorProjH Y (m + 1) b) := by abel
  | hsingle s r =>
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, ← smul_add]
    congr 1
    have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (m + 1)) (1 : ZMod 2) =
        pureTensor (by omega : p + (m + 1 - p) = m + 1)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt]
    exact S.tensorBoundary_tensorHomotopy_succ_pureTensor _ _ _

lemma tensorBoundary_pureTensor_of_cycle {p q n : ℕ} (hpq : p + (q + 1) = n + 1)
    (z : cyclesSub X p) (c₂ : SingChain Y (q + 1)) :
    tensorBoundary X Y n (pureTensor hpq z.1 c₂) =
      pureTensor (by omega : p + q = n) z.1 (boundary Y q c₂) := by
  cases p with
  | zero =>
    have hq : q = n := by omega
    subst hq
    exact tensorBoundary_pureTensor_zero_succ _ z.1 c₂
  | succ p' =>
    rw [tensorBoundary_pureTensor_succ_succ]
    have hz : boundary X p' z.1 = 0 := z.2
    rw [hz, map_zero, LinearMap.zero_apply, zero_add]

lemma projH_boundary (S : ChainSplit X) (p : ℕ) (y : SingChain X (p + 1)) :
    S.projH p (boundary X p y) = 0 := by
  change (S.toH p (boundary X p y)).1.1 = 0
  rw [S.toH_boundary]; rfl

lemma tensorCocycle_comp_tensorProjH_pureTensor (S : ChainSplit X) {p q n : ℕ}
    (hpq : p + q = n + 1) (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    Ψ (S.tensorProjH Y n (tensorBoundary X Y n (pureTensor hpq c₁ c₂))) = 0 := by
  cases p with
  | zero =>
    have hqn : q = n + 1 := by omega
    subst hqn
    rw [tensorBoundary_pureTensor_zero_succ, S.tensorProjH_pureTensor]
    have hcycle : S.projH 0 c₁ = (S.toH 0 c₁).1.1 := rfl
    rw [hcycle, ← tensorBoundary_pureTensor_of_cycle (by omega : 0 + (n + 1) = n + 1)]
    exact LinearMap.congr_fun hΨ _
  | succ p' =>
    cases q with
    | zero =>
      have hp' : p' = n := by omega
      subst hp'
      rw [tensorBoundary_pureTensor_succ_zero, S.tensorProjH_pureTensor, S.projH_boundary]
      simp
    | succ q' =>
      rw [tensorBoundary_pureTensor_succ_succ, map_add, S.tensorProjH_pureTensor,
        S.tensorProjH_pureTensor, S.projH_boundary]
      simp only [map_zero, LinearMap.zero_apply, zero_add]
      have hcycle : S.projH (p' + 1) c₁ = (S.toH (p' + 1) c₁).1.1 := rfl
      rw [hcycle, ← tensorBoundary_pureTensor_of_cycle (by omega : (p' + 1) + (q' + 1) = n + 1)]
      exact LinearMap.congr_fun hΨ _

lemma tensorCocycle_comp_tensorProjH (S : ChainSplit X) (n : ℕ)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0) :
    (Ψ.comp (S.tensorProjH Y n)).comp (tensorBoundary X Y n) = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (n + 1)) (1 : ZMod 2) =
      pureTensor (by omega : p + (n + 1 - p) = n + 1)
        (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
  rw [hpt]
  exact S.tensorCocycle_comp_tensorProjH_pureTensor _ Ψ hΨ _ _

private lemma tensorEval_zero_left {a b m : ℕ} (hab : a + b = m) (β : SingCochain Y b) :
    tensorEval hab (0 : SingCochain X a) β = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp [tensorEval]

private lemma tensorEval_zero_right {a b m : ℕ} (hab : a + b = m) (α : SingCochain X a) :
    tensorEval hab α (0 : SingCochain Y b) = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp [tensorEval]

private lemma cohomologyMap_toCohomologyClass' {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ) (φ : LinearMap.ker (coboundary B n)) :
    cohomologyMap f n (toCohomologyClass n φ) =
      toCohomologyClass n ⟨cochainPullback f n φ.1, by
        change coboundary A n (cochainPullback f n φ.1) = 0
        rw [coboundary_pullback]
        have hφ : coboundary B n φ.1 = 0 := φ.2
        rw [hφ]; ext _; simp [cochainPullback]⟩ := by
  cases n <;> rfl

private lemma cupProduct_toCohomologyClass' {A : Type} [TopologicalSpace A]
    (p q : ℕ) (φ : LinearMap.ker (coboundary A p)) (ψ : LinearMap.ker (coboundary A q)) :
    cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψ) =
      toCohomologyClass (p + q) ⟨cupCochain p q φ.1 ψ.1, by
        change coboundary A (p + q) (cupCochain p q φ.1 ψ.1) = 0
        rw [coboundary_cupCochain]
        have hφ : coboundary A p φ.1 = 0 := φ.2
        have hψ : coboundary A q ψ.1 = 0 := ψ.2
        have h1 : cupCochain (p + 1) q (0 : SingCochain A (p + 1)) ψ.1 = 0 := by
          ext _; simp [cupCochain]
        have h2 : cupCochain p (q + 1) φ.1 (0 : SingCochain A (q + 1)) = 0 := by
          ext _; simp [cupCochain]
        rw [hφ, hψ, h1, h2, map_zero, add_zero]⟩ := by
  cases p <;> cases q <;> rfl

private noncomputable def tensorEvalCocycle {p q n : ℕ} (hpq : p + q = n)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary Y q)) :
    LinearMap.ker (coboundary (X × Y) n) :=
  ⟨awPullback n (tensorEval hpq φ.1 ψ.1), by
    change coboundary (X × Y) n (awPullback n (tensorEval hpq φ.1 ψ.1)) = 0
    rw [coboundary_awPullback]
    have h0 : (tensorEval hpq φ.1 ψ.1).comp (tensorBoundary X Y n) = 0 := by
      apply LinearMap.ext; intro c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorEval_tensorBoundary]
      have hφ : coboundary X p φ.1 = 0 := φ.2
      have hψ : coboundary Y q ψ.1 = 0 := ψ.2
      rw [hφ, hψ, tensorEval_zero_left, tensorEval_zero_right, LinearMap.zero_apply, add_zero]
    rw [h0, awPullback_zero]⟩

lemma awPullback_tensorEval_mem_crossProdSpan {p q n : ℕ} (hpq : p + q = n)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary Y q)) :
    toCohomologyClass n (tensorEvalCocycle hpq φ ψ) ∈ crossProdSpan X Y n := by
  have heq :
      toCohomologyClass n (tensorEvalCocycle hpq φ ψ) =
        cohomologyCast hpq (crossProd p q (toCohomologyClass p φ) (toCohomologyClass q ψ)) := by
    subst hpq
    simp only [cohomologyCast, LinearEquiv.refl_apply, crossProd]
    rw [cohomologyMap_toCohomologyClass', cohomologyMap_toCohomologyClass',
      cupProduct_toCohomologyClass']
    congr 1
    apply Subtype.ext
    simpa [cochainCast, tensorEvalCocycle] using awPullback_tensorEval rfl φ.1 ψ.1
  rw [heq]
  exact Submodule.subset_span ⟨p, q, hpq, toCohomologyClass p φ, toCohomologyClass q ψ, rfl⟩

private noncomputable def finBasisH (S : ChainSplit X) (p : ℕ)
    (hfin : Finite (SingCohomology X p)) :
    Basis (Fin (Module.finrank (ZMod 2) (S.H p))) (ZMod 2) (S.H p) :=
  letI : Finite (SingCohomology X p) := hfin
  letI : Finite (S.H p) := S.finite_H_of_finite_cohom p
  letI : Module.Finite (ZMod 2) (S.H p) := Module.Finite.of_finite
  Module.finBasis (ZMod 2) (S.H p)

private lemma projH_eq_sum_basis (S : ChainSplit X) (p : ℕ) {ι : Type*} [Fintype ι]
    (b : Basis ι (ZMod 2) (S.H p)) (c : SingChain X p) :
    S.projH p c = ∑ i : ι, (b.coord i (S.toH p c)) • (b i).1.1 := by
  have hb := (b.sum_repr (S.toH p c)).symm
  have hval := congrArg (fun x : S.H p => x.1.1) hb
  change S.projH p c = ((∑ i, (b.repr (S.toH p c) i) • b i).1 : cyclesSub X p).1 at hval
  rw [AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum] at hval
  simpa [SetLike.val_smul] using hval

private lemma psi_tensorProjH_pureTensor (S : ChainSplit X) {p₀ n : ℕ} (hp₀ : p₀ < n + 1)
    {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) (S.H p₀))
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (τ : SingSimplex X p₀) (η : SingSimplex Y (n - p₀)) :
    Ψ (S.tensorProjH Y n (pureTensor (by omega : p₀ + (n - p₀) = n)
        (Finsupp.single τ 1) (Finsupp.single η 1))) =
      ∑ i : ι, tensorEval (by omega : p₀ + (n - p₀) = n)
        (S.cocycleOfDual p₀ (b.coord i)).1
        (fun η' => Ψ (pureTensor (by omega : p₀ + (n - p₀) = n) (b i).1.1 (Finsupp.single η' 1)))
        (pureTensor (by omega : p₀ + (n - p₀) = n) (Finsupp.single τ 1) (Finsupp.single η 1)) := by
  rw [S.tensorProjH_pureTensor, projH_eq_sum_basis S p₀ b, map_sum, LinearMap.coeFn_sum,
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul,
    tensorEval_pureTensor_eq, S.evalCochain_cocycleOfDual, evalCochain_single]

private lemma cohomologous_awPullback_tensorProjH (S : ChainSplit X) (n : ℕ)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0) :
    toCohomologyClass n ⟨awPullback n Ψ, by
      change coboundary (X × Y) n (awPullback n Ψ) = 0
      rw [coboundary_awPullback, hΨ, awPullback_zero]⟩ =
    toCohomologyClass n ⟨awPullback n (Ψ.comp (S.tensorProjH Y n)), by
      change coboundary (X × Y) n (awPullback n (Ψ.comp (S.tensorProjH Y n))) = 0
      rw [coboundary_awPullback, S.tensorCocycle_comp_tensorProjH n Ψ hΨ, awPullback_zero]⟩ := by
  cases n with
  | zero =>
    congr 1; apply Subtype.ext; ext σ
    have h0 := congrArg Ψ (S.tensorBoundary_tensorHomotopy_zero (awMap X Y 0 (Finsupp.single σ 1)))
    have hΨ0 : Ψ (tensorBoundary X Y 0 (S.tensorHomotopy Y 0 (awMap X Y 0 (Finsupp.single σ 1)))) = 0 :=
      LinearMap.congr_fun hΨ _
    rw [hΨ0, map_add] at h0
    change Ψ (awMap X Y 0 (Finsupp.single σ 1)) = Ψ (S.tensorProjH Y 0 (awMap X Y 0 (Finsupp.single σ 1)))
    have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hadd0 _ _ h0.symm
  | succ m =>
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

private lemma psi_tensorProjH_eq_sum (S : ChainSplit X) (n : ℕ)
    (hfin : ∀ p ≤ n, Finite (SingCohomology X p))
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) (c : TensorChain X Y n) :
    Ψ (S.tensorProjH Y n c) =
      ∑ p : Fin (n + 1),
        let b := finBasisH S p.1 (hfin p.1 (Nat.lt_succ_iff.mp p.2))
        ∑ i,
          tensorEval (by omega : p.1 + (n - p.1) = n)
            (S.cocycleOfDual p.1 (b.coord i)).1
            (fun η => Ψ (pureTensor (by omega : p.1 + (n - p.1) = n) (b i).1.1 (Finsupp.single η 1))) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | hsingle s r =>
    rcases s with ⟨⟨p₀, hp₀⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    have hpt : Finsupp.single (⟨⟨p₀, hp₀⟩, (τ, η)⟩ : TensorSimplex X Y n) (1 : ZMod 2) =
        pureTensor (by omega : p₀ + (n - p₀) = n)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt]
    rw [Finset.sum_eq_single (⟨p₀, hp₀⟩ : Fin (n + 1))]
    · exact psi_tensorProjH_pureTensor S hp₀
        (finBasisH S p₀ (hfin p₀ (Nat.lt_succ_iff.mp hp₀))) Ψ τ η
    · intro p' _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      exact tensorEval_pureTensor_ne _ _ (fun h => hne (Fin.ext h.symm)) _ _ _ _
    · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def psiSliceCocycle {p q n : ℕ} (hpq : p + q = n)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0)
    (z : cyclesSub X p) : LinearMap.ker (coboundary Y q) :=
  ⟨fun η => Ψ (pureTensor hpq z.1 (Finsupp.single η 1)), by
    change coboundary Y q _ = 0
    ext η
    change ∑ j : Fin (q + 2),
      Ψ (pureTensor hpq z.1 (Finsupp.single (η.comp (faceMap j)) 1)) = 0
    rw [← map_sum, ← map_sum, ← boundary_single,
      ← tensorBoundary_pureTensor_of_cycle (by omega : p + (q + 1) = n + 1) z]
    exact LinearMap.congr_fun hΨ _⟩

/-- Main algebraic Künneth theorem: if `H^p(X; ℤ₂)` is finite for all `p ≤ n`, then the
`awPullback` of any tensor `n`-cocycle lies in `crossProdSpan X Y n`. -/
theorem tensorCocycle_mem_crossProdSpan (S : ChainSplit X) (n : ℕ)
    (hfin : ∀ p ≤ n, Finite (SingCohomology X p))
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X Y n) = 0) :
    toCohomologyClass n ⟨awPullback n Ψ, by
      change coboundary (X × Y) n (awPullback n Ψ) = 0
      rw [coboundary_awPullback, hΨ, awPullback_zero]⟩ ∈ crossProdSpan X Y n := by
  have hΨP : (Ψ.comp (S.tensorProjH Y n)).comp (tensorBoundary X Y n) = 0 :=
    S.tensorCocycle_comp_tensorProjH n Ψ hΨ
  rw [cohomologous_awPullback_tensorProjH S n Ψ hΨ]
  let term : (p : Fin (n + 1)) → LinearMap.ker (coboundary (X × Y) n) := fun p =>
    let b := finBasisH S p.1 (hfin p.1 (Nat.lt_succ_iff.mp p.2))
    ∑ i, tensorEvalCocycle (by omega : p.1 + (n - p.1) = n)
      (S.cocycleOfDual p.1 (b.coord i))
      (psiSliceCocycle (by omega : p.1 + (n - p.1) = n) Ψ hΨ (b i).1)
  have hsumEq :
      (⟨awPullback n (Ψ.comp (S.tensorProjH Y n)), by
        change coboundary (X × Y) n _ = 0; rw [coboundary_awPullback, hΨP, awPullback_zero]⟩ :
        LinearMap.ker (coboundary (X × Y) n)) = ∑ p : Fin (n + 1), term p := by
    apply Subtype.ext
    ext σ
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, awPullback, LinearMap.comp_apply]
    rw [psi_tensorProjH_eq_sum S n hfin Ψ (awMap X Y n (Finsupp.single σ 1))]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [term]
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [hsumEq, map_sum]
  refine Submodule.sum_mem (crossProdSpan X Y n) fun p _ => ?_
  dsimp only [term]
  rw [map_sum]
  refine Submodule.sum_mem (crossProdSpan X Y n) fun i _ => ?_
  exact awPullback_tensorEval_mem_crossProdSpan _ _ _

end ChainSplit

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

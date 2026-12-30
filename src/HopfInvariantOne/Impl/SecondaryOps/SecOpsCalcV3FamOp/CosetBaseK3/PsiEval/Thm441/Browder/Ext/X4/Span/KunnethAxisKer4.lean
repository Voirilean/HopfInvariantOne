import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.TensorProjRight
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PairRed
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Degree-4 Axis-Kernel Künneth Lemma Without High-Degree Finiteness

Given a path-connected space `X` with `H^1(X; ℤ₂) = 0` and `H^2(X; ℤ₂) = ℤ₂ · u₂`,
every class `w ∈ H^4(X × X; ℤ₂)` vanishing on both coordinate axes `x ↦ (x, x₀)` and
`x ↦ (x₀, x)` is a `ℤ₂`-multiple of `π₁^*(u₂) ∪ π₂^*(u₂)`.

Crucially, this requires no finiteness hypothesis on `H^3(X; ℤ₂)` or `H^4(X; ℤ₂)`:
projecting both factors of `TensorChain X X 4` onto the homology summands of
`mkChainSplit X` ensures that in every bidegree `(p, 4 - p)`, at least one factor
lies in degree `≤ 2` and hence has a finite basis.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.TwoCell (cohomologyMap_zero_cohomologyOne)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
  (exists_smul_cohomologyOne_of_pathConnected)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
  (cohomologyMap_const_eq_zero)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

noncomputable section

private lemma projH_eq_sum_basis {X : Type} [TopologicalSpace X] (S : ChainSplit X) (p : ℕ)
    {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) (S.H p)) (c : SingChain X p) :
    S.projH p c = ∑ i : ι, (b.coord i (S.toH p c)) • (b i).1.1 := by
  have hb := (b.sum_repr (S.toH p c)).symm
  have hval := congrArg (fun x : S.H p => x.1.1) hb
  change S.projH p c = ((∑ i, (b.repr (S.toH p c) i) • b i).1 : cyclesSub X p).1 at hval
  rw [AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum] at hval
  simpa [SetLike.val_smul] using hval

private def finBasisH {X : Type} [TopologicalSpace X] (S : ChainSplit X) (p : ℕ)
    (hfin : Finite (SingCohomology X p)) :
    Basis (Fin (Module.finrank (ZMod 2) (S.H p))) (ZMod 2) (S.H p) :=
  letI : Finite (SingCohomology X p) := hfin
  letI : Finite (S.H p) := S.finite_H_of_finite_cohom p
  letI : Module.Finite (ZMod 2) (S.H p) := Module.Finite.of_finite
  Module.finBasis (ZMod 2) (S.H p)

private def psiSliceLeft {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) (hΨ : Ψ.comp (tensorBoundary X Y n) = 0)
    (z : cyclesSub X p) : LinearMap.ker (coboundary Y q) :=
  ⟨fun η => Ψ (pureTensor hpq z.1 (Finsupp.single η 1)), by
    change coboundary Y q _ = 0; ext η
    change ∑ j : Fin (q + 2), Ψ (pureTensor hpq z.1 (Finsupp.single (η.comp (faceMap j)) 1)) = 0
    rw [← map_sum, ← map_sum, ← boundary_single,
      ← ChainSplit.tensorBoundary_pureTensor_of_cycle (by omega : p + (q + 1) = n + 1) z]
    exact LinearMap.congr_fun hΨ _⟩

private def psiSliceRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) (hΨ : Ψ.comp (tensorBoundary X Y n) = 0)
    (z : cyclesSub Y q) : LinearMap.ker (coboundary X p) :=
  ⟨fun τ => Ψ (pureTensor hpq (Finsupp.single τ 1) z.1), by
    change coboundary X p _ = 0; ext τ
    change ∑ j : Fin (p + 2), Ψ (pureTensor hpq (Finsupp.single (τ.comp (faceMap j)) 1) z.1) = 0
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, ← boundary_single,
      ← tensorBoundary_pureTensor_of_cycle_right (by omega : (p + 1) + q = n + 1) _ z]
    exact LinearMap.congr_fun hΨ _⟩

private lemma tensorEval_zero_left' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b m : ℕ} (hab : a + b = m) (β : SingCochain Y b) :
    tensorEval hab (0 : SingCochain X a) β = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring; simp [tensorEval]

private lemma tensorEval_zero_right' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b m : ℕ} (hab : a + b = m) (α : SingCochain X a) :
    tensorEval hab α (0 : SingCochain Y b) = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring; simp [tensorEval]

private def tensorEvalCocycle' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n)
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
      rw [hφ, hψ, tensorEval_zero_left', tensorEval_zero_right', LinearMap.zero_apply, add_zero]
    rw [h0, awPullback_zero]⟩

private lemma toCohomologyClass_tensorEvalCocycle'
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary Y q)) :
    toCohomologyClass n (tensorEvalCocycle' hpq φ ψ) ∈ crossProdSpan X Y n :=
  ChainSplit.awPullback_tensorEval_mem_crossProdSpan hpq φ ψ

private lemma sum_tensorEval_pureTensor_ne
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b p q n : ℕ} (hab : a + b = n) (hpq : p + q = n) (hne : a ≠ p)
    {ι : Type*} [Fintype ι] (f : ι → SingCochain X a) (g : ι → SingCochain Y b)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    (∑ i : ι, tensorEval hab (f i) (g i) (pureTensor hpq c₁ c₂)) = 0 :=
  Finset.sum_eq_zero fun i _ => tensorEval_pureTensor_ne hab hpq hne.symm (f i) (g i) c₁ c₂

private lemma psi_eq_sum_left {X : Type} [TopologicalSpace X] (S : ChainSplit X)
    {p q : ℕ} (hpq : p + q = 4) {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) (S.H p))
    (Ψ Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (hΨ₂_pure : ∀ (c₁ : SingChain X p) (c₂ : SingChain X q),
      Ψ₂ (pureTensor hpq c₁ c₂) = Ψ (pureTensor hpq (S.projH p c₁) (S.projH q c₂)))
    (hΨ₂_fixL : ∀ (h : S.H p) (c₂ : SingChain X q),
      Ψ (pureTensor hpq h.1.1 (S.projH q c₂)) = Ψ₂ (pureTensor hpq h.1.1 c₂))
    (τ : SingSimplex X p) (η : SingSimplex X q) :
    Ψ₂ (pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1)) =
      ∑ i : ι, tensorEval hpq (S.cocycleOfDual p (b.coord i)).1
        (psiSliceLeft hpq Ψ₂ hΨ₂ (b i).1).1
        (pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1)) := by
  rw [hΨ₂_pure, projH_eq_sum_basis S p b, map_sum, LinearMap.coeFn_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul,
    hΨ₂_fixL, tensorEval_pureTensor_eq, S.evalCochain_cocycleOfDual, evalCochain_single]
  rfl

private lemma psi_eq_sum_right {X : Type} [TopologicalSpace X] (S : ChainSplit X)
    {p q : ℕ} (hpq : p + q = 4) {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) (S.H q))
    (Ψ Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (hΨ₂_pure : ∀ (c₁ : SingChain X p) (c₂ : SingChain X q),
      Ψ₂ (pureTensor hpq c₁ c₂) = Ψ (pureTensor hpq (S.projH p c₁) (S.projH q c₂)))
    (hΨ₂_fixR : ∀ (c₁ : SingChain X p) (h : S.H q),
      Ψ (pureTensor hpq (S.projH p c₁) h.1.1) = Ψ₂ (pureTensor hpq c₁ h.1.1))
    (τ : SingSimplex X p) (η : SingSimplex X q) :
    Ψ₂ (pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1)) =
      ∑ i : ι, tensorEval hpq (psiSliceRight hpq Ψ₂ hΨ₂ (b i).1).1
        (S.cocycleOfDual q (b.coord i)).1
        (pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1)) := by
  rw [hΨ₂_pure, projH_eq_sum_basis S q b, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
    hΨ₂_fixR, tensorEval_pureTensor_eq, S.evalCochain_cocycleOfDual, evalCochain_single, mul_comm]
  rfl

private lemma tensorEvalCocycle'_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary Y q))
    (σ : SingSimplex (X × Y) n) :
    (tensorEvalCocycle' hpq φ ψ).1 σ =
      tensorEval hpq φ.1 ψ.1 (awMap X Y n (Finsupp.single σ 1)) := rfl

private def deg4TermEval {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (p : Fin 5) : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2 :=
  match p with
  | ⟨0, _⟩ => ∑ i, tensorEval (rfl : 0 + 4 = 4) (S.cocycleOfDual 0 (b0.coord i)).1
      (psiSliceLeft (rfl : 0 + 4 = 4) Ψ₂ hΨ₂ (b0 i).1).1
  | ⟨1, _⟩ => ∑ i, tensorEval (rfl : 1 + 3 = 4) (S.cocycleOfDual 1 (b1.coord i)).1
      (psiSliceLeft (rfl : 1 + 3 = 4) Ψ₂ hΨ₂ (b1 i).1).1
  | ⟨2, _⟩ => ∑ i, tensorEval (rfl : 2 + 2 = 4) (S.cocycleOfDual 2 (b2.coord i)).1
      (psiSliceLeft (rfl : 2 + 2 = 4) Ψ₂ hΨ₂ (b2 i).1).1
  | ⟨3, _⟩ => ∑ i, tensorEval (rfl : 3 + 1 = 4)
      (psiSliceRight (rfl : 3 + 1 = 4) Ψ₂ hΨ₂ (b1 i).1).1 (S.cocycleOfDual 1 (b1.coord i)).1
  | ⟨4, _⟩ => ∑ i, tensorEval (rfl : 4 + 0 = 4)
      (psiSliceRight (rfl : 4 + 0 = 4) Ψ₂ hΨ₂ (b0 i).1).1 (S.cocycleOfDual 0 (b0.coord i)).1

private def deg4TermCocycle {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (p : Fin 5) : LinearMap.ker (coboundary (X × X) 4) :=
  match p with
  | ⟨0, _⟩ => ∑ i, tensorEvalCocycle' (rfl : 0 + 4 = 4) (S.cocycleOfDual 0 (b0.coord i))
      (psiSliceLeft (rfl : 0 + 4 = 4) Ψ₂ hΨ₂ (b0 i).1)
  | ⟨1, _⟩ => ∑ i, tensorEvalCocycle' (rfl : 1 + 3 = 4) (S.cocycleOfDual 1 (b1.coord i))
      (psiSliceLeft (rfl : 1 + 3 = 4) Ψ₂ hΨ₂ (b1 i).1)
  | ⟨2, _⟩ => ∑ i, tensorEvalCocycle' (rfl : 2 + 2 = 4) (S.cocycleOfDual 2 (b2.coord i))
      (psiSliceLeft (rfl : 2 + 2 = 4) Ψ₂ hΨ₂ (b2 i).1)
  | ⟨3, _⟩ => ∑ i, tensorEvalCocycle' (rfl : 3 + 1 = 4)
      (psiSliceRight (rfl : 3 + 1 = 4) Ψ₂ hΨ₂ (b1 i).1) (S.cocycleOfDual 1 (b1.coord i))
  | ⟨4, _⟩ => ∑ i, tensorEvalCocycle' (rfl : 4 + 0 = 4)
      (psiSliceRight (rfl : 4 + 0 = 4) Ψ₂ hΨ₂ (b0 i).1) (S.cocycleOfDual 0 (b0.coord i))

private lemma deg4TermCocycle_apply {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (p : Fin 5) (σ : SingSimplex (X × X) 4) :
    (deg4TermCocycle S b0 b1 b2 Ψ₂ hΨ₂ p).1 σ =
      deg4TermEval S b0 b1 b2 Ψ₂ hΨ₂ p (awMap X X 4 (Finsupp.single σ 1)) := by
  fin_cases p <;>
    simp only [deg4TermCocycle, deg4TermEval, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply,
      LinearMap.coeFn_sum, tensorEvalCocycle'_apply]

private lemma deg4TermCocycle_mem {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (p : Fin 5) :
    toCohomologyClass 4 (deg4TermCocycle S b0 b1 b2 Ψ₂ hΨ₂ p) ∈ crossProdSpan X X 4 := by
  have hmk_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → LinearMap.ker (coboundary (X × X) 4)),
      toCohomologyClass 4 (∑ i ∈ s, f i) = ∑ i ∈ s, toCohomologyClass 4 (f i) := fun s f =>
    map_sum (Submodule.mkQ _) f s
  fin_cases p <;>
    · dsimp only [deg4TermCocycle]
      rw [hmk_sum]
      exact Submodule.sum_mem _ fun i _ => toCohomologyClass_tensorEvalCocycle' _ _ _

private lemma deg4TermEval_pureTensor_ne {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (p' : Fin 5) {p₀ q₀ : ℕ} (hpq : p₀ + q₀ = 4) (hne : p'.1 ≠ p₀)
    (c₁ : SingChain X p₀) (c₂ : SingChain X q₀) :
    deg4TermEval S b0 b1 b2 Ψ₂ hΨ₂ p' (pureTensor hpq c₁ c₂) = 0 := by
  fin_cases p' <;>
    · simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ =>
        tensorEval_pureTensor_ne _ hpq (fun h => hne h.symm) _ _ _ _

private lemma psi2_eq_sum_deg4 {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (hΨ₂_pure : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (c₂ : SingChain X q),
      Ψ₂ (pureTensor hpq c₁ c₂) = Ψ (pureTensor hpq (S.projH p c₁) (S.projH q c₂)))
    (hΨ₂_fixL : ∀ (p q : ℕ) (hpq : p + q = 4) (h : S.H p) (c₂ : SingChain X q),
      Ψ (pureTensor hpq h.1.1 (S.projH q c₂)) = Ψ₂ (pureTensor hpq h.1.1 c₂))
    (hΨ₂_fixR : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (h : S.H q),
      Ψ (pureTensor hpq (S.projH p c₁) h.1.1) = Ψ₂ (pureTensor hpq c₁ h.1.1))
    (c : TensorChain X X 4) :
    Ψ₂ c = ∑ p : Fin 5, deg4TermEval S b0 b1 b2 Ψ₂ hΨ₂ p c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | hsingle s r =>
    rcases s with ⟨⟨p₀, hp₀⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    have hpt : Finsupp.single (⟨⟨p₀, hp₀⟩, (τ, η)⟩ : TensorSimplex X X 4) (1 : ZMod 2) =
        pureTensor (by omega : p₀ + (4 - p₀) = 4)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt, Finset.sum_eq_single (⟨p₀, hp₀⟩ : Fin 5)]
    · match p₀, hp₀, τ, η with
      | 0, _, τ, η =>
        simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
        exact psi_eq_sum_left S (rfl : 0 + 4 = 4) b0 Ψ Ψ₂ hΨ₂ (hΨ₂_pure 0 4 rfl) (hΨ₂_fixL 0 4 rfl) τ η
      | 1, _, τ, η =>
        simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
        exact psi_eq_sum_left S (rfl : 1 + 3 = 4) b1 Ψ Ψ₂ hΨ₂ (hΨ₂_pure 1 3 rfl) (hΨ₂_fixL 1 3 rfl) τ η
      | 2, _, τ, η =>
        simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
        exact psi_eq_sum_left S (rfl : 2 + 2 = 4) b2 Ψ Ψ₂ hΨ₂ (hΨ₂_pure 2 2 rfl) (hΨ₂_fixL 2 2 rfl) τ η
      | 3, _, τ, η =>
        simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
        exact psi_eq_sum_right S (rfl : 3 + 1 = 4) b1 Ψ Ψ₂ hΨ₂ (hΨ₂_pure 3 1 rfl) (hΨ₂_fixR 3 1 rfl) τ η
      | 4, _, τ, η =>
        simp only [deg4TermEval, LinearMap.coeFn_sum, Finset.sum_apply]
        exact psi_eq_sum_right S (rfl : 4 + 0 = 4) b0 Ψ Ψ₂ hΨ₂ (hΨ₂_pure 4 0 rfl) (hΨ₂_fixR 4 0 rfl) τ η
      | n + 5, hp₀, _, _ => omega
    · intro p' _ hne
      exact deg4TermEval_pureTensor_ne S b0 b1 b2 Ψ₂ hΨ₂ p' (p₀ := p₀) (q₀ := 4 - p₀)
        (by omega) (fun h => hne (Fin.ext h)) _ _
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma awPullback_apply' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) (σ : SingSimplex (X × Y) n) :
    awPullback n Ψ σ = Ψ (awMap X Y n (Finsupp.single σ 1)) := rfl

private lemma awPullback_mem_crossProdSpan_deg4 {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    {ι0 ι1 ι2 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (b0 : Basis ι0 (ZMod 2) (S.H 0))
    (b1 : Basis ι1 (ZMod 2) (S.H 1))
    (b2 : Basis ι2 (ZMod 2) (S.H 2))
    (Ψ Ψ₂ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ₂ : Ψ₂.comp (tensorBoundary X X 4) = 0)
    (hΨ₂_pure : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (c₂ : SingChain X q),
      Ψ₂ (pureTensor hpq c₁ c₂) = Ψ (pureTensor hpq (S.projH p c₁) (S.projH q c₂)))
    (hΨ₂_fixL : ∀ (p q : ℕ) (hpq : p + q = 4) (h : S.H p) (c₂ : SingChain X q),
      Ψ (pureTensor hpq h.1.1 (S.projH q c₂)) = Ψ₂ (pureTensor hpq h.1.1 c₂))
    (hΨ₂_fixR : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (h : S.H q),
      Ψ (pureTensor hpq (S.projH p c₁) h.1.1) = Ψ₂ (pureTensor hpq c₁ h.1.1)) :
    toCohomologyClass 4
      ⟨awPullback 4 Ψ₂, by
        change coboundary (X × X) 4 (awPullback 4 Ψ₂) = 0
        rw [coboundary_awPullback, hΨ₂, awPullback_zero]⟩ ∈ crossProdSpan X X 4 := by
  have hcoc_eq :
      (⟨awPullback 4 Ψ₂, by
        change coboundary (X × X) 4 (awPullback 4 Ψ₂) = 0
        rw [coboundary_awPullback, hΨ₂, awPullback_zero]⟩ : LinearMap.ker (coboundary (X × X) 4)) =
      ∑ p : Fin 5, deg4TermCocycle S b0 b1 b2 Ψ₂ hΨ₂ p := by
    apply Subtype.ext; ext σ
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, deg4TermCocycle_apply]
    rw [awPullback_apply']
    exact psi2_eq_sum_deg4 S b0 b1 b2 Ψ Ψ₂ hΨ₂ hΨ₂_pure hΨ₂_fixL hΨ₂_fixR
      (awMap X X 4 (Finsupp.single σ 1))
  rw [hcoc_eq]
  have hmk_sum : toCohomologyClass 4 (∑ p : Fin 5, deg4TermCocycle S b0 b1 b2 Ψ₂ hΨ₂ p) =
      ∑ p : Fin 5, toCohomologyClass 4 (deg4TermCocycle S b0 b1 b2 Ψ₂ hΨ₂ p) :=
    map_sum (Submodule.mkQ _) _ _
  rw [hmk_sum]
  exact Submodule.sum_mem _ fun p _ => deg4TermCocycle_mem S b0 b1 b2 Ψ₂ hΨ₂ p

private lemma awPullback_mem_crossProdSpan_deg4_of_split {X : Type} [TopologicalSpace X]
    (S : ChainSplit X)
    (hfin0 : Finite (SingCohomology X 0))
    (hfin1 : Finite (SingCohomology X 1))
    (hfin2 : Finite (SingCohomology X 2))
    (Ψ : TensorChain X X 4 →ₗ[ZMod 2] ZMod 2)
    (hΨ : Ψ.comp (tensorBoundary X X 4) = 0) :
    toCohomologyClass 4
      ⟨awPullback 4 Ψ, by
        change coboundary (X × X) 4 (awPullback 4 Ψ) = 0
        rw [coboundary_awPullback, hΨ, awPullback_zero]⟩ ∈ crossProdSpan X X 4 := by
  rw [cohomologous_awPullback_tensorProjH_succ S 3 Ψ hΨ]
  have hΨ₁ : (Ψ.comp (S.tensorProjH X 4)).comp (tensorBoundary X X 4) = 0 :=
    S.tensorCocycle_comp_tensorProjH 4 Ψ hΨ
  rw [cohomologous_awPullback_tensorProjHRight_succ S 3 (Ψ.comp (S.tensorProjH X 4)) hΨ₁]
  have hΨ₂ : ((Ψ.comp (S.tensorProjH X 4)).comp (tensorProjHRight S 4)).comp
      (tensorBoundary X X 4) = 0 :=
    tensorCocycle_comp_tensorProjHRight S 4 (Ψ.comp (S.tensorProjH X 4)) hΨ₁
  have hΨ₂_pure : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (c₂ : SingChain X q),
      ((Ψ.comp (S.tensorProjH X 4)).comp (tensorProjHRight S 4)) (pureTensor hpq c₁ c₂) =
        Ψ (pureTensor hpq (S.projH p c₁) (S.projH q c₂)) := fun _ _ hpq c₁ c₂ => by
    simp only [LinearMap.comp_apply, tensorProjHRight_pureTensor, S.tensorProjH_pureTensor]
  have hΨ₂_fixL : ∀ (p q : ℕ) (hpq : p + q = 4) (h : S.H p) (c₂ : SingChain X q),
      Ψ (pureTensor hpq h.1.1 (S.projH q c₂)) =
        ((Ψ.comp (S.tensorProjH X 4)).comp (tensorProjHRight S 4)) (pureTensor hpq h.1.1 c₂) :=
    fun p q hpq h c₂ => by
      rw [hΨ₂_pure]
      have hfix : S.projH p h.1.1 = h.1.1 := by
        change (S.toH p h.1.1).1.1 = h.1.1; rw [S.toH_of_H]
      rw [hfix]
  have hΨ₂_fixR : ∀ (p q : ℕ) (hpq : p + q = 4) (c₁ : SingChain X p) (h : S.H q),
      Ψ (pureTensor hpq (S.projH p c₁) h.1.1) =
        ((Ψ.comp (S.tensorProjH X 4)).comp (tensorProjHRight S 4)) (pureTensor hpq c₁ h.1.1) :=
    fun p q hpq c₁ h => by
      rw [hΨ₂_pure]
      have hfix : S.projH q h.1.1 = h.1.1 := by
        change (S.toH q h.1.1).1.1 = h.1.1; rw [S.toH_of_H]
      rw [hfix]
  exact awPullback_mem_crossProdSpan_deg4 S
    (finBasisH S 0 hfin0) (finBasisH S 1 hfin1) (finBasisH S 2 hfin2)
    Ψ ((Ψ.comp (S.tensorProjH X 4)).comp (tensorProjHRight S 4)) hΨ₂ hΨ₂_pure hΨ₂_fixL hΨ₂_fixR

private lemma crossProdSpan_eq_top_deg4 {X : Type} [TopologicalSpace X]
    (hfin0 : Finite (SingCohomology X 0))
    (hfin1 : Finite (SingCohomology X 1))
    (hfin2 : Finite (SingCohomology X 2)) :
    crossProdSpan X X 4 = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨φ, rfl⟩ : ∃ φ : LinearMap.ker (coboundary (X × X) 4), toCohomologyClass 4 φ = w := by
    refine Quotient.inductionOn' w ?_; intro φ; exact ⟨φ, rfl⟩
  obtain ⟨hΨ, hcohom⟩ := cohomologous_awPullback_ezMap 4 φ
  rw [hcohom]
  exact awPullback_mem_crossProdSpan_deg4_of_split (mkChainSplit X) hfin0 hfin1 hfin2
    ((evalCochain 4 φ.1).comp (ezMap X X 4)) hΨ

/-- General degree-4 axis-kernel spanning theorem on `X × X`. -/
theorem axisKerSpan4_of_low_cohom {X : Type} [TopologicalSpace X] (x₀ : X)
    [PathConnectedSpace X]
    (hH1 : Subsingleton (SingCohomology X 1))
    (u₂ : SingCohomology X 2)
    (hH2 : ∀ z : SingCohomology X 2, ∃ c : ZMod 2, z = c • u₂)
    (w : SingCohomology (X × X) 4)
    (hL : cohomologyMap ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)) 4 w = 0)
    (hR : cohomologyMap ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X)) 4 w = 0) :
    ∃ c : ZMod 2,
      w = c • cupProduct 2 2
        (cohomologyMap ContinuousMap.fst 2 u₂)
        (cohomologyMap ContinuousMap.snd 2 u₂) := by
  have hfin0 : Finite (SingCohomology X 0) :=
    Finite.of_equiv (ZMod 2) (singCohomologyZeroEquivOfPathConnected x₀).toEquiv.symm
  have hfin1 : Finite (SingCohomology X 1) := Finite.of_subsingleton
  have hfin2 : Finite (SingCohomology X 2) :=
    Finite.of_surjective (fun c : ZMod 2 => c • u₂) fun z => by
      obtain ⟨c, rfl⟩ := hH2 z; exact ⟨c, rfl⟩
  let S_sub : Submodule (ZMod 2) (SingCohomology (X × X) 4) :=
    LinearMap.range (cohomologyMap (ContinuousMap.fst : C(X × X, X)) 4) ⊔
      LinearMap.range (cohomologyMap (ContinuousMap.snd : C(X × X, X)) 4) ⊔
      Submodule.span (ZMod 2) {cupProduct 2 2
        (cohomologyMap ContinuousMap.fst 2 u₂) (cohomologyMap ContinuousMap.snd 2 u₂)}
  have hspan_le : crossProdSpan X X 4 ≤ S_sub := by
    rw [crossProdSpan, Submodule.span_le]
    rintro _ ⟨p, q, hpq, a, b, rfl⟩
    have hp4 : p ≤ 4 := by omega
    interval_cases p
    · have hq4 : q = 4 := by omega
      subst hq4
      obtain ⟨c, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected a
      have heq : cohomologyCast hpq (crossProd 0 4 (c • cohomologyOne X) b) =
          cohomologyMap ContinuousMap.snd 4 (c • b) := by
        simp only [crossProd, map_smul, cohomologyMap_zero_cohomologyOne, LinearMap.smul_apply]
        congr 1
        rw [(HopfInvariantOne.Impl.Cohomology.CupStruct.cupProduct_unit (X × X) 4 _).1]
        rfl
      rw [heq]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨c • b, rfl⟩)
    · have ha0 : a = 0 := Subsingleton.elim a 0
      subst ha0
      simp only [crossProd, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · have hq2 : q = 2 := by omega
      subst hq2
      obtain ⟨c₁, rfl⟩ := hH2 a
      obtain ⟨c₂, rfl⟩ := hH2 b
      have heq : cohomologyCast hpq (crossProd 2 2 (c₁ • u₂) (c₂ • u₂)) =
          (c₁ * c₂) • cupProduct 2 2
            (cohomologyMap ContinuousMap.fst 2 u₂) (cohomologyMap ContinuousMap.snd 2 u₂) := by
        simp only [crossProd, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
        rfl
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · have hq1 : q = 1 := by omega
      subst hq1
      have hb0 : b = 0 := Subsingleton.elim b 0
      subst hb0
      simp only [crossProd, map_zero]
      exact Submodule.zero_mem _
    · have hq0 : q = 0 := by omega
      subst hq0
      obtain ⟨c, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected b
      have heq : cohomologyCast hpq (crossProd 4 0 a (c • cohomologyOne X)) =
          cohomologyMap ContinuousMap.fst 4 (c • a) := by
        simp only [crossProd, map_smul, cohomologyMap_zero_cohomologyOne]
        congr 1
        rw [(HopfInvariantOne.Impl.Cohomology.CupStruct.cupProduct_unit (X × X) 4 _).2]
        rfl
      rw [heq]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨c • a, rfl⟩)
  have hw_mem : w ∈ S_sub := hspan_le (by rw [crossProdSpan_eq_top_deg4 hfin0 hfin1 hfin2]; trivial)
  rcases Submodule.mem_sup.mp hw_mem with ⟨u, hu, v, hv, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
  rw [Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  have hcomp_map : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (g : C(A, B)) (f : C(B, C)) (n : ℕ) (x : SingCohomology C n),
      cohomologyMap g n (cohomologyMap f n x) = cohomologyMap (f.comp g) n x := fun g f n x => by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hcomp_fstL : (ContinuousMap.fst : C(X × X, X)).comp
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)) = ContinuousMap.id X := by ext x; rfl
  have hcomp_sndL : (ContinuousMap.snd : C(X × X, X)).comp
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)) = ContinuousMap.const X x₀ := by ext x; rfl
  have hcomp_fstR : (ContinuousMap.fst : C(X × X, X)).comp
      ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X)) = ContinuousMap.const X x₀ := by ext x; rfl
  have hcomp_sndR : (ContinuousMap.snd : C(X × X, X)).comp
      ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X)) = ContinuousMap.id X := by ext x; rfl
  have hα : α = 0 := by
    simp only [map_add, map_smul] at hL
    rw [HopfInvariantOne.Impl.Cohomology.CupStruct.cupProduct_natural
        ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)) 2 2] at hL
    simp only [hcomp_map, hcomp_fstL, hcomp_sndL, cohomologyMap_id, LinearMap.id_apply,
      cohomologyMap_const_eq_zero x₀ 4 (by decide),
      cohomologyMap_const_eq_zero x₀ 2 (by decide),
      map_zero, smul_zero, add_zero] at hL
    exact hL
  have hβ : β = 0 := by
    simp only [map_add, map_smul] at hR
    rw [HopfInvariantOne.Impl.Cohomology.CupStruct.cupProduct_natural
        ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X)) 2 2] at hR
    simp only [hcomp_map, hcomp_fstR, hcomp_sndR, cohomologyMap_id, LinearMap.id_apply,
      cohomologyMap_const_eq_zero x₀ 4 (by decide),
      cohomologyMap_const_eq_zero x₀ 2 (by decide),
      map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero] at hR
    exact hR
  subst hα; subst hβ
  refine ⟨c, ?_⟩
  simp

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

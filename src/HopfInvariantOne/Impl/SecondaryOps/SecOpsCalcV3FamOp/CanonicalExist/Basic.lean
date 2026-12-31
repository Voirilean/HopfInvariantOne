import HopfInvariantOne.Specs.SecOpsCanonicalModel
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetModel.Basic

/-!
# Reduction of `M10M_SQFAM_CANONICAL_EXIST`

Assembles `CanonicalAdamsSquaringFamilyExists` from three independent child obligations:
1. `CPDomainAndIndetBot` (`M10M_SQFAM_CP_DOM_INDET`): on any `ℂP^∞` model, `y^{2^k t}` lies in
   `InDomain S d.J` and `indeterminacy` vanishes at degree `2 * (2^k * t)`.
2. `CosetSecondaryOpLift` (`M10M_SQFAM_LINEAR_LIFT`): any coset-additive `CosetSecondaryOp`
   lifts to a strictly additive `SecondaryOp` agreeing with it modulo `indeterminacy` on
   `InDomain`.
3. `CosetAdamsSquaringFamilyExists` (`M10M_SQFAM_COSET_MODEL`): existence of a canonical model
   `(S, α, σ)` carrying a `CosetAdamsSquaringFamily`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CanonicalExist.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
open HopfInvariantOne.Specs.SecOpsCanonicalModel

theorem canonicalAdamsSquaringFamilyExists : CanonicalAdamsSquaringFamilyExists := by
  have hCPDom :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic.cpDomainAndIndetBot
  have hLift :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic.cosetSecondaryOpLift
  have hCoset :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetModel.Basic.cosetAdamsSquaringFamilyExists
  obtain ⟨S, α, σ, hS, hα, hσ, ⟨fam⟩⟩ := hCoset
  let liftOp : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      SecondaryOp S α σ d.z d.N d.hN d.J :=
    fun k hk d =>
      Classical.choose (hLift S α σ hS hα hσ d.z d.N d.hN d.J (fam.op k hk d))
  have hliftOp : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
      InDomain S d.J m u →
      (liftOp k hk d).val m u - (fam.op k hk d).val m u ∈
        indeterminacy S α d.z d.N d.hN m :=
    fun k hk d =>
      Classical.choose_spec (hLift S α σ hS hα hσ d.z d.N d.hN d.J (fam.op k hk d))
  have hop_eq : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (t : ℕ), 1 ≤ t →
        (liftOp k hk d).val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) =
        (fam.op k hk d).val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) := by
    intro k hk d CP hCP t ht
    obtain ⟨hdom, hbot⟩ := hCPDom S α hS hα k hk d CP hCP t ht
    have hmem := hliftOp k hk d (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) hdom
    rw [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hop_eq1 : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
        (liftOp k hk d).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        (fam.op k hk d).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) := by
    intro k hk d CP hCP
    have haux : ∀ (m : ℕ) (_hm : m = 2 ^ k),
        InDomain S d.J (2 * m) (cupPowEven CP.y m) →
        indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * m) = ⊥ →
        (liftOp k hk d).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        (fam.op k hk d).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) := by
      rintro m rfl hdom hbot
      have hmem := hliftOp k hk d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) hdom
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    obtain ⟨hdom, hbot⟩ := hCPDom S α hS hα k hk d CP hCP 1 (le_refl 1)
    exact haux (2 ^ k * 1) (Nat.mul_one _) hdom hbot
  refine ⟨S, α, σ, hS, hα, hσ, ⟨{
    op := liftOp
    cartan := ?_
    base_k3 := ?_
    squaring_step := ?_
  }⟩⟩
  · intro k hk d CP hCP t ht
    rw [hop_eq k hk d CP hCP (t + 1) (by omega),
        hop_eq k hk d CP hCP t ht,
        hop_eq1 k hk d CP hCP]
    exact fam.cartan k hk d CP hCP t ht
  · intro d CP hCP
    rw [hop_eq1 3 (le_refl 3) d CP hCP]
    exact fam.base_k3 d CP hCP
  · intro k hk d₁ d₂ CP hCP
    rw [hop_eq1 (k + 1) (by omega) d₂ CP hCP, hop_eq1 k hk d₁ CP hCP]
    exact fam.squaring_step k hk d₁ d₂ CP hCP

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CanonicalExist.Basic

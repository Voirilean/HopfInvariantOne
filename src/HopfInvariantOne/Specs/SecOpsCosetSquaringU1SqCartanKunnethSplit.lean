import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_KUNNETH`

Decomposes `CartanProdKunnethKill` (Adams 1960, §3.9, Theorem 3.9.4) into three flat,
independent proof obligations:
1. `UniversalFiberKerZero`: stable-range cohomology vanishing and fiber-inclusion kernel
   characterization on the universal two-stage Postnikov space `E` for `m > 2^k + 1`.
2. `UniversalFiberSphereSection`: existence of a sphere lift `s : S^m → E` with
   `(p ∘ s)* (ι_m) ≠ 0`.
3. `ProdFiberKerFactor`: Künneth fiber-kernel factorization on `E₁ × E₂` along `i₁ × id`
   and Künneth decomposition/uniqueness on `S^m × Y`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_KUNNETH_KER`):
stable-range cohomology of the universal two-stage Postnikov space `E` for `m > 2^k + 1`. -/
def UniversalFiberKerZero : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m : ℕ) (hm : 2 ^ k + 1 < m),
      let hm_pos : 1 ≤ m := by have := Nat.two_pow_pos k; omega
      let kMap := (u.univ m hm_pos).kMap
      let E := HomotopyFiber kMap (kMap (emBasepoint m))
      let p := homotopyFiberProj kMap (kMap (emBasepoint m))
      let i := homotopyFiberIncl kMap (emBasepoint m)
      (∀ x : SingCohomology E 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E}) ∧
      (∀ q : ℕ, 1 ≤ q → q < m → Subsingleton (SingCohomology E q)) ∧
      (∀ x : SingCohomology E m, cohomologyMap i m x = 0 →
        x ∈ Submodule.span (ZMod 2) {cohomologyMap p m (ι.ι m)}) ∧
      (∀ q : ℕ, m < q → q ≤ m + 2 ^ k →
        ∀ x : SingCohomology E q, cohomologyMap i q x = 0 → x = 0)

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_KUNNETH_SPHERE`):
existence of a sphere section `s : S^m → E` detecting the fundamental class `ι_m`. -/
def UniversalFiberSphereSection : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m : ℕ) (hm : 2 ^ k + 1 < m),
      let hm_pos : 1 ≤ m := by have := Nat.two_pow_pos k; omega
      let kMap := (u.univ m hm_pos).kMap
      let E := HomotopyFiber kMap (kMap (emBasepoint m))
      let p := homotopyFiberProj kMap (kMap (emBasepoint m))
      ∃ s : C(Sphere m, E), cohomologyMap (p.comp s) m (ι.ι m) ≠ 0

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_KUNNETH_FACTOR`):
Künneth fiber-kernel factorization on `E₁ × E₂` and Künneth decomposition/uniqueness on `S^m × Y`. -/
def ProdFiberKerFactor : Prop :=
  (∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
      SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
      ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
        (u : UniversalCosetOp S α σ ι k hk d)
        (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (hm₂ : 2 ^ k + 1 < m₂),
        let hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
        let hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
        let k₁ := (u.univ m₁ hm₁_pos).kMap
        let k₂ := (u.univ m₂ hm₂_pos).kMap
        let E₁ := HomotopyFiber k₁ (k₁ (emBasepoint m₁))
        let E₂ := HomotopyFiber k₂ (k₂ (emBasepoint m₂))
        let i₁ := homotopyFiberIncl k₁ (emBasepoint m₁)
        ∀ (n : ℕ) (z : SingCohomology (E₁ × E₂) n),
          cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) n z = 0 →
          z ∈ Submodule.span (ZMod 2)
            { w | ∃ (p q : ℕ) (hpq : p + q = n)
                (a : SingCohomology E₁ p) (b : SingCohomology E₂ q),
                cohomologyMap i₁ p a = 0 ∧ w = cohomologyCast hpq (crossProd p q a b) }) ∧
  (∀ {Y : Type} [TopologicalSpace Y] (m : ℕ) (hm : 1 ≤ m)
      (g : SingCohomology (Sphere m) m), g ≠ 0 →
      (∀ (n : ℕ) (hmle : m ≤ n) (z : SingCohomology (Sphere m × Y) n),
        ∃ (y₀ : SingCohomology Y n) (y₁ : SingCohomology Y (n - m)),
          z = cohomologyCast (Nat.zero_add n) (crossProd 0 n (cohomologyOne (Sphere m)) y₀) +
              cohomologyCast (by omega : m + (n - m) = n) (crossProd m (n - m) g y₁)) ∧
      (∀ (n : ℕ) (hmle : m ≤ n) (y₀ : SingCohomology Y n) (y₁ : SingCohomology Y (n - m)),
        cohomologyCast (Nat.zero_add n) (crossProd 0 n (cohomologyOne (Sphere m)) y₀) +
          cohomologyCast (by omega : m + (n - m) = n) (crossProd m (n - m) g y₁) = 0 →
        y₁ = 0))

end HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit

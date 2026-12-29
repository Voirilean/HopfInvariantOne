import HopfInvariantOne.Specs.SecondaryOpsCore
import HopfInvariantOne.Specs.ProjectiveSpaces

/-!
# Split interfaces for Adams Theorem 4.6.1 (`M10H`)

Separates the purely algebraic indecomposability of `Sq^{2^{k+1}}` in `A_{2^{k+1}}`
and the `ℂP^∞` common-domain verification (`M10H_ALG`) from the construction of the
secondary operation system, Theorem 3.7.1 linearity, and `ℂP^∞` non-vanishing
(`M10H_SECOPS`).
-/

namespace HopfInvariantOne.Specs.Chapter4RelationSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsCore

/-- Algebraic half of Adams §4.6 (p. 99):
(1) every homogeneous element `c ∈ A_{2^{k+1}}` (`k ≥ 3`) acts on any cohomology class `u`
    satisfying `Sq^{2^r} u = 0` (`0 ≤ r ≤ k`) as `λ • Sq^{2^{k+1}} u` for some `λ : ZMod 2`;
(2) for any model `CP` of `ℂP^∞`, the class `y^{2^k}` lies in `InDomain S j (2 · 2^k)`
    for every pair `(i, j) : PairIdx k`. -/
def AlgebraicReductionStatement : Prop :=
  (∀ (k : ℕ), 3 ≤ k →
    ∀ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))),
    ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S), SteenrodActionProps S α →
      ∃ lam : ZMod 2,
        ∀ {X : Type} [TopologicalSpace X] (m : ℕ), 1 ≤ m →
          ∀ (u : SingCohomology X m),
            (∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) →
            α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u = lam • S.sq (2 ^ (k + 1)) m u) ∧
  (∀ (S : SteenrodSquareOperations) (CP : ComplexProjectiveSpaceData),
    ComplexProjectiveSpaceAxioms S CP →
    ∀ (k : ℕ), 3 ≤ k →
      ∀ (p : PairIdx k), InDomain S p.1.2.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))

/-- Secondary-operation half of Adams §§3.6–4.5:
there exists a `SecondarySystem` together with Adams cycles `z_{i,j}` and coefficients `a_{i,j,k}`
(`k ≥ 3`) satisfying `∑ a_{i,j,k} z_{i,j} = 0`, the Theorem 3.7.1 congruence against some primary
operation `c ∈ A_{2^{k+1}}`, and non-vanishing on `y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)`. -/
def SecOpsLinearityAndEvalStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ (α : SteenrodAction S), SteenrodActionProps S α →
      ∀ (σ : SuspensionStructure S), SuspensionProps S σ →
        ∃ sys : SecondarySystem S α σ,
          ∀ (k : ℕ), 3 ≤ k →
            ∃ (Z : PairIdx k → (ℕ →₀ SteenrodAlgebra))
              (hN : ∀ p, FreeHomogDeg (Z p) (pairDeg p))
              (hcut : ∀ p r, p.1.2.val < r → Z p r = 0)
              (hz : ∀ p, IsMinimalCycle (Z p))
              (hrel : ∀ p, RelHolds S α (Z p) (pairDeg p) (hN p))
              (a : PairIdx k → SteenrodAlgebra)
              (ha : ∀ p, a p ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - pairDeg p))
              (hlin : ∀ r : ℕ, ∑ p : PairIdx k, a p * Z p r = 0)
              (hN1 : ∀ p, 1 ≤ pairDeg p)
              (hQ : ∀ p, pairDeg p ≤ 2 ^ (k + 1) + 1)
              (c : SteenrodAlgebra)
              (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))),
              (∀ {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
                (u : SingCohomology X m),
                (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
                cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
                    (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
                  (∑ p : PairIdx k,
                    linTerm S α (σ := σ) Z (fun p => pairDeg p) hN (fun p => p.1.2.val)
                      (fun p => sys.op (Z p) (pairDeg p) (hN p) p.1.2.val (hcut p)
                        (hz p) (hrel p))
                      (2 ^ (k + 1) + 1) hN1 hQ a ha m u p) ∈
                  totalIndeterminacy S α Z (fun p => pairDeg p) hN (2 ^ (k + 1) + 1)
                    hN1 hQ a ha m) ∧
              (∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
                (∑ p : PairIdx k,
                  linTerm S α (σ := σ) Z (fun p => pairDeg p) hN (fun p => p.1.2.val)
                    (fun p => sys.op (Z p) (pairDeg p) (hN p) p.1.2.val (hcut p)
                      (hz p) (hrel p))
                    (2 ^ (k + 1) + 1) hN1 hQ a ha (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) p) ∉
                  totalIndeterminacy S α Z (fun p => pairDeg p) hN (2 ^ (k + 1) + 1)
                    hN1 hQ a ha (X := CP.space) (2 * 2 ^ k))

end HopfInvariantOne.Specs.Chapter4RelationSplit

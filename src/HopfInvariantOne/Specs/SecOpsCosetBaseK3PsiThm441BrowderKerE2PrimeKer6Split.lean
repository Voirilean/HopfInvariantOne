import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit

/-!
# Split contracts for `M10M_BROWDER_KER_E2PRIME_KER6_LIFT`

Decomposes `PsiLoopE2PrimeKer6Lift` into two flat, independent obligations:
1. `PsiLoopE2PrimeKer6SerreSS`: multiplicative mod 2 cohomological Serre spectral sequence
   for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` with `d_2(Sq^1 f_2) = 0`, `d_3(f_2) = Sq^1 b_2`, and
   `d_5(f_2^2) = Sq^2 Sq^1 b_2`.
2. `PsiLoopE2PrimeKer6EM2Cohom`: low-degree mod 2 cohomology of `ΩK(ℤ₂, 3)` and
   `ΩF'_2 = Ω²K(ℤ₂, 4)` (both `≃ K(ℤ₂, 2)`).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit

/-- Fundamental degree-2 class `f_2 ∈ H^2(ΩF'_2; ℤ₂)` on `ΩF'_2 = Ω²K(ℤ₂, 4)`. -/
noncomputable def psiLoopF2PrimeClass2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopF2Prime S σ ι ψ) 2 :=
  (σ.susp 2 (by decide)).symm
    (cohomologyMap
      (evalLoop (psiF2Prime S σ ι ψ) (psiF2PrimeBase S σ ι ψ))
      3
      ((σ.susp 3 (by decide)).symm
        (cohomologyMap
          (evalLoop (emSpace 4) (psiK0Map S σ ι ψ (emBasepoint 3)))
          4 (ι.ι 4))))

/-- First-quadrant multiplicative mod 2 cohomological Serre spectral sequence for a
fibration `F --i--> E --p--> B`. -/
structure FibrationSerreSS {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] (p : C(E, B)) (i : C(F, E)) where
  page : ℕ → Type
  ring : ∀ r, CommRing (page r)
  alg : ∀ r, Algebra (ZMod 2) (page r)
  piece : ∀ r, ℕ → ℕ → Submodule (ZMod 2) (page r)
  d : ∀ r, page r →ₗ[ZMod 2] page r
  d_leibniz : ∀ r x y, d r (x * y) = d r x * y + x * d r y
  d_piece : ∀ r m n x, x ∈ piece r m n → r ≤ n + 1 → d r x ∈ piece r (m + r) (n + 1 - r)
  d_piece_zero : ∀ r m n x, x ∈ piece r m n → n + 1 < r → d r x = 0
  next : ∀ r, LinearMap.ker (d r) →ₗ[ZMod 2] page (r + 1)
  next_ker : ∀ r (x : LinearMap.ker (d r)), next r x = 0 ↔ x.1 ∈ LinearMap.range (d r)
  next_mul : ∀ r (x y xy : LinearMap.ker (d r)), xy.1 = x.1 * y.1 →
    next r xy = next r x * next r y
  next_piece : ∀ r m n (x : LinearMap.ker (d r)), x.1 ∈ piece r m n →
    next r x ∈ piece (r + 1) m n
  piece_next_surj : ∀ r m n y, y ∈ piece (r + 1) m n →
    ∃ x : LinearMap.ker (d r), x.1 ∈ piece r m n ∧ next r x = y
  d_range_piece : ∀ r m n x, x ∈ piece r m n → x ∈ LinearMap.range (d r) →
    x = 0 ∨ (r ≤ m ∧ ∃ z ∈ piece r (m - r) (n + r - 1), d r z = x)
  edgeBase : ∀ m, SingCohomology B m →ₗ[ZMod 2] page 2
  edgeFiber : ∀ n, SingCohomology F n →ₗ[ZMod 2] page 2
  edgeBase_mem : ∀ m b, edgeBase m b ∈ piece 2 m 0
  edgeFiber_mem : ∀ n f, edgeFiber n f ∈ piece 2 0 n
  edgeBase_inj : ∀ m, Function.Injective (edgeBase m)
  edgeBase_mul : ∀ m₁ m₂ b₁ b₂,
    edgeBase (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) = edgeBase m₁ b₁ * edgeBase m₂ b₂
  edgeFiber_mul : ∀ n₁ n₂ f₁ f₂,
    edgeFiber (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = edgeFiber n₁ f₁ * edgeFiber n₂ f₂
  piece_e2_span : ∀ m n, piece 2 m n ≤
    Submodule.span (ZMod 2) { z | ∃ (b : SingCohomology B m) (f : SingCohomology F n),
      z = edgeBase m b * edgeFiber n f }
  ker_incl_subset_im_proj : ∀ (n : ℕ) (c : SingCohomology E n),
    cohomologyMap i n c = 0 →
    (∀ m k, m + k = n → 1 ≤ m → m < n → piece (n + 2) m k = ⊥) →
    ∃ w : SingCohomology B n, c = cohomologyMap p n w

attribute [instance] FibrationSerreSS.ring FibrationSerreSS.alg

/-- Child 1 (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_SS`): Serre spectral sequence for
`ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` with `d_2(Sq^1 f_2) = 0`, `d_3(f_2) = Sq^1 b_2`, and
`d_5(f_2^2) = Sq^2 Sq^1 b_2`. -/
def PsiLoopE2PrimeKer6SerreSS : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ ss : FibrationSerreSS (psiLoopE2PrimeProj S σ ι ψ) (psiLoopE2PrimeIncl S σ ι ψ),
        (ss.d 2 (ss.edgeFiber 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ))) = 0) ∧
        (∀ (hf₂ : ss.edgeFiber 2 (psiLoopF2PrimeClass2 S σ ι ψ) ∈ LinearMap.ker (ss.d 2))
           (hb₃ : ss.edgeBase 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) ∈ LinearMap.ker (ss.d 2)),
          ss.d 3 (ss.next 2 ⟨ss.edgeFiber 2 (psiLoopF2PrimeClass2 S σ ι ψ), hf₂⟩) =
            ss.next 2 ⟨ss.edgeBase 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)), hb₃⟩) ∧
        (∀ (x₂ : LinearMap.ker (ss.d 2)) (x₃ : LinearMap.ker (ss.d 3))
           (x₄ : LinearMap.ker (ss.d 4))
           (y₂ : LinearMap.ker (ss.d 2)) (y₃ : LinearMap.ker (ss.d 3))
           (y₄ : LinearMap.ker (ss.d 4)),
          x₂.1 = ss.edgeFiber 4 (cupProduct 2 2
            (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ)) →
          x₃.1 = ss.next 2 x₂ → x₄.1 = ss.next 3 x₃ →
          y₂.1 = ss.edgeBase 5 (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) →
          y₃.1 = ss.next 2 y₂ → y₄.1 = ss.next 3 y₃ →
          ss.d 5 (ss.next 4 x₄) = ss.next 4 y₄)

/-- Child 2 (`M10M_BROWDER_KER_E2PRIME_KER6_EM2_COHOM`): low-degree mod 2 cohomology of
`ΩK(ℤ₂, 3)` and `ΩF'_2 = Ω²K(ℤ₂, 4)` (both `≃ K(ℤ₂, 2)`). -/
def PsiLoopE2PrimeKer6EM2Cohom : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      Subsingleton (SingCohomology psiLoopEM3 1) ∧
      (∀ x : SingCohomology psiLoopEM3 2, ∃ a : ZMod 2, x = a • psiLoopEM3Class2 S σ ι) ∧
      (∀ x : SingCohomology psiLoopEM3 3,
        ∃ a : ZMod 2, x = a • S.sq 1 2 (psiLoopEM3Class2 S σ ι)) ∧
      (∀ x : SingCohomology psiLoopEM3 4,
        ∃ a : ZMod 2, x = a • cupProduct 2 2 (psiLoopEM3Class2 S σ ι) (psiLoopEM3Class2 S σ ι)) ∧
      (∀ a c : ZMod 2,
        a • cupProduct 4 3
              (cupProduct 2 2 (psiLoopEM3Class2 S σ ι) (psiLoopEM3Class2 S σ ι))
              (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) +
        c • cupProduct 2 5
              (psiLoopEM3Class2 S σ ι)
              (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) = 0 →
        a = 0 ∧ c = 0) ∧
      Subsingleton (SingCohomology (psiLoopF2Prime S σ ι ψ) 1) ∧
      (∀ x : SingCohomology (psiLoopF2Prime S σ ι ψ) 2,
        ∃ a : ZMod 2, x = a • psiLoopF2PrimeClass2 S σ ι ψ) ∧
      (∀ x : SingCohomology (psiLoopF2Prime S σ ι ψ) 3,
        ∃ a : ZMod 2, x = a • S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) ∧
      (∀ x : SingCohomology (psiLoopF2Prime S σ ι ψ) 4,
        ∃ a : ZMod 2, x = a • cupProduct 2 2
          (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split

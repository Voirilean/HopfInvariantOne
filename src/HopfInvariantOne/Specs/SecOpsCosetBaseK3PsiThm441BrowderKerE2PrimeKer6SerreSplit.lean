import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

/-!
# Split contracts for `M10M_BROWDER_KER_E2PRIME_KER6_SERRE_SS`

Decomposes `PsiLoopE2PrimeKer6SerreSS` into two orthogonal `PROOF` obligations via the
`BoundedFilteredMod2DGA` framework:
1. `FDGAFibrationSerreSS` (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FDGA`):
   Pure homological algebra constructing a `FibrationSerreSS p i` from any
   `BoundedFilteredMod2DGA` equipped with a `FibrationE2Witness A p i`, transporting
   filtrational `d_2 = 0` and transgression witnesses to `d_2`, `d_3`, and `d_5` differentials.
2. `PsiLoopE2PrimeFilteredDGA` (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FILT`):
   Topological/simplicial construction of the filtered cochain DGA and `FibrationE2Witness`
   for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)`, together with filtrational witnesses for
   `d_2(Sq^1 f_2) = 0`, `d_3(f_2) = Sq^1 b_2`, and `d_5(f_2^2) = Sq^2 Sq^1 b_2`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

/-- Coboundary `A.d m` landing in `ker (A.d (m + 1))`. -/
def dgaCoboundaryToKer (A : BoundedFilteredMod2DGA) (m : ℕ) :
    A.cochain m →ₗ[ZMod 2] LinearMap.ker (A.d (m + 1)) where
  toFun x := ⟨A.d m x, A.d_sq m x⟩
  map_add' x y := Subtype.ext (map_add (A.d m) x y)
  map_smul' r x := Subtype.ext (map_smul (A.d m) r x)

/-- Total cohomology `H^n(A)` of a `BoundedFilteredMod2DGA`. -/
def dgaCohom (A : BoundedFilteredMod2DGA) : ℕ → Type
  | 0 => LinearMap.ker (A.d 0)
  | m + 1 => LinearMap.ker (A.d (m + 1)) ⧸ LinearMap.range (dgaCoboundaryToKer A m)

instance instAddCommGroupDgaCohom (A : BoundedFilteredMod2DGA) (n : ℕ) :
    AddCommGroup (dgaCohom A n) := by
  cases n with
  | zero => exact inferInstanceAs (AddCommGroup (LinearMap.ker (A.d 0)))
  | succ m =>
    exact inferInstanceAs
      (AddCommGroup (LinearMap.ker (A.d (m + 1)) ⧸ LinearMap.range (dgaCoboundaryToKer A m)))

instance instModuleDgaCohom (A : BoundedFilteredMod2DGA) (n : ℕ) :
    Module (ZMod 2) (dgaCohom A n) := by
  cases n with
  | zero => exact inferInstanceAs (Module (ZMod 2) (LinearMap.ker (A.d 0)))
  | succ m =>
    exact inferInstanceAs
      (Module (ZMod 2) (LinearMap.ker (A.d (m + 1)) ⧸ LinearMap.range (dgaCoboundaryToKer A m)))

/-- Quotient map from cocycles `ker (A.d n)` to `H^n(A)`. -/
def dgaToCohom (A : BoundedFilteredMod2DGA) : ∀ n, LinearMap.ker (A.d n) →ₗ[ZMod 2] dgaCohom A n
  | 0 => LinearMap.id
  | m + 1 => Submodule.mkQ (LinearMap.range (dgaCoboundaryToKer A m))

/-- Induced filtration `F^p H^n(A)` on total cohomology. -/
def dgaFiltCohom (A : BoundedFilteredMod2DGA) (p n : ℕ) : Submodule (ZMod 2) (dgaCohom A n) :=
  Submodule.map (dgaToCohom A n) ((A.filt p n).comap (LinearMap.ker (A.d n)).subtype)

/-- `E_2`-page and abutment witness identifying the spectral sequence of a `BoundedFilteredMod2DGA`
with the mod 2 Serre spectral sequence of a fibration `F --i--> E --p--> B`. -/
structure FibrationE2Witness (A : BoundedFilteredMod2DGA)
    {B F E : Type} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
    (p : C(E, B)) (i : C(F, E)) where
  e2Base : ∀ m, SingCohomology B m →ₗ[ZMod 2] filtPage A 2 m 0
  e2Fiber : ∀ n, SingCohomology F n →ₗ[ZMod 2] filtPage A 2 0 n
  e2Base_inj : ∀ m, Function.Injective (e2Base m)
  e2Base_mul : ∀ m₁ m₂ b₁ b₂,
    e2Base (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) =
      e2Mul A m₁ 0 m₂ 0 (e2Base m₁ b₁) (e2Base m₂ b₂)
  e2Fiber_mul : ∀ n₁ n₂ f₁ f₂,
    e2Fiber (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) =
      e2Mul A 0 n₁ 0 n₂ (e2Fiber n₁ f₁) (e2Fiber n₂ f₂)
  e2_span : ∀ m n (x : filtPage A 2 m n),
    x ∈ Submodule.span (ZMod 2)
      { z | ∃ (b : SingCohomology B m) (f : SingCohomology F n),
        z = filtPageCast A (Nat.add_zero m) (Nat.zero_add n)
          (e2Mul A m 0 0 n (e2Base m b) (e2Fiber n f)) }
  cohomIso : ∀ n, SingCohomology E n ≃ₗ[ZMod 2] dgaCohom A n
  ker_incl_mem_filt1 : ∀ n (c : SingCohomology E n),
    cohomologyMap i n c = 0 → cohomIso n c ∈ dgaFiltCohom A 1 n
  filt_top_mem_im_proj : ∀ n (c : SingCohomology E n),
    cohomIso n c ∈ dgaFiltCohom A n n →
    ∃ w : SingCohomology B n, c = cohomologyMap p n w

/-- Filtrational witness that `d_2(f) = 0` on a fiber class `f ∈ H^q(F; ℤ₂)`. -/
def FiltD2Zero (A : BoundedFilteredMod2DGA) {B F E : Type}
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
    {p : C(E, B)} {i : C(F, E)} (W : FibrationE2Witness A p i)
    (q : ℕ) (f : SingCohomology F q) : Prop :=
  ∃ (x : filtZ A 2 0 q),
    mkFiltPage A 2 0 q x = W.e2Fiber q f ∧
    A.d (0 + q) x.1 ∈ A.filt 3 ((0 + q) + 1)

/-- Filtrational transgression witness `d_{q+1}(f) = b` from `H^q(F; ℤ₂)` to `H^{q+1}(B; ℤ₂)`. -/
def FiltTransgresses (A : BoundedFilteredMod2DGA) {B F E : Type}
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
    {p : C(E, B)} {i : C(F, E)} (W : FibrationE2Witness A p i)
    (q : ℕ) (f : SingCohomology F q) (b : SingCohomology B (q + 1)) : Prop :=
  ∃ (x : filtZ A 2 0 q) (y : filtZ A 2 (q + 1) 0),
    mkFiltPage A 2 0 q x = W.e2Fiber q f ∧
    mkFiltPage A 2 (q + 1) 0 y = W.e2Base (q + 1) b ∧
    A.d (0 + q) x.1 = cochainCastDGA A (by omega : (q + 1) + 0 = (0 + q) + 1) y.1

/-- Child 1 (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FDGA`): pure homological algebra constructing
`FibrationSerreSS p i` from a `BoundedFilteredMod2DGA` and `FibrationE2Witness`, preserving
`d_2 = 0` and `d_3`, `d_5` transgressions. -/
def FDGAFibrationSerreSS : Prop :=
  ∀ {B F E : Type} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
    {p : C(E, B)} {i : C(F, E)}
    (A : BoundedFilteredMod2DGA) (W : FibrationE2Witness A p i)
    (f₃ : SingCohomology F 3)
    (f₂ : SingCohomology F 2) (b₃ : SingCohomology B 3)
    (f₄ : SingCohomology F 4) (b₅ : SingCohomology B 5),
    FiltD2Zero A W 3 f₃ →
    FiltTransgresses A W 2 f₂ b₃ →
    FiltTransgresses A W 4 f₄ b₅ →
    ∃ ss : FibrationSerreSS p i,
      (ss.d 2 (ss.edgeFiber 3 f₃) = 0) ∧
      (∀ (hf₂ : ss.edgeFiber 2 f₂ ∈ LinearMap.ker (ss.d 2))
         (hb₃ : ss.edgeBase 3 b₃ ∈ LinearMap.ker (ss.d 2)),
        ss.d 3 (ss.next 2 ⟨ss.edgeFiber 2 f₂, hf₂⟩) =
          ss.next 2 ⟨ss.edgeBase 3 b₃, hb₃⟩) ∧
      (∀ (x₂ : LinearMap.ker (ss.d 2)) (x₃ : LinearMap.ker (ss.d 3))
         (x₄ : LinearMap.ker (ss.d 4))
         (y₂ : LinearMap.ker (ss.d 2)) (y₃ : LinearMap.ker (ss.d 3))
         (y₄ : LinearMap.ker (ss.d 4)),
        x₂.1 = ss.edgeFiber 4 f₄ →
        x₃.1 = ss.next 2 x₂ → x₄.1 = ss.next 3 x₃ →
        y₂.1 = ss.edgeBase 5 b₅ →
        y₃.1 = ss.next 2 y₂ → y₄.1 = ss.next 3 y₃ →
        ss.d 5 (ss.next 4 x₄) = ss.next 4 y₄)

/-- Child 2 (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FILT`): filtered cochain DGA and `E_2` witness
for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` with filtrational `d_2`, `d_3`, and `d_5` witnesses. -/
def PsiLoopE2PrimeFilteredDGA : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ (A : BoundedFilteredMod2DGA)
        (W : FibrationE2Witness A (psiLoopE2PrimeProj S σ ι ψ) (psiLoopE2PrimeIncl S σ ι ψ)),
        FiltD2Zero A W 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) ∧
        FiltTransgresses A W 2
          (psiLoopF2PrimeClass2 S σ ι ψ)
          (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) ∧
        FiltTransgresses A W 4
          (cupProduct 2 2 (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ))
          (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit

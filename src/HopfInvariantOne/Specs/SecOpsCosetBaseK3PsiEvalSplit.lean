import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_EVAL`

Decomposes Adams §§4.3–4.4 (`UniversalCosetPsiEval`: `Φ_{0,2}(y^4) = y^6` on `ℂP^∞`) into
three flat, parallel proof obligations via Adams's auxiliary degree-4 secondary cohomology
operation `Ψ` associated with the Adem relation `Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`:
1. `UniversalPsiOpExists`: existence of a universal two-stage Postnikov secondary operation `Ψ`.
2. `UniversalPsiThm441`: Adams Addendum Theorem 4.4.1 (`Ψ(y) = y^3` on `ℂP^∞`).
3. `UniversalPsiLemma431CP`: Adams Lemma 4.3.1 on `ℂP^∞` (`Φ_{0,2}(y^4) = Sq^6(Ψ(y))`).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-- Primary operation degrees `(1, 3, 4)` in the Adem relation
`Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`. -/
def psiDeg (i : Fin 3) : ℕ :=
  match i.1 with
  | 0 => 1
  | 1 => 3
  | _ => 4

/-- Left coefficient degrees `(4, 2, 1)` in `Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`. -/
def psiCoefDeg (i : Fin 3) : ℕ :=
  match i.1 with
  | 0 => 4
  | 1 => 2
  | _ => 1

lemma psiDeg_add_psiCoefDeg (i : Fin 3) : psiDeg i + psiCoefDeg i = 5 := by
  fin_cases i <;> rfl

lemma psiDeg_pos (i : Fin 3) : 1 ≤ psiDeg i := by
  fin_cases i <;> decide

/-- Domain of Adams's secondary operation `Ψ`: classes annihilated by `Sq^1`, `Sq^3`, `Sq^4`. -/
def InDomainPsi (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) : Prop :=
  ∀ i : Fin 3, S.sq (psiDeg i) m u = 0

/-- Indeterminacy of `Ψ` in degree `m + 4`:
`im(Sq^4 : H^m → H^{m+4}) + im(Sq^2 : H^{m+2} → H^{m+4}) + im(Sq^1 : H^{m+3} → H^{m+4})`. -/
noncomputable def indeterminacyPsi (S : SteenrodSquareOperations)
    {X : Type} [TopologicalSpace X] (m : ℕ) :
    Submodule (ZMod 2) (SingCohomology X (m + 4)) :=
  ⨆ i : Fin 3,
    LinearMap.range
      ((cohomologyCast
          (by
            have hsum := psiDeg_add_psiCoefDeg i
            have hpos := psiDeg_pos i
            omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)).toLinearMap.comp
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1)))

/-- Coordinate projection from `∏_{j : Fin 3} K(ℤ₂, m + psiDeg j)`. -/
def emPsiProdProj (m : ℕ) (i : Fin 3) :
    C(∀ j : Fin 3, emSpace (m + psiDeg j), emSpace (m + psiDeg i)) where
  toFun f := f i
  continuous_toFun := continuous_apply i

/-- Canonical loop-space fiber class in `H^{m + psiDeg i - 1}(Ω(∏ K(ℤ₂, m + psiDeg j), b₀))`. -/
noncomputable def psiLoopClass (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m)
    (b₀ : ∀ j : Fin 3, emSpace (m + psiDeg j)) (i : Fin 3) :
    SingCohomology (LoopSpace (∀ j : Fin 3, emSpace (m + psiDeg j)) b₀)
      (m + psiDeg i - 1) :=
  (σ.susp (m + psiDeg i - 1) (by have := psiDeg_pos i; omega)).symm
    (cohomologyCast
      (by have := psiDeg_pos i; omega : m + psiDeg i = (m + psiDeg i - 1) + 1)
      (cohomologyMap
        ((emPsiProdProj m i).comp
          (evalLoop (∀ j : Fin 3, emSpace (m + psiDeg j)) b₀))
        (m + psiDeg i) (ι.ι (m + psiDeg i))))

/-- Two-stage Postnikov universal example for `Ψ` in degree `m ≥ 1`:
classifying map `kMap : K(ℤ₂, m) → K(ℤ₂, m+1) × K(ℤ₂, m+3) × K(ℤ₂, m+4)` realizing
`(Sq^1, Sq^3, Sq^4)` and universal class `φ ∈ H^{m+4}(hofib kMap)` restricting on the fiber to
`Sq^4(ι_m) + Sq^2(ι_{m+2}) + Sq^1(ι_{m+3})`. -/
structure TwoStageUniversalPsiData (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m) : Type where
  kMap : C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i))
  hkMap : ∀ i : Fin 3,
    cohomologyMap ((emPsiProdProj m i).comp kMap) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
      S.sq (psiDeg i) m (ι.ι m)
  φ : SingCohomology (HomotopyFiber kMap (kMap (emBasepoint m))) (m + 4)
  hφ_fiber :
    cohomologyMap (homotopyFiberIncl kMap (emBasepoint m)) (m + 4) φ =
      ∑ i : Fin 3,
        cohomologyCast
          (by
            have hsum := psiDeg_add_psiCoefDeg i
            have hpos := psiDeg_pos i
            omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
          (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
            (psiLoopClass S σ ι m hm (kMap (emBasepoint m)) i))

/-- A stable, natural, coset-additive universal secondary operation `Ψ` associated with
`Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`, equipped with two-stage Postnikov universal examples
in all degrees `m ≥ 1`. -/
structure UniversalPsiOp (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (ι : EMFundClasses) : Type 1 where
  val : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
    SingCohomology X m → SingCohomology X (m + 4)
  additive_mod : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u v : SingCohomology X m),
    InDomainPsi S m u → InDomainPsi S m v →
    val m (u + v) - (val m u + val m v) ∈ indeterminacyPsi S m
  natural : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (m : ℕ) (u : SingCohomology Y m), InDomainPsi S m u →
    val m (cohomologyMap f m u) - cohomologyMap f (m + 4) (val m u) ∈ indeterminacyPsi S m
  stable : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m),
    InDomainPsi S m u →
    val (m + 1) (σ.susp m hm u) -
      cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) (val m u)) ∈ indeterminacyPsi S (m + 1)
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalPsiData S σ ι m hm
  compat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
    val m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) -
      cohomologyMap g (m + 4) (univ m hm).φ ∈ indeterminacyPsi S m

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST`): existence of `UniversalPsiOp`. -/
def UniversalPsiOpExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses), Nonempty (UniversalPsiOp S σ ι)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441`): Adams Addendum Theorem 4.4.1
(`Ψ(y) = y^3` on every model of `ℂP^∞`). -/
def UniversalPsiThm441 : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ψ.val 2 CP.y = cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven CP.y 3)

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_LEMMA431`): Adams §4.3 Lemma 4.3.1 on `ℂP^∞`
(`Φ_{0,2}(y^4) = Sq^6(Ψ(y))` in `H^{12}(ℂP^∞; ℤ₂)`). -/
def UniversalPsiLemma431CP : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (ψ : UniversalPsiOp S σ ι)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2)) =
        cohomologyCast
          (by
            have hN : d₂.N - 1 = 2 ^ 2 := by rw [d₂.hNk]; simp
            rw [hN]; norm_num : (2 + 4) + 6 = 2 * 2 ^ 2 + (d₂.N - 1))
          (S.sq 6 (2 + 4) (ψ.val 2 CP.y))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_STDFIB_COND`

Decomposes `AuxStableEMSpan → AuxStdCycleVanish` into four flat, independent proof obligations
corresponding to Adams's inductive vanishing on `ℂP^∞` (`r ≥ 2`):
1. `AuxStdFibReduceToTwoStage`: reduces the multi-stage fibration statement `AuxStdCycleVanish`
   to `∀ r ≥ 2, TwoStageStdCycleVanishAt r`.
2. `AuxStdFibCupSquareStep`: proves `∀ r ≥ 2, MidDegPullbackVanishAt r → TwoStageStdCycleVanishAt r`.
3. `AuxStdFibMidBase`: proves the base case `MidDegPullbackVanishAt 2` for all `p ≥ 2`.
4. `AuxStdFibMidStep`: proves `AuxStableEMSpan → ∀ r ≥ 3, TwoStageStdCycleVanishAt (r - 1) → MidDegPullbackVanishAt r`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit

/-- Two-stage standard cycle vanishing at index `r` (`r ≥ 2`): for every `p ≥ 2` with `r ≤ p`,
every suspension count `s : ℕ`, every homogeneous degree-`(2^r + 1)` cycle `z` supported on
`{0, ..., r}`, every 2-stage classifying map `k_z` over `K(ℤ₂, 4·2^p + s)` realizing
`(Sq^{2^0}, ..., Sq^{2^r})`, every universal class `φ_z` restricting on the fiber to
`∑_{j ≤ r} coefActLow z (loopClass j)`, and every lift `g_z : |Sing(Σ^s ℂP^∞)| → E_z` of
`Σ^s(y^{2^{p+1}})`, any desuspended pullback `η ∈ H^{4·2^p + 2^r}(ℂP^∞)` of `φ_z` vanishes. -/
def TwoStageStdCycleVanishAt (r : ℕ) : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (p : ℕ) (_hp : 2 ≤ p) (_hrp : r ≤ p) (s : ℕ)
        (z : ℕ →₀ SteenrodAlgebra)
        (hz_deg : FreeHomogDeg z (2 ^ r + 1))
        (_hz_supp : ∀ j : ℕ, r < j → z j = 0)
        (_hz_cyc : ∑ j : Fin (r + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1) = 0)
        (k_z : C(emSpace (4 * 2 ^ p + s),
          ∀ j : Fin (r + 1), emSpace (4 * 2 ^ p + s + 2 ^ j.1)))
        (_hk_z : ∀ j : Fin (r + 1),
          cohomologyMap ((emProdProj (4 * 2 ^ p + s) r j).comp k_z)
            (4 * 2 ^ p + s + 2 ^ j.1) (ι.ι (4 * 2 ^ p + s + 2 ^ j.1)) =
            S.sq (2 ^ j.1) (4 * 2 ^ p + s) (ι.ι (4 * 2 ^ p + s)))
        (φ_z : SingCohomology
          (HomotopyFiber k_z (k_z (emBasepoint (4 * 2 ^ p + s))))
          (4 * 2 ^ p + s + (2 ^ r + 1 - 1)))
        (_hφ_fiber :
          cohomologyMap (homotopyFiberIncl k_z (emBasepoint (4 * 2 ^ p + s)))
            (4 * 2 ^ p + s + (2 ^ r + 1 - 1)) φ_z =
            ∑ j : Fin (r + 1),
              coefActLow S α z (2 ^ r + 1) hz_deg (4 * 2 ^ p + s) j.1
                (by
                  have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                  omega)
                (loopClass S σ ι (4 * 2 ^ p + s) r
                  (by have := Nat.two_pow_pos p; omega)
                  (k_z (emBasepoint (4 * 2 ^ p + s))) j))
        (g_z : C(GeomReal (singSimpSet (iterSusp s CP.space)),
          HomotopyFiber k_z (k_z (emBasepoint (4 * 2 ^ p + s))))),
        cohomologyMap ((homotopyFiberProj _ _).comp g_z) (4 * 2 ^ p + s)
            (ι.ι (4 * 2 ^ p + s)) =
          cohomologyMap (geomRealCounit (iterSusp s CP.space)) (4 * 2 ^ p + s)
            (cohomologyCast
              (by rw [Nat.pow_succ]; ring : 2 * 2 ^ (p + 1) + s = 4 * 2 ^ p + s)
              (iterSuspEquiv S σ s (2 * 2 ^ (p + 1))
                (by have := Nat.two_pow_pos (p + 1); omega) (cupPowEven CP.y (2 ^ (p + 1))))) →
        ∀ (η : SingCohomology CP.space (4 * 2 ^ p + 2 ^ r)),
          cohomologyMap g_z (4 * 2 ^ p + s + (2 ^ r + 1 - 1)) φ_z =
            cohomologyMap (geomRealCounit (iterSusp s CP.space))
              (4 * 2 ^ p + s + (2 ^ r + 1 - 1))
              (cohomologyCast
                (by have := Nat.two_pow_pos r; omega :
                  4 * 2 ^ p + 2 ^ r + s = 4 * 2 ^ p + s + (2 ^ r + 1 - 1))
                (iterSuspEquiv S σ s (4 * 2 ^ p + 2 ^ r)
                  (by have := Nat.two_pow_pos p; have := Nat.two_pow_pos r; omega) η)) →
          η = 0

/-- Middle-degree pullback vanishing at index `r` (`r ≥ 2`): for every `p ≥ 2` with `r ≤ p`,
every 2-stage classifying map `k₁` over `K(ℤ₂, 2·2^p)` realizing `(Sq^{2^0}, ..., Sq^{2^{r-1}})`,
and every lift `g₁ : |Sing(ℂP^∞)| → E₁` of `y^{2^p}`, every class `w ∈ H^{2·2^p + 2^{r-1}}(E₁)`
satisfies `g₁^* w = 0`. -/
def MidDegPullbackVanishAt (r : ℕ) : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (p : ℕ) (_hp : 2 ≤ p) (_hrp : r ≤ p)
        (k₁ : C(emSpace (2 * 2 ^ p),
          ∀ j : Fin ((r - 1) + 1), emSpace (2 * 2 ^ p + 2 ^ j.1)))
        (_hk₁ : ∀ j : Fin ((r - 1) + 1),
          cohomologyMap ((emProdProj (2 * 2 ^ p) (r - 1) j).comp k₁)
            (2 * 2 ^ p + 2 ^ j.1) (ι.ι (2 * 2 ^ p + 2 ^ j.1)) =
            S.sq (2 ^ j.1) (2 * 2 ^ p) (ι.ι (2 * 2 ^ p)))
        (g₁ : C(GeomReal (singSimpSet CP.space),
          HomotopyFiber k₁ (k₁ (emBasepoint (2 * 2 ^ p))))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₁) (2 * 2 ^ p) (ι.ι (2 * 2 ^ p)) =
          cohomologyMap (geomRealCounit CP.space) (2 * 2 ^ p) (cupPowEven CP.y (2 ^ p)) →
        ∀ (w : SingCohomology
          (HomotopyFiber k₁ (k₁ (emBasepoint (2 * 2 ^ p))))
          (2 * 2 ^ p + 2 ^ (r - 1))),
          cohomologyMap g₁ (2 * 2 ^ p + 2 ^ (r - 1)) w = 0

/-- Child 1 (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`): reduction from multi-stage
`AuxStdCycleVanish` to `∀ r ≥ 2, TwoStageStdCycleVanishAt r`. -/
def AuxStdFibReduceToTwoStage : Prop :=
  AuxStableEMSpan → (∀ r : ℕ, 2 ≤ r → TwoStageStdCycleVanishAt r) → AuxStdCycleVanish

/-- Child 2 (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_CUPSQ`): cup-square step from middle-degree
pullback vanishing to two-stage standard cycle vanishing. -/
def AuxStdFibCupSquareStep : Prop :=
  ∀ r : ℕ, 2 ≤ r → MidDegPullbackVanishAt r → TwoStageStdCycleVanishAt r

/-- Child 3 (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_MIDBASE`): base case `r = 2` for all `p ≥ 2`. -/
def AuxStdFibMidBase : Prop :=
  MidDegPullbackVanishAt 2

/-- Child 4 (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_MIDSTEP`): inductive step from `r - 1` to `r`
for all `r ≥ 3`. -/
def AuxStdFibMidStep : Prop :=
  AuxStableEMSpan → ∀ r : ℕ, 3 ≤ r → TwoStageStdCycleVanishAt (r - 1) → MidDegPullbackVanishAt r

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit

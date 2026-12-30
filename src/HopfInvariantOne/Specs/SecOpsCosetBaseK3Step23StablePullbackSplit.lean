import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK`

Decomposes `Step23StablePullback` into two flat, parallel proof obligations:
1. `Step23StablePullbackLift`: existence of a continuous CW-approximation lift
   `g : |Sing(Σ^{16} ℂP^∞)| → E''` representing `Σ^{16}(y^4)`.
2. `Step23StablePullbackDesusp`: given any such lift `g`, pullback of the universal degree-40
   relation on `E''` along `g` and 16-fold desuspension to `H^{24}(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

/-- `n`-fold iterated unreduced suspension bundled with its topology. -/
def iterSuspPair : ℕ → (Σ T : Type, TopologicalSpace T) → (Σ T : Type, TopologicalSpace T)
  | 0, P => P
  | n + 1, P =>
    let Q := iterSuspPair n P
    letI : TopologicalSpace Q.1 := Q.2
    ⟨Suspension Q.1, inferInstance⟩

/-- `n`-fold iterated unreduced suspension `Σ^n X`. -/
abbrev iterSusp (n : ℕ) (X : Type) [tX : TopologicalSpace X] : Type :=
  (iterSuspPair n ⟨X, tX⟩).1

instance instTopologicalSpaceIterSusp (n : ℕ) (X : Type) [tX : TopologicalSpace X] :
    TopologicalSpace (iterSusp n X) :=
  (iterSuspPair n ⟨X, tX⟩).2

/-- `n`-fold iterated suspension isomorphism `H^m(X; ℤ₂) ≃ H^{m + n}(Σ^n X; ℤ₂)` (`m ≥ 1`). -/
noncomputable def iterSuspEquiv (S : SteenrodSquareOperations) (σ : SuspensionStructure S) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ) (_hm : 1 ≤ m),
      SingCohomology X m ≃ₗ[ZMod 2] SingCohomology (iterSusp n X) (m + n)
  | 0, _, _, _, _ => LinearEquiv.refl (ZMod 2) _
  | n + 1, X, _, m, hm =>
      (iterSuspEquiv S σ n (X := X) m hm).trans
        (σ.susp (X := iterSusp n X) (m + n) (by omega))

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK_LIFT`): existence of a CW-approximation
lift `g : |Sing(Σ^{16} ℂP^∞)| → E''` representing `Σ^{16}(y^4)`. -/
def Step23StablePullbackLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (CP : ComplexProjectiveSpaceData),
      ComplexProjectiveSpaceAxioms S CP →
      ∀ (k'' : SixStageBase S ι 24),
        ∃ g : C(GeomReal (singSimpSet (iterSusp 16 CP.space)),
            HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))),
          cohomologyMap ((homotopyFiberProj _ _).comp g) 24 (ι.ι 24) =
            cohomologyMap (geomRealCounit (iterSusp 16 CP.space)) 24
              (iterSuspEquiv S σ 16 8 (by omega) (cupPowEven CP.y 4))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK_DESUSP`): pullback of the universal
degree-40 relation on `E''` along any CW-approximation lift `g` and 16-fold desuspension to
`H^{24}(ℂP^∞; ℤ₂)`. -/
def Step23StablePullbackDesusp : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
      (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (k'' : SixStageBase S ι 24)
        (maps : SixStageFibrationMaps S α σ ι d₂ d₃ u₂ u₃ k'')
        (alg : Step23AlgData S α d₂ d₃)
        (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16)
        (ψ_univ : (j : Fin alg.M) →
          SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)))
            (24 + (alg.N j - 1)))
        (g : C(GeomReal (singSimpSet (iterSusp 16 CP.space)),
          HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) 24 (ι.ι 24) =
          cohomologyMap (geomRealCounit (iterSusp 16 CP.space)) 24
            (iterSuspEquiv S σ 16 8 (by omega) (cupPowEven CP.y 4)) →
        cohomologyCast (by have h3 : d₃.N = 9 := (by rw [d₃.hNk]; norm_num); omega)
          (cohomologyMap maps.f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ) =
        cohomologyCast (by omega : 28 + 12 = 40)
          (α.act 12 ⟨alg.a02, alg.ha02⟩ 28
            (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
              (cohomologyMap maps.f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ))) +
        cohomologyCast (by omega : 36 + 4 = 40)
          (α.act 4 ⟨alg.a02', alg.ha02'⟩ 36
            (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
              (cohomologyMap maps.f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ))) +
        (∑ j : Fin alg.M,
          cohomologyCast
            (by have := alg.hN_range j; omega : (24 + (alg.N j - 1)) + (17 - alg.N j) = 40)
            (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (24 + (alg.N j - 1)) (ψ_univ j))) +
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 40
          (cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 ⟨c, hc⟩ 24 (ι.ι 24))) →
        ∃ (ψ : (j : Fin alg.M) → SingCohomology CP.space (8 + (alg.N j - 1))),
          cohomologyCast (by have h3 : d₃.N - 1 = 8 := (by rw [d₃.hNk]; simp); omega)
            (u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))) =
          cohomologyCast (by omega : 12 + 12 = 24)
            (α.act 12 ⟨alg.a02, alg.ha02⟩ 12
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2))))) +
          cohomologyCast (by omega : 20 + 4 = 24)
            (α.act 4 ⟨alg.a02', alg.ha02'⟩ 20
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))) +
          (∑ j : Fin alg.M,
            cohomologyCast
              (by have := alg.hN_range j; omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24)
              (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j))) +
          cohomologyCast (by omega : 8 + 16 = 24)
            (α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

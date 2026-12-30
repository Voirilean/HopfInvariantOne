import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

lemma psiDeg_le (i : Fin 3) : psiDeg i ≤ 4 := by
  fin_cases i <;> decide

lemma deg_psi0 : (14 + psiDeg 0 - 1) + 1 = 15 := by decide
lemma deg_psi1 : (14 + psiDeg 1 - 1) + 1 = 17 := by decide
lemma deg_psi1_7 : (14 + psiDeg 1 - 1) + 7 = 23 := by decide
lemma deg_psi2_6 : (14 + psiDeg 2 - 1) + 6 = 23 := by decide

lemma rho42_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₂ : StdCycle S α 2) (i : Fin 3) :
    rho42 d₂.z i ∈ steenrodDegreePiece (11 - psiDeg i) := by
  have hN : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by
    have h := (d₂.hN 0).2; rw [hN] at h; exact h
  have h1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by
    have h := (d₂.hN 1).2; rw [hN] at h; exact h
  have h2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by
    have h := (d₂.hN 2).2; rw [hN] at h; exact h
  match i with
  | 0 =>
    change d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7 +
      d₂.z 2 * (HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 *
        HopfInvariantOne.Specs.SteenrodAlgebra.sq 3) ∈ steenrodDegreePiece 10
    have hm1 := steenrodDegreePiece_mul_mem h1 (sq_mem_degreePiece 7)
    have hm63 := steenrodDegreePiece_mul_mem (sq_mem_degreePiece 6) (sq_mem_degreePiece 3)
    have hm2 := steenrodDegreePiece_mul_mem h2 hm63
    exact Submodule.add_mem _ hm1 hm2
  | 1 =>
    change d₂.z 0 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4 +
      d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 5 +
      d₂.z 2 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7 ∈ steenrodDegreePiece 8
    have hm0 := steenrodDegreePiece_mul_mem h0 (sq_mem_degreePiece 4)
    have hm1 := steenrodDegreePiece_mul_mem h1 (sq_mem_degreePiece 5)
    have hm2 := steenrodDegreePiece_mul_mem h2 (sq_mem_degreePiece 7)
    exact Submodule.add_mem _ (Submodule.add_mem _ hm0 hm1) hm2
  | 2 =>
    change d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4 ∈ steenrodDegreePiece 7
    have hm := steenrodDegreePiece_mul_mem h1 (sq_mem_degreePiece 4)
    rwa [show (3 : ℕ) + 4 = 7 by decide] at hm

def Lemma431StableMap : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (ψ : UniversalPsiOp S σ ι),
      let U := ψ.univ 14 (by omega)
      let V := u₂.univ 20 (by omega)
      ∃ f : C(HomotopyFiber U.kMap (U.kMap (emBasepoint 14)),
              HomotopyFiber V.kMap (V.kMap (emBasepoint 20))),
        cohomologyMap ((homotopyFiberProj V.kMap (V.kMap (emBasepoint 20))).comp f) 20 (ι.ι 20) =
          cohomologyMap (homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))) 20
            (S.sq 4 16 (S.sq 2 14 (ι.ι 14))) ∧
        cohomologyCast
            (by have hN : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega : 20 + (d₂.N - 1) = 24)
            (cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14))
              (20 + (d₂.N - 1))
              (cohomologyMap f (20 + (d₂.N - 1)) V.φ)) =
          ∑ i : Fin 3,
            cohomologyCast
              (by have := psiDeg_pos i; have := psiDeg_le i; omega :
                (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
              (α.act (11 - psiDeg i) ⟨rho42 d₂.z i, rho42_deg d₂ i⟩ (14 + psiDeg i - 1)
                (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) i))

def Lemma431StableSerre : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      let U := ψ.univ 14 (by omega)
      (∃ θ₀ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 15,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 15 θ₀ =
          cohomologyCast deg_psi0
            (S.sq 1 (14 + psiDeg 0 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 0))) ∧
      (∃ θ₁ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 17,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 17 θ₁ =
          cohomologyCast deg_psi1
            (S.sq 1 (14 + psiDeg 1 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 1))) ∧
      (∃ θ₂ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 23,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 23 θ₂ =
          cohomologyCast deg_psi1_7
            (S.sq 7 (14 + psiDeg 1 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 1)) +
          cohomologyCast deg_psi2_6
            (S.sq 6 (14 + psiDeg 2 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 2))) ∧
      (∀ D : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 24,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 24 D = 0 →
        ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 10),
          D = cohomologyMap (homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))) 24
            (cohomologyCast (by omega : 14 + 10 = 24) (α.act 10 ⟨c, hc⟩ 14 (ι.ι 14))))

def Lemma431StableLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (X : Type) [TopologicalSpace X] (u : SingCohomology X 2),
      InDomainPsi S 2 u →
      let U := ψ.univ 14 (by omega)
      ∃ g : C(GeomReal (singSimpSet (iterSusp 12 X)),
          HomotopyFiber U.kMap (U.kMap (emBasepoint 14))),
        cohomologyMap ((homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))).comp g) 14 (ι.ι 14) =
          cohomologyMap (geomRealCounit (iterSusp 12 X)) 14
            (iterSuspEquiv S σ 12 2 (by omega) u)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit

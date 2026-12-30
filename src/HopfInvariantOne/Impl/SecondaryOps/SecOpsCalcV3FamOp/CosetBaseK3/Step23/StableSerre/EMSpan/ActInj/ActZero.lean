import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

/-!
# Universal Vanishing and Normalized Cocycle Representatives

1. If `c ∈ A_{16}` annihilates the fundamental class `ι_{24} ∈ H^{24}(K(ℤ₂, 24); ℤ₂)`,
   then `c` annihilates every class `u ∈ H^{24}(X; ℤ₂)` on every topological space `X`.
2. Every singular cohomology class `u ∈ H^n(X; ℤ₂)` (`n ≥ 1`) has a normalized cocycle
   representative (vanishing on all degenerate simplices).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

noncomputable section

/-- If `c ∈ A_{16}` kills `ι_{24} ∈ H^{24}(emSpace 24; ℤ₂)`, then `c` kills every class
`u ∈ H^{24}(X; ℤ₂)` on every topological space `X`. -/
theorem act_eq_zero_of_fund
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    (c : ↥(steenrodDegreePiece 16))
    (hc : α.act 16 c 24 (ι.ι 24) = 0)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 24) :
    α.act 16 c 24 u = 0 := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep.rep_by_simpMap
      24 (by omega) u
  have hrep : cohomologyMap (geomRealMap φ) 24 (ι.ι 24) =
      cohomologyMap (geomRealCounit X) 24 u := by
    have hinj :=
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (singSimpSet X) 24).1
    apply hinj
    rw [geomRealUnitCohom_natural φ 24 (ι.ι 24), ι.hι 24, hφ, geomRealUnitCohom_counit X 24 u]
  have h40 : cohomologyMap (geomRealCounit X) (24 + 16) (α.act 16 c 24 u) = 0 := by
    rw [← hα.act_natural 16 c (geomRealCounit X) 24 u, ← hrep,
      hα.act_natural 16 c (geomRealMap φ) 24 (ι.ι 24), hc, map_zero]
  have hres := congrArg (geomRealUnitCohom (singSimpSet X) (24 + 16)) h40
  rw [geomRealUnitCohom_counit X (24 + 16), map_zero] at hres
  exact hres

/-- Every singular cohomology class `u ∈ H^n(X; ℤ₂)` (`n ≥ 1`) is represented by a normalized
cocycle `z : ker (coboundary X n)` vanishing on `σ ∘ toTop.map α` for every non-injective
morphism `α : [n] ⟶ [r]`. -/
theorem exists_normalized_cocycle {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    (u : SingCohomology X n) :
    ∃ z : LinearMap.ker (coboundary X n),
      toCohomologyClass n z = u ∧
      ∀ {r : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk r),
        ¬ Function.Injective α.toOrderHom →
        ∀ σ : SingSimplex X r,
          z.1 (σ.comp (SimplexCategory.toTop.map α)) = 0 := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep.rep_by_simpMap
      n hn u
  let z : LinearMap.ker (coboundary X n) :=
    ⟨fun σ => (φ.toFun n σ).1 (𝟙 (SimplexCategory.mk n)), by
      ext σ
      change ∑ i : Fin (n + 2),
        (φ.toFun n ((singSimpSet X).map (SimplexCategory.δ i) σ)).1 (𝟙 _) = 0
      have hnat : ∀ i : Fin (n + 2),
          (φ.toFun n ((singSimpSet X).map (SimplexCategory.δ i) σ)).1 (𝟙 _) =
            (φ.toFun (n + 1) σ).1 (SimplexCategory.δ i) := by
        intro i
        rw [φ.naturality (SimplexCategory.δ i) σ]
        change (φ.toFun (n + 1) σ).1 (𝟙 _ ≫ SimplexCategory.δ i) = _
        rw [Category.id_comp]
      simp_rw [hnat]
      simpa only [Category.comp_id] using (φ.toFun (n + 1) σ).2.2 (𝟙 (SimplexCategory.mk (n + 1)))⟩
  refine ⟨z, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hφ
  · intro r α hnotinj σ
    change (φ.toFun n ((singSimpSet X).map α σ)).1 (𝟙 _) = 0
    rw [φ.naturality α σ]
    change (φ.toFun r σ).1 (𝟙 _ ≫ α) = 0
    rw [Category.id_comp]
    exact (φ.toFun r σ).2.1 α hnotinj

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero

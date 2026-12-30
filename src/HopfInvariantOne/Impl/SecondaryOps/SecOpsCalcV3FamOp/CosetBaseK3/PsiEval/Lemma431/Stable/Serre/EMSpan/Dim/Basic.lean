import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431EM10DimSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Comb
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Cartan.Basic

/-!
# Reduction of `Lemma431EM10DimBound` to `EMSimpCartanDimBound10`

Combines:
1. `geomRealCohomIso (emSimpSet 10) 20` (`H^{20}(K(ℤ₂, 10); ℤ₂) ≃ H^{20}_simp(emSimpSet 10; ℤ₂)`),
2. `emSimpCartanDimBound10` (`H^{20}_simp(emSimpSet 10; ℤ₂) ↪ (CartanMonomial 10 20 → ℤ₂)`),
3. `cartanMonomial10Deg20Equiv` (`CartanMonomial 10 20 ≃ AdmissibleSeq 10`), and
4. `steenrod_admissible_linearIndependent 10` (`(AdmissibleSeq 10 → ℤ₂) ↪ steenrodDegreePiece 10`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Comb
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Cartan.Basic

theorem lemma431EM10DimBound : Lemma431EM10DimBound := by
  classical
  obtain ⟨f, hf⟩ := emSimpCartanDimBound10
  obtain ⟨e⟩ := cartanMonomial10Deg20Equiv
  haveI : Finite (AdmissibleSeq 10) :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.finite_admissibleSeq 10
  letI : Fintype (AdmissibleSeq 10) := Fintype.ofFinite _
  let admVec : AdmissibleSeq 10 → ↥(steenrodDegreePiece 10) :=
    fun I => ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩
  let g : (CartanMonomial 10 20 → ZMod 2) →ₗ[ZMod 2] ↥(steenrodDegreePiece 10) :=
    { toFun := fun v => ∑ I : AdmissibleSeq 10, v (e.symm I) • admVec I
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hli : LinearIndependent (ZMod 2) admVec :=
      HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent 10
    have h0 : ∀ I ∈ (Finset.univ : Finset (AdmissibleSeq 10)), v (e.symm I) = 0 :=
      (linearIndependent_iff'.mp hli) Finset.univ (fun I => v (e.symm I)) hv
    funext m
    simpa using h0 (e m) (Finset.mem_univ _)
  have hIso :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (emSimpSet 10) 20
  exact ⟨g.comp (f.comp (geomRealUnitCohom (emSimpSet 10) 20)), hg.comp (hf.comp hIso.1)⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Basic

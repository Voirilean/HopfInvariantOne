import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit

private noncomputable def emSpaceModelFamily : EMSpaceFamily := by
  have h_iso :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
  have h_coho :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm
  have h_htpy :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy
  have h_susp :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic.emSpaceSuspMap
  let ι_fn : ∀ n, SingCohomology (emSpace n) n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).symm (emFundSimpClass n)
  have h_ι : ∀ n, geomRealUnitCohom (emSimpSet n) n (ι_fn n) = emFundSimpClass n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).apply_symm_apply (emFundSimpClass n)
  exact {
    K := emSpace
    top := fun n => instTopologicalSpaceGeomReal (emSimpSet n)
    ι := ι_fn
    ι_ne_zero := fun n hn h0 => by
      have h1 : emFundSimpClass n = 0 := by
        rw [← h_ι n, h0, map_zero]
      exact (h_coho.1 n hn).1 h1
    h_n_span := fun n hn x => by
      rcases (h_coho.1 n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
      · left
        apply (h_iso (emSimpSet n) n).1
        rw [h0, map_zero]
      · right
        apply (h_iso (emSimpSet n) n).1
        rw [h1, h_ι n]
    rep := fun n hn {X} _ x => by
      obtain ⟨φ, hφ⟩ := h_coho.2 n hn x
      refine ⟨GeomReal (singSimpSet X), instTopologicalSpaceGeomReal (singSimpSet X),
        geomRealCounit X, geomRealMap φ, ?_, ?_⟩
      · intro q a b hab
        have ha := geomRealUnitCohom_counit X q a
        have hb := geomRealUnitCohom_counit X q b
        rw [← ha, ← hb, hab]
      · apply (h_iso (singSimpSet X) n).1
        rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, h_ι n, hφ]
    path_conn := h_htpy.1
    pi_vanish := h_htpy.2.1
    pi_n_iso := fun n hn => h_htpy.2.2 n hn (ι_fn n) (h_ι n)
    susp_map := fun n hn => h_susp n hn (ι_fn (n + 1)) (h_ι (n + 1))
  }

private lemma emSpace_desusp_step (n : ℕ) (hn : 10 ≤ n) :
    ∃ g : SingCohomology (emSpace (n + 1)) (n + 11) → SingCohomology (emSpace n) (n + 10),
      Function.Injective g := by
  obtain ⟨ε, hε⟩ := emSpaceModelFamily.susp_map n (by omega)
  let ε' : C(Suspension (emSpace n), emSpace (n + 1)) := ε
  have hε_inj : Function.Injective (cohomologyMap ε' (n + 11)) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
      emSpaceModelFamily n (by omega) ε hε (n + 11) (by omega)
  let e :=
    Equiv.ofBijective _
      (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
        (X := emSpace n) (n + 10) (by omega))
  refine ⟨fun x => e.symm (cohomologyMap ε' (n + 11) x), ?_⟩
  intro x y hxy
  exact hε_inj (e.symm.injective hxy)

private lemma add_eq_zero_iff_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y = 0 ↔ x = y := by
  have h2 : ∀ z : M, z + z = 0 := fun z => by
    have h : ((2 : ZMod 2) • z) = 0 := by
      change ((0 : ZMod 2) • z) = 0
      exact zero_smul _ _
    simpa [two_smul] using h
  constructor
  · intro hxy
    have h1 : x + y + y = y := by rw [hxy, zero_add]
    rw [add_assoc, h2 y, add_zero] at h1
    exact h1
  · intro hxy
    rw [hxy, h2]

theorem lemma431StableSerreEMSpan : Lemma431StableSerreEMSpan := by
  intro S α hS hα ι b
  have hActInj :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.Basic.lemma431EMActionInj
      S α hS hα ι
  obtain ⟨fDim, hfDim⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Basic.lemma431EM10DimBound
  obtain ⟨g13, hg13⟩ := emSpace_desusp_step 13 (by omega)
  obtain ⟨g12, hg12⟩ := emSpace_desusp_step 12 (by omega)
  obtain ⟨g11, hg11⟩ := emSpace_desusp_step 11 (by omega)
  obtain ⟨g10, hg10⟩ := emSpace_desusp_step 10 (by omega)
  let ψ : SingCohomology (emSpace 14) 24 → ↥(steenrodDegreePiece 10) :=
    fun x => fDim (g10 (g11 (g12 (g13 x))))
  have hψ : Function.Injective ψ :=
    hfDim.comp (hg10.comp (hg11.comp (hg12.comp hg13)))
  let φ : ↥(steenrodDegreePiece 10) → SingCohomology (emSpace 14) 24 :=
    fun c => cohomologyCast (by omega : 14 + 10 = 24) (α.act 10 c 14 (ι.ι 14))
  have hφ : Function.Injective φ := by
    intro c₁ c₂ hc
    have h0 : α.act 10 c₁ 14 (ι.ι 14) = α.act 10 c₂ 14 (ι.ι 14) := by
      simpa [φ, cohomologyCast] using hc
    have hsum : α.act 10 (c₁ + c₂) 14 (ι.ι 14) = 0 := by
      rw [hα.act_add, h0, (add_eq_zero_iff_eq _ _).mpr rfl]
    exact (add_eq_zero_iff_eq c₁ c₂).mp (hActInj (c₁ + c₂) hsum)
  haveI : Module.Finite (ZMod 2) ↥(steenrodDegreePiece 10) :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.steenrodDegreePiece_finite 10
  haveI : Finite ↥(steenrodDegreePiece 10) := Module.finite_of_finite (ZMod 2)
  have hcomp_surj : Function.Surjective (ψ ∘ φ) :=
    Finite.surjective_of_injective (hψ.comp hφ)
  obtain ⟨c, hc⟩ := hcomp_surj (ψ b)
  exact ⟨c.1, c.2, (hψ hc).symm⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Basic

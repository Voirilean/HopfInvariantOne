import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Basic

/-!
# Reduction of `Step23StableSerreEMSpan` (`H^{40}(K(ℤ₂, 24); ℤ₂) = A_{16} · ι_{24}`)

Combines:
1. Iterated Serre–Freudenthal suspension injectivity (`emSpaceSuspInj`), giving an injective
   `ℤ₂`-linear map `H^{40}(K(ℤ₂, 24); ℤ₂) ↪ H^{32}(K(ℤ₂, 16); ℤ₂)`,
2. Child 1 (`Step23EMActionInj`): injectivity of `c ↦ c · ι_{24} : A_{16} → H^{40}(K(ℤ₂, 24); ℤ₂)`,
3. Child 2 (`Step23EM16DimBound`): existence of an injection `H^{32}(K(ℤ₂, 16); ℤ₂) ↪ A_{16}`,
and finite-dimensionality of `A_{16}` (`steenrodDegreePiece_finite 16`) to conclude surjectivity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit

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

private lemma emSpaceSuspInj_step (n q : ℕ) (hn : 1 ≤ n) (hq : q ≤ 2 * n + 1) :
    ∃ ε : C(Suspension (emSpace n), emSpace (n + 1)),
      Function.Injective (cohomologyMap ε q) := by
  obtain ⟨ε, hε⟩ := emSpaceModelFamily.susp_map n hn
  exact ⟨ε,
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
      emSpaceModelFamily n hn ε hε q hq⟩

private lemma exists_emSusp_inj {S : SteenrodSquareOperations} (σ : SuspensionStructure S) :
    ∀ (k n q : ℕ), 1 ≤ n → 1 ≤ q → q + 1 ≤ 2 * n + 1 →
      ∃ f : SingCohomology (emSpace (n + k)) (q + k) →ₗ[ZMod 2] SingCohomology (emSpace n) q,
        Function.Injective f
  | 0, _, _, _, _, _ => ⟨LinearMap.id, Function.injective_id⟩
  | k + 1, n, q, hn, hq1, hq => by
      obtain ⟨f_k, hf_k⟩ := exists_emSusp_inj σ k n q hn hq1 hq
      obtain ⟨ε, hinj_ε⟩ := emSpaceSuspInj_step (n + k) (q + k + 1) (by omega) (by omega)
      let step :
          SingCohomology (emSpace (n + k + 1)) (q + k + 1) →ₗ[ZMod 2]
            SingCohomology (emSpace (n + k)) (q + k) :=
        (σ.susp (q + k) (by omega)).symm.toLinearMap.comp (cohomologyMap ε (q + k + 1))
      have hstep : Function.Injective step :=
        (σ.susp (q + k) (by omega)).symm.injective.comp hinj_ε
      exact ⟨f_k.comp step, hf_k.comp hstep⟩

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) : α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact (add_left_eq_self (a := α.act d 0 n x)).mp h.symm

private noncomputable def actLinearMap {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses) :
    ↥(steenrodDegreePiece 16) →ₗ[ZMod 2] SingCohomology (emSpace 24) 40 where
  toFun c := cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 c 24 (ι.ι 24))
  map_add' a b := by
    change α.act 16 (a + b) 24 (ι.ι 24) = α.act 16 a 24 (ι.ι 24) + α.act 16 b 24 (ι.ι 24)
    exact hα.act_add 16 a b 24 (ι.ι 24)
  map_smul' r a := by
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, zero_smul, RingHom.id_apply]
      change α.act 16 0 24 (ι.ι 24) = 0
      exact act_zero_left hα 16 24 (ι.ι 24)
    · simp only [Fin.mk_one, Fin.isValue, one_smul, RingHom.id_apply]

theorem step23StableSerreEMSpan : Step23StableSerreEMSpan := by
  intro S α σ hS hα _hσ ι z
  have hActInj : Step23EMActionInj :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.Basic.step23EMActionInj
  have hDim : Step23EM16DimBound :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Basic.step23EM16DimBound
  obtain ⟨fDim, hfDim⟩ := hDim
  obtain ⟨fSusp, hfSusp⟩ := exists_emSusp_inj σ 8 16 32 (by omega) (by omega) (by omega)
  let actMap := actLinearMap hα ι
  have hActMap_inj : Function.Injective actMap := by
    intro a b hab
    have hsub : actMap (a - b) = 0 := by rw [LinearMap.map_sub, hab, sub_self]
    have h0 : α.act 16 (a - b) 24 (ι.ι 24) = 0 := hsub
    exact sub_eq_zero.mp (hActInj S α hS hα ι (a - b) h0)
  let g : ↥(steenrodDegreePiece 16) →ₗ[ZMod 2] ↥(steenrodDegreePiece 16) :=
    fDim.comp (fSusp.comp actMap)
  have hg_inj : Function.Injective g := hfDim.comp (hfSusp.comp hActMap_inj)
  haveI : Module.Finite (ZMod 2) ↥(steenrodDegreePiece 16) :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.steenrodDegreePiece_finite 16
  have hg_surj : Function.Surjective g := LinearMap.surjective_of_injective hg_inj
  obtain ⟨c, hc⟩ := hg_surj (fDim (fSusp z))
  have hz : actMap c = z := hfSusp (hfDim hc)
  exact ⟨c.1, c.2, hz.symm⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Basic

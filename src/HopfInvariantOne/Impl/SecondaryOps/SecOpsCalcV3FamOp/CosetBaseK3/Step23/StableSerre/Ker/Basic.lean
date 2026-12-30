import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-!
# Stable-Range Serre Exactness on `E''` (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_KER`)

Proves `Step23StableSerreKer`: for the 23-connected 6-stage universal Postnikov fibration
`F'' → E'' → K(ℤ₂, 24)` classifying `(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})`,
every class `D ∈ H^{40}(E''; ℤ₂)` vanishing on the fiber `F''` lies in the image of
`p''^* : H^{40}(K(ℤ₂, 24); ℤ₂) → H^{40}(E''; ℤ₂)`.

Directly applies the general stable-range Serre relative surjectivity theorem
`homotopyFiberProj_relCohomologyMap_surjective` with `n = 23` and `q = 40 = 39 + 1 ≤ 46 = 2n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Ker.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_KER`). -/
theorem step23StableSerreKer : Step23StableSerreKer := by
  intro S α σ _ _ _ ι k'' D hD
  let k := k''.kMap
  let x₀ := emBasepoint 24
  let b₀ := k x₀
  let E := HomotopyFiber k b₀
  let p := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected 23 (emSpace 24) := isNConnected_emSpace 24 (by omega)
  have hK : IsNConnected 23 (∀ j : Fin 6, emSpace (24 + deg6 j)) := by
    refine isNConnected_pi (fun j => ?_)
    have hpos : 1 ≤ deg6 j := deg6_pos j
    exact isNConnected_mono (by omega : 23 ≤ 24 + deg6 j - 1)
      (isNConnected_emSpace (24 + deg6 j) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg k e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl k x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hD_F : cohomologyMap (subtypeIncl F) 40 D = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hD, map_zero]
  have hD_mem : D ∈ LinearMap.range (relToAbsMap E F 40) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F 40,
      LinearMap.mem_ker]
    exact hD_F
  obtain ⟨u, hu⟩ := hD_mem
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 40) :=
    homotopyFiberProj_relCohomologyMap_surjective 23 (by omega) hB hK k x₀ (r := 39) (by omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace 24) {x₀} 40 v, ?_⟩
  have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace 24) {x₀} q),
      cohomologyMap p q (relToAbsMap (emSpace 24) {x₀} q w) =
      relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
    intro q w
    cases q with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  symm
  rw [hnat 40 v, hv, hu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Ker.Basic

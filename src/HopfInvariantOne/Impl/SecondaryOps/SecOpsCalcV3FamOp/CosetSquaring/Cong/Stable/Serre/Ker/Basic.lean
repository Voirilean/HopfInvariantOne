import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-!
# Stable-Range Serre Exactness on `E''` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_KER`)

Proves `CosetSquaringStableSerreKer`: for `k ≥ 3` and the `(3·2^{k+1} - 1)`-connected
`2(k + 1)`-stage universal Postnikov fibration `F'' → E'' → K(ℤ₂, 3·2^{k+1})`,
every class `D ∈ H^{5·2^{k+1}}(E''; ℤ₂)` vanishing on the fiber `F''` lies in the image of
`p''^* : H^{5·2^{k+1}}(K(ℤ₂, 3·2^{k+1}); ℤ₂) → H^{5·2^{k+1}}(E''; ℤ₂)`.

Directly applies `homotopyFiberProj_relCohomologyMap_surjective` with
`n = 3·2^{k+1} - 1` and `r + 1 = 5·2^{k+1} ≤ 6·2^{k+1} - 2 = 2n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Ker.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-- Main target theorem (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_KER`). -/
theorem cosetSquaringStableSerreKer : CosetSquaringStableSerreKer := by
  intro S α σ _ _ _ ι k hk k'' D hD
  let m := 3 * 2 ^ (k + 1)
  let q := 5 * 2 ^ (k + 1)
  let f := k''.kMap
  let x₀ := emBasepoint m
  let b₀ := f x₀
  let E := HomotopyFiber f b₀
  let p := homotopyFiberProj f b₀
  let F : Set E := p ⁻¹' {x₀}
  have hpow : 16 ≤ 2 ^ (k + 1) := by
    calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : IsNConnected (m - 1) (emSpace m) :=
    isNConnected_emSpace m (by omega)
  have hK : IsNConnected (m - 1) (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) := by
    refine isNConnected_pi (fun j => ?_)
    have hpos : 1 ≤ degC0'' k j := degC0''_pos k j
    exact isNConnected_mono (by omega : m - 1 ≤ (m + degC0'' k j) - 1)
      (isNConnected_emSpace (m + degC0'' k j) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg f e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl f x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hD_F : cohomologyMap (subtypeIncl F) q D = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hD, map_zero]
  have hD_mem : D ∈ LinearMap.range (relToAbsMap E F q) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F q,
      LinearMap.mem_ker]
    exact hD_F
  obtain ⟨u, hu⟩ := hD_mem
  have hq_succ : (q - 1) + 1 = q := by dsimp only [q]; omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q) := by
    rw [← hq_succ]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) (by dsimp only [m]; omega) hB hK f x₀
      (r := q - 1) (by dsimp only [m, q]; omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} q v, ?_⟩
  have hnat : ∀ (d : ℕ) (w : RelSingCohomology (emSpace m) {x₀} d),
      cohomologyMap p d (relToAbsMap (emSpace m) {x₀} d w) =
      relToAbsMap E F d (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) d w) := by
    intro d w
    cases d with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  symm
  rw [hnat q v, hv, hu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Ker.Basic

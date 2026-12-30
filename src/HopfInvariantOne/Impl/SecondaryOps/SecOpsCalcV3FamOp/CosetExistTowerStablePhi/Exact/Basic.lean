import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-!
# Stable-Range Serre Exactness `ker(i_m^*) ⊆ im(p_m^*)` for General `k ≥ 3`

Proves `StableSerreKerSubIm` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EXACT`) directly from the
general stable-range Serre relative surjectivity theorem
`homotopyFiberProj_relCohomologyMap_surjective` (proven in
`CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic`): for `m ≥ d.N + 1` (with `d.N = 2^k + 1 ≥ 9`),
both `emSpace m` and `∏_{r ≤ d.J} emSpace (m + 2^r)` are `(m - 1)`-connected, and
`q = m + (d.N - 1) ≤ 2(m - 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Exact.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

theorem stableSerreKerSubIm : StableSerreKerSubIm := by
  intro S α σ _ _ _ ι k hk d T m hm x hx
  have hN : 9 ≤ d.N := by
    have hNk := d.hNk
    have hpow : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  let kMap := T.kMap m hm1
  let x₀ := emBasepoint m
  let b₀ := kMap x₀
  let E := HomotopyFiber kMap b₀
  let p := homotopyFiberProj kMap b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected (m - 1) (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) := by
    refine isNConnected_pi (fun r => ?_)
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : m - 1 ≤ m + 2 ^ r.1 - 1)
      (isNConnected_emSpace (m + 2 ^ r.1) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg kMap e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl kMap x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) (m + (d.N - 1)) x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hx, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F (m + (d.N - 1))) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F (m + (d.N - 1)),
      LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hq_eq : m + (d.N - 1) = (m + (d.N - 2)) + 1 := by omega
  have hq_le : (m + (d.N - 2)) + 1 ≤ 2 * (m - 1) := by omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) (m + (d.N - 1))) := by
    rw [hq_eq]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) hn hB hK kMap x₀ hq_le
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} (m + (d.N - 1)) v, ?_⟩
  have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace m) {x₀} q),
      cohomologyMap p q (relToAbsMap (emSpace m) {x₀} q w) =
      relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
    intro q w
    cases q with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  rw [hnat (m + (d.N - 1)) v, hv, hu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Exact.Basic

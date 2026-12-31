import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Universal
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

/-!
# Adams §3.7 (Theorem 3.7.1): Linearity Congruence for `UniversalCosetSystem`

Proves `UniversalCosetSysLin` (`M10M_SYS_VAL_SYSLIN`):
1. In every stable degree `m ≥ 2^{k+1} + 4`, the universal syzygy class
   `Ψ_m = ∑_p a_p · (forgetHofib_p)^*(φ_{p,m})` restricts to zero on the fiber `Ω ∏_{r ≤ k} K(ℤ₂, m + 2^r)`
   because `∑_p a_p · Z_p(r) = 0`.
2. Stable-range Serre exactness and `emSpace_stable_span` yield a primary operation
   `c_m ∈ A_{2^{k+1}}` satisfying the linearity congruence in degree `m`.
3. Since `A_{2^{k+1}}` is finite over `ℤ₂`, the pigeonhole principle selects a single `c`
   working in arbitrarily high degrees, and suspension descent (`sysLin_descend`) propagates
   it down to all degrees `m ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Universal

/-- Adams Theorem 3.7.1 linearity congruence modulo `linIndet` for any `UniversalCosetSystem`. -/
theorem universalCosetSysLin : UniversalCosetSysLin := by
  intro S α σ hS hα hσ ι U k hk d hrel
  let M₀ : ℕ := 2 ^ (k + 1) + 4
  have hdeg_ex : ∀ n : ℕ, ∃ c : ↥(steenrodDegreePiece (2 ^ (k + 1))),
      ∀ {X : Type} [TopologicalSpace X] (u : SingCohomology X (M₀ + n)),
        (∀ p : PairIdx k, InDomain S p.1.2.val (M₀ + n) u) →
        cohomologyCast (by rfl : (M₀ + n) + 2 ^ (k + 1) = (M₀ + n) + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) c (M₀ + n) u) -
          cosetLinSum S α σ ι U d hrel (M₀ + n) u ∈ linIndet S α d (M₀ + n) := by
    intro n
    obtain ⟨c, hc, hlin⟩ := exists_c_at_degree hS hα hσ U k hk d hrel (M₀ + n) (by omega)
    exact ⟨⟨c, hc⟩, hlin⟩
  choose cSeq hcSeq using hdeg_ex
  haveI : Module.Finite (ZMod 2) (steenrodDegreePiece (2 ^ (k + 1))) :=
    steenrodDegreePiece_finite (2 ^ (k + 1))
  haveI : Finite (steenrodDegreePiece (2 ^ (k + 1))) := Module.finite_of_finite (ZMod 2)
  obtain ⟨c, hinf⟩ := Finite.exists_infinite_fiber cSeq
  refine ⟨c.1, c.2, fun {X} _ m hm u hu => ?_⟩
  obtain ⟨n, hn_mem, hn_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt m
  have hn_eq : cSeq n = c := hn_mem
  have htop : ∀ {Y : Type} [TopologicalSpace Y] (v : SingCohomology Y (m + (M₀ + n - m))),
      (∀ p : PairIdx k, InDomain S p.1.2.val (m + (M₀ + n - m)) v) →
      cohomologyCast (by rfl : (m + (M₀ + n - m)) + 2 ^ (k + 1) = (m + (M₀ + n - m)) + ((2 ^ (k + 1) + 1) - 1))
          (α.act (2 ^ (k + 1)) c (m + (M₀ + n - m)) v) -
        cosetLinSum S α σ ι U d hrel (m + (M₀ + n - m)) v ∈ linIndet S α d (m + (M₀ + n - m)) := by
    have hmeq : m + (M₀ + n - m) = M₀ + n :=
      Nat.add_sub_of_le (le_trans (le_of_lt hn_gt) (Nat.le_add_left n M₀))
    rw [hmeq, ← hn_eq]
    exact fun {Y} _ v hv => hcSeq n v hv
  exact sysLin_descend hα hσ.props U d hrel c.1 c.2 (M₀ + n - m) m hm
    (fun {Y} _ v hv => htop v hv) u hu

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Basic

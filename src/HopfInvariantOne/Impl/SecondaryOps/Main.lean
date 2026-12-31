import HopfInvariantOne.Specs.PowerOfTwoDecomposability
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.ActionV2.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Final.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3.Basic

/-!
# Reduction of Milestone `M10` (`SecondaryOperationDecomposabilityStatement`)

Assembles Adams's Chapters 3–4 decomposability theorem (`Sq^{2^{k+1}} u = 0` for
`k ≥ 3` when intermediate cohomology vanishes) from the two flat child cards
`M10M_NAT` (naturality of the canonical suspension isomorphism) and `M10M_SYS`
(stable secondary operations with Theorem 3.7.1 linearity and Theorem 4.5.1
`ℂP^∞` evaluations under natural suspension), together with the completed mainline
results `M1`, `M6`, `M10J`, `M10L_ALG`, `M10L_SECOPS_ALG`, `M10L_SECOPS_REL`,
`M10L_SECOPS_CP`, and `M10L_SECOPS_FINAL`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Main

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.PowerOfTwoDecomposability
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecondaryOpsV3

private lemma pairDeg_sub_one_bounds {k : ℕ} (p : PairIdx k) :
    0 < pairDeg p - 1 ∧ pairDeg p - 1 < 2 ^ (k + 1) := by
  have hi_pos : 1 ≤ 2 ^ p.1.1.val := Nat.one_le_two_pow
  have hj_pos : 1 ≤ 2 ^ p.1.2.val := Nat.one_le_two_pow
  have hi_le : 2 ^ p.1.1.val ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp p.1.1.isLt)
  have hj_le : 2 ^ p.1.2.val ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp p.1.2.isLt)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [pow_succ, mul_two]
  unfold pairDeg
  omega

/-- Adams (1960), Chapters 3–4 (`M10`): `Sq^{2^{k+1}}` (`k ≥ 3`) annihilates every
cohomology class `u ∈ H^m(X; ℤ₂)` (`m ≥ 1`) whose intermediate cohomology groups
`H^{m+t}(X; ℤ₂)` (`0 < t < 2^{k+1}`) are trivial. -/
theorem secondaryOperationDecomposability : SecondaryOperationDecomposabilityStatement := by
  intro S hS
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  obtain ⟨α, hα⟩ := HopfInvariantOne.Impl.SecondaryOps.ActionV2.steenrodActionStatement S hS
  obtain ⟨σ, hσ⟩ := HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.naturalSuspensionStatement S hS
  obtain ⟨⟨CP, hCP⟩, _⟩ := HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS
  obtain ⟨sys, hSysLin, hCPVal⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3.secOpsCalcNaturalStatement P hP S hS α hα σ hσ
  have hMilnor : MilnorActionCP P S hS α hα :=
    (HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction.cpAction P hP S hS α hα).1
  have hAlgRed := HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.Alg.algebraicReductionStatement
  intro k hk
  obtain ⟨d, hstd, hnorm⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.algSyzygy S α P hP k hk
  have hrel : RelOf S α d :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel.relOf S hS α hα d
  obtain ⟨c, hc, hcong⟩ := hSysLin k hk d hrel
  obtain ⟨lam, hlam⟩ := hAlgRed.1 k hk c hc S α hα
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hdomCP : ∀ p : PairIdx k, InDomain S p.1.2.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) :=
      hAlgRed.2 S CP hCP k hk
    have hmCP : 1 ≤ 2 * 2 ^ k := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have hcongCP := hcong (2 * 2 ^ k) hmCP (cupPowEven CP.y (2 ^ k)) hdomCP
    have hdomAll : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
      intro r hr
      exact hdomCP (pair0k hk) r hr
    have hact0 : α.act (2 ^ (k + 1)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
      rw [hlam (2 * 2 ^ k) hmCP (cupPowEven CP.y (2 ^ k)) hdomAll, h0, zero_smul]
    rw [hact0, map_zero, zero_sub] at hcongCP
    have hmem : linSum S α (σ := σ) sys d hrel (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) ∈
        linIndet S α d (X := CP.space) (2 * 2 ^ k) := by
      simpa using Submodule.neg_mem _ hcongCP
    exact HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Final.nonVanishing
      P hP S hS α hα sys hMilnor hCPVal k hk d hstd hnorm hrel CP hCP hmem
  have hlam_one : lam = 1 := by
    fin_cases lam
    · exact False.elim (hlam_ne rfl)
    · rfl
  intro X _hX m hm u htriv
  have hdomAll : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0 := by
    intro r hr
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hlt : 2 ^ r < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_of_le hr)
    haveI : Subsingleton (SingCohomology X (m + 2 ^ r)) := htriv (2 ^ r) hpos hlt
    exact Subsingleton.elim _ _
  have hdom : ∀ p : PairIdx k, InDomain S p.1.2.val m u := by
    intro p r hr
    exact hdomAll r (le_trans hr (Nat.lt_succ_iff.mp p.1.2.isLt))
  have hmem := hcong m hm u hdom
  rw [hlam m hm u hdomAll, hlam_one, one_smul] at hmem
  have hsum_zero : linSum S α (σ := σ) sys d hrel m u = 0 := by
    unfold linSum
    apply Finset.sum_eq_zero
    intro p _
    have ⟨hpos, hlt⟩ := pairDeg_sub_one_bounds p
    haveI : Subsingleton (SingCohomology X (m + (pairDeg p - 1))) :=
      htriv (pairDeg p - 1) hpos hlt
    unfold linTerm
    have hval0 : (sys.op (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p)
        (d.hz p) (hrel p)).val m u = 0 := Subsingleton.elim _ _
    rw [hval0, map_zero, map_zero]
  have hind_bot : linIndet S α d (X := X) m = ⊥ := by
    unfold linIndet totalIndeterminacy
    rw [iSup_eq_bot]
    intro p
    have ⟨hpos, hlt⟩ := pairDeg_sub_one_bounds p
    haveI : Subsingleton (SingCohomology X (m + (pairDeg p - 1))) :=
      htriv (pairDeg p - 1) hpos hlt
    have hsub : indeterminacy S α (d.Z p) (pairDeg p) (d.hN p) (X := X) m = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x _
      exact Subsingleton.elim _ _
    rw [hsub, Submodule.map_bot]
  rw [hsum_zero, sub_zero, hind_bot, Submodule.mem_bot] at hmem
  exact (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))).injective
    (by rw [map_zero]; exact hmem)

end HopfInvariantOne.Impl.SecondaryOps.Main

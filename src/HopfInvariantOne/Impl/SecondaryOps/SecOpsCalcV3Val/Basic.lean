import HopfInvariantOne.Specs.SecOpsCalcV3Std
import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Basic

/-!
# Reduction of `M10M_SYS_VAL` (`SecOpsValuesStatement`)

Assembles a `SecondarySystem S α σ` satisfying both `SysLin S α sys` (Adams Theorem 3.7.1)
and `FamilyEvalStd S α σ sys` (Adams Theorem 4.5.1 on standard cycles in `ℂP^∞`) from three
independent flat child cards:

1. `M10M_SYS_VAL_UNIV` (`UniversalCosetSystemExists`): universal two-stage Postnikov
   coset-additive secondary operation system over a shared coordinate classifying family.
2. `M10M_SYS_VAL_SYSLIN` (`UniversalCosetSysLin`): Adams Theorem 3.7.1 linearity for any
   `UniversalCosetSystem`.
3. `M10M_SYS_VAL_K2VANISH` (`UniversalCosetVanishK2`): vanishing of universal `Φ_{0,2}` on
   `y^{2^{k'}}` in `ℂP^∞` for `k' ≥ 3`.

Combined with mainline `LinearLift`, `CPDomIndet`, `CosetCartan`, `CosetBaseK3`,
`CosetSquaring`, `CartanInduction`, `PowEval`, `SecOpsCalcV3FamCycle`, and `CPAction`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Val

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3Std
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := by
  rw [show h = rfl from Subsingleton.elim h (rfl : a = a)]
  rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ h₂ : a = b) (x : SingCohomology X a) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

private lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupPowEven_zero {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    cupPowEven y 0 = cohomologyOne X := by
  unfold cupPowEven
  exact cohomologyCast_self _ _

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  subst h; rfl

private lemma cupPowEven_succ_eq {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupPowEven y (a + 1) =
      cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)) := rfl

private lemma cupProduct_two_cupPowEven {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupProduct 2 (2 * a) y (cupPowEven y a) =
      cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a) (cupPowEven y (a + 1)) := by
  change cupProduct 2 (2 * a) y (cupPowEven y a) =
    cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a)
      (cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)))
  rw [cohomologyCast_trans, cohomologyCast_rfl]

private lemma cupPowEven_add {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) :
    ∀ a b : ℕ,
      cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
        cohomologyCast (by omega : 2 * (a + b) = 2 * a + 2 * b)
          (cupPowEven y (a + b)) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [cupPowEven_zero y, (cupProduct_one X (2 * b) (cupPowEven y b)).1,
        ← cupPowEven_cast y (Nat.zero_add b)]
      rw [cohomologyCast_trans]
  | succ a ih =>
      intro b
      have hpow : 2 + 2 * a = 2 * (a + 1) := by omega
      rw [cupPowEven_succ_eq y a]
      rw [cupProduct_cohomologyCast_left (h := hpow)]
      rw [cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b)]
      rw [cohomologyCast_trans]
      rw [ih b]
      rw [cupProduct_cohomologyCast_right]
      rw [cupProduct_two_cupPowEven y (a + b)]
      rw [cohomologyCast_trans, cohomologyCast_trans]
      rw [← cupPowEven_cast y (by omega : (a + b) + 1 = (a + 1) + b)]
      rw [cohomologyCast_trans]

private lemma cast_cupPowEven_congr {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b m : ℕ} (hab : a = b)
    (h₁ : 2 * a = m) (h₂ : 2 * b = m) :
    cohomologyCast h₁ (cupPowEven y a) = cohomologyCast h₂ (cupPowEven y b) := by
  subst hab
  exact cohomologyCast_congr h₁ h₂ (cupPowEven y a)

private lemma cp_inDomain_k2
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k' : ℕ} (hk' : 3 ≤ k') :
    InDomain S 2 (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) := by
  intro r hr
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · exact hCP.sq_odd (2 ^ k') 0
  · have hsq := hCP.sq_even (2 ^ k') 1
    have hch : Nat.choose (2 ^ k') 1 = 2 ^ k' := Nat.choose_one_right (2 ^ k')
    have h2 : 2 ∣ 2 ^ k' := dvd_pow_self 2 (by omega : k' ≠ 0)
    rcases h2 with ⟨q, hq⟩
    have hcast : ((Nat.choose (2 ^ k') 1 : ℕ) : ZMod 2) = 0 := by
      rw [hch, hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · have hsq := hCP.sq_even (2 ^ k') 2
    have h4 : 4 ∣ 2 ^ k' := by
      have hpow : 2 ^ k' = 4 * 2 ^ (k' - 2) := by
        calc 2 ^ k' = 2 ^ (2 + (k' - 2)) := by congr 1; omega
          _ = 2 ^ 2 * 2 ^ (k' - 2) := Nat.pow_add 2 2 (k' - 2)
          _ = 4 * 2 ^ (k' - 2) := by norm_num
      exact ⟨2 ^ (k' - 2), hpow⟩
    rcases h4 with ⟨q, hq⟩
    have hdvd : 2 ∣ Nat.choose (2 ^ k') 2 := by
      rw [Nat.choose_two_right, hq]
      refine ⟨q * (4 * q - 1), ?_⟩
      have hmul : 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) := by ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rcases hdvd with ⟨m, hm⟩
    have hcast : ((Nat.choose (2 ^ k') 2 : ℕ) : ZMod 2) = 0 := by
      rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq

private lemma exists_smul_cupPowEven
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (m : ℕ)
    (w : SingCohomology CP.space (2 * m)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y m = w :=
  (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y m) (hCP.pow_ne_zero m)).mp
    (hCP.even_finrank m) w

private lemma cp_indet_bot_k2
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k' : ℕ} (hk' : 3 ≤ k')
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5) :
    indeterminacy S α z 5 hN (X := CP.space) (2 * 2 ^ k') = ⊥ := by
  rw [indeterminacy, Submodule.span_eq_bot]
  rintro y ⟨r, hr, w, rfl⟩
  unfold coefActLow
  suffices hzero :
      α.act (5 - 2 ^ r) ⟨z r, (hN r).2⟩ (2 * 2 ^ k' + 2 ^ r - 1) w = 0 by
    rw [hzero, map_zero]
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
    have hdeg_m : 2 * 2 ^ k' + 2 ^ 0 - 1 = 2 * 2 ^ k' := by omega
    have hdeg_N : 5 - 2 ^ 0 = 4 := by norm_num
    have hw_cast : ∀ {n : ℕ} (hn : n = 2 * 2 ^ k') (u : SingCohomology CP.space n)
        (dN : ℕ) (hdN : dN = 4) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece dN),
        α.act dN ⟨a, ha⟩ n u = 0 := by
      intro n hn u dN hdN a ha
      subst hn
      subst hdN
      rcases exists_smul_cupPowEven hCP (2 ^ k') u with ⟨c, rfl⟩
      have hlt : 4 < 2 ^ (k' + 1) := by
        have h8 : 2 ^ 3 ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) hk'
        rw [Nat.pow_succ]
        omega
      have hann :=
        (HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction.cpAction
          P hP S hS α hα).2 k' (by omega) 4 (by omega) hlt CP hCP a ha
      rw [map_smul, hann, smul_zero]
    exact hw_cast hdeg_m w (5 - 2 ^ 0) hdeg_N (z 0) (hN 0).2
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have h2r_even : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    rcases h2r_even with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    have hodd : 2 * 2 ^ k' + 2 ^ r - 1 = 2 * (2 ^ k' + q - 1) + 1 := by omega
    have hsub : Subsingleton (SingCohomology CP.space (2 * 2 ^ k' + 2 ^ r - 1)) := by
      rw [hodd]
      exact hCP.odd_subsingleton (2 ^ k' + q - 1)
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, map_zero]

private theorem baseValueAll_of_universal
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {σ : SuspensionStructure S} (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    (sys : SecondarySystem S α σ)
    (hsys_eq1 : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).op.val
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) :
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      BaseValue S α σ k hk d (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk d₂
      by_cases hk3 : 3 ≤ k
      · obtain ⟨d₁⟩ :=
          HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists
            S hS α hα k hk3
        intro CP hCP
        rw [hsys_eq1 (k + 1) hk d₂ CP hCP]
        have hstep :=
          HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic.universalCosetSquaringStep
            S α σ hS hα hσ ι k hk3 d₁ d₂
            (U.toUniversalCosetOp k hk3 d₁)
            (U.toUniversalCosetOp (k + 1) hk d₂)
            CP hCP
        refine hstep.trans ?_
        have hbase :
            (U.toUniversalCosetOp k hk3 d₁).op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
              cohomologyCast (by
                have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
                rw [d₁.hNk]
                have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
                rw [h2]
                omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
          dsimp only [UniversalCosetSystem.toUniversalCosetOp]
          rw [← hsys_eq1 k hk3 d₁ CP hCP]
          exact ih hk3 d₁ CP hCP
        have hB : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (d₁.N - 1) := by
          have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
          rw [d₁.hNk]
          have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
          rw [h2]
          omega
        have hexp : (2 ^ k + 2 ^ (k - 1)) + (2 ^ k + 2 ^ (k - 1)) =
            2 ^ (k + 1) + 2 ^ (k + 1 - 1) := by
          have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
          have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
          have h4 : k + 1 - 1 = k := by omega
          rw [h4]
          omega
        rw [hbase]
        rw [cupProduct_cohomologyCast_left (h := hB)]
        rw [cohomologyCast_trans]
        rw [cupProduct_cohomologyCast_right (h := hB)]
        rw [cohomologyCast_trans]
        rw [cupPowEven_add CP.y (2 ^ k + 2 ^ (k - 1)) (2 ^ k + 2 ^ (k - 1))]
        rw [cohomologyCast_trans]
        exact cast_cupPowEven_congr CP.y hexp _ _
      · have hk2 : k = 2 := by omega
        subst hk2
        intro CP hCP
        rw [hsys_eq1 3 (le_refl 3) d₂ CP hCP]
        exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic.universalCosetBaseK3
          S α σ hS hα hσ ι d₂ (U.toUniversalCosetOp 3 (le_refl 3) d₂) CP hCP

/-- **Adams 1960, §§3.6–4.5 (`M10M_SYS_VAL`)**: existence of a system `sys` of stable
secondary cohomology operations satisfying both `SysLin` (Theorem 3.7.1) and
`FamilyEvalStd` (Theorem 4.5.1 on standard cycles in `ℂP^∞`). -/
theorem secOpsValuesStatement : SecOpsValuesStatement := by
  classical
  intro S hS α hα σ hσ
  obtain ⟨ι, ⟨U⟩⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.Basic.universalCosetSystemExists
      S α σ hS hα hσ
  have hLift :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic.cosetSecondaryOpLift
  let sys : SecondarySystem S α σ :=
    { op := fun z N hN J hcut hz hrel =>
        Classical.choose
          (hLift S α σ hS hα hσ z N hN J (U.genOp z N hN J hcut hz hrel).op) }
  have hsys_diff : ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
      (hcut : ∀ r : ℕ, J < r → z r = 0) (hz : IsMinimalCycle z) (hrel : RelHolds S α z N hN)
      {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
      InDomain S J m u →
      (sys.op z N hN J hcut hz hrel).val m u -
        (U.genOp z N hN J hcut hz hrel).op.val m u ∈ indeterminacy S α z N hN m :=
    fun z N hN J hcut hz hrel =>
      Classical.choose_spec
        (hLift S α σ hS hα hσ z N hN J (U.genOp z N hN J hcut hz hrel).op)
  have hSysLin : SysLin S α sys := by
    intro k hk d hrel
    obtain ⟨c, hc, hcong⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Basic.universalCosetSysLin
        S α σ hS hα hσ ι U k hk d hrel
    refine ⟨c, hc, ?_⟩
    intro X _ m hm u hdom
    have hbase := hcong m hm u hdom
    have hdiff_sum :
        linSum S α (σ := σ) sys d hrel m u - cosetLinSum S α σ ι U d hrel m u ∈
          linIndet S α d m := by
      unfold linSum cosetLinSum linIndet totalIndeterminacy
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ ?_
      intro p _
      unfold linTerm cosetLinTerm
      rw [← map_sub, ← map_sub]
      refine Submodule.mem_iSup_of_mem p ?_
      exact Submodule.mem_map_of_mem
        (hsys_diff (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)
          m u (hdom p))
    have heq :
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
          linSum S α (σ := σ) sys d hrel m u =
        (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
          cosetLinSum S α σ ι U d hrel m u) -
        (linSum S α (σ := σ) sys d hrel m u - cosetLinSum S α σ ι U d hrel m u) := by
      abel
    rw [heq]
    exact Submodule.sub_mem _ hbase hdiff_sum
  have hCPDom :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic.cpDomainAndIndetBot
  have hsys_eq : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (t : ℕ), 1 ≤ t →
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel).val
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) =
        (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).op.val
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) := by
    intro k hk d CP hCP t ht
    obtain ⟨hdom, hbot⟩ := hCPDom S α hS hα k hk d CP hCP t ht
    have hmem := hsys_diff d.z d.N d.hN d.J d.hcut d.hz d.hrel
      (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) hdom
    rw [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hsys_eq1 : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel).val
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).op.val
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) := by
    intro k hk d CP hCP
    have haux : ∀ (m : ℕ) (_hm : m = 2 ^ k),
        InDomain S d.J (2 * m) (cupPowEven CP.y m) →
        indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * m) = ⊥ →
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel).val
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).op.val
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) := by
      rintro m rfl hdom hbot
      have hmem := hsys_diff d.z d.N d.hN d.J d.hcut d.hz d.hrel
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) hdom
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    obtain ⟨hdom, hbot⟩ := hCPDom S α hS hα k hk d CP hCP 1 (le_refl 1)
    exact haux (2 ^ k * 1) (Nat.mul_one _) hdom hbot
  have hBaseAll := baseValueAll_of_universal hS hα hσ U sys hsys_eq1
  have hOpEval : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      OpEvalStd S α σ k hk d.z d.N d.hN d.J
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel) := by
    intro k hk d
    have hCartan : CartanPow S α σ k hk d
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel) := by
      intro CP hCP t ht
      rw [hsys_eq k hk d CP hCP (t + 1) (by omega),
          hsys_eq k hk d CP hCP t ht,
          hsys_eq1 k hk d CP hCP]
      exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic.universalCosetCartanPow
        S α σ hS hα hσ ι k hk d (U.toUniversalCosetOp k hk d) CP hCP t ht
    have hPow : PowFormula S α σ k hk d
        (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction.cartanInduction
        S α σ hS hα hσ k hk d (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel)
        (hBaseAll k hk d) hCartan
    exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval.powEval
      S α σ hS hα hσ k hk d (sys.op d.z d.N d.hN d.J d.hcut d.hz d.hrel) hPow
  refine ⟨sys, hSysLin, ?_, ?_⟩
  · intro k hk z N hN J hcut hz hrel hNk hJk hstd CP hCP
    let d : StdCycle S α k :=
      { z := z, N := N, hN := hN, J := J, hcut := hcut, hz := hz, hrel := hrel,
        hNk := hNk, hJk := hJk, hstd := hstd }
    exact (hOpEval k hk d).1 hNk hJk CP hCP
  · intro k k' hk0 hk' hkk' z N hN J hcut hz hrel hNk hJk hstd CP hCP
    by_cases hk3 : 3 ≤ k
    · let d : StdCycle S α k :=
        { z := z, N := N, hN := hN, J := J, hcut := hcut, hz := hz, hrel := hrel,
          hNk := hNk, hJk := hJk, hstd := hstd }
      exact (hOpEval k hk3 d).2 hNk hJk k' hk0 hk' hkk' CP hCP
    · have hk_cases : k = 0 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · have hodd : 2 * 2 ^ k' + (N - 1) = 2 * 2 ^ k' + 1 := by omega
        have hsub : Subsingleton (SingCohomology CP.space (2 * 2 ^ k' + (N - 1))) := by
          rw [hodd]
          exact hCP.odd_subsingleton (2 ^ k')
        exact Subsingleton.elim _ 0
      · have hN5 : N = 5 := by omega
        subst hN5
        subst hJk
        have hdom := cp_inDomain_k2 hCP hk'
        have hbot := cp_indet_bot_k2 hS hα hCP hk' z hN
        have hmem := hsys_diff z 5 hN 2 hcut hz hrel (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) hdom
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
        rw [hmem]
        exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Basic.universalCosetVanishK2
          S α σ hS hα hσ ι U z hN hcut hz hrel hstd k' hk' CP hCP

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Val

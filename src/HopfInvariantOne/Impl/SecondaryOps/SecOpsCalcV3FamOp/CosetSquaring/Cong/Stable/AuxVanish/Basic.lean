import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.CPAlg
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.FiberHelpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic

/-!
# Reduction proof for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH`

Proves `CosetSquaringStableAuxVanish` from the three flat child contracts:
1. `AuxCycleDecomp` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`),
2. `AuxStdCycleVanish` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_STDFIB`),
3. `AuxStableEMSpan` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_EMSPAN`),
together with the already-proved `CPAlg` vanishing lemmas and `CosetSquaringStableSerreLift`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.CPAlg
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.FiberHelpers

private lemma act_eq_zero_of_deg_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d1 d2 q : ℕ} (hd : d1 = d2)
    {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece d1) (y : SingCohomology X q)
    (h0 : α.act d2 ⟨x, hd ▸ hx⟩ q y = 0) :
    α.act d1 ⟨x, hx⟩ q y = 0 := by
  subst hd; exact h0

private lemma act_b_of_even_N {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k N : ℕ} (hNeven : Even N) (hN_lo : 2 ≤ N)
    (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - N))
    (ψ : SingCohomology CP.space (2 * 2 ^ k + (N - 1))) :
    α.act (2 ^ (k + 2) + 1 - N) ⟨b, hb⟩ (2 * 2 ^ k + (N - 1)) ψ = 0 := by
  rcases hNeven with ⟨t, rfl⟩
  have hodd : Odd (2 * 2 ^ k + (t + t - 1)) := ⟨2 ^ k + t - 1, by omega⟩
  rw [cp_odd_eq_zero hCP hodd ψ, map_zero]

private lemma act_b_of_pow_succ_add_one {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ}
    (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - (2 ^ (k + 1) + 1)))
    (ψ : SingCohomology CP.space (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1))) :
    α.act (2 ^ (k + 2) + 1 - (2 ^ (k + 1) + 1)) ⟨b, hb⟩
      (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1)) ψ = 0 := by
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hdeg : 2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1) = 2 * 2 ^ (k + 1) := by omega
  have hd : 2 ^ (k + 2) + 1 - (2 ^ (k + 1) + 1) = 2 ^ (k + 1) := by omega
  have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hψ' := cp_act_two_pow_eq_zero hα hCP (m := k + 1) (d := 2 ^ (k + 1))
    hpos (by omega) b (hd ▸ hb) (cohomologyCast hdeg ψ)
  have hact := act_cohomologyCast α (2 ^ (k + 1)) ⟨b, hd ▸ hb⟩ hdeg ψ
  rw [hψ'] at hact
  have h0 : α.act (2 ^ (k + 1)) ⟨b, hd ▸ hb⟩ (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1)) ψ = 0 :=
    (cohomologyCast _).injective (by rw [← hact, map_zero])
  exact act_eq_zero_of_deg_eq α hd hb ψ h0

private lemma act_b_of_simple {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k N M : ℕ} (hk : 3 ≤ k)
    (hN_odd : ∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N = 2 ^ r + 1 ∨ N = 2 ^ (k + 1) + 2 ^ r + 1))
    (hM : (Even M ∧ 2 ≤ M ∧ M ≤ N) ∨ (M = 2 ^ (k + 1) + 1 ∧ M ≤ N) ∨ (M = 2 ^ k + 1 ∧ M ≤ N))
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (N - M))
    (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - N))
    (η : SingCohomology CP.space (2 * 2 ^ k + (M - 1))) :
    α.act (2 ^ (k + 2) + 1 - N) ⟨b, hb⟩ (2 * 2 ^ k + (N - 1))
      (cohomologyCast (by
        have hM1 : 1 ≤ M := by
          have := Nat.two_pow_pos k; have := Nat.two_pow_pos (k + 1)
          rcases hM with ⟨_, hlo, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hMN : M ≤ N := by rcases hM with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        omega : (2 * 2 ^ k + (M - 1)) + (N - M) = 2 * 2 ^ k + (N - 1))
        (α.act (N - M) ⟨a, ha⟩ (2 * 2 ^ k + (M - 1)) η)) = 0 := by
  rcases hM with ⟨hMeven, hMlo, hMN⟩ | ⟨rfl, hMN⟩ | ⟨rfl, hMN⟩
  · rcases hMeven with ⟨t, rfl⟩
    have hodd : Odd (2 * 2 ^ k + (t + t - 1)) := ⟨2 ^ k + t - 1, by omega⟩
    rw [cp_odd_eq_zero hCP hodd η, map_zero, map_zero, map_zero]
  · have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hN_le : N ≤ 2 ^ (k + 2) := by
      have h2k : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      rcases hN_odd with ⟨r, hr2, hrk, rfl | rfl⟩
      · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk; omega
      · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk; omega
    have hmem : b * a ∈ steenrodDegreePiece ((2 ^ (k + 2) + 1 - N) + (N - (2 ^ (k + 1) + 1))) :=
      steenrodDegreePiece_mul_mem hb ha
    rw [act_cohomologyCast, ← hα.act_mul (2 ^ (k + 2) + 1 - N) (N - (2 ^ (k + 1) + 1))
      ⟨b, hb⟩ ⟨a, ha⟩ (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1)) η hmem]
    have hd : (2 ^ (k + 2) + 1 - N) + (N - (2 ^ (k + 1) + 1)) = 2 ^ (k + 1) := by omega
    have hdeg : 2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1) = 2 * 2 ^ (k + 1) := by omega
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hη' := cp_act_two_pow_eq_zero hα hCP (m := k + 1) (d := 2 ^ (k + 1))
      hpos (by omega) (b * a) (hd ▸ hmem) (cohomologyCast hdeg η)
    have hact := act_cohomologyCast α (2 ^ (k + 1)) ⟨b * a, hd ▸ hmem⟩ hdeg η
    rw [hη'] at hact
    have h0 : α.act (2 ^ (k + 1)) ⟨b * a, hd ▸ hmem⟩
        (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1)) η = 0 :=
      (cohomologyCast _).injective (by rw [← hact, map_zero])
    suffices h1 : α.act ((2 ^ (k + 2) + 1 - N) + (N - (2 ^ (k + 1) + 1))) ⟨b * a, hmem⟩
        (2 * 2 ^ k + (2 ^ (k + 1) + 1 - 1)) η = 0 by
      rw [h1, map_zero, map_zero]
    exact act_eq_zero_of_deg_eq α hd hmem η h0
  · have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hk1 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
    rcases hN_odd with ⟨r, hr2, hrk, rfl | rfl⟩
    · have hrlt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
      omega
    · have hrlt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
      have hrpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hdeg : 2 * 2 ^ k + (2 ^ k + 1 - 1) = 2 * (3 * 2 ^ (k - 1)) := by omega
      have hd0 : 0 < 2 ^ (k + 1) + 2 ^ r + 1 - (2 ^ k + 1) := by omega
      have hdlt : 2 ^ (k + 1) + 2 ^ r + 1 - (2 ^ k + 1) < 2 ^ (k + 1) := by omega
      have hdne : 2 ^ (k + 1) + 2 ^ r + 1 - (2 ^ k + 1) ≠ 2 ^ k := by omega
      have hη' := cp_act_3pow_ne_eq_zero hα hCP hk hd0 hdlt hdne a ha (cohomologyCast hdeg η)
      have hact := act_cohomologyCast α (2 ^ (k + 1) + 2 ^ r + 1 - (2 ^ k + 1)) ⟨a, ha⟩ hdeg η
      rw [hη'] at hact
      have h0 : α.act (2 ^ (k + 1) + 2 ^ r + 1 - (2 ^ k + 1)) ⟨a, ha⟩
          (2 * 2 ^ k + (2 ^ k + 1 - 1)) η = 0 :=
        (cohomologyCast _).injective (by rw [← hact, map_zero])
      rw [h0, map_zero, map_zero]

set_option maxHeartbeats 800000 in
/-- Main target theorem (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH`). -/
theorem cosetSquaringStableAuxVanish : CosetSquaringStableAuxVanish := by
  intro S α σ hS hα hσ ι k hk CP hCP k'' g hg_base N hN w hw_deg hw_cyc b hb ψ_univ hψ_fib ψ hψ_g
  rcases hN with ⟨hNeven, hNlo, _hNhi⟩ | rfl | hN_odd
  · exact act_b_of_even_N hCP hNeven hNlo b hb ψ
  · exact act_b_of_pow_succ_add_one hα hCP b hb ψ
  · have hN_bounds : 2 ≤ N ∧ N ≤ 2 ^ (k + 2) :=
      algN_bounds k hk N (Or.inr (Or.inr hN_odd))
    have hN1 : 1 ≤ N := by omega
    obtain ⟨dec⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Basic.auxCycleDecomp
        k hk N hN_odd w hw_deg hw_cyc
    let m := 3 * 2 ^ (k + 1)
    let E := HomotopyFiber k''.kMap (k''.kMap (emBasepoint m))
    let p := homotopyFiberProj k''.kMap (k''.kMap (emBasepoint m))
    let incl := homotopyFiberIncl k''.kMap (emBasepoint m)
    have hm1 : 1 ≤ m := by have := Nat.two_pow_pos (k + 1); dsimp only [m]; omega
    -- 1. Lift each simple cycle `u_simple j` via `cosetSquaringStableSerreLift` and desuspend.
    have hSimpleLift : ∀ j : Fin dec.numSimple,
        ∃ (η_u : SingCohomology E (m + (dec.M_simple j - 1)))
          (η : SingCohomology CP.space (2 * 2 ^ k + (dec.M_simple j - 1))),
          cohomologyMap incl (m + (dec.M_simple j - 1)) η_u =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k m (dec.M_simple j)
                (by rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
                (dec.u_simple j) (dec.hu_deg j) i
                (multiLoopClass S σ ι k m hm1 (k''.kMap (emBasepoint m)) i) ∧
          cohomologyMap g (m + (dec.M_simple j - 1)) η_u =
            cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
              (m + (dec.M_simple j - 1))
              (cohomologyCast (desusp_eq_deg k (dec.M_simple j - 1))
                (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (dec.M_simple j - 1))
                  (by have := Nat.two_pow_pos k; omega) η)) := by
      intro j
      have hMlo : 2 ≤ dec.M_simple j := by
        rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hlo
        · have := Nat.two_pow_pos (k + 1); omega
        · have := Nat.two_pow_pos k; omega
      have hMhi : dec.M_simple j ≤ 2 ^ (k + 2) := by
        rcases dec.hM_simple j with ⟨_, _, hle⟩ | ⟨_, hle⟩ | ⟨_, hle⟩ <;> omega
      obtain ⟨η_u, hη_fib⟩ :=
        cosetSquaringStableSerreLift S α σ hS hα hσ ι k hk k''
          (dec.M_simple j) hMlo hMhi (dec.u_simple j) (dec.hu_deg j) (dec.hu_cyc j)
      obtain ⟨η, hη_g⟩ := desusp_of_pullback σ g (dec.M_simple j - 1) η_u
      exact ⟨η_u, η, hη_fib, hη_g⟩
    choose ηS_u ηS hηS_fib hηS_g using hSimpleLift
    -- 2. Lift each standard cycle `auxStdVec` via `cosetSquaringStableSerreLift` and desuspend.
    have hStdLift : ∀ t : Fin dec.numStd,
        ∃ (ζ_u : SingCohomology E (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)))
          (ζ : SingCohomology CP.space (2 * 2 ^ k + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1))),
          cohomologyMap incl (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) ζ_u =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k m (auxStdDeg k (dec.r_std t) (dec.isUpper t))
                (by have := auxStdDeg_bounds k (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t); omega)
                (auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t))
                (auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.hz_deg t) (dec.isUpper t)) i
                (multiLoopClass S σ ι k m hm1 (k''.kMap (emBasepoint m)) i) ∧
          cohomologyMap g (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) ζ_u =
            cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
              (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1))
              (cohomologyCast (desusp_eq_deg k (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1))
                (iterSuspEquiv S σ (2 ^ (k + 2))
                  (2 * 2 ^ k + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1))
                  (by have := Nat.two_pow_pos k; omega) ζ)) := by
      intro t
      have hbnd := auxStdDeg_bounds k (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t)
      obtain ⟨ζ_u, hζ_fib⟩ :=
        cosetSquaringStableSerreLift S α σ hS hα hσ ι k hk k''
          (auxStdDeg k (dec.r_std t) (dec.isUpper t)) hbnd.1 hbnd.2
          (auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t))
          (auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.hz_deg t) (dec.isUpper t))
          (auxStdVec_cyc k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.hz_cyc t) (dec.isUpper t))
      obtain ⟨ζ, hζ_g⟩ :=
        desusp_of_pullback σ g (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1) ζ_u
      exact ⟨ζ_u, ζ, hζ_fib, hζ_g⟩
    choose ζS_u ζS hζS_fib hζS_g using hStdLift
    -- 3. Each `ζS t = 0` by Child 2 (`auxStdCycleVanish`).
    have hζS_zero : ∀ t : Fin dec.numStd, ζS t = 0 := fun t =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Basic.auxStdCycleVanish
        S α σ hS hα hσ ι k hk CP hCP k'' g hg_base
        dec.M (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t)
        (dec.z_std t) (dec.hz_deg t) (dec.hz_supp t) (dec.hz_cyc t)
        (ζS_u t) (hζS_fib t) (ζS t) (hζS_g t)
    -- 4. Form the difference `D = ψ_univ - ∑_j a_j · ηS_u j - ∑_t c_t · ζS_u t` on `E''`.
    let termS_u : Fin dec.numSimple → SingCohomology E (m + (N - 1)) := fun j =>
      cohomologyCast
        (by
          have hM1 : 1 ≤ dec.M_simple j := by
            rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hMN : dec.M_simple j ≤ N := by
            rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          omega : (m + (dec.M_simple j - 1)) + (N - dec.M_simple j) = m + (N - 1))
        (α.act (N - dec.M_simple j) ⟨dec.a_simple j, dec.ha_simple j⟩
          (m + (dec.M_simple j - 1)) (ηS_u j))
    let termT_u : Fin dec.numStd → SingCohomology E (m + (N - 1)) := fun t =>
      cohomologyCast
        (by
          have hbnd := auxStdDeg_bounds k (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t)
          have hMN := dec.hM_std t
          omega : (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) +
            (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) = m + (N - 1))
        (α.act (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) ⟨dec.c_std t, dec.hc_std t⟩
          (m + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) (ζS_u t))
    let D : SingCohomology E (m + (N - 1)) :=
      ψ_univ - ((∑ j : Fin dec.numSimple, termS_u j) + (∑ t : Fin dec.numStd, termT_u t))
    -- 5. Verify `incl^* D = 0` on the fiber `F''`.
    have hD_fib : cohomologyMap incl (m + (N - 1)) D = 0 := by
      dsimp only [D]
      rw [map_sub, map_add, map_sum, map_sum, sub_eq_zero]
      rw [hψ_fib]
      have hS_fib : ∀ j : Fin dec.numSimple,
          cohomologyMap incl (m + (N - 1)) (termS_u j) =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k m N hN1 (fun i => dec.a_simple j * dec.u_simple j i)
                (fun i => by
                  dsimp only
                  have hMN : dec.M_simple j ≤ N := by
                    rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
                  refine ⟨fun hlt => by rw [(dec.hu_deg j i).1 (by omega), mul_zero], ?_⟩
                  by_cases hle : degC0'' k i ≤ dec.M_simple j
                  · have hmul := steenrodDegreePiece_mul_mem (dec.ha_simple j) (dec.hu_deg j i).2
                    have heq : (N - dec.M_simple j) + (dec.M_simple j - degC0'' k i) =
                        N - degC0'' k i := by omega
                    rw [heq] at hmul; exact hmul
                  · rw [(dec.hu_deg j i).1 (by omega), mul_zero]; exact Submodule.zero_mem _)
                i (multiLoopClass S σ ι k m hm1 (k''.kMap (emBasepoint m)) i) := by
        intro j
        have hM1 : 1 ≤ dec.M_simple j := by
          rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hMN : dec.M_simple j ≤ N := by
          rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        dsimp only [termS_u]
        rw [cohomologyMap_cast, ← hα.act_natural, hηS_fib j, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact multiCoefAct_mul_left hα k m (dec.M_simple j) N hM1 hMN
          (dec.a_simple j) (dec.ha_simple j) (dec.u_simple j) (dec.hu_deg j) i _
      have hT_fib : ∀ t : Fin dec.numStd,
          cohomologyMap incl (m + (N - 1)) (termT_u t) =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k m N hN1
                (fun i => dec.c_std t *
                  auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i)
                (fun i => by
                  dsimp only
                  have hMN := dec.hM_std t
                  have hdeg := auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t)
                    (dec.z_std t) (dec.hz_deg t) (dec.isUpper t) i
                  refine ⟨fun hlt => by rw [hdeg.1 (by omega), mul_zero], ?_⟩
                  by_cases hle : degC0'' k i ≤ auxStdDeg k (dec.r_std t) (dec.isUpper t)
                  · have hmul := steenrodDegreePiece_mul_mem (dec.hc_std t) hdeg.2
                    have heq : (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) +
                        (auxStdDeg k (dec.r_std t) (dec.isUpper t) - degC0'' k i) =
                        N - degC0'' k i := by omega
                    rw [heq] at hmul; exact hmul
                  · rw [hdeg.1 (by omega), mul_zero]; exact Submodule.zero_mem _)
                i (multiLoopClass S σ ι k m hm1 (k''.kMap (emBasepoint m)) i) := by
        intro t
        have hbnd := auxStdDeg_bounds k (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t)
        have hMN := dec.hM_std t
        dsimp only [termT_u]
        rw [cohomologyMap_cast, ← hα.act_natural, hζS_fib t, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact multiCoefAct_mul_left hα k m (auxStdDeg k (dec.r_std t) (dec.isUpper t)) N
          (by omega) hMN (dec.c_std t) (dec.hc_std t)
          (auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t))
          (auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.hz_deg t) (dec.isUpper t))
          i _
      simp_rw [hS_fib, hT_fib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dec.numSimple))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin dec.numStd))), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hU_deg : ∀ i : Fin (2 * (k + 1)),
          (N < degC0'' k i → (∑ j : Fin dec.numSimple, dec.a_simple j * dec.u_simple j i) = 0) ∧
          (∑ j : Fin dec.numSimple, dec.a_simple j * dec.u_simple j i) ∈
            steenrodDegreePiece (N - degC0'' k i) := by
        intro i
        refine ⟨fun hlt => Finset.sum_eq_zero fun j _ => ?_, Submodule.sum_mem _ fun j _ => ?_⟩
        · have hMN : dec.M_simple j ≤ N := by
            rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          rw [(dec.hu_deg j i).1 (by omega), mul_zero]
        · have hMN : dec.M_simple j ≤ N := by
            rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          by_cases hle : degC0'' k i ≤ dec.M_simple j
          · have hmul := steenrodDegreePiece_mul_mem (dec.ha_simple j) (dec.hu_deg j i).2
            have heq : (N - dec.M_simple j) + (dec.M_simple j - degC0'' k i) =
                N - degC0'' k i := by omega
            rw [heq] at hmul; exact hmul
          · rw [(dec.hu_deg j i).1 (by omega), mul_zero]; exact Submodule.zero_mem _
      have hV_deg : ∀ i : Fin (2 * (k + 1)),
          (N < degC0'' k i →
            (∑ t : Fin dec.numStd,
              dec.c_std t *
                auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i) = 0) ∧
          (∑ t : Fin dec.numStd,
            dec.c_std t *
              auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i) ∈
            steenrodDegreePiece (N - degC0'' k i) := by
        intro i
        refine ⟨fun hlt => Finset.sum_eq_zero fun t _ => ?_, Submodule.sum_mem _ fun t _ => ?_⟩
        · have hMN := dec.hM_std t
          have hdeg := auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t)
            (dec.z_std t) (dec.hz_deg t) (dec.isUpper t) i
          rw [hdeg.1 (by omega), mul_zero]
        · have hMN := dec.hM_std t
          have hdeg := auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t)
            (dec.z_std t) (dec.hz_deg t) (dec.isUpper t) i
          by_cases hle : degC0'' k i ≤ auxStdDeg k (dec.r_std t) (dec.isUpper t)
          · have hmul := steenrodDegreePiece_mul_mem (dec.hc_std t) hdeg.2
            have heq : (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) +
                (auxStdDeg k (dec.r_std t) (dec.isUpper t) - degC0'' k i) =
                N - degC0'' k i := by omega
            rw [heq] at hmul; exact hmul
          · rw [hdeg.1 (by omega), mul_zero]; exact Submodule.zero_mem _
      rw [multiCoefAct_add hα k m N hN1 _ _ w hU_deg hV_deg hw_deg dec.hdecomp i]
      congr 1
      · have hU_term_deg : ∀ j ∈ (Finset.univ : Finset (Fin dec.numSimple)), ∀ i' : Fin (2 * (k + 1)),
            (N < degC0'' k i' → dec.a_simple j * dec.u_simple j i' = 0) ∧
            dec.a_simple j * dec.u_simple j i' ∈ steenrodDegreePiece (N - degC0'' k i') := by
          intro j _ i'
          have hMN : dec.M_simple j ≤ N := by
            rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          refine ⟨fun hlt => by rw [(dec.hu_deg j i').1 (by omega), mul_zero], ?_⟩
          by_cases hle : degC0'' k i' ≤ dec.M_simple j
          · have hmul := steenrodDegreePiece_mul_mem (dec.ha_simple j) (dec.hu_deg j i').2
            have heq : (N - dec.M_simple j) + (dec.M_simple j - degC0'' k i') =
                N - degC0'' k i' := by omega
            rw [heq] at hmul; exact hmul
          · rw [(dec.hu_deg j i').1 (by omega), mul_zero]; exact Submodule.zero_mem _
        rw [multiCoefAct_ext_sum hα Finset.univ k m N hN1
          (fun j i => dec.a_simple j * dec.u_simple j i) hU_term_deg _ hU_deg (fun _ => rfl) i]
        refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_univ x.1)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => rfl)
      · have hV_term_deg : ∀ t ∈ (Finset.univ : Finset (Fin dec.numStd)), ∀ i' : Fin (2 * (k + 1)),
            (N < degC0'' k i' →
              dec.c_std t * auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i' = 0) ∧
            dec.c_std t * auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i' ∈
              steenrodDegreePiece (N - degC0'' k i') := by
          intro t _ i'
          have hMN := dec.hM_std t
          have hdeg := auxStdVec_deg k dec.M (dec.r_std t) (dec.hr_hi t)
            (dec.z_std t) (dec.hz_deg t) (dec.isUpper t) i'
          refine ⟨fun hlt => by rw [hdeg.1 (by omega), mul_zero], ?_⟩
          by_cases hle : degC0'' k i' ≤ auxStdDeg k (dec.r_std t) (dec.isUpper t)
          · have hmul := steenrodDegreePiece_mul_mem (dec.hc_std t) hdeg.2
            have heq : (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) +
                (auxStdDeg k (dec.r_std t) (dec.isUpper t) - degC0'' k i') =
                N - degC0'' k i' := by omega
            rw [heq] at hmul; exact hmul
          · rw [hdeg.1 (by omega), mul_zero]; exact Submodule.zero_mem _
        rw [multiCoefAct_ext_sum hα Finset.univ k m N hN1
          (fun t i => dec.c_std t *
            auxStdVec k dec.M (dec.r_std t) (dec.hr_hi t) (dec.z_std t) (dec.isUpper t) i)
          hV_term_deg _ hV_deg (fun _ => rfl) i]
        refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_univ x.1)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => rfl)
    -- 6. By `ker_eq_range_proj` and Child 3 (`auxStableEMSpan`), `D = p''^* (a · ι_m)`.
    have hq_lo : 1 ≤ N - 1 := by omega
    have hq_hi : N - 1 ≤ 2 ^ (k + 2) - 1 := by omega
    obtain ⟨z_em, hD_proj⟩ := ker_eq_range_proj hk k'' (N - 1) hq_lo hq_hi D hD_fib
    obtain ⟨a_em, ha_em, hz_em⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic.auxStableEMSpan
        S α σ hS hα hσ ι k hk (N - 1) hq_lo hq_hi z_em
    -- 7. Pull back along `g` and desuspend to get `ψ = ∑_j a_j · ηS j + a_em · y^{2^k}` on `ℂP^∞`.
    let termS_cp : Fin dec.numSimple → SingCohomology CP.space (2 * 2 ^ k + (N - 1)) := fun j =>
      cohomologyCast
        (by
          have hM1 : 1 ≤ dec.M_simple j := by
            rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hMN : dec.M_simple j ≤ N := by
            rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          omega : (2 * 2 ^ k + (dec.M_simple j - 1)) + (N - dec.M_simple j) =
            2 * 2 ^ k + (N - 1))
        (α.act (N - dec.M_simple j) ⟨dec.a_simple j, dec.ha_simple j⟩
          (2 * 2 ^ k + (dec.M_simple j - 1)) (ηS j))
    have hT_g_zero : ∀ t : Fin dec.numStd, cohomologyMap g (m + (N - 1)) (termT_u t) = 0 := by
      intro t
      have hbnd := auxStdDeg_bounds k (dec.r_std t) (dec.hr_lo t) (dec.hr_hi t) (dec.isUpper t)
      have hMN := dec.hM_std t
      have hpull := pullback_act_desusp hα hσ g
        (q₁ := auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)
        (q₂ := N - 1)
        (d := N - auxStdDeg k (dec.r_std t) (dec.isUpper t))
        (by omega)
        ⟨dec.c_std t, dec.hc_std t⟩ (ζS_u t) (ζS t) (hζS_g t)
      have hzero : cohomologyMap g (3 * 2 ^ (k + 1) + (N - 1))
          (cohomologyCast
            (by omega : (3 * 2 ^ (k + 1) + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) +
              (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) = 3 * 2 ^ (k + 1) + (N - 1))
            (α.act (N - auxStdDeg k (dec.r_std t) (dec.isUpper t)) ⟨dec.c_std t, dec.hc_std t⟩
              (3 * 2 ^ (k + 1) + (auxStdDeg k (dec.r_std t) (dec.isUpper t) - 1)) (ζS_u t))) = 0 := by
        rw [hpull, hζS_zero t, map_zero, map_zero, map_zero, map_zero, map_zero]
      exact hzero
    have hψ_eq : ψ = (∑ j : Fin dec.numSimple, termS_cp j) +
        α.act (N - 1) ⟨a_em, ha_em⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) := by
      apply desusp_unique_of_eq σ (k := k) (q := N - 1)
      rw [← hψ_g]
      have hψ_u_eq : ψ_univ = D + ((∑ j : Fin dec.numSimple, termS_u j) +
          (∑ t : Fin dec.numStd, termT_u t)) := by
        dsimp only [D]; abel
      rw [hψ_u_eq, map_add, map_add, map_sum, map_sum]
      have hT_sum : (∑ t : Fin dec.numStd, cohomologyMap g (m + (N - 1)) (termT_u t)) = 0 :=
        Finset.sum_eq_zero fun t _ => hT_g_zero t
      rw [hT_sum, add_zero]
      have hS_sum : ∀ j : Fin dec.numSimple,
          cohomologyMap g (m + (N - 1)) (termS_u j) =
            cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (m + (N - 1))
              (cohomologyCast (desusp_eq_deg k (N - 1))
                (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (N - 1))
                  (by have := Nat.two_pow_pos k; omega) (termS_cp j))) := by
        intro j
        have hM1 : 1 ≤ dec.M_simple j := by
          rcases dec.hM_simple j with ⟨_, hlo, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hMN : dec.M_simple j ≤ N := by
          rcases dec.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        exact pullback_act_desusp hα hσ g
          (q₁ := dec.M_simple j - 1)
          (q₂ := N - 1)
          (d := N - dec.M_simple j)
          (by omega)
          ⟨dec.a_simple j, dec.ha_simple j⟩ (ηS_u j) (ηS j) (hηS_g j)
      rw [Finset.sum_congr rfl fun j _ => hS_sum j]
      rw [hD_proj, hz_em, pullback_proj_act_desusp hα hσ g hg_base (N - 1) ⟨a_em, ha_em⟩]
      rw [map_add, map_add, map_add, map_sum, map_sum, map_sum]
      exact add_comm _ _
    -- 8. Show `a_em · y^{2^k} = 0` and every `b · termS_cp j = 0`.
    have ha_em_zero : α.act (N - 1) ⟨a_em, ha_em⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
      rcases hN_odd with ⟨r, hr2, hrk, rfl | rfl⟩
      · have hpos : 0 < 2 ^ r + 1 - 1 := by have := Nat.two_pow_pos r; omega
        have hlt : 2 ^ r + 1 - 1 < 2 * 2 ^ k := by
          have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk; omega
        exact cp_act_two_pow_eq_zero hα hCP hpos hlt a_em ha_em (cupPowEven CP.y (2 ^ k))
      · have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
        have hrpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have hrlt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
        exact cp_act_two_pow_ne_eq_zero hα hCP (by omega) (by omega) (by omega) a_em ha_em
    rw [hψ_eq, ha_em_zero, add_zero, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact act_b_of_simple hα hCP hk hN_odd (dec.hM_simple j)
      (dec.a_simple j) (dec.ha_simple j) b hb (ηS j)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Basic

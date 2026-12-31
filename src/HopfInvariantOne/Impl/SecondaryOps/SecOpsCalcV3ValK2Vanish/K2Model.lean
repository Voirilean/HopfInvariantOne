import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
import Mathlib.Data.Nat.Choose.Lucas

/-!
# `k = 2` Universal Two-Stage Model, `ℂP^∞` Domain/Indeterminacy, and Lifting

Packages a `k = 2` minimal cycle `(z, 5, hN, 2, hcut, hz, hrel, hstd)` into `StdCycle S α 2`
and `TwoStageUniversalData`, proves `InDomain` and `indeterminacy = ⊥` on `ℂP^∞` at degrees
`2 * (4 * t)`, and constructs two-stage lifts into `HomotopyFiber td.kMap`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux

noncomputable section

/-- Package the `k = 2` cycle hypotheses into `StdCycle S α 2`. -/
def stdCycleK2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
    (hcut : ∀ r : ℕ, 2 < r → z r = 0) (hz : IsMinimalCycle z)
    (hrel : RelHolds S α z 5 hN) (hstd : z 2 = Specs.SteenrodAlgebra.sq 1) :
    StdCycle S α 2 where
  z := z
  N := 5
  hN := hN
  J := 2
  hcut := hcut
  hz := hz
  hrel := hrel
  hNk := by norm_num
  hJk := rfl
  hstd := hstd

/-- Extract `TwoStageUniversalData` at degree `m ≥ 1` for `stdCycleK2` from a
`UniversalCosetSystem`. -/
def tdK2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (U : UniversalCosetSystem S α σ ι)
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
    (hcut : ∀ r : ℕ, 2 < r → z r = 0) (hz : IsMinimalCycle z)
    (hrel : RelHolds S α z 5 hN) (hstd : z 2 = Specs.SteenrodAlgebra.sq 1)
    (m : ℕ) (hm : 1 ≤ m) :
    TwoStageUniversalData S α σ ι (stdCycleK2 z hN hcut hz hrel hstd) m hm where
  kMap := prodSqMap U.sqMap m hm 2
  hkMap := fun r => by
    dsimp only [stdCycleK2]
    have hcomp : (emProdProj m 2 r).comp (prodSqMap U.sqMap m hm 2) = U.sqMap m hm r.1 :=
      ContinuousMap.ext fun _ => rfl
    rw [hcomp]
    exact U.hsqMap m hm r.1
  φ := ((U.genOp z 5 hN 2 hcut hz hrel).univ m hm).φ
  hφ_fiber := by
    have hf := ((U.genOp z 5 hN 2 hcut hz hrel).univ m hm).hφ_fiber
    refine hf.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have hle : 2 ^ r.1 ≤ 5 := by
      have hr : r.1 ≤ 2 := Nat.lt_succ_iff.mp r.2
      have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr
      omega
    exact dif_pos hle

/-- Two-stage lifting lemma for `StdCycle S α 2` (without `3 ≤ k`). -/
lemma twoStageLiftK2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {d : StdCycle S α 2} {m : ℕ} (hm : 1 ≤ m)
    (td : TwoStageUniversalData S α σ ι d m hm)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X m)
    (hx : InDomain S d.J m x) :
    ∃ g : C(GeomReal (singSimpSet X), HomotopyFiber td.kMap (td.kMap (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp g) m (ι.ι m) =
        cohomologyMap (geomRealCounit X) m x := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 m hm x
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf_cohom : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m x := by
    apply (geomRealCohomIso (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural φ m (ι.ι m), ι.hι m, hφ, geomRealUnitCohom_counit X m x]
  have hf_sq : ∀ r : Fin (d.J + 1),
      S.sq (2 ^ r.1) m (cohomologyMap f m (ι.ι m)) = 0 := by
    intro r
    rw [hf_cohom, hS.natural, hx r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
  obtain ⟨g, hg⟩ := lift_map_to_twoStage hS td f hf_sq
  exact ⟨g, by rw [hg, hf_cohom]⟩

/-- By Lucas's theorem mod 2, `C(2^k * t, b)` is even whenever `0 < b < 2^k`. -/
private lemma two_dvd_choose_two_pow_mul :
    ∀ (k t b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k * t) b
  | 0, _, _, hb0, hblt => by omega
  | k + 1, t, b, hb0, hblt => by
    have hL :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 2 ^ (k + 1) * t) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    have hmod : (2 ^ (k + 1) * t) % 2 = 0 := by
      rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1) * t) / 2 = 2 ^ k * t := by
      rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have hbdiv0 : 0 < b / 2 := by omega
      have hbdivlt : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hblt; omega
      have ih := two_dvd_choose_two_pow_mul k t (b / 2) hbdiv0 hbdivlt
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

private lemma sq_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t a : ℕ) (ha0 : 0 < a) (halt : a < 2 * 2 ^ k) :
    S.sq a (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    rcases two_dvd_choose_two_pow_mul k t b (by omega) (by omega) with ⟨q, hq⟩
    have hcast : ((Nat.choose (2 ^ k * t) b : ℕ) : ZMod 2) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsq := hCP.sq_even (2 ^ k * t) b
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k * t) b

private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) : α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  simp only [add_zero] at h
  exact add_left_eq_self.mp h.symm

private lemma act_eq_zero_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (h : α.act d₁ ⟨a, ha₁⟩ n x = 0) :
    α.act d₂ ⟨a, ha₂⟩ n x = 0 := by
  subst hd; exact h

private lemma act_sqMonomial_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil => intro hpos _; simp at hpos
  | append_singleton L a ih =>
    intro hpos hlt
    have hsum : (L ++ [a]).sum = L.sum + a := by simp
    have hmon : sqMonomial (L ++ [a]) = sqMonomial L * Specs.SteenrodAlgebra.sq a := by
      simp [sqMonomial]
    by_cases ha : a = 0
    · subst ha
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have hih := ih (by omega) (by omega)
      have h1 := act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L)
        (hsum0 ▸ sqMonomial_mem_degreePiece L) _ _ hih
      simpa [hmon0] using h1
    · have hmul := hα.act_mul L.sum a
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
        (by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [a]))
      rw [hα.act_sq a, sq_cupPowEven_eq_zero hCP k t a (by omega) (by omega), map_zero] at hmul
      have hzero : α.act (L.sum + a)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq a,
            by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [a])⟩
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' := act_eq_zero_of_eq hsum.symm (sqMonomial L * Specs.SteenrodAlgebra.sq a)
        _ (by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [a])) _ _ hzero
      simpa [hmon] using hzero'

private lemma act_degreePiece_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t : ℕ) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (2 ^ k)) :
    α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, hIsum, rfl⟩
    have hpos : 0 < I.sum := by rw [hIsum]; exact Nat.two_pow_pos k
    have hlt : I.sum < 2 * 2 ^ k := by rw [hIsum]; have := Nat.two_pow_pos k; omega
    exact act_eq_zero_of_eq hIsum (sqMonomial I) (sqMonomial_mem_degreePiece I) _ _ _
      (act_sqMonomial_cupPowEven_eq_zero hα hCP k t I hpos hlt)
  · exact act_zero_elem hα (2 ^ k) _ _
  · intro x y hx hy ihx ihy
    simpa [ihx, ihy] using hα.act_add (2 ^ k) ⟨x, hx⟩ ⟨y, hy⟩
      (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
  · intro c x hx ihx
    fin_cases c
    · change α.act (2 ^ k) ⟨(0 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using act_zero_elem hα (2 ^ k) (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
    · change α.act (2 ^ k) ⟨(1 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using ihx

/-- Domain membership and vanishing indeterminacy on `ℂP^∞` at degrees `2 * (4 * t)` for `k = 2`. -/
theorem cpDomainAndIndetBotK2
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    (t : ℕ) :
    InDomain S 2 (2 * (2 ^ 2 * t)) (cupPowEven CP.y (2 ^ 2 * t)) ∧
    indeterminacy S α z 5 hN (X := CP.space) (2 * (2 ^ 2 * t)) = ⊥ := by
  constructor
  · intro r hr
    have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have h2r_lt : 2 ^ r < 2 * 2 ^ 2 := by
      have hle : 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr
      omega
    exact sq_cupPowEven_eq_zero hCP 2 t (2 ^ r) h2r_pos h2r_lt
  · rw [indeterminacy, Submodule.span_eq_bot]
    rintro y ⟨r, hr, w, rfl⟩
    unfold coefActLow
    suffices hzero :
        α.act (5 - 2 ^ r) ⟨z r, (hN r).2⟩ (2 * (2 ^ 2 * t) + 2 ^ r - 1) w = 0 by
      rw [hzero, map_zero]
    by_cases hr0 : r = 0
    · subst hr0
      have hdeg_m : 2 * (2 ^ 2 * t) + 2 ^ 0 - 1 = 2 * (2 ^ 2 * t) := by omega
      have hdeg_N : 5 - 2 ^ 0 = 2 ^ 2 := by norm_num
      have hw_cast : ∀ {n : ℕ} (hn : n = 2 * (2 ^ 2 * t)) (u : SingCohomology CP.space n)
          (dN : ℕ) (hdN : dN = 2 ^ 2) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece dN),
          α.act dN ⟨a, ha⟩ n u = 0 := by
        intro n hn u dN hdN a ha
        subst hn; subst hdN
        rcases (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y (2 ^ 2 * t))
          (hCP.pow_ne_zero (2 ^ 2 * t))).mp (hCP.even_finrank (2 ^ 2 * t)) u with ⟨c, rfl⟩
        rw [map_smul, act_degreePiece_cupPowEven_eq_zero hα hCP 2 t a ha, smul_zero]
      exact hw_cast hdeg_m w (5 - 2 ^ 0) hdeg_N (z 0) (hN 0).2
    · have h2r_even : 2 ∣ 2 ^ r := by
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        exact ⟨2 ^ (r - 1), hpow⟩
      rcases h2r_even with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by have := Nat.two_pow_pos r; omega
      have hodd : 2 * (2 ^ 2 * t) + 2 ^ r - 1 = 2 * (2 ^ 2 * t + q - 1) + 1 := by omega
      haveI : Subsingleton (SingCohomology CP.space (2 * (2 ^ 2 * t) + 2 ^ r - 1)) := by
        rw [hodd]; exact hCP.odd_subsingleton (2 ^ 2 * t + q - 1)
      rw [Subsingleton.elim w 0, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model

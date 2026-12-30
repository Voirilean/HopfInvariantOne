import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH`

Decomposes `CosetSquaringStableAuxVanish` (Adams Theorem 3.7.2, `k ≥ 3`) into three flat,
independent proof obligations:
1. `AuxCycleDecomp` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`): pure Steenrod-algebra
   decomposition of any homogeneous cycle `w` in `C_0''` of degree `N = 2^r + 1` or
   `N = 2^(k+1) + 2^r + 1` (`2 ≤ r < k`) into simple cycles (even degrees `2 ≤ M ≤ N`,
   `M = 2^(k+1) + 1`, or `M = 2^k + 1`) and lower standard cycles `auxStdVec k M r' z isUpper`
   (`2 ≤ r' < k`).
2. `AuxStdCycleVanish` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_STDFIB`): vanishing on
   `ℂP^∞` of any desuspended pullback of a universal lift of `auxStdVec k M r z isUpper`
   (`2 ≤ r < k`).
3. `AuxStableEMSpan` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_EMSPAN`): Serre Theorem 2
   span `H^{3·2^{k+1} + q}(K(ℤ₂, 3·2^{k+1}); ℤ₂) = A_q · ι_{3·2^{k+1}}` for `1 ≤ q ≤ 2^{k+2} - 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

/-- Internal degree of the standard auxiliary cycle in `C_0''` for index `r < k` and upper/lower
flag `isUpper`. -/
def auxStdDeg (k r : ℕ) (isUpper : Bool) : ℕ :=
  if isUpper then 2 ^ (k + 1) + 2 ^ r + 1 else 2 ^ r + 1

/-- Standard auxiliary cycle vector in `C_0''` obtained from a degree-`(2^r + 1)` cycle `z`
supported on `{0, ..., r}` (`r < k`): either embedded directly into the lower half (`isUpper = false`)
or right-multiplied by `Sq^{2^{k+1}}` via `M : AdemRightMulMatrix k` (`isUpper = true`). -/
def auxStdVec (k : ℕ) (M : AdemRightMulMatrix k) (r : ℕ) (hr : r < k)
    (z : ℕ →₀ SteenrodAlgebra) (isUpper : Bool) (i : Fin (2 * (k + 1))) : SteenrodAlgebra :=
  if isUpper then
    ∑ s : Fin (r + 1), z s.1 * M.entry ⟨s.1, by omega⟩ i
  else
    if i.1 < r + 1 then z i.1 else 0

lemma auxStdDeg_bounds (k r : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r < k) (isUpper : Bool) :
    2 ≤ auxStdDeg k r isUpper ∧ auxStdDeg k r isUpper ≤ 2 ^ (k + 2) := by
  unfold auxStdDeg
  cases isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_lo
    have hle : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  · simp only [↓reduceIte]
    have h4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_lo
    have hle : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega

lemma auxStdVec_deg (k : ℕ) (M : AdemRightMulMatrix k) (r : ℕ) (hr : r < k)
    (z : ℕ →₀ SteenrodAlgebra)
    (hz_deg : ∀ s : ℕ, (2 ^ r + 1 < 2 ^ s → z s = 0) ∧ z s ∈ steenrodDegreePiece (2 ^ r + 1 - 2 ^ s))
    (isUpper : Bool) (i : Fin (2 * (k + 1))) :
    (auxStdDeg k r isUpper < degC0'' k i → auxStdVec k M r hr z isUpper i = 0) ∧
    auxStdVec k M r hr z isUpper i ∈
      steenrodDegreePiece (auxStdDeg k r isUpper - degC0'' k i) := by
  unfold auxStdVec auxStdDeg
  cases isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · have hdegC : degC0'' k i = 2 ^ i.1 := by
        unfold degC0''; split_ifs with h2
        · rfl
        · omega
      have hi_le : 2 ^ i.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨fun hlt => by omega, ?_⟩
      rw [hdegC]
      exact (hz_deg i.1).2
    · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  · simp only [↓reduceIte]
    refine ⟨fun hlt => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun s _ => ?_
      have hs : 2 ^ s.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hM0 := (M.hdeg ⟨s.1, by omega⟩ i).1
      simp only [] at hM0
      rw [hM0 (by omega), mul_zero]
    · refine Submodule.sum_mem _ fun s _ => ?_
      by_cases hlt : 2 ^ s.1 + 2 ^ (k + 1) < degC0'' k i
      · have hM0 := (M.hdeg ⟨s.1, by omega⟩ i).1
        simp only [] at hM0
        rw [hM0 hlt, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := (hz_deg s.1).2
        have h2 := (M.hdeg ⟨s.1, by omega⟩ i).2
        simp only [] at h2
        have hmul := steenrodDegreePiece_mul_mem h1 h2
        have hs : 2 ^ s.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have heq : (2 ^ r + 1 - 2 ^ s.1) + (2 ^ s.1 + 2 ^ (k + 1) - degC0'' k i) =
            2 ^ (k + 1) + 2 ^ r + 1 - degC0'' k i := by omega
        rw [heq] at hmul
        exact hmul

lemma auxStdVec_cyc (k : ℕ) (M : AdemRightMulMatrix k) (r : ℕ) (hr : r < k)
    (z : ℕ →₀ SteenrodAlgebra)
    (hz_cyc : ∑ s : Fin (r + 1), z s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) = 0)
    (isUpper : Bool) :
    ∑ i : Fin (2 * (k + 1)),
      auxStdVec k M r hr z isUpper i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 := by
  unfold auxStdVec
  cases isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    calc
      ∑ i : Fin (2 * (k + 1)),
          (if i.1 < r + 1 then z i.1 else 0) * Specs.SteenrodAlgebra.sq (degC0'' k i)
        = ∑ i : Fin (2 * (k + 1)),
            if i.1 < r + 1 then z i.1 * Specs.SteenrodAlgebra.sq (2 ^ i.1) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · unfold degC0''; split_ifs with h2
            · rfl
            · omega
          · rw [zero_mul]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.1 < r + 1),
            z i.1 * Specs.SteenrodAlgebra.sq (2 ^ i.1) := by
          rw [Finset.sum_filter]
      _ = ∑ s : Fin (r + 1), z s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) := by
          symm
          refine Finset.sum_nbij' (fun s : Fin (r + 1) => (⟨s.1, by omega⟩ : Fin (2 * (k + 1))))
            (fun i => if h : i.1 < r + 1 then ⟨i.1, h⟩ else ⟨0, Nat.succ_pos _⟩) ?_ ?_ ?_ ?_ ?_
          · intro s _; simp [s.2]
          · intro i _; exact Finset.mem_univ _
          · intro s _; simp
          · intro i hi
            have hlt : i.1 < r + 1 := (Finset.mem_filter.mp hi).2
            ext; simp [hlt]
          · intro s _; rfl
      _ = 0 := hz_cyc
  · simp only [↓reduceIte]
    calc
      ∑ i : Fin (2 * (k + 1)),
          (∑ s : Fin (r + 1), z s.1 * M.entry ⟨s.1, by omega⟩ i) *
            Specs.SteenrodAlgebra.sq (degC0'' k i)
        = ∑ i : Fin (2 * (k + 1)), ∑ s : Fin (r + 1),
            z s.1 * (M.entry ⟨s.1, by omega⟩ i * Specs.SteenrodAlgebra.sq (degC0'' k i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
      _ = ∑ s : Fin (r + 1), z s.1 *
            (∑ i : Fin (2 * (k + 1)),
              M.entry ⟨s.1, by omega⟩ i * Specs.SteenrodAlgebra.sq (degC0'' k i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ s : Fin (r + 1), z s.1 *
            (Specs.SteenrodAlgebra.sq (2 ^ s.1) * Specs.SteenrodAlgebra.sq (2 ^ (k + 1))) := by
          refine Finset.sum_congr rfl fun s _ => by rw [← M.hadem ⟨s.1, by omega⟩]
      _ = (∑ s : Fin (r + 1), z s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1)) *
            Specs.SteenrodAlgebra.sq (2 ^ (k + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [hz_cyc, zero_mul]

/-- Algebraic decomposition of a homogeneous cycle `w` in `C_0''` of degree `N` (`N = 2^r + 1` or
`N = 2^(k+1) + 2^r + 1` with `2 ≤ r < k`) into simple cycles (even degrees, `2^(k+1) + 1`, or
`2^k + 1`) and lower standard cycles `auxStdVec`. -/
structure AuxCycleDecompData (k : ℕ) (hk : 3 ≤ k) (N : ℕ)
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra) : Type where
  M : AdemRightMulMatrix k
  numSimple : ℕ
  M_simple : Fin numSimple → ℕ
  hM_simple : ∀ j : Fin numSimple,
    (Even (M_simple j) ∧ 2 ≤ M_simple j ∧ M_simple j ≤ N) ∨
    (M_simple j = 2 ^ (k + 1) + 1 ∧ M_simple j ≤ N) ∨
    (M_simple j = 2 ^ k + 1 ∧ M_simple j ≤ N)
  u_simple : Fin numSimple → Fin (2 * (k + 1)) → SteenrodAlgebra
  hu_deg : ∀ (j : Fin numSimple) (i : Fin (2 * (k + 1))),
    (M_simple j < degC0'' k i → u_simple j i = 0) ∧
    u_simple j i ∈ steenrodDegreePiece (M_simple j - degC0'' k i)
  hu_cyc : ∀ j : Fin numSimple,
    ∑ i : Fin (2 * (k + 1)), u_simple j i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0
  a_simple : Fin numSimple → SteenrodAlgebra
  ha_simple : ∀ j : Fin numSimple, a_simple j ∈ steenrodDegreePiece (N - M_simple j)
  numStd : ℕ
  r_std : Fin numStd → ℕ
  hr_lo : ∀ t : Fin numStd, 2 ≤ r_std t
  hr_hi : ∀ t : Fin numStd, r_std t < k
  isUpper : Fin numStd → Bool
  hM_std : ∀ t : Fin numStd, auxStdDeg k (r_std t) (isUpper t) ≤ N
  z_std : Fin numStd → ℕ →₀ SteenrodAlgebra
  hz_deg : ∀ (t : Fin numStd) (s : ℕ),
    (2 ^ (r_std t) + 1 < 2 ^ s → z_std t s = 0) ∧
    z_std t s ∈ steenrodDegreePiece (2 ^ (r_std t) + 1 - 2 ^ s)
  hz_supp : ∀ (t : Fin numStd) (j : ℕ), r_std t < j → z_std t j = 0
  hz_cyc : ∀ t : Fin numStd,
    ∑ s : Fin (r_std t + 1), z_std t s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) = 0
  c_std : Fin numStd → SteenrodAlgebra
  hc_std : ∀ t : Fin numStd,
    c_std t ∈ steenrodDegreePiece (N - auxStdDeg k (r_std t) (isUpper t))
  hdecomp : ∀ i : Fin (2 * (k + 1)),
    w i =
      (∑ j : Fin numSimple, a_simple j * u_simple j i) +
      (∑ t : Fin numStd,
        c_std t * auxStdVec k M (r_std t) (hr_hi t) (z_std t) (isUpper t) i)

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`): pure Steenrod-algebra
decomposition of any cycle `w` in `C_0''` of degree `N = 2^r + 1` or `2^(k+1) + 2^r + 1`
(`2 ≤ r < k`). -/
def AuxCycleDecomp : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (N : ℕ)
    (_hN : ∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N = 2 ^ r + 1 ∨ N = 2 ^ (k + 1) + 2 ^ r + 1))
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (_hw_deg : ∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i)),
    ∑ i : Fin (2 * (k + 1)), w i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 →
    Nonempty (AuxCycleDecompData k hk N w)

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_STDFIB`): vanishing on `ℂP^∞` of
any desuspended pullback of a universal lift of `auxStdVec k M r z isUpper` (`2 ≤ r < k`). -/
def AuxStdCycleVanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
        (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
          HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1))
            (ι.ι (3 * 2 ^ (k + 1))) =
          cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
            (cohomologyCast
              (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
              (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
                (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))) →
        ∀ (M : AdemRightMulMatrix k) (r : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r < k) (isUpper : Bool)
          (z : ℕ →₀ SteenrodAlgebra)
          (hz_deg : ∀ s : ℕ, (2 ^ r + 1 < 2 ^ s → z s = 0) ∧
            z s ∈ steenrodDegreePiece (2 ^ r + 1 - 2 ^ s))
          (_hz_supp : ∀ j : ℕ, r < j → z j = 0)
          (_hz_cyc : ∑ s : Fin (r + 1), z s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) = 0)
          (η_univ : SingCohomology
            (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
            (3 * 2 ^ (k + 1) + (auxStdDeg k r isUpper - 1))),
          cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
            (3 * 2 ^ (k + 1) + (auxStdDeg k r isUpper - 1)) η_univ =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k (3 * 2 ^ (k + 1)) (auxStdDeg k r isUpper)
                (by have := auxStdDeg_bounds k r hr_lo hr_hi isUpper; omega)
                (auxStdVec k M r hr_hi z isUpper)
                (auxStdVec_deg k M r hr_hi z hz_deg isUpper) i
                (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
                  (by have := Nat.two_pow_pos (k + 1); omega)
                  (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) →
          ∀ (η : SingCohomology CP.space (2 * 2 ^ k + (auxStdDeg k r isUpper - 1))),
            cohomologyMap g (3 * 2 ^ (k + 1) + (auxStdDeg k r isUpper - 1)) η_univ =
              cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
                (3 * 2 ^ (k + 1) + (auxStdDeg k r isUpper - 1))
                (cohomologyCast
                  (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                    2 * 2 ^ k + (auxStdDeg k r isUpper - 1) + 2 ^ (k + 2) =
                      3 * 2 ^ (k + 1) + (auxStdDeg k r isUpper - 1))
                  (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (auxStdDeg k r isUpper - 1))
                    (by have := Nat.two_pow_pos k; omega) η)) →
            η = 0

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_EMSPAN`): Serre Theorem 2 span
`H^{3·2^{k+1} + q}(K(ℤ₂, 3·2^{k+1}); ℤ₂) = A_q · ι_{3·2^{k+1}}` for `1 ≤ q ≤ 2^{k+2} - 1`. -/
def AuxStableEMSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (q : ℕ) (_hq_lo : 1 ≤ q)
      (_hq_hi : q ≤ 2 ^ (k + 2) - 1)
      (z : SingCohomology (emSpace (3 * 2 ^ (k + 1))) (3 * 2 ^ (k + 1) + q)),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece q),
        z = α.act q ⟨a, ha⟩ (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit

import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_STABLE_PHI`

Decomposes `StablePhiK2Exists` (Adams 1960, §§3.3–3.6 for a `k = 2` standard cycle `d₂` in the
stable range `m ≥ 6`) into three flat, independent proof obligations:
1. `StableSerreLiftK2`: existence of a class `φ ∈ H^{m + (d₂.N - 1)}(E_m; ℤ₂)` restricting on
   the fiber `F_m = Ω(∏_{r ≤ 2} K(ℤ₂, m + 2^r))` to `∑_r (d₂.z r) · loopClass r`, via the
   Serre exact sequence in the stable range `m + 5 ≤ 2m - 1` and transgression vanishing by `d₂.hrel`.
2. `StableSerreKerSubImK2`: exactness of the Serre sequence at `E_m` in degree `m + (d₂.N - 1)`
   for `m ≥ 6`, i.e., `ker(i_m^*) ⊆ im(p_m^*)`.
3. `StableEMDeg4Span`: Serre (1953), Theorem 2 in stable degree `m + 4` (`m ≥ 6`), showing that
   `H^{m + 4}(K(ℤ₂, m); ℤ₂)` is spanned over `ℤ₂` by `Sq^4 ι_m` and `Sq^3 Sq^1 ι_m`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

private lemma one_le_of_six_le {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_LIFT`): Adams §§3.3–3.6 stable-range
Serre exact sequence fiber lifting for a `k = 2` standard cycle `d₂` (`m ≥ 6`). -/
def StableSerreLiftK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂)
      (m : ℕ) (hm : 6 ≤ m),
      ∃ φ : SingCohomology
          (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
          (m + (d₂.N - 1)),
        cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
            (m + (d₂.N - 1)) φ =
          ∑ r : Fin (d₂.J + 1),
            coefActLow S α d₂.z d₂.N d₂.hN m r.1
              (by
                have hle : r.1 ≤ 2 := by
                  have hr := Nat.lt_succ_iff.mp r.2
                  have hJk := d₂.hJk
                  omega
                have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
                have hNk := d₂.hNk
                omega)
              (loopClass S σ ι m d₂.J (one_le_of_six_le hm)
                ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) r)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EXACT`): Adams §§3.3–3.6 stable-range
Serre exactness at `E_m` (`ker(i_m^*) ⊆ im(p_m^*)`) in degree `m + (d₂.N - 1)` for `m ≥ 6`. -/
def StableSerreKerSubImK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂)
      (m : ℕ) (hm : 6 ≤ m)
      (x : SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + (d₂.N - 1))),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
          (m + (d₂.N - 1)) x = 0 →
      ∃ b : SingCohomology (emSpace m) (m + (d₂.N - 1)),
        cohomologyMap (homotopyFiberProj (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))) (m + (d₂.N - 1)) b = x

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4`): Serre (1953), Theorem 2 in
stable degree `m + 4` (`m ≥ 6`): `H^{m + 4}(K(ℤ₂, m); ℤ₂)` is spanned by `Sq^4 ι_m` and
`Sq^3 Sq^1 ι_m`. -/
def StableEMDeg4Span : Prop :=
  ∀ (S : SteenrodSquareOperations),
    SteenrodSquaresAxioms S →
    ∀ (ι : EMFundClasses) (m : ℕ), 6 ≤ m →
      ∀ b : SingCohomology (emSpace m) (m + 4),
        ∃ c₁ c₂ : ZMod 2,
          b = c₁ • S.sq 4 m (ι.ι m) +
              c₂ • cohomologyCast (by omega : (m + 1) + 3 = m + 4)
                (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit

import HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI`

Decomposes `StablePhiExists` (Adams 1960, §§3.3–3.6 for all `k ≥ 3` in the stable range
`m ≥ d.N + 1`) into three flat, independent proof obligations:
1. `StableSerreLift` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_LIFT`): existence of a class
   `φ ∈ H^{m + (d.N - 1)}(E_m; ℤ₂)` restricting on the fiber `F_m` to
   `∑_r (d.z r) · loopClass r`, via the Serre exact sequence in the stable range.
2. `StableSerreKerSubIm` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EXACT`): exactness of the
   Serre sequence at `E_m` in degree `m + (d.N - 1)` for `m ≥ d.N + 1`, i.e.,
   `ker(i_m^*) ⊆ im(p_m^*)`.
3. `StableEMSpan` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN`): Serre (1953), Theorem 2
   in the stable range `1 ≤ q`, `q + 2 ≤ m`, showing that every class in
   `H^{m + q}(K(ℤ₂, m); ℤ₂)` is of the form `a · ι_m` for some `a ∈ A_q`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit

private lemma one_le_of_add_one_le {N m : ℕ} (hm : N + 1 ≤ m) : 1 ≤ m := by omega

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_LIFT`): Adams §§3.3–3.6 stable-range
Serre exact sequence fiber lifting for a standard cycle `d : StdCycle S α k` (`k ≥ 3`,
`m ≥ d.N + 1`). -/
def StableSerreLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (T : KMapTower S α σ ι d) (m : ℕ) (hm : d.N + 1 ≤ m),
      ∃ φ : SingCohomology
          (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
            ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
          (m + (d.N - 1)),
        cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))
            (m + (d.N - 1)) φ =
          ∑ r : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN m r.1
              (by
                have hle : r.1 ≤ k := by
                  have hr := Nat.lt_succ_iff.mp r.2
                  have hJk := d.hJk
                  omega
                have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
                have hNk := d.hNk
                omega)
              (loopClass S σ ι m d.J (one_le_of_add_one_le hm)
                ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)) r)

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EXACT`): Adams §§3.3–3.6 stable-range
Serre exactness at `E_m` (`ker(i_m^*) ⊆ im(p_m^*)`) in degree `m + (d.N - 1)` for
`m ≥ d.N + 1`. -/
def StableSerreKerSubIm : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (T : KMapTower S α σ ι d) (m : ℕ) (hm : d.N + 1 ≤ m)
      (x : SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
          ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
        (m + (d.N - 1))),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))
          (m + (d.N - 1)) x = 0 →
      ∃ b : SingCohomology (emSpace m) (m + (d.N - 1)),
        cohomologyMap (homotopyFiberProj (T.kMap m (one_le_of_add_one_le hm))
          ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))) (m + (d.N - 1)) b = x

/-- Child 3 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN`): Serre (1953), Theorem 2 in the
stable range `1 ≤ q`, `q + 2 ≤ m`: `H^{m + q}(K(ℤ₂, m); ℤ₂)` is spanned by `A_q · ι_m`. -/
def StableEMSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (ι : EMFundClasses) (q m : ℕ), 1 ≤ q → q + 2 ≤ m →
      ∀ b : SingCohomology (emSpace m) (m + q),
        ∃ a : ↥(steenrodDegreePiece q),
          b = α.act q a m (ι.ι m)

end HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit

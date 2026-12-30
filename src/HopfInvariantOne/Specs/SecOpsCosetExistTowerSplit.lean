import HopfInvariantOne.Specs.SecOpsCosetExistSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_TOWER`

Decomposes `StableAdditiveTowerExists` (Adams 1960, §§3.3–3.6, Theorem 3.6.1 for all `k ≥ 3`)
into three flat, independent proof obligations:
1. `KMapTowerExists` (`M10M_SQFAM_COSET_EXIST_TOWER_KMAP`): geometric classifying maps `kMap m hm`,
   base-level H-space addition on `HomotopyFiber (kMap m hm)`, and compatible suspension maps
   `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}`.
2. `StablePhiExists` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI`): existence of stable-range
   universal classes `φ m hm ∈ H^{m + (d.N - 1)}(E_m)` for `m ≥ d.N + 1` satisfying `hφ_fiber`
   and `hsusp_compat`.
3. `StablePhiProps` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PROPS`): for any `m ≥ d.N + 1` and
   any `φ` satisfying `hφ_fiber`, lift uniqueness and H-space additivity modulo indeterminacy on
   arbitrary topological spaces `Y`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistSplit

private lemma one_le_of_add_one_le {N m : ℕ} (hm : N + 1 ≤ m) : 1 ≤ m := by omega
private lemma add_one_le_succ {N m : ℕ} (hm : N + 1 ≤ m) : N + 1 ≤ m + 1 := by omega
private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega
private lemma add_succ_comm_sub (m N : ℕ) : (m + (N - 1)) + 1 = (m + 1) + (N - 1) := by omega

/-- Geometric two-stage Postnikov base-and-suspension tower for a standard cycle
`d : StdCycle S α k`, independent of the universal classes `φ_m`. -/
structure KMapTower (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    {k : ℕ} (d : StdCycle S α k) : Type 1 where
  kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
  hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      cohomologyMap ((emProdProj m d.J r).comp (kMap m hm)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m)
  base_add_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)
  suspE : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
        HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
          ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))))
  hsuspE_proj : ∀ (m : ℕ) (hm : 1 ≤ m),
      cohomologyMap ((homotopyFiberProj _ _).comp (suspE m hm)) (m + 1) (ι.ι (m + 1)) =
        σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))
  suspF : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (LoopSpace (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
          ((kMap m hm) (emBasepoint m))),
        LoopSpace (∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1))
          ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))))
  hsusp_comm : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℕ)
      (x : SingCohomology (HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
        ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))) q),
      cohomologyMap ((suspE m hm).comp (suspMap (homotopyFiberIncl (kMap m hm) (emBasepoint m)))) q x =
        cohomologyMap ((homotopyFiberIncl (kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))).comp
          (suspF m hm)) q x
  hsuspF_loop : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      cohomologyMap (suspF m hm) ((m + 1) + 2 ^ r.1 - 1)
          (loopClass S σ ι (m + 1) d.J (one_le_add_right hm)
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))) r) =
        cohomologyCast
          (by have := Nat.two_pow_pos r.1; omega : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
          (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
            (loopClass S σ ι m d.J hm ((kMap m hm) (emBasepoint m)) r))

/-- Stable-range (`m ≥ d.N + 1`) universal classes `φ_m` on a geometric tower `T : KMapTower`
satisfying the fiber restriction and suspension compatibility modulo indeterminacy. -/
structure StablePhi (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    {k : ℕ} (d : StdCycle S α k) (T : KMapTower S α σ ι d) : Type where
  φ : ∀ (m : ℕ) (hm : d.N + 1 ≤ m),
      SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
          ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
        (m + (d.N - 1))
  hφ_fiber : ∀ (m : ℕ) (hm : d.N + 1 ≤ m),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))
        (m + (d.N - 1)) (φ m hm) =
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
  hsusp_compat : ∀ (m : ℕ) (hm : d.N + 1 ≤ m),
      cohomologyMap (T.suspE m (one_le_of_add_one_le hm)) ((m + 1) + (d.N - 1))
          (φ (m + 1) (add_one_le_succ hm)) -
        cohomologyCast (add_succ_comm_sub m d.N)
          (σ.susp (m + (d.N - 1)) (one_le_add_right (one_le_of_add_one_le hm)) (φ m hm)) ∈
        indeterminacy S α d.z d.N d.hN (m + 1)

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_TOWER_KMAP`): existence of the geometric tower
`KMapTower` for any `k ≥ 3` and standard cycle `d : StdCycle S α k`. -/
def KMapTowerExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k),
      Nonempty (KMapTower S α σ ι d)

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI`): existence of stable-range
(`m ≥ d.N + 1`) universal classes `StablePhi` on any geometric tower `T : KMapTower`. -/
def StablePhiExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (T : KMapTower S α σ ι d),
      Nonempty (StablePhi S α σ ι d T)

/-- Child 3 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PROPS`): for any geometric tower `T`,
any stable-range degree `m ≥ d.N + 1`, and any class `φ` restricting to the universal fiber class,
lift uniqueness and H-space additivity hold modulo indeterminacy on all topological spaces `Y`. -/
def StablePhiProps : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (T : KMapTower S α σ ι d) (m : ℕ) (hm : d.N + 1 ≤ m)
      (φ : SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
          ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
        (m + (d.N - 1))),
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
              ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)) r) →
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
            ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
          cohomologyMap g₁ (m + (d.N - 1)) φ - cohomologyMap g₂ (m + (d.N - 1)) φ ∈
            indeterminacy S α d.z d.N d.hN m) ∧
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
            ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))),
          ∃ g₃ : C(Y, HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
            ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))),
            cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
              cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
                cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
            cohomologyMap g₃ (m + (d.N - 1)) φ -
              (cohomologyMap g₁ (m + (d.N - 1)) φ + cohomologyMap g₂ (m + (d.N - 1)) φ) ∈
              indeterminacy S α d.z d.N d.hN m)

end HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit

import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER`

Decomposes `UniversalTowerK2Exists` (Adams 1960, §§3.3–3.6 for a `k = 2` standard cycle `d₂`)
into three flat, independent proof obligations:
1. `KMapTowerK2Exists`: geometric classifying maps `kMap m hm`, lift existence on `|Sing(X)|`,
   base-level H-space addition on `HomotopyFiber (kMap m hm)`, and compatible suspension maps
   `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}`.
2. `StablePhiK2Exists`: existence of stable-range universal classes `φ m hm ∈ H^{m + (d₂.N - 1)}(E_m)`
   for `m ≥ 6` satisfying `hφ_fiber` and `hsusp_compat`.
3. `StablePhiK2Props`: for any `m ≥ 6` and any `φ` satisfying `hφ_fiber`, lift uniqueness and
   additivity modulo indeterminacy on arbitrary topological spaces `Y`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit

private lemma one_le_of_six_le {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega
private lemma six_le_succ {m : ℕ} (hm : 6 ≤ m) : 6 ≤ m + 1 := by omega
private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega
private lemma add_succ_comm_sub (m N : ℕ) : (m + (N - 1)) + 1 = (m + 1) + (N - 1) := by omega

/-- Geometric two-stage Postnikov base-and-suspension tower for a `k = 2` standard cycle `d`,
independent of the universal classes `φ_m`. -/
structure KMapTowerK2 (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (d : StdCycle S α 2) : Type 1 where
  kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
  hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      cohomologyMap ((emProdProj m d.J r).comp (kMap m hm)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m)
  lift_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m), InDomain S d.J m u →
      ∃ g : C(GeomReal (singSimpSet X),
          HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m u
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

/-- Stable-range (`m ≥ 6`) universal classes `φ_m` on a geometric tower `T : KMapTowerK2`
satisfying the fiber restriction and suspension compatibility modulo indeterminacy. -/
structure StablePhiK2 (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (d : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d) : Type where
  φ : ∀ (m : ℕ) (hm : 6 ≤ m),
      SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + (d.N - 1))
  hφ_fiber : ∀ (m : ℕ) (hm : 6 ≤ m),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
        (m + (d.N - 1)) (φ m hm) =
      ∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN m r.1
          (by
            have hle : r.1 ≤ 2 := by
              have hr := Nat.lt_succ_iff.mp r.2
              have hJk := d.hJk
              omega
            have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
            have hNk := d.hNk
            omega)
          (loopClass S σ ι m d.J (one_le_of_six_le hm)
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) r)
  hsusp_compat : ∀ (m : ℕ) (hm : 6 ≤ m),
      cohomologyMap (T.suspE m (one_le_of_six_le hm)) ((m + 1) + (d.N - 1))
          (φ (m + 1) (six_le_succ hm)) -
        cohomologyCast (add_succ_comm_sub m d.N)
          (σ.susp (m + (d.N - 1)) (one_le_add_right (one_le_of_six_le hm)) (φ m hm)) ∈
        indeterminacy S α d.z d.N d.hN (m + 1)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP`): existence of the geometric tower
`KMapTowerK2` for any `k = 2` standard cycle `d₂`. -/
def KMapTowerK2Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2),
      Nonempty (KMapTowerK2 S α σ ι d₂)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_STABLE_PHI`): existence of stable-range
(`m ≥ 6`) universal classes `StablePhiK2` on any geometric tower `T : KMapTowerK2`. -/
def StablePhiK2Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂),
      Nonempty (StablePhiK2 S α σ ι d₂ T)

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_STABLE_PROPS`): for any geometric tower `T`,
any stable-range degree `m ≥ 6`, and any class `φ` restricting to the universal fiber class,
lift uniqueness and additivity hold modulo indeterminacy on all topological spaces `Y`. -/
def StablePhiK2Props : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂)
      (m : ℕ) (hm : 6 ≤ m)
      (φ : SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + (d₂.N - 1))),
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
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) r) →
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
          cohomologyMap g₁ (m + (d₂.N - 1)) φ - cohomologyMap g₂ (m + (d₂.N - 1)) φ ∈
            indeterminacy S α d₂.z d₂.N d₂.hN m) ∧
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))),
          ∃ g₃ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))),
            cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
              cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
                cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
            cohomologyMap g₃ (m + (d₂.N - 1)) φ -
              (cohomologyMap g₁ (m + (d₂.N - 1)) φ + cohomologyMap g₂ (m + (d₂.N - 1)) φ) ∈
              indeterminacy S α d₂.z d₂.N d₂.hN m)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

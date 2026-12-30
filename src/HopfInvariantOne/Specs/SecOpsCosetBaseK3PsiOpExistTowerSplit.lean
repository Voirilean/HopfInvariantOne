import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER`

Decomposes `UniversalPsiTowerExists` (Adams 1960, §§3.3–3.6 & §4.3 for `Ψ` associated with
`Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`) into three flat, independent proof obligations:
1. `KMapTowerPsiExists`: geometric classifying maps `kMap m hm`, lift existence on `|Sing(X)|`,
   base-level H-space addition on `HomotopyFiber (kMap m hm)`, and compatible suspension maps
   `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}`.
2. `StablePhiPsiExists`: existence of stable-range universal classes `φ m hm ∈ H^{m + 4}(E_m)`
   for `m ≥ 6` satisfying `hφ_fiber` and `hsusp_compat`.
3. `StablePhiPsiProps`: for any `m ≥ 6` and any `φ` satisfying `hφ_fiber`, lift uniqueness and
   additivity modulo `indeterminacyPsi` on arbitrary topological spaces `Y`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit

private lemma one_le_of_six_le {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega
private lemma six_le_succ {m : ℕ} (hm : 6 ≤ m) : 6 ≤ m + 1 := by omega
private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega

/-- Geometric two-stage Postnikov base-and-suspension tower for Adams's degree-4 secondary
operation `Ψ` (associated with `Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`), independent of the
universal classes `φ_m`. -/
structure KMapTowerPsi (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) : Type 1 where
  kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i))
  hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
      cohomologyMap ((emPsiProdProj m i).comp (kMap m hm)) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m)
  lift_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m), InDomainPsi S m u →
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
      C(Suspension (LoopSpace (∀ i : Fin 3, emSpace (m + psiDeg i))
          ((kMap m hm) (emBasepoint m))),
        LoopSpace (∀ i : Fin 3, emSpace ((m + 1) + psiDeg i))
          ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))))
  hsusp_comm : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℕ)
      (x : SingCohomology (HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
        ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))) q),
      cohomologyMap ((suspE m hm).comp (suspMap (homotopyFiberIncl (kMap m hm) (emBasepoint m)))) q x =
        cohomologyMap ((homotopyFiberIncl (kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))).comp
          (suspF m hm)) q x
  hsuspF_loop : ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
      cohomologyMap (suspF m hm) ((m + 1) + psiDeg i - 1)
          (psiLoopClass S σ ι (m + 1) (one_le_add_right hm)
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))) i) =
        cohomologyCast
          (by have := psiDeg_pos i; omega : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1)
          (σ.susp (m + psiDeg i - 1) (by have := psiDeg_pos i; omega)
            (psiLoopClass S σ ι m hm ((kMap m hm) (emBasepoint m)) i))

/-- Stable-range (`m ≥ 6`) universal classes `φ_m` on a geometric tower `T : KMapTowerPsi`
satisfying the fiber restriction and suspension compatibility modulo `indeterminacyPsi`. -/
structure StablePhiPsi (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (T : KMapTowerPsi S σ ι) : Type where
  φ : ∀ (m : ℕ) (hm : 6 ≤ m),
      SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + 4)
  hφ_fiber : ∀ (m : ℕ) (hm : 6 ≤ m),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
        (m + 4) (φ m hm) =
      ∑ i : Fin 3,
        cohomologyCast
          (by
            have hsum := psiDeg_add_psiCoefDeg i
            have hpos := psiDeg_pos i
            omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
          (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
            (psiLoopClass S σ ι m (one_le_of_six_le hm)
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) i))
  hsusp_compat : ∀ (m : ℕ) (hm : 6 ≤ m),
      cohomologyMap (T.suspE m (one_le_of_six_le hm)) ((m + 1) + 4)
          (φ (m + 1) (six_le_succ hm)) -
        cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
          (σ.susp (m + 4) (one_le_add_right (one_le_of_six_le hm)) (φ m hm)) ∈
        indeterminacyPsi S (m + 1)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP`): existence of the geometric tower
`KMapTowerPsi` for `Ψ`. -/
def KMapTowerPsiExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses), Nonempty (KMapTowerPsi S σ ι)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PHI`): existence of stable-range
(`m ≥ 6`) universal classes `StablePhiPsi` on any geometric tower `T : KMapTowerPsi`. -/
def StablePhiPsiExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (T : KMapTowerPsi S σ ι),
      Nonempty (StablePhiPsi S σ ι T)

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PROPS`): for any geometric tower `T`,
any stable-range degree `m ≥ 6`, and any class `φ` restricting to the universal fiber class,
lift uniqueness and additivity hold modulo `indeterminacyPsi` on all topological spaces `Y`. -/
def StablePhiPsiProps : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (T : KMapTowerPsi S σ ι)
      (m : ℕ) (hm : 6 ≤ m)
      (φ : SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
          ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + 4)),
      cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
          (m + 4) φ =
        ∑ i : Fin 3,
          cohomologyCast
            (by
              have hsum := psiDeg_add_psiCoefDeg i
              have hpos := psiDeg_pos i
              omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
              (psiLoopClass S σ ι m (one_le_of_six_le hm)
                ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) i)) →
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
          cohomologyMap g₁ (m + 4) φ - cohomologyMap g₂ (m + 4) φ ∈
            indeterminacyPsi S m) ∧
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))),
          ∃ g₃ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))),
            cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
              cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
                cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
            cohomologyMap g₃ (m + 4) φ -
              (cohomologyMap g₁ (m + 4) φ + cohomologyMap g₂ (m + 4) φ) ∈
              indeterminacyPsi S m)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

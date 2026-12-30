import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP`

Decomposes the remaining geometric obligations of `KMapTowerPsiExists` into two flat, independent
sub-obligations parameterized over any classifying map family `kMap` realizing `(Sq^1, Sq^3, Sq^4)`:
1. `KMapBaseAddExistsPsi`: base-level H-space addition on `HomotopyFiber kMap (kMap x₀)`.
2. `KMapSuspTowerExistsPsi`: compatible suspension maps `suspE : Σ E_m → E_{m+1}` and
   `suspF : Σ F_m → F_{m+1}` satisfying `hsuspE_proj`, `hsusp_comm`, and `hsuspF_loop`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP_ADD`): base-level H-space addition
on `HomotopyFiber kMap (kMap (emBasepoint m))` for arbitrary topological spaces `Y`. -/
def KMapBaseAddExistsPsi : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (m : ℕ) (_hm : 1 ≤ m)
      (kMap : C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i))),
      (∀ i : Fin 3,
        cohomologyMap ((emPsiProdProj m i).comp kMap) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
          S.sq (psiDeg i) m (ι.ι m)) →
      ∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m)))),
        ∃ g₃ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
              cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP_SUSP`): compatible suspension maps
`suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}` on any classifying map family `kMap`. -/
def KMapSuspTowerExistsPsi : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses)
      (kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
        C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i))),
      (∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
        cohomologyMap ((emPsiProdProj m i).comp (kMap m hm)) (m + psiDeg i)
            (ι.ι (m + psiDeg i)) =
          S.sq (psiDeg i) m (ι.ι m)) →
      ∃ (suspE : ∀ (m : ℕ) (hm : 1 ≤ m),
          C(Suspension (HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
            HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
              ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))))
        (suspF : ∀ (m : ℕ) (hm : 1 ≤ m),
          C(Suspension (LoopSpace (∀ i : Fin 3, emSpace (m + psiDeg i))
              ((kMap m hm) (emBasepoint m))),
            LoopSpace (∀ i : Fin 3, emSpace ((m + 1) + psiDeg i))
              ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))))),
        (∀ (m : ℕ) (hm : 1 ≤ m),
          cohomologyMap ((homotopyFiberProj _ _).comp (suspE m hm)) (m + 1) (ι.ι (m + 1)) =
            σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))) ∧
        (∀ (m : ℕ) (hm : 1 ≤ m) (q : ℕ)
          (x : SingCohomology (HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
            ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))) q),
          cohomologyMap ((suspE m hm).comp
              (suspMap (homotopyFiberIncl (kMap m hm) (emBasepoint m)))) q x =
            cohomologyMap ((homotopyFiberIncl (kMap (m + 1) (one_le_add_right hm))
                (emBasepoint (m + 1))).comp (suspF m hm)) q x) ∧
        (∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
          cohomologyMap (suspF m hm) ((m + 1) + psiDeg i - 1)
              (psiLoopClass S σ ι (m + 1) (one_le_add_right hm)
                ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))) i) =
            cohomologyCast
              (by have := psiDeg_pos i; omega :
                (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1)
              (σ.susp (m + psiDeg i - 1) (by have := psiDeg_pos i; omega)
                (psiLoopClass S σ ι m hm ((kMap m hm) (emBasepoint m)) i)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit

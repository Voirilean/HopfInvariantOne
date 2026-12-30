import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP`

Decomposes `KMapTowerK2Exists` (Adams 1960, §§3.3–3.6 for a `k = 2` standard cycle `d`) into
three flat, independent proof obligations parameterized over any classifying map family `kMap`
realizing `Sq^{2^r}(ι_m)`:
1. `KMapLiftExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_LIFT`):
   CW-approximation lifting into `HomotopyFiber kMap (kMap (emBasepoint m))` for classes in
   `InDomain S d.J m`.
2. `KMapBaseAddExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD`):
   base-level H-space addition on `HomotopyFiber kMap (kMap (emBasepoint m))` for arbitrary
   topological spaces `Y`.
3. `KMapSuspTowerExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_SUSP`):
   compatible suspension maps `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}`
   satisfying `hsuspE_proj`, `hsusp_comm`, and `hsuspF_loop`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_LIFT`): CW-approximation lifting into
`HomotopyFiber kMap (kMap (emBasepoint m))` for any class `u ∈ InDomain S d.J m`. -/
def KMapLiftExistsK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (_hm : 1 ≤ m)
      (kMap : C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))),
      (∀ r : Fin (d.J + 1),
        cohomologyMap ((emProdProj m d.J r).comp kMap) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
          S.sq (2 ^ r.1) m (ι.ι m)) →
      ∀ {X : Type} [TopologicalSpace X] (u : SingCohomology X m),
        InDomain S d.J m u →
        ∃ g : C(GeomReal (singSimpSet X),
            HomotopyFiber kMap (kMap (emBasepoint m))),
          cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
            cohomologyMap (geomRealCounit X) m u

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD`): base-level H-space addition on
`HomotopyFiber kMap (kMap (emBasepoint m))` for arbitrary topological spaces `Y`. -/
def KMapBaseAddExistsK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (_hm : 1 ≤ m)
      (kMap : C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))),
      (∀ r : Fin (d.J + 1),
        cohomologyMap ((emProdProj m d.J r).comp kMap) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
          S.sq (2 ^ r.1) m (ι.ι m)) →
      ∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m)))),
        ∃ g₃ : C(Y, HomotopyFiber kMap (kMap (emBasepoint m))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
              cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_SUSP`): compatible suspension maps
`suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}` on any classifying map family `kMap`. -/
def KMapSuspTowerExistsK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d : StdCycle S α 2)
      (kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
        C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))),
      (∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
        cohomologyMap ((emProdProj m d.J r).comp (kMap m hm)) (m + 2 ^ r.1)
            (ι.ι (m + 2 ^ r.1)) =
          S.sq (2 ^ r.1) m (ι.ι m)) →
      ∃ (suspE : ∀ (m : ℕ) (hm : 1 ≤ m),
          C(Suspension (HomotopyFiber (kMap m hm) ((kMap m hm) (emBasepoint m))),
            HomotopyFiber (kMap (m + 1) (one_le_add_right hm))
              ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1)))))
        (suspF : ∀ (m : ℕ) (hm : 1 ≤ m),
          C(Suspension (LoopSpace (∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
              ((kMap m hm) (emBasepoint m))),
            LoopSpace (∀ r : Fin (d.J + 1), emSpace ((m + 1) + 2 ^ r.1))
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
        (∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
          cohomologyMap (suspF m hm) ((m + 1) + 2 ^ r.1 - 1)
              (loopClass S σ ι (m + 1) d.J (one_le_add_right hm)
                ((kMap (m + 1) (one_le_add_right hm)) (emBasepoint (m + 1))) r) =
            cohomologyCast
              (by have := Nat.two_pow_pos r.1; omega :
                (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
              (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                (loopClass S σ ι m d.J hm ((kMap m hm) (emBasepoint m)) r)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit

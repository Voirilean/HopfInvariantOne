import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_FIBER_ACTION`

Decomposes `FiberActionFactorK2` into two flat, independent obligations about `emSpace m`:
1. `EMNullhomotopicOfZero`: any map `GeomReal S → emSpace m` (`m ≥ 1`) pulling back `ι_m` to `0`
   is nullhomotopic to `emBasepoint m`.
2. `EMSpaceGroupOp`: continuous involutive H-space addition `add : emSpace m × emSpace m → emSpace m`
   with left unit `emBasepoint m`, self-inverse cancellation `add (add (x, y), y) = x`, and
   `add^*(ι_m) = fst^*(ι_m) + snd^*(ι_m)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EM_NULLHOM`): maps from `GeomReal S` to `emSpace m`
killing the fundamental class `ι_m` are nullhomotopic. -/
def EMNullhomotopicOfZero : Prop :=
  ∀ (ι : EMFundClasses) (m : ℕ) (_hm : 1 ≤ m) (S : SimpSet)
    (f : C(GeomReal S, emSpace m)),
    cohomologyMap f m (ι.ι m) = 0 →
    ContinuousMap.Homotopic f (ContinuousMap.const (GeomReal S) (emBasepoint m))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EM_ADD`): continuous `Z/2` H-space addition on
`emSpace m` (`m ≥ 1`) with left unit `emBasepoint m`, involutive cancellation, and primitive `ι_m`. -/
def EMSpaceGroupOp : Prop :=
  ∀ (ι : EMFundClasses) (m : ℕ) (_hm : 1 ≤ m),
    ∃ add : C(emSpace m × emSpace m, emSpace m),
      (∀ x : emSpace m, add (emBasepoint m, x) = x) ∧
      (∀ x y : emSpace m, add (add (x, y), y) = x) ∧
      cohomologyMap add m (ι.ι m) =
        cohomologyMap ContinuousMap.fst m (ι.ι m) +
        cohomologyMap ContinuousMap.snd m (ι.ι m)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit

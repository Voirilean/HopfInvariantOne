import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

namespace HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

def EMExtendNullAboveQStatement : Prop :=
  ∀ (S : SimpSet) (q : ℕ), 1 ≤ q →
    ∀ h : C(GeomReal S, emSpace q),
      (∀ y ∈ geomRealSkel S q, h y = emBasepoint q) →
      ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q))

end HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit

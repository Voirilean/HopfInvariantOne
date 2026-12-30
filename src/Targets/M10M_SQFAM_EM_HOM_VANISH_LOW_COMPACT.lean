import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

theorem verify_m10m_sqfam_em_hom_vanish_low_compact :
    ∀ (S : SimpSet) (K : Set (GeomReal S)), IsCompact K →
      ∃ k : ℕ, K ⊆ { y | ∃ (d : ℕ) (_ : d ≤ k) (x : S.obj d) (t : StdSimplex d),
        Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩ = y } :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main.geomRealCompactSkel

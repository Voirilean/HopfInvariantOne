import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal

theorem verify_m10m_sqfam_em_hom_vanish_low_avoid :
    ∀ (m k : ℕ), 1 ≤ m → m < k →
      ∀ (U : Set (Sphere m)), IsOpen U →
      ∀ (g : C(U, { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i })),
        (∀ C : Set { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }, IsCompact C →
          IsClosed { z : Sphere m | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C }) →
        ∃ (p : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }) (K : Set (Sphere m)),
          IsClosed K ∧ K ⊆ U ∧
          ∃ G : C(unitInterval × U, { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }),
            (∀ u : U, G (0, u) = g u) ∧
            (∀ (s : unitInterval) (u : U), u.1 ∉ K → G (s, u) = g u) ∧
            (∀ u : U, G (1, u) ≠ p) :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main.sphereSimplexAvoid

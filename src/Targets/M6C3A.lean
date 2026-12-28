import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.SimplexFactor.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

theorem verify_m6c3a :
    ∀ (d : ℕ) (σ : SingSimplex RPInfSpace d),
      ∃ (m : ℕ) (τ : SingSimplex (RPFin m) d),
        σ = (rpFinToInf m).comp τ :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.SimplexFactor.simplex_factorization

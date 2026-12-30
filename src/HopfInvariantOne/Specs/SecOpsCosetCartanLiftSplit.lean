import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Split contracts for `M10M_SQFAM_COSET_CARTAN_LIFT`

Decomposes `TwoStageLiftExists` into three independent flat proof obligations on `emSpace q`:
1. `SphereNullhomotopicInEM` (`M10M_SQFAM_COSET_CARTAN_LIFT_PIN`): maps `S^q → emSpace q`
   inducing `0` on `H^q` are nullhomotopic.
2. `SkelCompressAndExtendEM` (`M10M_SQFAM_COSET_CARTAN_LIFT_SKEL`): skeletal compression
   below degree `q` and nullhomotopy extension above degree `q` on `GeomReal S`.
3. `KillDimQObstructionEM` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS`): killing the `q`-dimensional
   obstruction cocycle on `GeomReal S → emSpace q` assuming `SphereNullhomotopicInEM`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- The `k`-skeleton subset of the geometric realization `GeomReal S`. -/
def geomRealSkel (S : SimpSet) (k : ℕ) : Set (GeomReal S) :=
  { y | ∃ (d : ℕ), d ≤ k ∧ ∃ (x : S.obj d) (t : StdSimplex d),
    y = Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩ }

/-- Child 1 (`M10M_SQFAM_COSET_CARTAN_LIFT_PIN`): every continuous map `S^q → emSpace q`
(`q ≥ 1`) pulling back a fundamental class `ι_q` to `0` is nullhomotopic to `emBasepoint q`. -/
def SphereNullhomotopicInEM : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ (ι_q : SingCohomology (emSpace q) q),
    geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q →
    ∀ f : C(Sphere q, emSpace q),
      cohomologyMap f q ι_q = 0 →
      ContinuousMap.Homotopic f (ContinuousMap.const (Sphere q) (emBasepoint q))

/-- Child 2 (`M10M_SQFAM_COSET_CARTAN_LIFT_SKEL`): skeletal compression below degree `q`
and nullhomotopy extension above degree `q` for maps `GeomReal S → emSpace q` (`q ≥ 1`). -/
def SkelCompressAndExtendEM : Prop :=
  ∀ (S : SimpSet) (q : ℕ), 1 ≤ q →
    (∀ h : C(GeomReal S, emSpace q),
      ∃ h' : C(GeomReal S, emSpace q),
        ContinuousMap.Homotopic h h' ∧
        ∀ y ∈ geomRealSkel S (q - 1), h' y = emBasepoint q) ∧
    (∀ h : C(GeomReal S, emSpace q),
      (∀ y ∈ geomRealSkel S q, h y = emBasepoint q) →
      ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q)))

/-- Child 3 (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS`): assuming `SphereNullhomotopicInEM`, any map
`GeomReal S → emSpace q` (`q ≥ 1`) that is constant `emBasepoint q` on the `(q - 1)`-skeleton
and induces `0` on `H^q` is homotopic to a map constant `emBasepoint q` on the `q`-skeleton. -/
def KillDimQObstructionEM : Prop :=
  SphereNullhomotopicInEM →
  ∀ (S : SimpSet) (q : ℕ), 1 ≤ q →
    ∀ (ι_q : SingCohomology (emSpace q) q),
      geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q →
      ∀ h : C(GeomReal S, emSpace q),
        (∀ y ∈ geomRealSkel S (q - 1), h y = emBasepoint q) →
        cohomologyMap h q ι_q = 0 →
        ∃ h' : C(GeomReal S, emSpace q),
          ContinuousMap.Homotopic h h' ∧
          ∀ y ∈ geomRealSkel S q, h' y = emBasepoint q

end HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

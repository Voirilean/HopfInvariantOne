import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY`

Decomposes `PsiSuspEMNullHtpy` via the suspension–loop adjunction into three independent flat
proof obligations on `LoopSpace (emSpace q) b₀` (`q ≥ 2`):
1. `SphereNullhomotopicInLoopEM` (`..._PIN`): maps `S^{q-1} → Ω(emSpace q, b₀)` whose adjoint
   induces `0` on `H^q` are nullhomotopic.
2. `SkelCompressAndExtendLoopEM` (`..._SKEL`): skeletal compression below degree `q - 1` and
   nullhomotopy extension above degree `q - 1` on `GeomReal S`.
3. `KillDimPObstructionLoopEM` (`..._OBS`): killing the `(q - 1)`-dimensional obstruction cocycle
   on `GeomReal S → Ω(emSpace q, b₀)` assuming `SphereNullhomotopicInLoopEM`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

/-- The constant loop at `y₀` in `LoopSpace Y y₀`. -/
def constLoop {Y : Type} [TopologicalSpace Y] (y₀ : Y) : LoopSpace Y y₀ :=
  ⟨ContinuousMap.const unitInterval y₀, rfl, rfl⟩

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_PIN`): every continuous map
`g : S^{q-1} → LoopSpace (emSpace q) b₀` (`q ≥ 2`) whose adjoint `evalLoop ∘ Σg` pulls back
`ι.ι q` to `0` is nullhomotopic to `constLoop b₀`. -/
def SphereNullhomotopicInLoopEM : Prop :=
  ∀ (ι : EMFundClasses) (q : ℕ), 2 ≤ q → ∀ (b₀ : emSpace q)
    (g : C(Sphere (q - 1), LoopSpace (emSpace q) b₀)),
    cohomologyMap ((evalLoop (emSpace q) b₀).comp (suspMap g)) q (ι.ι q) = 0 →
    ContinuousMap.Homotopic g (ContinuousMap.const (Sphere (q - 1)) (constLoop b₀))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_SKEL`): skeletal compression
below degree `q - 1` and nullhomotopy extension above degree `q - 1` for maps
`GeomReal S → LoopSpace (emSpace q) b₀` (`q ≥ 2`). -/
def SkelCompressAndExtendLoopEM : Prop :=
  ∀ (S : SimpSet) (q : ℕ), 2 ≤ q → ∀ (b₀ : emSpace q),
    (∀ f : C(GeomReal S, LoopSpace (emSpace q) b₀),
      ∃ f' : C(GeomReal S, LoopSpace (emSpace q) b₀),
        ContinuousMap.Homotopic f f' ∧
        ∀ y ∈ geomRealSkel S (q - 2), f' y = constLoop b₀) ∧
    (∀ f : C(GeomReal S, LoopSpace (emSpace q) b₀),
      (∀ y ∈ geomRealSkel S (q - 1), f y = constLoop b₀) →
      ContinuousMap.Homotopic f (ContinuousMap.const (GeomReal S) (constLoop b₀)))

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_OBS`): assuming
`SphereNullhomotopicInLoopEM`, any map `GeomReal S → LoopSpace (emSpace q) b₀` (`q ≥ 2`) that is
constant `constLoop b₀` on the `(q - 2)`-skeleton and whose adjoint induces `0` on `H^q` is
homotopic to a map constant `constLoop b₀` on the `(q - 1)`-skeleton. -/
def KillDimPObstructionLoopEM : Prop :=
  SphereNullhomotopicInLoopEM →
  ∀ (ι : EMFundClasses) (S : SimpSet) (q : ℕ), 2 ≤ q → ∀ (b₀ : emSpace q)
    (f : C(GeomReal S, LoopSpace (emSpace q) b₀)),
    (∀ y ∈ geomRealSkel S (q - 2), f y = constLoop b₀) →
    cohomologyMap ((evalLoop (emSpace q) b₀).comp (suspMap f)) q (ι.ι q) = 0 →
    ∃ f' : C(GeomReal S, LoopSpace (emSpace q) b₀),
      ContinuousMap.Homotopic f f' ∧
      ∀ y ∈ geomRealSkel S (q - 1), f' y = constLoop b₀

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit

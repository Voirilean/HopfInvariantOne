import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.Basic

/-!
# Reduction of `M10M_STEP23_EM16_KUDO_SSS`

Combines:
1. `RelSteenrodSquaresConnecting` (`M10M_STEP23_EM16_KUDO_REL_SQ`): relative Steenrod squares
   commuting with maps of pairs and with the connecting homomorphism `δ : H^q(A) → H^{q+1}(X, A)`.
2. `EMPathLoopSerreSSTransgressionChar` (`M10M_STEP23_EM16_KUDO_PATH_SSS`): the path-loop Serre
   spectral sequence for `emSpace n → E → emSpace (n + 1)` with its topological transgression
   characterization `IsTransgressive ss q x ↔ ∃ y, p*(y) = δ(iF⁻¹*(x))`.

to prove Kudo's transgression stability theorem `EMPathLoopKudoSerreSS`: if `x` is transgressive
in `ss`, then `Sq^k x` is transgressive in `ss` for all `k : ℕ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.Basic

theorem emPathLoopKudoSerreSS : EMPathLoopKudoSerreSS := by
  intro S hS n hn
  rcases relSteenrodSquaresConnecting S hS with ⟨relSq, hnat, hcomm⟩
  rcases emPathLoopSerreSSTransgressionChar n hn with ⟨ss, E, instE, p, b₀, iF, hchar⟩
  refine ⟨ss, fun q k x hx => ?_⟩
  rcases (hchar q x).mp hx with ⟨y, hy⟩
  refine (hchar (q + k) (S.sq k q x)).mpr ?_
  have h1 : (q + 1) + k = (q + k) + 1 := by omega
  refine ⟨relCohomologyCast h1 (relSq k ({b₀} : Set (emSpace (n + 1))) (q + 1) y), ?_⟩
  have hstep :
      relCohomologyMap p (fun _ (h : p _ ∈ ({b₀} : Set (emSpace (n + 1)))) => h) ((q + 1) + k)
        (relSq k ({b₀} : Set (emSpace (n + 1))) (q + 1) y) =
      relSq k (p ⁻¹' ({b₀} : Set (emSpace (n + 1)))) (q + 1)
        (relCohomologyMap p (fun _ (h : p _ ∈ ({b₀} : Set (emSpace (n + 1)))) => h) (q + 1) y) :=
    hnat k p (fun _ h => h) (q + 1) y
  rw [relCohomologyMap_relCohomologyCast, hstep, hy, hcomm,
    relCohomologyCast_relCohomologyCast, relCohomologyCast_rfl,
    hS.natural k (iF.symm : C(p ⁻¹' ({b₀} : Set (emSpace (n + 1))), emSpace n)) q x]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.Basic

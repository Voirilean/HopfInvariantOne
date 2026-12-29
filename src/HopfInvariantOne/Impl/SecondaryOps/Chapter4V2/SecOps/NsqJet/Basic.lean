import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.Basic

/-!
# Jet form of the dual exactness for non-square cycles: assembly

This file assembles `HopfInvariantOne.Specs.SecOpsAlgSpan.JetExactnessOfNonSquare`
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Annals of Math. (2)
**72** (1960), §4.2 pp. 87–89, Lemma 2.2.1, dual form) from the four independent lemmas
proved by the split children of `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET`:

* `NsqJetKosz` : contractibility of the Koszul complex `(A*, ∂¹)`;
* `NsqJetFrob` : the divided-power / Frobenius calculus of the contractions `∂^k`;
* `NsqJetBase` : the case `J = 1` of the jet lifting statement;
* `NsqJetStep` : the induction step `J ↦ J + 1`.

The assembly is a plain induction on `J`.  Note that the induction is performed on the
*unrestricted* statement (the cycle `q` is not required to be a non-square), so the
hypothesis `¬ ∃ r, q = r ^ 2` of `JetExactnessOfNonSquare` is simply discarded.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- The unrestricted jet lifting statement at level `J`: every cycle `q ∈ A*_d` which is
annihilated by `∂_r` for `r + 2 ≤ J` and by `∂_J` admits a lift `P ∈ A*_{d + 2^J}` with
`∂_J P = q` which is annihilated by every contraction `∂^k` with `1 ≤ k < 2^J`. -/
private theorem jetAll (hc : DualCalc) (h : MonoCalc) (hk : NsqKosz) (hf : NsqFrob) :
    ∀ (J d : ℕ), 1 ≤ J → ∀ q : MilnorDual, q ∈ milnorDegreePiece d →
      (∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0) → dualPartial J q = 0 →
      ∃ P : MilnorDual, P ∈ milnorDegreePiece (d + 2 ^ J) ∧
        (∀ k : ℕ, 1 ≤ k → k < 2 ^ J → dualContraction k P = 0) ∧ dualPartial J P = q := by
  intro J
  induction J with
  | zero => intro d hJ; exact absurd hJ (by omega)
  | succ J ih =>
      intro d hJ q hqd hlow hJq
      by_cases hJ0 : J = 0
      · subst hJ0
        exact HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase.base hc h hk hf
          d q hqd (by simpa [dualPartial, pow_one] using hJq)
      · exact HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.step hc h hk hf
          J (by omega)
          (fun d' q' hqd' hlow' hJq' => ih d' (by omega) q' hqd' hlow' hJq') d q hqd hlow hJq

/-- Entry point claimed by the card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET`. -/
theorem ofMonoCalc (hc : DualCalc) (h : MonoCalc) : JetExactnessOfNonSquare := by
  have hk : NsqKosz :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz.koszul hc h
  have hf : NsqFrob :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob.frob hc h
  intro J d hJ q _ hqd hlow hJq
  exact jetAll hc h hk hf J d hJ q hqd hlow hJq

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet

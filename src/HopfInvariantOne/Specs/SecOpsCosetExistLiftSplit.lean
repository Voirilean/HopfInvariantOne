import HopfInvariantOne.Specs.SecOpsCosetExistSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_LIFT`

Decomposes `HomotopyFiberLiftStatement` (via `CosetExistLift/CoordLift.lean`) into two flat,
independent proof obligations on maps `|S| → emSpace q` (`q ≥ 1`):
1. `EMSkelCollapseStatement` (`M10M_SQFAM_COSET_EXIST_LIFT_SKEL`): every continuous map
   `h : |S| → emSpace q` is homotopic to a map sending the `(q - 1)`-skeleton of `|S|` to
   `emBasepoint q`.
2. `EMNullOfSkelTrivStatement` (`M10M_SQFAM_COSET_EXIST_LIFT_NULL`): every continuous map
   `h : |S| → emSpace q` that is constant `emBasepoint q` on the `(q - 1)`-skeleton of `|S|`
   and induces `0` on `H^q(|S|; ℤ₂)` is homotopic to `ContinuousMap.const _ (emBasepoint q)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_LIFT_SKEL`): every continuous map `h : |S| → emSpace q`
(`q ≥ 1`) is homotopic to a map sending the `(q - 1)`-skeleton of `|S|` to `emBasepoint q`. -/
def EMSkelCollapseStatement : Prop :=
  ∀ (S : SimpSet) (q : ℕ) (_hq : 1 ≤ q) (h : C(GeomReal S, emSpace q)),
    ∃ h' : C(GeomReal S, emSpace q),
      ContinuousMap.Homotopic h h' ∧
      ∀ (d : ℕ) (_hd : d < q) (σ : S.obj d) (t : StdSimplex d),
        h' (Quot.mk (GeomRealRel S) ⟨⟨d, σ⟩, t⟩) = emBasepoint q

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_LIFT_NULL`): every continuous map `h : |S| → emSpace q`
(`q ≥ 1`) that maps the `(q - 1)`-skeleton of `|S|` to `emBasepoint q` and induces `0` on
`H^q(|S|; ℤ₂)` is homotopic to `ContinuousMap.const _ (emBasepoint q)`. -/
def EMNullOfSkelTrivStatement : Prop :=
  ∀ (S : SimpSet) (q : ℕ) (_hq : 1 ≤ q) (ι : SingCohomology (emSpace q) q),
    geomRealUnitCohom (emSimpSet q) q ι = emFundSimpClass q →
    ∀ (h : C(GeomReal S, emSpace q)),
      (∀ (d : ℕ) (_hd : d < q) (σ : S.obj d) (t : StdSimplex d),
        h (Quot.mk (GeomRealRel S) ⟨⟨d, σ⟩, t⟩) = emBasepoint q) →
      cohomologyMap h q ι = 0 →
      ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q))

end HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit

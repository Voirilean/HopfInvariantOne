import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_CARTAN_LIFT_OBS`

Decomposes `KillDimQObstructionEM` into three independent flat proof obligations:
1. `GeomRealCellHEP` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_HEP`): homotopy extension from a single
   skeleton dimension `k` of `GeomReal S`.
2. `SimplexRelNullOfSphereNull` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_RELNULL`): upgrading a free
   nullhomotopy of `S^q → emSpace q` (`SphereNullhomotopicInEM`) to a rel-boundary nullhomotopy
   on `(Δ^q, ∂Δ^q)`.
3. `KillDimQCocycleWitness` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_COCYCLE`): constructing `(q - 1)`-cell
   self-homotopies that kill the `q`-dimensional obstruction cocycle on every `q`-simplex.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

/-- Child 1 (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_HEP`): homotopy extension from a single skeleton
dimension `k` of `GeomReal S`. Given `h : |S| → Y` constant at `y₀` on simplices of dimension `< k`
and compatible rel-boundary homotopies `g x : I × Δ^k → Y` on non-degenerate `k`-simplices, there is
a continuous homotopy `H : I × |S| → Y` extending `h` and `g` and staying constant `y₀` on simplices
of dimension `< k`. -/
def GeomRealCellHEP : Prop :=
  ∀ (S : SimpSet) {Y : Type} [TopologicalSpace Y] (k : ℕ) (y₀ : Y)
    (h : C(GeomReal S, Y)),
    (∀ (d : ℕ), d < k → ∀ (x : S.obj d) (t : StdSimplex d),
      h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = y₀) →
    ∀ (g : ∀ (x : S.obj k), ¬ IsDegenerate S x → C(unitInterval × StdSimplex k, Y)),
      (∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (t : StdSimplex k),
        g x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩)) →
      (∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (s : unitInterval) (t : StdSimplex k),
        (∃ i : Fin (k + 1), t.1 i = 0) → g x hx (s, t) = y₀) →
      ∃ H : C(unitInterval × GeomReal S, Y),
        (∀ y : GeomReal S, H (0, y) = h y) ∧
        (∀ (d : ℕ), d < k → ∀ (x : S.obj d) (t : StdSimplex d) (s : unitInterval),
          H (s, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = y₀) ∧
        (∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (s : unitInterval) (t : StdSimplex k),
          H (s, Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩) = g x hx (s, t))

/-- Child 2 (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_RELNULL`): assuming `SphereNullhomotopicInEM`, any
continuous map `f : Δ^q → emSpace q` (`q ≥ 1`) sending `∂Δ^q` to `emBasepoint q` whose induced map
`S^q → emSpace q` pulls back `ι_q` to `0` admits a nullhomotopy `I × Δ^q → emSpace q` to
`emBasepoint q` relative to `∂Δ^q`. -/
def SimplexRelNullOfSphereNull : Prop :=
  SphereNullhomotopicInEM →
  ∀ (q : ℕ), 1 ≤ q → ∀ (ι_q : SingCohomology (emSpace q) q),
    geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q →
    ∀ (f : C(StdSimplex q, emSpace q)),
      (∀ t : StdSimplex q, (∃ i : Fin (q + 1), t.1 i = 0) → f t = emBasepoint q) →
      (∀ fS : C(Sphere q, emSpace q),
        fS.comp (SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere q) = f →
        cohomologyMap fS q ι_q = 0) →
      ∃ H : C(unitInterval × StdSimplex q, emSpace q),
        (∀ t : StdSimplex q, H (0, t) = f t) ∧
        (∀ t : StdSimplex q, H (1, t) = emBasepoint q) ∧
        (∀ (s : unitInterval) (t : StdSimplex q),
          (∃ i : Fin (q + 1), t.1 i = 0) → H (s, t) = emBasepoint q)

/-- Child 3 (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_COCYCLE`): given `h : GeomReal S → emSpace q`
(`q ≥ 1`) constant `emBasepoint q` on `geomRealSkel S (q - 1)` with `cohomologyMap h q ι_q = 0`,
there exists a family of `(q - 1)`-cell self-homotopies `g` (constant `emBasepoint q` on
`∂(I × Δ^{q-1})`) such that for any homotopy `H : I × GeomReal S → emSpace q` extending `h` and `g`
(and constant on simplices of dimension `< q - 1`), the terminal map `H(1, -)` induces `0` on `H^q`
on every `q`-simplex `Δ^q → S^q → emSpace q`. -/
def KillDimQCocycleWitness : Prop :=
  ∀ (S : SimpSet) (q : ℕ), 1 ≤ q →
    ∀ (ι_q : SingCohomology (emSpace q) q),
      geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q →
      ∀ h : C(GeomReal S, emSpace q),
        (∀ y ∈ geomRealSkel S (q - 1), h y = emBasepoint q) →
        cohomologyMap h q ι_q = 0 →
        ∃ g : ∀ (x : S.obj (q - 1)), ¬ IsDegenerate S x →
            C(unitInterval × StdSimplex (q - 1), emSpace q),
          (∀ x hx t, g x hx (0, t) = emBasepoint q) ∧
          (∀ x hx t, g x hx (1, t) = emBasepoint q) ∧
          (∀ x hx s t, (∃ i : Fin ((q - 1) + 1), t.1 i = 0) →
            g x hx (s, t) = emBasepoint q) ∧
          (∀ H : C(unitInterval × GeomReal S, emSpace q),
            (∀ y, H (0, y) = h y) →
            (∀ d, d < q - 1 → ∀ (x : S.obj d) (t : StdSimplex d) (s : unitInterval),
              H (s, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint q) →
            (∀ (x : S.obj (q - 1)) (hx : ¬ IsDegenerate S x)
                (s : unitInterval) (t : StdSimplex (q - 1)),
              H (s, Quot.mk (GeomRealRel S) ⟨⟨q - 1, x⟩, t⟩) = g x hx (s, t)) →
            ∀ (x : S.obj q) (fS : C(Sphere q, emSpace q)),
              (∀ t : StdSimplex q,
                fS (SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere q t) =
                  H (1, Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, t⟩)) →
              cohomologyMap fS q ι_q = 0)

end HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit

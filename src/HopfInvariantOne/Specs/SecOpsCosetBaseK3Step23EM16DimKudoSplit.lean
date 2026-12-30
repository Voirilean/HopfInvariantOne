import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-!
# Split contracts for `M10M_STEP23_EM16_KUDO_SSS`

Separates Kudo's transgression stability theorem (`EMPathLoopKudoSerreSS`) into two independent
obligations:
1. `RelSteenrodSquaresConnecting` (`M10M_STEP23_EM16_KUDO_REL_SQ`): relative Steenrod squares on
   `RelSingCohomology X A n`, natural under maps of pairs and commuting with the connecting
   homomorphism `pairConnectingMap : H^q(A; ℤ₂) → H^{q+1}(X, A; ℤ₂)`.
2. `EMPathLoopSerreSSTransgressionChar` (`M10M_STEP23_EM16_KUDO_PATH_SSS`): existence of a
   `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` (`n ≥ 1`) accompanied by a fibration
   `p : E → emSpace (n + 1)` and fiber homeomorphism `emSpace n ≃ₜ p ⁻¹' {b₀}` characterizing
   `IsTransgressive ss q x` via `∃ y, p*(y) = δ(iF⁻¹*(x))`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-- Transport along a degree equality in relative singular cohomology. -/
noncomputable def relCohomologyCast {X : Type} [TopologicalSpace X] {A : Set X} {m n : ℕ}
    (h : m = n) : RelSingCohomology X A m → RelSingCohomology X A n :=
  fun x => h ▸ x

@[simp] lemma relCohomologyCast_rfl {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (x : RelSingCohomology X A n) :
    relCohomologyCast rfl x = x := rfl

lemma relCohomologyCast_relCohomologyCast {X : Type} [TopologicalSpace X] {A : Set X}
    {m n k : ℕ} (h1 : m = n) (h2 : n = k) (x : RelSingCohomology X A m) :
    relCohomologyCast h2 (relCohomologyCast h1 x) = relCohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma relCohomologyMap_relCohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    {m n : ℕ} (h : m = n) (y : RelSingCohomology Y B m) :
    relCohomologyMap f hf n (relCohomologyCast h y) =
      relCohomologyCast h (relCohomologyMap f hf m y) := by
  subst h; rfl

/-- Lift a singular simplex in `X` whose range lies in `A` to a singular simplex in `A`. -/
def pairLiftSimplex {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (σ : SingSimplex X n) (h : Set.range σ ⊆ A) : SingSimplex A n where
  toFun t := ⟨σ t, h ⟨t, rfl⟩⟩
  continuous_toFun := σ.continuous.subtype_mk (fun t => h ⟨t, rfl⟩)

lemma range_subtypeIncl_comp_pair {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (τ : SingSimplex A n) :
    Set.range ((subtypeIncl A).comp τ) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  exact (τ t).2

/-- Canonical `ℤ₂`-linear extension of a cochain on `A` to `X` by `0` outside `A`. -/
noncomputable def pairExtendCochain (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    SingCochain A n →ₗ[ZMod 2] SingCochain X n where
  toFun ψ σ :=
    if h : Set.range σ ⊆ A then ψ (pairLiftSimplex A σ h) else 0
  map_add' ψ₁ ψ₂ := by
    ext σ; by_cases h : Set.range σ ⊆ A <;> simp [h]
  map_smul' r ψ := by
    ext σ; by_cases h : Set.range σ ⊆ A <;> simp [h]

lemma pullback_pairExtendCochain (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ)
    (ψ : SingCochain A n) :
    cochainPullback (subtypeIncl A) n (pairExtendCochain X A n ψ) = ψ := by
  ext τ
  have h : Set.range ((subtypeIncl A).comp τ) ⊆ A := range_subtypeIncl_comp_pair A τ
  change (if h' : Set.range ((subtypeIncl A).comp τ) ⊆ A
    then ψ (pairLiftSimplex A ((subtypeIncl A).comp τ) h') else 0) = ψ τ
  rw [dif_pos h]
  congr 1

lemma mem_relSingCochain_iff_pullback_eq_zero' {X : Type} [TopologicalSpace X] (A : Set X)
    (n : ℕ) (φ : SingCochain X n) :
    φ ∈ RelSingCochain X A n ↔ cochainPullback (subtypeIncl A) n φ = 0 := by
  constructor
  · intro hφ; ext τ
    exact hφ ((subtypeIncl A).comp τ) (range_subtypeIncl_comp_pair A τ)
  · intro hφ σ hσ
    have h1 := congrFun hφ (pairLiftSimplex A σ hσ)
    have hcomp : (subtypeIncl A).comp (pairLiftSimplex A σ hσ) = σ := by ext t; rfl
    simpa [cochainPullback, hcomp] using h1

/-- Cocycle-level connecting homomorphism `ker δ^n_A → ker δ^{n+1}_{X,A}`. -/
noncomputable def pairConnectingCocycle (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.ker (coboundary A n) →ₗ[ZMod 2] LinearMap.ker (relCoboundary X A (n + 1)) where
  toFun ψ :=
    ⟨⟨coboundary X n (pairExtendCochain X A n ψ.1), by
        rw [mem_relSingCochain_iff_pullback_eq_zero', ← coboundary_pullback,
          pullback_pairExtendCochain]
        exact ψ.2⟩, by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (pairExtendCochain X A n ψ.1) = 0
      rw [coboundary_comp_coboundary]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; simp

/-- The connecting homomorphism `δ : H^n(A; ℤ₂) → H^{n+1}(X, A; ℤ₂)` of the pair `(X, A)`. -/
noncomputable def pairConnectingMap (X : Type) [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1)
  | 0 =>
      (Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A 0))).comp
        (pairConnectingCocycle X A 0)
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer A n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A (n + 1)))).comp
          (pairConnectingCocycle X A (n + 1)))
        (by
          rintro x ⟨α, rfl⟩
          change Submodule.Quotient.mk (pairConnectingCocycle X A (n + 1) (coboundaryToKer A n α)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          let γ : SingCochain X (n + 1) :=
            pairExtendCochain X A (n + 1) (coboundary A n α) -
              coboundary X n (pairExtendCochain X A n α)
          have hγ : γ ∈ RelSingCochain X A (n + 1) := by
            rw [mem_relSingCochain_iff_pullback_eq_zero']
            simp only [γ, map_sub, pullback_pairExtendCochain, ← coboundary_pullback, sub_self]
          refine ⟨⟨γ, hγ⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          change coboundary X (n + 1) γ =
            coboundary X (n + 1) (pairExtendCochain X A (n + 1) (coboundary A n α))
          simp only [γ, map_sub]
          have hdd : coboundary X (n + 1) (coboundary X n (pairExtendCochain X A n α)) = 0 := by
            change ((coboundary X (n + 1)).comp (coboundary X n)) (pairExtendCochain X A n α) = 0
            rw [coboundary_comp_coboundary]; rfl
          rw [hdd, sub_zero])

/-- Child 1 (`M10M_STEP23_EM16_KUDO_REL_SQ`):
Relative Steenrod squares on `RelSingCohomology X A n`, natural under maps of pairs and
commuting with the connecting homomorphism `pairConnectingMap`. -/
def RelSteenrodSquaresConnecting : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∃ relSq : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ),
      RelSingCohomology X A n → RelSingCohomology X A (n + k),
      (∀ (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
          {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
          (n : ℕ) (y : RelSingCohomology Y B n),
        relCohomologyMap f hf (n + k) (relSq k B n y) =
          relSq k A n (relCohomologyMap f hf n y)) ∧
      (∀ (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X)
          (q : ℕ) (x : SingCohomology A q),
        relSq k A (q + 1) (pairConnectingMap X A q x) =
          relCohomologyCast (by omega : (q + k) + 1 = (q + 1) + k)
            (pairConnectingMap X A (q + k) (S.sq k q x)))

/-- Child 2 (`M10M_STEP23_EM16_KUDO_PATH_SSS`):
Existence of a `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` (`n ≥ 1`) with a topological
fibration model `p : E → emSpace (n + 1)` and fiber homeomorphism `iF : emSpace n ≃ₜ p ⁻¹' {b₀}`
characterizing transgression via `p*(y) = δ(iF⁻¹*(x))`. -/
def EMPathLoopSerreSSTransgressionChar : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (ss : ContractibleSerreSS (emSpace (n + 1)) (emSpace n))
      (E : Type) (_ : TopologicalSpace E)
      (p : C(E, emSpace (n + 1))) (b₀ : emSpace (n + 1))
      (iF : Homeomorph (emSpace n) (p ⁻¹' ({b₀} : Set (emSpace (n + 1))))),
      ∀ (q : ℕ) (x : SingCohomology (emSpace n) q),
        IsTransgressive ss q x ↔
          ∃ y : RelSingCohomology (emSpace (n + 1)) ({b₀} : Set (emSpace (n + 1))) (q + 1),
            relCohomologyMap p (fun _ hx => hx) (q + 1) y =
              pairConnectingMap E (p ⁻¹' ({b₀} : Set (emSpace (n + 1)))) q
                (cohomologyMap (iF.symm : C(p ⁻¹' ({b₀} : Set (emSpace (n + 1))), emSpace n)) q x)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit

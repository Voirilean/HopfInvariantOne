import HopfInvariantOne.Specs.CohomologyBundles

/-!
# Long Exact Cohomology Sequence of a Pair `(X, A)` (Eilenberg–Steenrod Property 2)

Proves `HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle` for mod 2 singular
cohomology (`HopfInvariantOne.Specs.SingularCohomology`), following Eilenberg–Steenrod [15],
Ch. I, and Adams (1960), §1.1, p. 20.

## Proof Architecture

For any topological space `X` and subspace `A : Set X`, the restriction map
`i* = cochainPullback (subtypeIncl A) n : C^n(X; ℤ₂) → C^n(A; ℤ₂)` has:
1. Kernel equal to `RelSingCochain X A n` (`mem_relSingCochain_iff_pullback_eq_zero`);
2. A canonical linear right inverse `extendCochain X A n : C^n(A; ℤ₂) → C^n(X; ℤ₂)`
   extending a cochain on `A` by `0` on singular simplices whose image is not contained in `A`
   (`pullback_extendCochain`).

Thus `0 → C^n(X, A; ℤ₂) → C^n(X; ℤ₂) → C^n(A; ℤ₂) → 0` is a short exact sequence of cochain
complexes over `ℤ₂`. The connecting homomorphism `δ : H^n(A; ℤ₂) → H^{n+1}(X, A; ℤ₂)` is
defined via `extendCochain`, and the four exactness properties follow by standard diagram chase.
-/

namespace HopfInvariantOne.Impl.Cohomology.PairLES

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

/-- Lift a singular simplex `σ : Δⁿ → X` whose range lies in `A` to a singular simplex in `A`. -/
def liftSimplex {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (σ : SingSimplex X n) (h : Set.range σ ⊆ A) : SingSimplex A n where
  toFun t := ⟨σ t, h ⟨t, rfl⟩⟩
  continuous_toFun := σ.continuous.subtype_mk (fun t => h ⟨t, rfl⟩)

lemma subtypeIncl_comp_liftSimplex {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (σ : SingSimplex X n) (h : Set.range σ ⊆ A) :
    (subtypeIncl A).comp (liftSimplex A σ h) = σ := by
  ext t
  rfl

lemma range_subtypeIncl_comp {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (τ : SingSimplex A n) :
    Set.range ((subtypeIncl A).comp τ) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  exact (τ t).2

lemma liftSimplex_subtypeIncl_comp {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (τ : SingSimplex A n) (h : Set.range ((subtypeIncl A).comp τ) ⊆ A) :
    liftSimplex A ((subtypeIncl A).comp τ) h = τ := by
  ext t
  rfl

/-- Canonical `ℤ₂`-linear extension of a cochain on `A` to `X` by `0` on simplices not lying
in `A`. This is a section of `cochainPullback (subtypeIncl A) n`. -/
noncomputable def extendCochain (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    SingCochain A n →ₗ[ZMod 2] SingCochain X n where
  toFun ψ σ :=
    if h : Set.range σ ⊆ A then ψ (liftSimplex A σ h) else 0
  map_add' ψ₁ ψ₂ := by
    ext σ
    by_cases h : Set.range σ ⊆ A <;> simp [h]
  map_smul' r ψ := by
    ext σ
    by_cases h : Set.range σ ⊆ A <;> simp [h]

lemma pullback_extendCochain (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ)
    (ψ : SingCochain A n) :
    cochainPullback (subtypeIncl A) n (extendCochain X A n ψ) = ψ := by
  ext τ
  have h : Set.range ((subtypeIncl A).comp τ) ⊆ A := range_subtypeIncl_comp A τ
  change (if h' : Set.range ((subtypeIncl A).comp τ) ⊆ A
    then ψ (liftSimplex A ((subtypeIncl A).comp τ) h') else 0) = ψ τ
  rw [dif_pos h, liftSimplex_subtypeIncl_comp]

lemma mem_relSingCochain_iff_pullback_eq_zero {X : Type} [TopologicalSpace X] (A : Set X)
    (n : ℕ) (φ : SingCochain X n) :
    φ ∈ RelSingCochain X A n ↔ cochainPullback (subtypeIncl A) n φ = 0 := by
  constructor
  · intro hφ
    ext τ
    exact hφ ((subtypeIncl A).comp τ) (range_subtypeIncl_comp A τ)
  · intro hφ σ hσ
    have h1 := congrFun hφ (liftSimplex A σ hσ)
    simpa [cochainPullback, subtypeIncl_comp_liftSimplex] using h1

/-- Cocycle-level connecting homomorphism `ker δ^n_A → ker δ^{n+1}_{X,A}` sending a cocycle `ψ`
on `A` to `δ^n (extendCochain ψ)` viewed as a relative `(n+1)`-cocycle on `(X, A)`. -/
noncomputable def connectingCocycle (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.ker (coboundary A n) →ₗ[ZMod 2] LinearMap.ker (relCoboundary X A (n + 1)) where
  toFun ψ :=
    ⟨⟨coboundary X n (extendCochain X A n ψ.1), by
        rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback,
          pullback_extendCochain]
        exact ψ.2⟩, by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (extendCochain X A n ψ.1) = 0
      rw [coboundary_comp_coboundary]
      rfl⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; apply Subtype.ext
    simp
  map_smul' r ψ := by
    apply Subtype.ext; apply Subtype.ext
    simp

/-- The connecting homomorphism `δ : H^n(A; ℤ₂) → H^{n+1}(X, A; ℤ₂)` in the long exact
cohomology sequence of the pair `(X, A)`. -/
noncomputable def connectingMap (X : Type) [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1)
  | 0 =>
      (Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A 0))).comp
        (connectingCocycle X A 0)
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer A n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A (n + 1)))).comp
          (connectingCocycle X A (n + 1)))
        (by
          rintro x ⟨α, rfl⟩
          change Submodule.Quotient.mk (connectingCocycle X A (n + 1) (coboundaryToKer A n α)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          let γ : SingCochain X (n + 1) :=
            extendCochain X A (n + 1) (coboundary A n α) - coboundary X n (extendCochain X A n α)
          have hγ : γ ∈ RelSingCochain X A (n + 1) := by
            rw [mem_relSingCochain_iff_pullback_eq_zero]
            simp only [γ, map_sub, pullback_extendCochain, ← coboundary_pullback, sub_self]
          refine ⟨⟨γ, hγ⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          change coboundary X (n + 1) γ = coboundary X (n + 1) (extendCochain X A (n + 1) (coboundary A n α))
          simp only [γ, map_sub]
          have hdd : coboundary X (n + 1) (coboundary X n (extendCochain X A n α)) = 0 := by
            change ((coboundary X (n + 1)).comp (coboundary X n)) (extendCochain X A n α) = 0
            rw [coboundary_comp_coboundary]; rfl
          rw [hdd, sub_zero])

/-- Evaluating `connectingMap X A n` on any cocycle `ψ` using an arbitrary cochain lift `β` on `X`
with `i* β = ψ.1`: `δ [ψ]` is represented by the relative cocycle `δ β`. -/
lemma connectingMap_toCohomologyClass_eq_of_lift (X : Type) [TopologicalSpace X] (A : Set X)
    (n : ℕ) (ψ : LinearMap.ker (coboundary A n)) (β : SingCochain X n)
    (hβ : cochainPullback (subtypeIncl A) n β = ψ.1)
    (hrel : coboundary X n β ∈ RelSingCochain X A (n + 1))
    (hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n β, hrel⟩ = 0) :
    connectingMap X A n (toCohomologyClass n ψ) =
      Submodule.Quotient.mk (⟨⟨coboundary X n β, hrel⟩, hcocyc⟩ :
        LinearMap.ker (relCoboundary X A (n + 1))) := by
  have hmk :
      connectingMap X A n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle X A n ψ) := by
    cases n <;> rfl
  rw [hmk, Submodule.Quotient.eq]
  have hdiff : extendCochain X A n ψ.1 - β ∈ RelSingCochain X A n := by
    rw [mem_relSingCochain_iff_pullback_eq_zero, map_sub, pullback_extendCochain, hβ, sub_self]
  refine ⟨⟨extendCochain X A n ψ.1 - β, hdiff⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  change coboundary X n (extendCochain X A n ψ.1 - β) =
    coboundary X n (extendCochain X A n ψ.1) - coboundary X n β
  rw [map_sub]

/-- `j* : H^0(X, A; ℤ₂) → H^0(X; ℤ₂)` is injective. -/
lemma relToAbsMap_zero_injective (X : Type) [TopologicalSpace X] (A : Set X) :
    Function.Injective (relToAbsMap X A 0) := by
  intro φ ψ h
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun x : LinearMap.ker (coboundary X 0) => x.1) h

/-- Exactness at `H^n(X; ℤ₂)`: `range j* = ker i*`. -/
lemma range_relToAbsMap_eq_ker_pullback (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (relToAbsMap X A n) = LinearMap.ker (cohomologyMap (subtypeIncl A) n) := by
  cases n with
  | zero =>
      ext φ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z, rfl⟩
        apply Subtype.ext
        exact (mem_relSingCochain_iff_pullback_eq_zero A 0 z.1.1).mp z.1.2
      · intro hφ
        have hrel : φ.1 ∈ RelSingCochain X A 0 := by
          rw [mem_relSingCochain_iff_pullback_eq_zero]
          exact congrArg Subtype.val hφ
        refine ⟨⟨⟨φ.1, hrel⟩, Subtype.ext φ.2⟩, ?_⟩
        apply Subtype.ext; rfl
  | succ n =>
      ext x
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨y, hy⟩
          induction y using Submodule.Quotient.induction_on with
          | _ z =>
            rw [← hy]
            change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨0, ?_⟩
            apply Subtype.ext
            change coboundary A n 0 = cochainPullback (subtypeIncl A) (n + 1) z.1.1
            rw [map_zero, (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) z.1.1).mp z.1.2]
        · intro hφ
          change Submodule.Quotient.mk _ = 0 at hφ
          rw [Submodule.Quotient.mk_eq_zero] at hφ
          rcases hφ with ⟨α, hα⟩
          have hα' : coboundary A n α = cochainPullback (subtypeIncl A) (n + 1) φ.1 :=
            congrArg Subtype.val hα
          let φ' : SingCochain X (n + 1) := φ.1 - coboundary X n (extendCochain X A n α)
          have hrel : φ' ∈ RelSingCochain X A (n + 1) := by
            rw [mem_relSingCochain_iff_pullback_eq_zero]
            simp only [φ', map_sub, ← coboundary_pullback, pullback_extendCochain, hα', sub_self]
          have hcocyc : relCoboundary X A (n + 1) ⟨φ', hrel⟩ = 0 := by
            apply Subtype.ext
            change coboundary X (n + 1) (φ.1 - coboundary X n (extendCochain X A n α)) = 0
            rw [map_sub, φ.2]
            have hdd : coboundary X (n + 1) (coboundary X n (extendCochain X A n α)) = 0 := by
              change ((coboundary X (n + 1)).comp (coboundary X n)) (extendCochain X A n α) = 0
              rw [coboundary_comp_coboundary]; rfl
            rw [hdd, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨⟨φ', hrel⟩, hcocyc⟩, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          rw [Submodule.Quotient.eq]
          refine ⟨-extendCochain X A n α, ?_⟩
          apply Subtype.ext
          change coboundary X n (-extendCochain X A n α) = φ' - φ.1
          simp [φ']

/-- Exactness at `H^n(A; ℤ₂)`: `range i* = ker δ`. -/
lemma range_pullback_eq_ker_connectingMap (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (cohomologyMap (subtypeIncl A) n) = LinearMap.ker (connectingMap X A n) := by
  cases n with
  | zero =>
      ext ψ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨φ, rfl⟩
        have hrel : coboundary X 0 φ.1 ∈ RelSingCochain X A 1 := by
          rw [φ.2]; exact zero_mem _
        have hcocyc : relCoboundary X A 1 ⟨coboundary X 0 φ.1, hrel⟩ = 0 := by
          apply Subtype.ext
          change coboundary X 1 (coboundary X 0 φ.1) = 0
          rw [φ.2, map_zero]
        have h := connectingMap_toCohomologyClass_eq_of_lift X A 0
          (cohomologyMap (subtypeIncl A) 0 φ) φ.1 rfl hrel hcocyc
        change connectingMap X A 0 (cohomologyMap (subtypeIncl A) 0 φ) = _ at h
        rw [h, Submodule.Quotient.mk_eq_zero]
        refine ⟨0, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        change coboundary X 0 0 = coboundary X 0 φ.1
        rw [map_zero, φ.2]
      · intro hψ
        change Submodule.Quotient.mk (connectingCocycle X A 0 ψ) = 0 at hψ
        rw [Submodule.Quotient.mk_eq_zero] at hψ
        rcases hψ with ⟨γ, hγ⟩
        have hγ' : coboundary X 0 γ.1 = coboundary X 0 (extendCochain X A 0 ψ.1) :=
          congrArg (fun t => t.1.1) hγ
        let φ : SingCochain X 0 := extendCochain X A 0 ψ.1 - γ.1
        have hφ : coboundary X 0 φ = 0 := by
          simp only [φ, map_sub, hγ', sub_self]
        refine ⟨⟨φ, hφ⟩, ?_⟩
        apply Subtype.ext
        change cochainPullback (subtypeIncl A) 0 φ = ψ.1
        simp only [φ, map_sub, pullback_extendCochain,
          (mem_relSingCochain_iff_pullback_eq_zero A 0 γ.1).mp γ.2, sub_zero]
  | succ n =>
      ext y
      induction y using Submodule.Quotient.induction_on with
      | _ ψ =>
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨x, hx⟩
          induction x using Submodule.Quotient.induction_on with
          | _ φ =>
            rw [← hx]
            let ψ' : LinearMap.ker (coboundary A (n + 1)) :=
              ⟨cochainPullback (subtypeIncl A) (n + 1) φ.1, by
                change coboundary A (n + 1) (cochainPullback (subtypeIncl A) (n + 1) φ.1) = 0
                rw [coboundary_pullback, φ.2, map_zero]⟩
            have hrel : coboundary X (n + 1) φ.1 ∈ RelSingCochain X A (n + 2) := by
              rw [φ.2]; exact zero_mem _
            have hcocyc : relCoboundary X A (n + 2) ⟨coboundary X (n + 1) φ.1, hrel⟩ = 0 := by
              apply Subtype.ext
              change coboundary X (n + 2) (coboundary X (n + 1) φ.1) = 0
              rw [φ.2, map_zero]
            have h := connectingMap_toCohomologyClass_eq_of_lift X A (n + 1)
              ψ' φ.1 rfl hrel hcocyc
            change connectingMap X A (n + 1)
              (cohomologyMap (subtypeIncl A) (n + 1) (Submodule.Quotient.mk φ)) = _ at h
            rw [h, Submodule.Quotient.mk_eq_zero]
            refine ⟨0, ?_⟩
            apply Subtype.ext; apply Subtype.ext
            change coboundary X (n + 1) 0 = coboundary X (n + 1) φ.1
            rw [map_zero, φ.2]
        · intro hψ
          change Submodule.Quotient.mk (connectingCocycle X A (n + 1) ψ) = 0 at hψ
          rw [Submodule.Quotient.mk_eq_zero] at hψ
          rcases hψ with ⟨γ, hγ⟩
          have hγ' : coboundary X (n + 1) γ.1 = coboundary X (n + 1) (extendCochain X A (n + 1) ψ.1) :=
            congrArg (fun t => t.1.1) hγ
          let φ : SingCochain X (n + 1) := extendCochain X A (n + 1) ψ.1 - γ.1
          have hφ : coboundary X (n + 1) φ = 0 := by
            simp only [φ, map_sub, hγ', sub_self]
          refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
          congr 1
          apply Subtype.ext
          change cochainPullback (subtypeIncl A) (n + 1) φ = ψ.1
          simp only [φ, map_sub, pullback_extendCochain,
            (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) γ.1).mp γ.2, sub_zero]

/-- Exactness at `H^{n+1}(X, A; ℤ₂)`: `range δ = ker j*`. -/
lemma range_connectingMap_eq_ker_relToAbsMap (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (connectingMap X A n) = LinearMap.ker (relToAbsMap X A (n + 1)) := by
  ext zq
  induction zq using Submodule.Quotient.induction_on with
  | _ z =>
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      have hvanish : ∀ ψ : LinearMap.ker (coboundary A n),
          relToAbsMap X A (n + 1) (connectingMap X A n (toCohomologyClass n ψ)) = 0 := by
        intro ψ
        have hmk : connectingMap X A n (toCohomologyClass n ψ) =
            Submodule.Quotient.mk (connectingCocycle X A n ψ) := by
          cases n <;> rfl
        rw [hmk]
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨extendCochain X A n ψ.1, by apply Subtype.ext; rfl⟩
      cases n with
      | zero => exact hvanish y
      | succ n =>
          induction y using Submodule.Quotient.induction_on with
          | _ ψ => exact hvanish ψ
    · intro hz
      change Submodule.Quotient.mk _ = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨β, hβ⟩
      have hβ' : coboundary X n β = z.1.1 := congrArg Subtype.val hβ
      let ψ : SingCochain A n := cochainPullback (subtypeIncl A) n β
      have hψ : coboundary A n ψ = 0 := by
        dsimp only [ψ]
        rw [coboundary_pullback, hβ']
        exact (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) z.1.1).mp z.1.2
      let ψ_ker : LinearMap.ker (coboundary A n) := ⟨ψ, hψ⟩
      have hrel : coboundary X n β ∈ RelSingCochain X A (n + 1) := by
        rw [hβ']; exact z.1.2
      have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n β, hrel⟩ = 0 := by
        apply Subtype.ext
        change coboundary X (n + 1) (coboundary X n β) = 0
        rw [hβ']
        exact congrArg Subtype.val z.2
      refine ⟨toCohomologyClass n ψ_ker, ?_⟩
      rw [connectingMap_toCohomologyClass_eq_of_lift X A n ψ_ker β rfl hrel hcocyc]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      exact hβ'

/-- Card `M3B` contract: the long exact cohomology sequence bundle for mod 2 singular
cohomology of a pair `(X, A)` (Eilenberg–Steenrod property 2; Adams 1960, §1.1, p. 20, [15]). -/
theorem bundle : PairExactnessBundle where
  long_exact_sequence_pair :=
    ⟨connectingMap, fun X _ A =>
      ⟨relToAbsMap_zero_injective X A, fun n =>
        ⟨range_relToAbsMap_eq_ker_pullback X A n,
         range_pullback_eq_ker_connectingMap X A n,
         range_connectingMap_eq_ker_relToAbsMap X A n⟩⟩⟩

end HopfInvariantOne.Impl.Cohomology.PairLES

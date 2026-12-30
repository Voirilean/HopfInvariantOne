import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main

/-!
# Natural Long Exact Cohomology Sequence of a Topological Triple `(X, A, C)`

Proves `TripleLESStatement` (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_TRIPLE`) by defining
the connecting homomorphism `δ : H^n(A, C; ℤ₂) → H^{n+1}(X, A; ℤ₂)` as
`(connectingMap X A n).comp (relToAbsMap (↥A) (tripleSubSet A C) n)` using
`HopfInvariantOne.Impl.Cohomology.PairLES.connectingMap`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Impl.Cohomology.PairLES

/-- Extending a relative cochain on `(A, C)` by zero outside `A` yields a relative cochain on
`(X, C)` whenever `C ⊆ A`. -/
private lemma extendCochain_mem_relSingCochain
    {X : Type} [TopologicalSpace X] {A C : Set X} (hCA : C ⊆ A) (n : ℕ)
    (φ : RelSingCochain (↥A) (tripleSubSet A C) n) :
    extendCochain X A n φ.1 ∈ RelSingCochain X C n := by
  intro σ hσ
  have hA : Set.range σ ⊆ A := hσ.trans hCA
  simp only [extendCochain, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hA]
  apply φ.2
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨t, rfl⟩

/-- The connecting homomorphism `δ : H^n(A, C; ℤ₂) → H^{n+1}(X, A; ℤ₂)` of the triple `(X, A, C)`. -/
private noncomputable def tripleConnectingMap
    (X : Type) [TopologicalSpace X] (A C : Set X) (_hCA : C ⊆ A) (n : ℕ) :
    RelSingCohomology (↥A) (tripleSubSet A C) n →ₗ[ZMod 2] RelSingCohomology X A (n + 1) :=
  (connectingMap X A n).comp (relToAbsMap (↥A) (tripleSubSet A C) n)

/-- Degree-0 injectivity: `j* : H^0(X, A; ℤ₂) → H^0(X, C; ℤ₂)` is injective. -/
private lemma triple_zero_injective
    (X : Type) [TopologicalSpace X] (A C : Set X) (hCA : C ⊆ A) :
    Function.Injective (relCohomologyMap (ContinuousMap.id X) hCA 0) := by
  intro φ ψ h
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun z : RelSingCohomology X C 0 => z.1.1) h

/-- Exactness at `H^n(X, C; ℤ₂)`: `range j* = ker i*`. -/
private lemma triple_range_j_eq_ker_i
    (X : Type) [TopologicalSpace X] (A C : Set X) (hCA : C ⊆ A) (n : ℕ) :
    LinearMap.range (relCohomologyMap (ContinuousMap.id X) hCA n) =
      LinearMap.ker (relCohomologyMap (subtypeIncl A) (fun _ h => h) n) := by
  cases n with
  | zero =>
      ext φ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z, rfl⟩
        apply Subtype.ext; apply Subtype.ext
        exact (mem_relSingCochain_iff_pullback_eq_zero A 0 z.1.1).mp z.1.2
      · intro hφ
        have hrel : φ.1.1 ∈ RelSingCochain X A 0 := by
          rw [mem_relSingCochain_iff_pullback_eq_zero]
          exact congrArg (fun z : RelSingCohomology (↥A) (tripleSubSet A C) 0 => z.1.1) hφ
        have hcocyc : relCoboundary X A 0 ⟨φ.1.1, hrel⟩ = 0 := by
          apply Subtype.ext
          have hφ0 : coboundary X 0 φ.1.1 = 0 := congrArg Subtype.val φ.2
          exact hφ0
        refine ⟨⟨⟨φ.1.1, hrel⟩, hcocyc⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; rfl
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
            apply Subtype.ext; apply Subtype.ext
            change coboundary (↥A) n 0 = cochainPullback (subtypeIncl A) (n + 1) z.1.1
            rw [map_zero, (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) z.1.1).mp z.1.2]
        · intro hφ
          change Submodule.Quotient.mk _ = 0 at hφ
          rw [Submodule.Quotient.mk_eq_zero] at hφ
          rcases hφ with ⟨α, hα⟩
          have hα' : coboundary (↥A) n α.1 = cochainPullback (subtypeIncl A) (n + 1) φ.1.1 :=
            congrArg (fun t => t.1.1) hα
          let φ' : SingCochain X (n + 1) := φ.1.1 - coboundary X n (extendCochain X A n α.1)
          have hrel : φ' ∈ RelSingCochain X A (n + 1) := by
            rw [mem_relSingCochain_iff_pullback_eq_zero]
            simp only [φ', map_sub, ← coboundary_pullback, pullback_extendCochain, hα', sub_self]
          have hcocyc : relCoboundary X A (n + 1) ⟨φ', hrel⟩ = 0 := by
            apply Subtype.ext
            change coboundary X (n + 1) (φ.1.1 - coboundary X n (extendCochain X A n α.1)) = 0
            have hφ0 : coboundary X (n + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
            rw [map_sub, hφ0]
            have hdd : coboundary X (n + 1) (coboundary X n (extendCochain X A n α.1)) = 0 := by
              change ((coboundary X (n + 1)).comp (coboundary X n)) (extendCochain X A n α.1) = 0
              simp [coboundary_comp_coboundary]
            rw [hdd, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨⟨φ', hrel⟩, hcocyc⟩, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          rw [Submodule.Quotient.eq]
          refine ⟨⟨-extendCochain X A n α.1,
            neg_mem (extendCochain_mem_relSingCochain hCA n α)⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          change coboundary X n (-extendCochain X A n α.1) = φ' - φ.1.1
          simp [φ']

/-- Exactness at `H^n(A, C; ℤ₂)`: `range i* = ker δ`. -/
private lemma triple_range_i_eq_ker_δ
    (X : Type) [TopologicalSpace X] (A C : Set X) (hCA : C ⊆ A) (n : ℕ) :
    LinearMap.range (relCohomologyMap (subtypeIncl A) (fun _ h => h) n) =
      LinearMap.ker (tripleConnectingMap X A C hCA n) := by
  have hrel_comm : ∀ (z : RelSingCohomology X C n),
      relToAbsMap (↥A) (tripleSubSet A C) n
        (relCohomologyMap (subtypeIncl A) (fun _ h => h) n z) =
      cohomologyMap (subtypeIncl A) n (relToAbsMap X C n z) := by
    intro z
    cases n with
    | zero => apply Subtype.ext; rfl
    | succ n =>
        induction z using Submodule.Quotient.induction_on with
        | _ φ => rfl
  cases n with
  | zero =>
      ext ψ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨φ, rfl⟩
        change connectingMap X A 0
          (relToAbsMap (↥A) (tripleSubSet A C) 0
            (relCohomologyMap (subtypeIncl A) (fun _ h => h) 0 φ)) = 0
        rw [hrel_comm φ]
        have hmem : cohomologyMap (subtypeIncl A) 0 (relToAbsMap X C 0 φ) ∈
            LinearMap.ker (connectingMap X A 0) := by
          rw [← range_pullback_eq_ker_connectingMap X A 0]
          exact ⟨relToAbsMap X C 0 φ, rfl⟩
        exact hmem
      · intro hψ
        change Submodule.Quotient.mk
          (connectingCocycle X A 0 (relToAbsMap (↥A) (tripleSubSet A C) 0 ψ)) = 0 at hψ
        rw [Submodule.Quotient.mk_eq_zero] at hψ
        rcases hψ with ⟨γ, hγ⟩
        have hγ' : coboundary X 0 γ.1 = coboundary X 0 (extendCochain X A 0 ψ.1.1) :=
          congrArg (fun t => t.1.1) hγ
        let φ : SingCochain X 0 := extendCochain X A 0 ψ.1.1 - γ.1
        have hφ_rel : φ ∈ RelSingCochain X C 0 := by
          apply sub_mem (extendCochain_mem_relSingCochain hCA 0 ψ.1)
          intro σ hσ
          exact γ.2 σ (hσ.trans hCA)
        have hφ : relCoboundary X C 0 ⟨φ, hφ_rel⟩ = 0 := by
          apply Subtype.ext
          change coboundary X 0 φ = 0
          simp only [φ, map_sub, hγ', sub_self]
        refine ⟨⟨⟨φ, hφ_rel⟩, hφ⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        change cochainPullback (subtypeIncl A) 0 φ = ψ.1.1
        simp only [φ, map_sub, pullback_extendCochain,
          (mem_relSingCochain_iff_pullback_eq_zero A 0 γ.1).mp γ.2, sub_zero]
  | succ n =>
      ext y
      induction y using Submodule.Quotient.induction_on with
      | _ ψ =>
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨x, hx⟩
          rw [← hx]
          change connectingMap X A (n + 1)
            (relToAbsMap (↥A) (tripleSubSet A C) (n + 1)
              (relCohomologyMap (subtypeIncl A) (fun _ h => h) (n + 1) x)) = 0
          rw [hrel_comm x]
          have hmem : cohomologyMap (subtypeIncl A) (n + 1) (relToAbsMap X C (n + 1) x) ∈
              LinearMap.ker (connectingMap X A (n + 1)) := by
            rw [← range_pullback_eq_ker_connectingMap X A (n + 1)]
            exact ⟨relToAbsMap X C (n + 1) x, rfl⟩
          exact hmem
        · intro hψ
          change Submodule.Quotient.mk
            (connectingCocycle X A (n + 1) ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩) = 0 at hψ
          rw [Submodule.Quotient.mk_eq_zero] at hψ
          rcases hψ with ⟨γ, hγ⟩
          have hγ' : coboundary X (n + 1) γ.1 =
              coboundary X (n + 1) (extendCochain X A (n + 1) ψ.1.1) :=
            congrArg (fun t => t.1.1) hγ
          let φ : SingCochain X (n + 1) := extendCochain X A (n + 1) ψ.1.1 - γ.1
          have hφ_rel : φ ∈ RelSingCochain X C (n + 1) := by
            apply sub_mem (extendCochain_mem_relSingCochain hCA (n + 1) ψ.1)
            intro σ hσ
            exact γ.2 σ (hσ.trans hCA)
          have hφ : relCoboundary X C (n + 1) ⟨φ, hφ_rel⟩ = 0 := by
            apply Subtype.ext
            change coboundary X (n + 1) φ = 0
            simp only [φ, map_sub, hγ', sub_self]
          refine ⟨Submodule.Quotient.mk ⟨⟨φ, hφ_rel⟩, hφ⟩, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
          congr 1
          apply Subtype.ext; apply Subtype.ext
          change cochainPullback (subtypeIncl A) (n + 1) φ = ψ.1.1
          simp only [φ, map_sub, pullback_extendCochain,
            (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) γ.1).mp γ.2, sub_zero]

/-- Exactness at `H^{n+1}(X, A; ℤ₂)`: `range δ = ker j*`. -/
private lemma triple_range_δ_eq_ker_j
    (X : Type) [TopologicalSpace X] (A C : Set X) (hCA : C ⊆ A) (n : ℕ) :
    LinearMap.range (tripleConnectingMap X A C hCA n) =
      LinearMap.ker (relCohomologyMap (ContinuousMap.id X) hCA (n + 1)) := by
  ext zq
  induction zq using Submodule.Quotient.induction_on with
  | _ z =>
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      have hvanish : ∀ (ψ : LinearMap.ker (relCoboundary (↥A) (tripleSubSet A C) n)),
          relCohomologyMap (ContinuousMap.id X) hCA (n + 1)
            (connectingMap X A n (toCohomologyClass n ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩)) = 0 := by
        intro ψ
        have hmk : connectingMap X A n (toCohomologyClass n ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩) =
            Submodule.Quotient.mk (connectingCocycle X A n ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩) := by
          cases n <;> rfl
        rw [hmk]
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨extendCochain X A n ψ.1.1, extendCochain_mem_relSingCochain hCA n ψ.1⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; rfl
      cases n with
      | zero => exact hvanish y
      | succ n =>
          induction y using Submodule.Quotient.induction_on with
          | _ ψ => exact hvanish ψ
    · intro hz
      change Submodule.Quotient.mk _ = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨β, hβ⟩
      have hβ' : coboundary X n β.1 = z.1.1 := congrArg (fun t => t.1.1) hβ
      let ψ : SingCochain (↥A) n := cochainPullback (subtypeIncl A) n β.1
      have hψ_rel : ψ ∈ RelSingCochain (↥A) (tripleSubSet A C) n := by
        intro σ hσ
        apply β.2
        rintro _ ⟨t, rfl⟩
        exact hσ ⟨t, rfl⟩
      have hψ : relCoboundary (↥A) (tripleSubSet A C) n ⟨ψ, hψ_rel⟩ = 0 := by
        apply Subtype.ext
        change coboundary (↥A) n ψ = 0
        dsimp only [ψ]
        rw [coboundary_pullback, hβ']
        exact (mem_relSingCochain_iff_pullback_eq_zero A (n + 1) z.1.1).mp z.1.2
      let ψ_ker : LinearMap.ker (relCoboundary (↥A) (tripleSubSet A C) n) := ⟨⟨ψ, hψ_rel⟩, hψ⟩
      let ψ_abs : LinearMap.ker (coboundary (↥A) n) := ⟨ψ, congrArg Subtype.val hψ⟩
      have hrel : coboundary X n β.1 ∈ RelSingCochain X A (n + 1) := by
        rw [hβ']; exact z.1.2
      have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n β.1, hrel⟩ = 0 := by
        apply Subtype.ext
        change coboundary X (n + 1) (coboundary X n β.1) = 0
        rw [hβ']
        exact congrArg Subtype.val z.2
      have hlift := connectingMap_toCohomologyClass_eq_of_lift X A n ψ_abs β.1 rfl hrel hcocyc
      cases n with
      | zero =>
          refine ⟨ψ_ker, ?_⟩
          change connectingMap X A 0 (toCohomologyClass 0 ψ_abs) = _
          rw [hlift]
          congr 1; apply Subtype.ext; apply Subtype.ext; exact hβ'
      | succ n =>
          refine ⟨Submodule.Quotient.mk ψ_ker, ?_⟩
          change connectingMap X A (n + 1) (toCohomologyClass (n + 1) ψ_abs) = _
          rw [hlift]
          congr 1; apply Subtype.ext; apply Subtype.ext; exact hβ'

/-- Naturality of `tripleConnectingMap` under any continuous map of triples `f : (X, A₁, C₁) → (Y, A₂, C₂)`. -/
private lemma triple_connectingMap_natural
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (A₁ C₁ : Set X) (hCA₁ : C₁ ⊆ A₁) (A₂ C₂ : Set Y) (hCA₂ : C₂ ⊆ A₂)
    (f : C(X, Y)) (hfA : Set.MapsTo f A₁ A₂) (hfC : Set.MapsTo f C₁ C₂)
    (n : ℕ) (x : RelSingCohomology (↥A₂) (tripleSubSet A₂ C₂) n) :
    let fA : C(↥A₁, ↥A₂) :=
      ⟨fun a => ⟨f a.1, hfA a.2⟩,
       (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    relCohomologyMap f hfA (n + 1) (tripleConnectingMap Y A₂ C₂ hCA₂ n x) =
      tripleConnectingMap X A₁ C₁ hCA₁ n (relCohomologyMap fA (fun _ ha => hfC ha) n x) := by
  intro fA
  have hcocycle_nat :
      ∀ (ψ : LinearMap.ker (relCoboundary (↥A₂) (tripleSubSet A₂ C₂) n)),
        let ψ_abs : LinearMap.ker (coboundary (↥A₂) n) := ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩
        let ψ₁_abs : LinearMap.ker (coboundary (↥A₁) n) :=
          ⟨cochainPullback fA n ψ.1.1, by
            change coboundary (↥A₁) n (cochainPullback fA n ψ.1.1) = 0
            have hψ0 : coboundary (↥A₂) n ψ.1.1 = 0 := congrArg Subtype.val ψ.2
            rw [coboundary_pullback, hψ0, map_zero]⟩
        relCohomologyMap f hfA (n + 1) (connectingMap Y A₂ n (toCohomologyClass n ψ_abs)) =
          connectingMap X A₁ n (toCohomologyClass n ψ₁_abs) := by
    intro ψ ψ_abs ψ₁_abs
    have hmk : connectingMap Y A₂ n (toCohomologyClass n ψ_abs) =
        Submodule.Quotient.mk (connectingCocycle Y A₂ n ψ_abs) := by
      cases n <;> rfl
    rw [hmk]
    let β : SingCochain X n := cochainPullback f n (extendCochain Y A₂ n ψ.1.1)
    have hβ : cochainPullback (subtypeIncl A₁) n β = ψ₁_abs.1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A₁).comp τ) = (subtypeIncl A₂).comp (fA.comp τ) := by
        ext t; rfl
      change extendCochain Y A₂ n ψ.1.1 (f.comp ((subtypeIncl A₁).comp τ)) =
        ψ.1.1 (fA.comp τ)
      rw [hcomp]
      exact congrFun (pullback_extendCochain Y A₂ n ψ.1.1) (fA.comp τ)
    have hrel : coboundary X n β ∈ RelSingCochain X A₁ (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ]
      exact ψ₁_abs.2
    have hcocyc : relCoboundary X A₁ (n + 1) ⟨coboundary X n β, hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) β = 0
      simp [coboundary_comp_coboundary]
    rw [connectingMap_toCohomologyClass_eq_of_lift X A₁ n ψ₁_abs β hβ hrel hcocyc]
    rfl
  cases n with
  | zero => exact hcocycle_nat x
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ ψ => exact hcocycle_nat ψ

/-- Main theorem for card `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_TRIPLE`. -/
theorem tripleLES : TripleLESStatement :=
  ⟨tripleConnectingMap,
   fun X _ A C hCA =>
     ⟨triple_zero_injective X A C hCA, fun n =>
       ⟨triple_range_j_eq_ker_i X A C hCA n,
        triple_range_i_eq_ker_δ X A C hCA n,
        triple_range_δ_eq_ker_j X A C hCA n⟩⟩,
   triple_connectingMap_natural⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic

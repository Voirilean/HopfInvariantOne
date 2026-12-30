import HopfInvariantOne.Specs.SingularCohomology

/-!
# Fat geometric realization `DeltaReal X` of the singular Δ-set of `X`

Constructs the fat geometric realization `DeltaReal X` as the quotient of
`∐_{q, σ : Δ^q → X} Δ^q` by the face gluing relations `(q, σ ∘ faceMap i, t) ~ (q + 1, σ, faceMap i t)`,
together with the evaluation map `deltaRealEval X : C(DeltaReal X, X)`, canonical simplex lifts
`deltaRealLift X q σ : C(StdSimplex q, DeltaReal X)`, and an explicit cochain-level left inverse
proving `Function.Injective (cohomologyMap (deltaRealEval X) n)` for all `n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology

/-- Wrapper endowing any index type with the discrete topology. -/
structure DiscreteIdx (α : Type*) where
  val : α

instance instTopologicalSpaceDiscreteIdx (α : Type*) : TopologicalSpace (DiscreteIdx α) := ⊥

instance instDiscreteTopologyDiscreteIdx (α : Type*) : DiscreteTopology (DiscreteIdx α) := ⟨rfl⟩

/-- Pre-quotient space `Σ q, DiscreteIdx (SingSimplex X q) × StdSimplex q`. -/
abbrev DeltaRealPre (X : Type) [TopologicalSpace X] : Type :=
  Σ (q : ℕ), DiscreteIdx (SingSimplex X q) × StdSimplex q

/-- Elementary face gluing relation on `DeltaRealPre X`. -/
inductive DeltaRealRel (X : Type) [TopologicalSpace X] :
    DeltaRealPre X → DeltaRealPre X → Prop
  | face (q : ℕ) (σ : SingSimplex X (q + 1)) (i : Fin (q + 2)) (t : StdSimplex q) :
      DeltaRealRel X
        ⟨q, ⟨σ.comp (faceMap i)⟩, t⟩
        ⟨q + 1, ⟨σ⟩, faceMap i t⟩

/-- Fat geometric realization of the singular Δ-set of `X`. -/
def DeltaReal (X : Type) [TopologicalSpace X] : Type :=
  Quot (DeltaRealRel X)

instance instTopologicalSpaceDeltaReal (X : Type) [TopologicalSpace X] :
    TopologicalSpace (DeltaReal X) :=
  inferInstanceAs (TopologicalSpace (Quot (DeltaRealRel X)))

/-- Canonical evaluation map `DeltaReal X → X`, sending `[(q, σ, t)] ↦ σ t`. -/
noncomputable def deltaRealEval (X : Type) [TopologicalSpace X] : C(DeltaReal X, X) where
  toFun := Quot.lift (fun p : DeltaRealPre X => p.2.1.val p.2.2) (by
    intro a b h
    cases h with
    | face q σ i t => rfl)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_sigma (fun q => ?_)
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨σ⟩, t⟩
    have hopen : IsOpen ({DiscreteIdx.mk σ} ×ˢ (Set.univ : Set (StdSimplex q))) :=
      (isOpen_discrete _).prod isOpen_univ
    have hcont : ContinuousOn (fun p : DiscreteIdx (SingSimplex X q) × StdSimplex q => p.1.val p.2)
        ({DiscreteIdx.mk σ} ×ˢ Set.univ) := by
      refine (σ.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨⟨σ'⟩, t'⟩ ⟨hσ', _⟩
      have hEq : σ' = σ := congrArg DiscreteIdx.val (Set.mem_singleton_iff.mp hσ')
      subst hEq
      rfl
    exact hcont.continuousAt (hopen.mem_nhds ⟨Set.mem_singleton _, Set.mem_univ _⟩)

/-- Canonical lift of a singular `q`-simplex `σ : Δ^q → X` to `Δ^q → DeltaReal X`. -/
noncomputable def deltaRealLift (X : Type) [TopologicalSpace X] (q : ℕ) (σ : SingSimplex X q) :
    SingSimplex (DeltaReal X) q where
  toFun t := Quot.mk (DeltaRealRel X) ⟨q, ⟨σ⟩, t⟩
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prod_mk continuous_id))

lemma deltaRealEval_comp_lift (X : Type) [TopologicalSpace X] (q : ℕ) (σ : SingSimplex X q) :
    (deltaRealEval X).comp (deltaRealLift X q σ) = σ := by
  ext t
  rfl

lemma deltaRealLift_comp_faceMap (X : Type) [TopologicalSpace X] (q : ℕ)
    (σ : SingSimplex X (q + 1)) (i : Fin (q + 2)) :
    (deltaRealLift X (q + 1) σ).comp (faceMap i) =
      deltaRealLift X q (σ.comp (faceMap i)) := by
  ext t
  exact (Quot.sound (DeltaRealRel.face q σ i t)).symm

/-- Cochain-level left inverse `C^n(DeltaReal X; ℤ₂) → C^n(X; ℤ₂)` to `deltaRealEval X`. -/
noncomputable def deltaRealRetractCochain (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingCochain (DeltaReal X) n →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := φ (deltaRealLift X n σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma deltaRealRetractCochain_coboundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain (DeltaReal X) n) :
    coboundary X n (deltaRealRetractCochain X n φ) =
      deltaRealRetractCochain X (n + 1) (coboundary (DeltaReal X) n φ) := by
  ext σ
  simp only [coboundary, deltaRealRetractCochain, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deltaRealLift_comp_faceMap]

lemma deltaRealRetractCochain_pullback (X : Type) [TopologicalSpace X] (n : ℕ)
    (ψ : SingCochain X n) :
    deltaRealRetractCochain X n (cochainPullback (deltaRealEval X) n ψ) = ψ := by
  ext σ
  change ψ ((deltaRealEval X).comp (deltaRealLift X n σ)) = ψ σ
  rw [deltaRealEval_comp_lift]

/-- Induced cohomology retraction `H^n(DeltaReal X; ℤ₂) → H^n(X; ℤ₂)`. -/
noncomputable def deltaRealRetractCohom (X : Type) [TopologicalSpace X] :
    ∀ n : ℕ, SingCohomology (DeltaReal X) n →ₗ[ZMod 2] SingCohomology X n
  | 0 =>
      { toFun := fun φ => ⟨deltaRealRetractCochain X 0 φ.1, by
          change coboundary X 0 (deltaRealRetractCochain X 0 φ.1) = 0
          rw [deltaRealRetractCochain_coboundary, φ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer (DeltaReal X) n))
        ((toCohomologyClass (n + 1)).comp
          ({ toFun := fun φ => ⟨deltaRealRetractCochain X (n + 1) φ.1, by
              change coboundary X (n + 1) (deltaRealRetractCochain X (n + 1) φ.1) = 0
              rw [deltaRealRetractCochain_coboundary, φ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (coboundary (DeltaReal X) (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (coboundary X (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨deltaRealRetractCochain X n ψ, ?_⟩
          apply Subtype.ext
          exact deltaRealRetractCochain_coboundary X n ψ)

lemma deltaRealRetractCohom_comp_eval (X : Type) [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    deltaRealRetractCohom X n (cohomologyMap (deltaRealEval X) n x) = x := by
  cases n with
  | zero =>
    apply Subtype.ext
    exact deltaRealRetractCochain_pullback X 0 x.1
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | H φ =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
      congr 1

/-- `deltaRealEval X : DeltaReal X → X` induces an injection on mod 2 singular cohomology
in every degree `n`. -/
theorem deltaRealEval_cohomologyMap_injective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Injective (cohomologyMap (deltaRealEval X) n) := by
  intro x y hxy
  have := congrArg (deltaRealRetractCohom X n) hxy
  simpa [deltaRealRetractCohom_comp_eval] using this

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

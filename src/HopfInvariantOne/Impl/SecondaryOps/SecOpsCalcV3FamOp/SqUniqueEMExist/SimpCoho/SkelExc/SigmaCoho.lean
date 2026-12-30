import Mathlib.Topology.Connected.PathConnected
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Main

/-!
# Disjoint-Union Additivity & Functoriality for `RelSingCohomology`

Proves:
1. `PreconnectedSpace (StdSimplex m)` via straight-line paths.
2. Disjoint-union additivity: the pullback along summand inclusions
   `RelSingCohomology (Σ i, X i) { p | p.2 ∈ A p.1 } m → Π i, RelSingCohomology (X i) (A i) m`
   is bijective.
3. Functoriality and compatibility lemmas for `relCohomologyMap` and `thickenMap`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

/-- Base vertex `e₀` of `StdSimplex m`. -/
def stdSimplexVertex0 (m : ℕ) : StdSimplex m :=
  ⟨fun (i : Fin (m + 1)) => if i = 0 then (1 : NNReal) else 0, by
    show ∑ i : Fin (m + 1), (if i = 0 then (1 : NNReal) else 0) = 1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩

/-- Every standard topological `m`-simplex is path-connected (hence preconnected). -/
instance instPreconnectedSpaceStdSimplex (m : ℕ) : PreconnectedSpace (StdSimplex m) := by
  have hpc : IsPathConnected (Set.univ : Set (StdSimplex m)) := by
    let v0 : StdSimplex m := stdSimplexVertex0 m
    refine ⟨v0, Set.mem_univ _, fun {t} _ => ?_⟩
    refine ⟨{
      toFun := fun s =>
        ⟨fun (i : Fin (m + 1)) =>
            Real.toNNReal (1 - (s : ℝ)) * v0.1 i + Real.toNNReal (s : ℝ) * t.1 i, by
          show ∑ i : Fin (m + 1), _ = 1
          have hv0 : ∑ i : Fin (m + 1), v0.1 i = 1 := v0.2
          have ht : ∑ i : Fin (m + 1), t.1 i = 1 := t.2
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv0, ht,
            mul_one, mul_one]
          apply Subtype.ext
          change ((Real.toNNReal (1 - (s : ℝ)) + Real.toNNReal (s : ℝ) : NNReal) : ℝ) = (1 : ℝ)
          rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr s.2.2),
            Real.coe_toNNReal _ s.2.1]
          ring⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => ?_
        have hs1 : Continuous (fun s : unitInterval => Real.toNNReal (1 - (s : ℝ))) :=
          continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
        have hs2 : Continuous (fun s : unitInterval => Real.toNNReal (s : ℝ)) :=
          continuous_real_toNNReal.comp continuous_subtype_val
        exact (hs1.mul continuous_const).add (hs2.mul continuous_const)
      source' := by
        apply Subtype.ext; funext (i : Fin (m + 1)); apply Subtype.ext
        simp
      target' := by
        apply Subtype.ext; funext (i : Fin (m + 1)); apply Subtype.ext
        simp
    }, fun _ => Set.mem_univ _⟩
  exact ⟨hpc.isConnected.isPreconnected⟩

/-- Continuous inclusion of the `i`-th summand into `Σ i, X i`. -/
def sigmaInl {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] (i : ι) :
    C(X i, Σ j, X j) where
  toFun x := ⟨i, x⟩
  continuous_toFun := continuous_sigmaMk

/-- Pullback of relative cohomology along all summand inclusions into a sigma type. -/
noncomputable def relCohomologySigma {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (A : ∀ i, Set (X i)) (m : ℕ) :
    RelSingCohomology (Σ i, X i) { p | p.2 ∈ A p.1 } m →ₗ[ZMod 2]
      ∀ i : ι, RelSingCohomology (X i) (A i) m where
  toFun c i := relCohomologyMap (sigmaInl i) (fun _ hx => hx) m c
  map_add' c₁ c₂ := by ext i; exact map_add _ c₁ c₂
  map_smul' r c := by ext i; exact map_smul _ r c

/-- Every singular simplex `Δ^m → Σ i, X i` factors uniquely through a single summand. -/
private noncomputable def singSimplexSigmaIdx {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {m : ℕ} (σ : SingSimplex (Σ i, X i) m) : ι :=
  (σ (stdSimplexVertex0 m)).1

private lemma singSimplexSigma_fst_const {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {m : ℕ} (σ : SingSimplex (Σ i, X i) m) (t : StdSimplex m) :
    (σ t).1 = singSimplexSigmaIdx σ := by
  let i0 : ι := singSimplexSigmaIdx σ
  let U : Set (StdSimplex m) := { s | (σ s).1 = i0 }
  have hU_open : IsOpen U := by
    have h1 : IsOpen { p : Σ j, X j | p.1 = i0 } := by
      rw [isOpen_sigma_iff]
      intro j
      by_cases hji : j = i0
      · subst hji; simp
      · have hEq : (Sigma.mk j ⁻¹' { p : Σ k, X k | p.1 = i0 }) = (∅ : Set (X j)) := by
          ext x; simp [hji]
        rw [hEq]; exact isOpen_empty
    exact h1.preimage σ.continuous
  have hU_closed : IsClosed U := by
    have h1 : IsClosed { p : Σ j, X j | p.1 = i0 } := by
      rw [isClosed_sigma_iff]
      intro j
      by_cases hji : j = i0
      · subst hji; simp
      · have hEq : (Sigma.mk j ⁻¹' { p : Σ k, X k | p.1 = i0 }) = (∅ : Set (X j)) := by
          ext x; simp [hji]
        rw [hEq]; exact isClosed_empty
    exact h1.preimage σ.continuous
  have hU_ne : U.Nonempty := ⟨stdSimplexVertex0 m, rfl⟩
  have hU_univ : U = Set.univ :=
    (isClopen_iff.mp ⟨hU_closed, hU_open⟩).resolve_left hU_ne.ne_empty
  have ht : t ∈ U := by rw [hU_univ]; trivial
  exact ht

private lemma sigma_cast_eq {ι : Type} {X : ι → Type} {i : ι} (p : Σ j, X j) (h : p.1 = i) :
    (⟨i, h ▸ p.2⟩ : Σ j, X j) = p := by
  rcases p with ⟨j, x⟩
  dsimp only at h
  subst h
  rfl

private noncomputable def singSimplexSigmaLift {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {m : ℕ} (σ : SingSimplex (Σ i, X i) m) :
    SingSimplex (X (singSimplexSigmaIdx σ)) m where
  toFun t := (singSimplexSigma_fst_const σ t) ▸ (σ t).2
  continuous_toFun := by
    have hcont : Continuous (Sigma.mk (singSimplexSigmaIdx σ) ∘
        fun t : StdSimplex m => (singSimplexSigma_fst_const σ t) ▸ (σ t).2) := by
      have heq : (Sigma.mk (singSimplexSigmaIdx σ) ∘
          fun t : StdSimplex m => (singSimplexSigma_fst_const σ t) ▸ (σ t).2) =
          σ := funext fun t => sigma_cast_eq (σ t) (singSimplexSigma_fst_const σ t)
      rw [heq]
      exact σ.continuous
    exact (Topology.IsEmbedding.sigmaMk (i := singSimplexSigmaIdx σ)).continuous_iff.mpr hcont

private lemma sigmaInl_comp_lift {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {m : ℕ} (σ : SingSimplex (Σ i, X i) m) :
    (sigmaInl (singSimplexSigmaIdx σ)).comp (singSimplexSigmaLift σ) = σ := by
  apply ContinuousMap.ext
  intro t
  exact sigma_cast_eq (σ t) (singSimplexSigma_fst_const σ t)

/-- Assemble a family of relative `m`-cochains on `(X i, A i)` into a relative `m`-cochain
on `(Σ i, X i, Σ i, A i)`. -/
private noncomputable def relCochainSigmaInv {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] (A : ∀ i, Set (X i)) (m : ℕ)
    (ψ : ∀ i : ι, RelSingCochain (X i) (A i) m) :
    RelSingCochain (Σ i, X i) { p | p.2 ∈ A p.1 } m :=
  ⟨fun σ => (ψ (singSimplexSigmaIdx σ)).1 (singSimplexSigmaLift σ), by
    intro σ hσ
    apply (ψ (singSimplexSigmaIdx σ)).2
    rintro _ ⟨t, rfl⟩
    have ht := hσ ⟨t, rfl⟩
    have hcomp := congrFun (congrArg DFunLike.coe (sigmaInl_comp_lift σ)) t
    dsimp only [ContinuousMap.comp_apply, sigmaInl, ContinuousMap.coe_mk] at hcomp
    rw [← hcomp] at ht
    exact ht⟩

private lemma relCochainSigmaInv_pullback {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] (A : ∀ i, Set (X i)) (m : ℕ)
    (ψ : ∀ i : ι, RelSingCochain (X i) (A i) m) (i : ι) (τ : SingSimplex (X i) m) :
    (relCochainSigmaInv A m ψ).1 ((sigmaInl i).comp τ) = (ψ i).1 τ := by
  change (ψ i).1 (singSimplexSigmaLift ((sigmaInl i).comp τ)) = (ψ i).1 τ
  have hlift : singSimplexSigmaLift ((sigmaInl i).comp τ) = τ := by
    apply ContinuousMap.ext; intro t; rfl
  rw [hlift]

private lemma relCochainSigmaInv_coboundary {ι : Type} {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] (A : ∀ i, Set (X i)) (m : ℕ)
    (ψ : ∀ i : ι, RelSingCochain (X i) (A i) m) :
    relCoboundary (Σ i, X i) { p | p.2 ∈ A p.1 } m (relCochainSigmaInv A m ψ) =
      relCochainSigmaInv A (m + 1) (fun i => relCoboundary (X i) (A i) m (ψ i)) := by
  apply Subtype.ext; ext σ
  change ∑ j : Fin (m + 2), (relCochainSigmaInv A m ψ).1 (σ.comp (faceMap j)) =
    ∑ j : Fin (m + 2),
      (ψ (singSimplexSigmaIdx σ)).1 ((singSimplexSigmaLift σ).comp (faceMap j))
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : σ.comp (faceMap j) =
      (sigmaInl (singSimplexSigmaIdx σ)).comp ((singSimplexSigmaLift σ).comp (faceMap j)) := by
    rw [← ContinuousMap.comp_assoc, sigmaInl_comp_lift]
  rw [hfac, relCochainSigmaInv_pullback]

/-- Disjoint-union additivity for relative mod 2 singular cohomology. -/
theorem relCohomologySigma_bijective {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (A : ∀ i, Set (X i)) (m : ℕ) :
    Function.Bijective (relCohomologySigma A m) := by
  cases m with
  | zero =>
    constructor
    · intro x y hxy
      apply Subtype.ext; apply Subtype.ext; ext σ
      have hi := congrFun (congrArg (fun f => (f (singSimplexSigmaIdx σ)).1.1) hxy)
        (singSimplexSigmaLift σ)
      dsimp only [relCohomologySigma, LinearMap.coe_mk, AddHom.coe_mk, relCohomologyMap,
        cochainPullback] at hi
      rw [sigmaInl_comp_lift] at hi
      exact hi
    · intro f
      refine ⟨⟨relCochainSigmaInv A 0 (fun i => (f i).1), ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, relCochainSigmaInv_coboundary]
        apply Subtype.ext; ext σ
        change (relCoboundary (X (singSimplexSigmaIdx σ)) (A (singSimplexSigmaIdx σ)) 0
          (f (singSimplexSigmaIdx σ)).1).1 (singSimplexSigmaLift σ) = 0
        rw [(f (singSimplexSigmaIdx σ)).2]; rfl
      · funext i; apply Subtype.ext; apply Subtype.ext; ext σ
        exact relCochainSigmaInv_pullback A 0 (fun j => (f j).1) i σ
  | succ m =>
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          rw [Submodule.Quotient.eq]
          have hchoose : ∀ i : ι, ∃ β : RelSingCochain (X i) (A i) m,
              relCoboundaryToKer (X i) (A i) m β =
                ⟨⟨cochainPullback (sigmaInl i) (m + 1) (φ.1.1 - ψ.1.1), by
                  intro τ hτ
                  change φ.1.1 ((sigmaInl i).comp τ) - ψ.1.1 ((sigmaInl i).comp τ) = 0
                  rw [φ.1.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩),
                      ψ.1.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩), sub_self]⟩, by
                  apply Subtype.ext
                  change coboundary (X i) (m + 1)
                    (cochainPullback (sigmaInl i) (m + 1) (φ.1.1 - ψ.1.1)) = 0
                  have hφ : coboundary (Σ j, X j) (m + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
                  have hψ : coboundary (Σ j, X j) (m + 1) ψ.1.1 = 0 := congrArg Subtype.val ψ.2
                  rw [coboundary_pullback, map_sub, hφ, hψ, sub_self, map_zero]⟩ := by
            intro i
            have hi := congrFun hxy i
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hi
            rw [Submodule.Quotient.eq] at hi
            obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp hi
            refine ⟨β, ?_⟩
            apply Subtype.ext; apply Subtype.ext; ext τ
            exact congrFun (congrArg (fun z => z.1.1) hβ) τ
          choose β hβ using hchoose
          refine LinearMap.mem_range.mpr ⟨relCochainSigmaInv A m β, ?_⟩
          apply Subtype.ext; apply Subtype.ext; ext σ
          have h1 := congrFun (congrArg Subtype.val (relCochainSigmaInv_coboundary A m β)) σ
          change (relCoboundary (Σ i, X i) { p | p.2 ∈ A p.1 } m (relCochainSigmaInv A m β)).1 σ = _
          rw [h1]
          dsimp only [relCochainSigmaInv]
          have h2 := congrFun (congrArg (fun z => z.1.1) (hβ (singSimplexSigmaIdx σ)))
            (singSimplexSigmaLift σ)
          dsimp only [relCoboundaryToKer, LinearMap.coe_mk, AddHom.coe_mk, cochainPullback] at h2
          rw [h2, sigmaInl_comp_lift]
          rfl
    · intro f
      have hrep : ∀ i : ι, ∃ φ : LinearMap.ker (relCoboundary (X i) (A i) (m + 1)),
          Submodule.Quotient.mk φ = f i := fun i => Quotient.exists_rep (f i)
      choose φ hφ using hrep
      refine ⟨Submodule.Quotient.mk ⟨relCochainSigmaInv A (m + 1) (fun i => (φ i).1), ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, relCochainSigmaInv_coboundary]
        apply Subtype.ext; ext σ
        change (relCoboundary (X (singSimplexSigmaIdx σ)) (A (singSimplexSigmaIdx σ)) (m + 1)
          (φ (singSimplexSigmaIdx σ)).1).1 (singSimplexSigmaLift σ) = 0
        rw [(φ (singSimplexSigmaIdx σ)).2]; rfl
      · funext i
        rw [← hφ i]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk (φ i)
        congr 1

/-! ### Functoriality helpers for `relCohomologyMap` and `thickenMap` -/

lemma relCohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (m : ℕ) (c : RelSingCohomology Z C m) :
    relCohomologyMap (g.comp f) (hg.comp hf) m c =
      relCohomologyMap f hf m (relCohomologyMap g hg m c) := by
  cases m with
  | zero => rfl
  | succ m =>
    induction c using Submodule.Quotient.induction_on with
    | _ φ => rfl

lemma relCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (m : ℕ) (c : RelSingCohomology Y B m) :
    relCohomologyMap f hf m c = relCohomologyMap g hg m c := by
  subst hfg; rfl

lemma relCohomologyMap_thickenMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    (f : C(X, Y)) (hf1 : Set.MapsTo f A₁ B₁) (hf2 : Set.MapsTo f A₂ B₂)
    (m : ℕ) (c : RelSingCohomology Y B₂ m) :
    relCohomologyMap f hf1 m (thickenMap hB m c) =
      thickenMap hA m (relCohomologyMap f hf2 m c) := by
  cases m with
  | zero => rfl
  | succ m =>
    induction c using Submodule.Quotient.induction_on with
    | _ φ => rfl

lemma relCohomologyMap_bijective_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (e : X ≃ₜ Y)
    (hAB : ∀ x : X, e x ∈ B ↔ x ∈ A) (m : ℕ) :
    Function.Bijective
      (relCohomologyMap (e : C(X, Y)) (fun x hx => (hAB x).mpr hx) m) := by
  have hf : Set.MapsTo (e : C(X, Y)) A B := fun x hx => (hAB x).mpr hx
  have hinv : Set.MapsTo (e.symm : C(Y, X)) B A := fun y hy => by
    have h1 := (hAB (e.symm y)).mp
    rw [e.apply_symm_apply] at h1
    exact h1 hy
  refine ⟨fun c₁ c₂ h => ?_, fun c => ?_⟩
  · have h1 := congrArg (relCohomologyMap (e.symm : C(Y, X)) hinv m) h
    rw [← relCohomologyMap_comp, ← relCohomologyMap_comp] at h1
    have hid : ∀ c : RelSingCohomology Y B m,
        relCohomologyMap ((e : C(X, Y)).comp (e.symm : C(Y, X)))
          (fun y hy => hf (hinv hy)) m c = c := by
      intro c
      cases m with
      | zero =>
        apply Subtype.ext; apply Subtype.ext; ext σ
        change c.1.1 (((e : C(X, Y)).comp (e.symm : C(Y, X))).comp σ) = c.1.1 σ
        have : ((e : C(X, Y)).comp (e.symm : C(Y, X))).comp σ = σ := by ext t; simp
        rw [this]
      | succ m =>
        induction c using Submodule.Quotient.induction_on with
        | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
          change φ.1.1 (((e : C(X, Y)).comp (e.symm : C(Y, X))).comp σ) = φ.1.1 σ
          have : ((e : C(X, Y)).comp (e.symm : C(Y, X))).comp σ = σ := by ext t; simp
          rw [this]
    rw [hid c₁, hid c₂] at h1
    exact h1
  · refine ⟨relCohomologyMap (e.symm : C(Y, X)) hinv m c, ?_⟩
    rw [← relCohomologyMap_comp]
    cases m with
    | zero =>
      apply Subtype.ext; apply Subtype.ext; ext σ
      change c.1.1 (((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ) = c.1.1 σ
      have : ((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ = σ := by ext t; simp
      rw [this]
    | succ m =>
      induction c using Submodule.Quotient.induction_on with
      | _ φ =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
        congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
        change φ.1.1 (((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ) = φ.1.1 σ
        have : ((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ = σ := by ext t; simp
        rw [this]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

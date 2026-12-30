import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main

/-!
# Split-Exactness Helpers and Base Case `S⁰ × F`

Provides homeomorphism invariance for relative cohomology, product homotopies,
split-exactness consequences of the pair long exact sequence, and the base case
`prodKernel 0 F q ≃ₗ SingCohomology F q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-! ### Homeomorphism & Product Homotopy Helpers -/

/-- Congruence for `relCohomologyMap` along equal continuous maps. -/
lemma relCohomologyMap_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (h : f = g) (q : ℕ) :
    relCohomologyMap f hf q = relCohomologyMap g hg q := by
  subst h; rfl

/-- A homeomorphism of pairs induces a linear equivalence on relative singular cohomology. -/
noncomputable def relCohomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (e : X ≃ₜ Y)
    (he : Set.MapsTo e A B) (he' : Set.MapsTo e.symm B A) (q : ℕ) :
    RelSingCohomology Y B q ≃ₗ[ZMod 2] RelSingCohomology X A q :=
  LinearEquiv.ofLinear
    (relCohomologyMap (e : C(X, Y)) he q)
    (relCohomologyMap (e.symm : C(Y, X)) he' q)
    (by
      rw [← relCohomologyMap_comp]
      have hcomp : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
        ext x; exact e.symm_apply_apply x
      rw [relCohomologyMap_congr _ (fun _ hx => hx) hcomp q]
      exact relCohomologyMap_id A q)
    (by
      rw [← relCohomologyMap_comp]
      have hcomp : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
        ext y; exact e.apply_symm_apply y
      rw [relCohomologyMap_congr _ (fun _ hx => hx) hcomp q]
      exact relCohomologyMap_id B q)

/-- Product of a homotopy with the identity map on a second factor `F`. -/
def prodIdHomotopy {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) :
    ContinuousMap.Homotopy (f.prodMap (ContinuousMap.id F)) (g.prodMap (ContinuousMap.id F)) where
  toFun txf := (H (txf.1, txf.2.1), txf.2.2)
  continuous_toFun :=
    (H.continuous.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).prod_mk
      (continuous_snd.comp continuous_snd)
  map_zero_left xf := Prod.ext (H.map_zero_left xf.1) rfl
  map_one_left xf := Prod.ext (H.map_one_left xf.1) rfl

/-! ### Split-Exactness of the Pair Long Exact Sequence -/

/-- If `i* : H^n(X) → H^n(A)` is surjective in every degree, then
`H^q(X, A) ≃ₗ ker (i* : H^q(X) → H^q(A))`. -/
theorem relEquivOfSurj (hLES : PairExactnessBundle)
    {X : Type} [TopologicalSpace X] (A : Set X)
    (hsurj : ∀ n : ℕ, Function.Surjective (cohomologyMap (subtypeIncl A) n)) (q : ℕ) :
    Nonempty (RelSingCohomology X A q ≃ₗ[ZMod 2]
      LinearMap.ker (cohomologyMap (subtypeIncl A) q)) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  rcases hδ X A with ⟨hinj0, hpair⟩
  have hinj : Function.Injective (relToAbsMap X A q) := by
    cases q with
    | zero => exact hinj0
    | succ n =>
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hmem : z ∈ LinearMap.ker (relToAbsMap X A (n + 1)) := hz
      rw [← (hpair n).2.2] at hmem
      rcases hmem with ⟨a, rfl⟩
      rcases hsurj n a with ⟨x, rfl⟩
      have hker : cohomologyMap (subtypeIncl A) n x ∈ LinearMap.ker (δ X A n) := by
        rw [← (hpair n).2.1]
        exact ⟨x, rfl⟩
      exact hker
  exact ⟨(LinearEquiv.ofInjective (relToAbsMap X A q) hinj).trans
    (LinearEquiv.ofEq _ _ (hpair q).1)⟩

/-- If `i* : H^n(X) → H^n(A)` has a linear left inverse `r n` in every degree, then
`H⁰(X, A) = 0` and `H^{n+1}(X, A) ≃ₗ ker (r n)`. -/
theorem relZeroAndSuccOfSplitInj (hLES : PairExactnessBundle)
    {X : Type} [TopologicalSpace X] (A : Set X)
    (r : ∀ n : ℕ, SingCohomology A n →ₗ[ZMod 2] SingCohomology X n)
    (hr : ∀ n : ℕ, (r n).comp (cohomologyMap (subtypeIncl A) n) = LinearMap.id) :
    Subsingleton (RelSingCohomology X A 0) ∧
      ∀ n : ℕ, Nonempty (RelSingCohomology X A (n + 1) ≃ₗ[ZMod 2] LinearMap.ker (r n)) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  rcases hδ X A with ⟨hinj0, hpair⟩
  have hrelZero : ∀ m : ℕ, relToAbsMap X A m = 0 := by
    intro m
    ext z
    have hmem : relToAbsMap X A m z ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) m) := by
      rw [← (hpair m).1]
      exact ⟨z, rfl⟩
    have hri := LinearMap.congr_fun (hr m) (relToAbsMap X A m z)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hri
    rw [LinearMap.mem_ker.mp hmem, map_zero] at hri
    exact hri.symm
  constructor
  · refine ⟨fun a b => hinj0 ?_⟩
    simp [hrelZero 0]
  · intro n
    have hsurjδ : Function.Surjective (δ X A n) := by
      intro z
      have hmem : z ∈ LinearMap.ker (relToAbsMap X A (n + 1)) := by
        simp [hrelZero (n + 1)]
      rw [← (hpair n).2.2] at hmem
      exact hmem
    let f : LinearMap.ker (r n) →ₗ[ZMod 2] RelSingCohomology X A (n + 1) :=
      (δ X A n).comp (LinearMap.ker (r n)).subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      apply Subtype.ext
      have hmem : y.1 ∈ LinearMap.ker (δ X A n) := hy
      rw [← (hpair n).2.1] at hmem
      rcases hmem with ⟨x, hx⟩
      have hrx : x = 0 := by
        have h1 := LinearMap.congr_fun (hr n) x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
        rw [hx, LinearMap.mem_ker.mp y.2] at h1
        exact h1.symm
      rw [← hx, hrx, map_zero]; rfl
    have hf_surj : Function.Surjective f := by
      intro z
      rcases hsurjδ z with ⟨y, rfl⟩
      let y' : SingCohomology A n := y - cohomologyMap (subtypeIncl A) n (r n y)
      have hy' : y' ∈ LinearMap.ker (r n) := by
        rw [LinearMap.mem_ker]
        have h1 := LinearMap.congr_fun (hr n) (r n y)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
        simp [y', map_sub, h1]
      refine ⟨⟨y', hy'⟩, ?_⟩
      change δ X A n (y - cohomologyMap (subtypeIncl A) n (r n y)) = δ X A n y
      have hkill : δ X A n (cohomologyMap (subtypeIncl A) n (r n y)) = 0 := by
        change cohomologyMap (subtypeIncl A) n (r n y) ∈ LinearMap.ker (δ X A n)
        rw [← (hpair n).2.1]
        exact ⟨r n y, rfl⟩
      rw [map_sub, hkill, sub_zero]
    exact ⟨(LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

/-! ### Reduced Product Cohomology Kernel `prodKernel p F q` & Base Case `p = 0` -/

/-- Basepoint inclusion `f ↦ (northPole p, f)` into `Sphere p × F`. -/
noncomputable def ptIncl (p : ℕ) (F : Type) [TopologicalSpace F] : C(F, Sphere p × F) :=
  ⟨fun f => (northPole p, f), continuous_const.prod_mk continuous_id⟩

/-- Reduced product cohomology kernel `ker ((ptIncl p F)* : H^q(S^p × F) → H^q(F))`. -/
noncomputable abbrev prodKernel (p : ℕ) (F : Type) [TopologicalSpace F] (q : ℕ) :
    Submodule (ZMod 2) (SingCohomology (Sphere p × F) q) :=
  LinearMap.ker (cohomologyMap (ptIncl p F) q)

private lemma northPole_zero_eq_s0Pos : northPole 0 = s0Pos := by
  apply Subtype.ext; ext i; fin_cases i; simp [northPole, s0Pos]

private noncomputable def negIncl (F : Type) [TopologicalSpace F] : C(F, Sphere 0 × F) :=
  ⟨fun f => (s0Neg, f), continuous_const.prod_mk continuous_id⟩

private lemma cochainPullback_coboundary_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) (φ : SingCochain Y m) :
    coboundary X m (cochainPullback f m φ) = cochainPullback f (m + 1) (coboundary Y m φ) := by
  ext σ; rfl

private lemma simplex_s0Prod_fst_const {F : Type} [TopologicalSpace F] (m : ℕ)
    (σ : SingSimplex (Sphere 0 × F) m) (t : StdSimplex m) :
    (σ t).1 = (σ (stdSimplexPt m)).1 := by
  have h := sphere_zero_simplex_const m (ContinuousMap.fst.comp σ)
  exact congrArg (fun g : SingSimplex (Sphere 0) m => g t) h

private noncomputable def glueCochain (F : Type) [TopologicalSpace F] (m : ℕ) :
    SingCochain F m × SingCochain F m →ₗ[ZMod 2] SingCochain (Sphere 0 × F) m :=
  open Classical in
  { toFun := fun φ σ =>
      if (σ (stdSimplexPt m)).1 = s0Pos then φ.1 (ContinuousMap.snd.comp σ)
      else φ.2 (ContinuousMap.snd.comp σ)
    map_add' := fun φ ψ => by ext σ; simp only [Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c φ => by ext σ; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }

private lemma glueCochain_coboundary (F : Type) [TopologicalSpace F] (m : ℕ)
    (φ : SingCochain F m × SingCochain F m) :
    coboundary (Sphere 0 × F) m (glueCochain F m φ) =
      glueCochain F (m + 1) (coboundary F m φ.1, coboundary F m φ.2) := by
  classical
  ext σ
  change ∑ i : Fin (m + 2), glueCochain F m φ (σ.comp (faceMap i)) = _
  have hface : ∀ i : Fin (m + 2),
      ((σ.comp (faceMap i)) (stdSimplexPt m)).1 = (σ (stdSimplexPt (m + 1))).1 := fun i =>
    simplex_s0Prod_fst_const (m + 1) σ (faceMap i (stdSimplexPt m))
  by_cases hpos : (σ (stdSimplexPt (m + 1))).1 = s0Pos
  · simp only [glueCochain, LinearMap.coe_mk, AddHom.coe_mk, hface, hpos, ↓reduceIte]
    rfl
  · simp only [glueCochain, LinearMap.coe_mk, AddHom.coe_mk, hface, hpos, ↓reduceIte]
    rfl

private lemma glueCochain_left_inv (F : Type) [TopologicalSpace F] (m : ℕ)
    (ψ : SingCochain (Sphere 0 × F) m) :
    glueCochain F m
      (cochainPullback (ptIncl 0 F) m ψ, cochainPullback (negIncl F) m ψ) = ψ := by
  classical
  ext σ
  simp only [glueCochain, LinearMap.coe_mk, AddHom.coe_mk, cochainPullback]
  rcases sphere_zero_eq_pos_or_neg (σ (stdSimplexPt m)).1 with h | h
  · rw [if_pos h]
    congr 1; ext t
    · simp [ptIncl, northPole_zero_eq_s0Pos, simplex_s0Prod_fst_const m σ t, h]
    · rfl
  · rw [if_neg (by rw [h]; exact s0Pos_ne_s0Neg.symm)]
    congr 1; ext t
    · simp [negIncl, simplex_s0Prod_fst_const m σ t, h]
    · rfl

private lemma glueCochain_right_inv_fst (F : Type) [TopologicalSpace F] (m : ℕ)
    (φ : SingCochain F m × SingCochain F m) :
    cochainPullback (ptIncl 0 F) m (glueCochain F m φ) = φ.1 := by
  classical
  ext τ
  simp [cochainPullback, glueCochain, ptIncl, northPole_zero_eq_s0Pos]
  rfl

private lemma glueCochain_right_inv_snd (F : Type) [TopologicalSpace F] (m : ℕ)
    (φ : SingCochain F m × SingCochain F m) :
    cochainPullback (negIncl F) m (glueCochain F m φ) = φ.2 := by
  classical
  ext τ
  simp [cochainPullback, glueCochain, negIncl, s0Pos_ne_s0Neg.symm]
  rfl

/-- Base case `p = 0`: `prodKernel 0 F q ≃ₗ H^q(F; ℤ₂)`. -/
noncomputable def prodKernelZeroEquiv (F : Type) [TopologicalSpace F] (q : ℕ) :
    prodKernel 0 F q ≃ₗ[ZMod 2] SingCohomology F q := by
  let f : prodKernel 0 F q →ₗ[ZMod 2] SingCohomology F q :=
    (cohomologyMap (negIncl F) q).comp (prodKernel 0 F q).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨xval, hx1⟩ hx2
    apply Subtype.ext
    cases q with
    | zero =>
      apply Subtype.ext
      have h1 : cochainPullback (ptIncl 0 F) 0 xval.1 = 0 := congrArg Subtype.val hx1
      have h2 : cochainPullback (negIncl F) 0 xval.1 = 0 := congrArg Subtype.val hx2
      have h3 := glueCochain_left_inv F 0 xval.1
      rw [h1, h2] at h3
      have h0 : glueCochain F 0 (0, 0) = 0 := map_zero (glueCochain F 0)
      rw [h0] at h3
      exact h3.symm
    | succ n =>
      rcases Submodule.Quotient.mk_surjective _ xval with ⟨φ, rfl⟩
      have h1 : Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer F n))
          ⟨cochainPullback (ptIncl 0 F) (n + 1) φ.1,
            by rw [LinearMap.mem_ker, cochainPullback_coboundary_eq, LinearMap.mem_ker.mp φ.2,
              map_zero]⟩ = 0 := hx1
      have h2 : Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer F n))
          ⟨cochainPullback (negIncl F) (n + 1) φ.1,
            by rw [LinearMap.mem_ker, cochainPullback_coboundary_eq, LinearMap.mem_ker.mp φ.2,
              map_zero]⟩ = 0 := hx2
      change Submodule.Quotient.mk
        (p := LinearMap.range (coboundaryToKer (Sphere 0 × F) n)) φ = 0
      rw [Submodule.Quotient.mk_eq_zero] at h1 h2 ⊢
      rcases h1 with ⟨η₁, hη₁⟩
      rcases h2 with ⟨η₂, hη₂⟩
      refine ⟨glueCochain F n (η₁, η₂), ?_⟩
      apply Subtype.ext
      change coboundary (Sphere 0 × F) n (glueCochain F n (η₁, η₂)) = φ.1
      rw [glueCochain_coboundary]
      have e1 : coboundary F n η₁ = cochainPullback (ptIncl 0 F) (n + 1) φ.1 :=
        congrArg Subtype.val hη₁
      have e2 : coboundary F n η₂ = cochainPullback (negIncl F) (n + 1) φ.1 :=
        congrArg Subtype.val hη₂
      rw [e1, e2, glueCochain_left_inv]
  · intro y
    cases q with
    | zero =>
      let ψ : LinearMap.ker (coboundary (Sphere 0 × F) 0) :=
        ⟨glueCochain F 0 (0, y.1), by
          change coboundary (Sphere 0 × F) 0 (glueCochain F 0 (0, y.1)) = 0
          rw [glueCochain_coboundary, map_zero, LinearMap.mem_ker.mp y.2]
          exact map_zero (glueCochain F 1)⟩
      refine ⟨⟨ψ, ?_⟩, ?_⟩
      · apply Subtype.ext; exact glueCochain_right_inv_fst F 0 (0, y.1)
      · apply Subtype.ext; exact glueCochain_right_inv_snd F 0 (0, y.1)
    | succ n =>
      rcases Submodule.Quotient.mk_surjective _ y with ⟨φ, rfl⟩
      let ψ : LinearMap.ker (coboundary (Sphere 0 × F) (n + 1)) :=
        ⟨glueCochain F (n + 1) (0, φ.1), by
          change coboundary (Sphere 0 × F) (n + 1) (glueCochain F (n + 1) (0, φ.1)) = 0
          rw [glueCochain_coboundary, map_zero, LinearMap.mem_ker.mp φ.2]
          exact map_zero (glueCochain F (n + 2))⟩
      refine ⟨⟨Submodule.Quotient.mk ψ, ?_⟩, ?_⟩
      · change Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer F n)) _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨0, ?_⟩
        rw [map_zero]
        apply Subtype.ext
        exact (glueCochain_right_inv_fst F (n + 1) (0, φ.1)).symm
      · change Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer F n)) _ = Submodule.Quotient.mk φ
        congr 1; apply Subtype.ext; exact glueCochain_right_inv_snd F (n + 1) (0, φ.1)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd

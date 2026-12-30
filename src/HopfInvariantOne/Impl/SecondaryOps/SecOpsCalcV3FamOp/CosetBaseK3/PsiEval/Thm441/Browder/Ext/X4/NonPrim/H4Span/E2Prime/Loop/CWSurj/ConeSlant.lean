import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary

/-!
# Algebraic Mapping Cone for Mod 2 Relative Singular Cohomology

For a continuous map of pairs `p : (E, E_A) → (X, A)`, defines the mod 2 algebraic mapping cone
cohomology `ConeCohom p hA n` (`H^{n+2}(Cone(p^*))`) together with:
- Exact sequence `H^{n+1}(X, A) → H^{n+1}(E, E_A) → ConeCohom p hA n → H^{n+2}(X, A) → H^{n+2}(E, E_A)`;
- Functoriality `coneMap` for commutative squares of pairs;
- Triple exactness `cone_triple_exact` for `C ⊆ A ⊆ X`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology

/-- Pullback of relative singular cochains along a map of pairs. -/
def relCochainPullback {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (q : ℕ) :
    RelSingCochain X A q →ₗ[ZMod 2] RelSingCochain E E_A q where
  toFun φ := ⟨cochainPullback p q φ.1, fun σ hσ =>
    φ.2 (p.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hA (hσ ⟨t, rfl⟩))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma relCoboundary_relCochainPullback {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (q : ℕ)
    (φ : RelSingCochain X A q) :
    relCoboundary E E_A q (relCochainPullback p hA q φ) =
      relCochainPullback p hA (q + 1) (relCoboundary X A q φ) := by
  apply Subtype.ext; funext σ
  change ∑ i : Fin (q + 2), φ.1 (p.comp (σ.comp (faceMap i))) =
    ∑ i : Fin (q + 2), φ.1 ((p.comp σ).comp (faceMap i))
  rfl

/-- Cochains in degree `n + 1` of the algebraic mapping cone of `p^* : C^*(X, A) → C^*(E, E_A)`. -/
abbrev ConeCochain {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (_p : C(E, X)) (_hA : Set.MapsTo _p E_A A) (n : ℕ) : Type :=
  RelSingCochain X A (n + 1) × RelSingCochain E E_A n

/-- Mod 2 coboundary of the algebraic mapping cone. -/
noncomputable def coneCoboundary {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ) :
    ConeCochain p hA n →ₗ[ZMod 2] ConeCochain p hA (n + 1) where
  toFun x := (relCoboundary X A (n + 1) x.1,
    relCochainPullback p hA (n + 1) x.1 + relCoboundary E E_A n x.2)
  map_add' x y := by
    apply Prod.ext
    · exact map_add (relCoboundary X A (n + 1)) x.1 y.1
    · change relCochainPullback p hA (n + 1) (x.1 + y.1) + relCoboundary E E_A n (x.2 + y.2) =
        (relCochainPullback p hA (n + 1) x.1 + relCoboundary E E_A n x.2) +
        (relCochainPullback p hA (n + 1) y.1 + relCoboundary E E_A n y.2)
      rw [map_add, map_add]; abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul (relCoboundary X A (n + 1)) a x.1
    · change relCochainPullback p hA (n + 1) (a • x.1) + relCoboundary E E_A n (a • x.2) =
        a • (relCochainPullback p hA (n + 1) x.1 + relCoboundary E E_A n x.2)
      rw [map_smul, map_smul, smul_add]

lemma coneCoboundary_comp {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ)
    (x : ConeCochain p hA n) :
    coneCoboundary p hA (n + 1) (coneCoboundary p hA n x) = 0 := by
  apply Prod.ext
  · change relCoboundary X A (n + 2) (relCoboundary X A (n + 1) x.1) = 0
    apply Subtype.ext
    exact LinearMap.congr_fun (coboundary_comp_coboundary X (n + 1)) x.1.1
  · change relCochainPullback p hA (n + 2) (relCoboundary X A (n + 1) x.1) +
      relCoboundary E E_A (n + 1) (relCochainPullback p hA (n + 1) x.1 + relCoboundary E E_A n x.2) = 0
    rw [map_add, relCoboundary_relCochainPullback]
    have hdd : relCoboundary E E_A (n + 1) (relCoboundary E E_A n x.2) = 0 := by
      apply Subtype.ext
      exact LinearMap.congr_fun (coboundary_comp_coboundary E n) x.2.1
    rw [hdd, add_zero]
    apply Subtype.ext; funext σ
    change _ + _ = (0 : ZMod 2)
    exact CharTwo.add_self_eq_zero _

/-- Coboundary map landing in the cocycle kernel. -/
noncomputable def coneCoboundaryToKer {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ) :
    ConeCochain p hA n →ₗ[ZMod 2] LinearMap.ker (coneCoboundary p hA (n + 1)) where
  toFun x := ⟨coneCoboundary p hA n x, coneCoboundary_comp p hA n x⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Cohomology `H^{n+2}(Cone(p^*))` of the algebraic mapping cone. -/
abbrev ConeCohom {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ) : Type :=
  LinearMap.ker (coneCoboundary p hA (n + 1)) ⧸ LinearMap.range (coneCoboundaryToKer p hA n)

/-- Canonical map `ι : H^{n+1}(E, E_A) → H^{n+2}(Cone(p^*))`, `[α] ↦ [(0, α)]`. -/
noncomputable def coneIota {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ) :
    RelSingCohomology E E_A (n + 1) →ₗ[ZMod 2] ConeCohom p hA n :=
  let f : LinearMap.ker (relCoboundary E E_A (n + 1)) →ₗ[ZMod 2]
      LinearMap.ker (coneCoboundary p hA (n + 1)) :=
    { toFun := fun α => ⟨(0, α.1), by
        change (relCoboundary X A (n + 2) 0,
          relCochainPullback p hA (n + 2) 0 + relCoboundary E E_A (n + 1) α.1) = 0
        rw [map_zero, map_zero, zero_add, α.2]; rfl⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  Submodule.liftQ (LinearMap.range (relCoboundaryToKer E E_A n))
    ((LinearMap.range (coneCoboundaryToKer p hA n)).mkQ.comp f)
    (by
      rintro _ ⟨ζ, rfl⟩
      change Submodule.Quotient.mk (f (relCoboundaryToKer E E_A n ζ)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(0, ζ), Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact map_zero _
      · change relCochainPullback p hA (n + 1) 0 + relCoboundary E E_A n ζ = _
        rw [map_zero, zero_add]; rfl)

/-- Canonical projection `π : H^{n+2}(Cone(p^*)) → H^{n+2}(X, A)`, `[(ω, θ)] ↦ [ω]`. -/
noncomputable def conePi {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ) :
    ConeCohom p hA n →ₗ[ZMod 2] RelSingCohomology X A (n + 2) :=
  let f : LinearMap.ker (coneCoboundary p hA (n + 1)) →ₗ[ZMod 2]
      LinearMap.ker (relCoboundary X A (n + 2)) :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  Submodule.liftQ (LinearMap.range (coneCoboundaryToKer p hA n))
    ((LinearMap.range (relCoboundaryToKer X A (n + 1))).mkQ.comp f)
    (by
      rintro _ ⟨⟨η, ζ⟩, rfl⟩
      change Submodule.Quotient.mk (f (coneCoboundaryToKer p hA n (η, ζ))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨η, rfl⟩)

lemma cone_exact_iota {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ)
    (x : RelSingCohomology E E_A (n + 1)) (hx : coneIota p hA n x = 0) :
    ∃ y : RelSingCohomology X A (n + 1), relCohomologyMap p hA (n + 1) y = x := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hx' : (⟨(0, α.1), by
      change (relCoboundary X A (n + 2) 0,
        relCochainPullback p hA (n + 2) 0 + relCoboundary E E_A (n + 1) α.1) = 0
      rw [map_zero, map_zero, zero_add, α.2]; rfl⟩ :
      LinearMap.ker (coneCoboundary p hA (n + 1))) ∈
      LinearMap.range (coneCoboundaryToKer p hA n) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  rcases hx' with ⟨⟨η, ζ⟩, hηζ⟩
  have h1 : relCoboundary X A (n + 1) η = 0 := congrArg (fun t => t.1.1) hηζ
  have h2 : relCochainPullback p hA (n + 1) η + relCoboundary E E_A n ζ = α.1 :=
    congrArg (fun t => t.1.2) hηζ
  refine ⟨Submodule.Quotient.mk ⟨η, h1⟩, ?_⟩
  apply (Submodule.Quotient.eq (LinearMap.range (relCoboundaryToKer E E_A n))).mpr
  refine ⟨ζ, Subtype.ext ?_⟩
  change relCoboundary E E_A n ζ = relCochainPullback p hA (n + 1) η - α.1
  rw [← h2]
  apply Subtype.ext; funext σ
  change (relCoboundary E E_A n ζ).1 σ =
    (relCochainPullback p hA (n + 1) η).1 σ -
    ((relCochainPullback p hA (n + 1) η).1 σ + (relCoboundary E E_A n ζ).1 σ)
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, CharTwo.neg_eq]

lemma cone_exact_pi {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ)
    (z : ConeCohom p hA n) (hz : conePi p hA n z = 0) :
    ∃ x : RelSingCohomology E E_A (n + 1), coneIota p hA n x = z := by
  obtain ⟨⟨⟨ω, θ⟩, hωθ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hz' : (⟨ω, congrArg Prod.fst hωθ⟩ : LinearMap.ker (relCoboundary X A (n + 2))) ∈
      LinearMap.range (relCoboundaryToKer X A (n + 1)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  rcases hz' with ⟨η, hη⟩
  have hη' : relCoboundary X A (n + 1) η = ω := congrArg Subtype.val hη
  have hθ_eq : relCochainPullback p hA (n + 2) ω + relCoboundary E E_A (n + 1) θ = 0 :=
    congrArg Prod.snd hωθ
  have hα_cyc : relCoboundary E E_A (n + 1) (θ + relCochainPullback p hA (n + 1) η) = 0 := by
    have hpb : relCoboundary E E_A (n + 1) (relCochainPullback p hA (n + 1) η) =
        relCochainPullback p hA (n + 2) ω := by
      rw [relCoboundary_relCochainPullback, hη']
    rw [map_add, hpb]
    exact (add_comm _ _).trans hθ_eq
  refine ⟨Submodule.Quotient.mk ⟨θ + relCochainPullback p hA (n + 1) η, hα_cyc⟩, ?_⟩
  apply (Submodule.Quotient.eq (LinearMap.range (coneCoboundaryToKer p hA n))).mpr
  refine ⟨(η, 0), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change relCoboundary X A (n + 1) η = 0 - ω
    rw [hη', zero_sub]
    apply Subtype.ext; funext σ
    exact (CharTwo.neg_eq (ω.1 σ)).symm
  · change relCochainPullback p hA (n + 1) η + relCoboundary E E_A n 0 =
      (θ + relCochainPullback p hA (n + 1) η) - θ
    rw [map_zero, add_zero, add_sub_cancel_left]

lemma cone_exact_lift {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ)
    (y : RelSingCohomology X A (n + 2)) (hy : relCohomologyMap p hA (n + 2) y = 0) :
    ∃ z : ConeCohom p hA n, conePi p hA n z = y := by
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hpull_ker : relCoboundary E E_A (n + 2) (relCochainPullback p hA (n + 2) ω.1) = 0 := by
    rw [relCoboundary_relCochainPullback, ω.2, map_zero]
  have hmem : (⟨relCochainPullback p hA (n + 2) ω.1, hpull_ker⟩ :
      LinearMap.ker (relCoboundary E E_A (n + 2))) ∈
      LinearMap.range (relCoboundaryToKer E E_A (n + 1)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hy
  rcases hmem with ⟨θ, hθ⟩
  have hθ' : relCoboundary E E_A (n + 1) θ = relCochainPullback p hA (n + 2) ω.1 :=
    congrArg Subtype.val hθ
  have hcyc : coneCoboundary p hA (n + 1) (ω.1, θ) = 0 := by
    apply Prod.ext
    · exact ω.2
    · change relCochainPullback p hA (n + 2) ω.1 + relCoboundary E E_A (n + 1) θ = 0
      rw [hθ']
      apply Subtype.ext; funext σ; exact CharTwo.add_self_eq_zero _
  refine ⟨Submodule.Quotient.mk ⟨(ω.1, θ), hcyc⟩, ?_⟩
  rfl

lemma coneCohom_subsingleton_of_surj_inj {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A) (n : ℕ)
    (hsurj : Function.Surjective (relCohomologyMap p hA (n + 1)))
    (hinj : Function.Injective (relCohomologyMap p hA (n + 2))) :
    Subsingleton (ConeCohom p hA n) := by
  refine ⟨fun a b => ?_⟩
  suffices hzero : ∀ z : ConeCohom p hA n, z = 0 by rw [hzero a, hzero b]
  intro z
  have hpi0 : conePi p hA n z = 0 := by
    apply hinj; rw [map_zero]
    obtain ⟨⟨⟨ω, θ⟩, hωθ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hω : relCoboundary X A (n + 2) ω = 0 := congrArg Prod.fst hωθ
    have hpull_ker : relCoboundary E E_A (n + 2) (relCochainPullback p hA (n + 2) ω) = 0 := by
      rw [relCoboundary_relCochainPullback, hω, map_zero]
    change Submodule.Quotient.mk (⟨relCochainPullback p hA (n + 2) ω, hpull_ker⟩ :
      LinearMap.ker (relCoboundary E E_A (n + 2))) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨θ, Subtype.ext ?_⟩
    have h2 : relCochainPullback p hA (n + 2) ω + relCoboundary E E_A (n + 1) θ = 0 :=
      congrArg Prod.snd hωθ
    apply Subtype.ext; funext σ
    have h2σ := congrFun (congrArg Subtype.val h2) σ
    change (relCochainPullback p hA (n + 2) ω).1 σ + (relCoboundary E E_A (n + 1) θ).1 σ = 0 at h2σ
    have := eq_neg_of_add_eq_zero_right h2σ
    rw [CharTwo.neg_eq] at this; exact this
  obtain ⟨x, rfl⟩ := cone_exact_pi p hA n z hpi0
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(η.1, 0), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact η.2
  · change relCochainPullback p hA (n + 1) η.1 + relCoboundary E E_A n 0 =
      relCochainPullback p hA (n + 1) η.1
    rw [map_zero, add_zero]

/-- Induced map on `ConeCohom` from a commutative square of pairs. -/
noncomputable def coneMap {E₁ X₁ E₂ X₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    {EA₁ : Set E₁} {A₁ : Set X₁} {EA₂ : Set E₂} {A₂ : Set X₂}
    {p₁ : C(E₁, X₁)} {p₂ : C(E₂, X₂)}
    (hA₁ : Set.MapsTo p₁ EA₁ A₁) (hA₂ : Set.MapsTo p₂ EA₂ A₂)
    (fE : C(E₁, E₂)) (fX : C(X₁, X₂))
    (hfE : Set.MapsTo fE EA₁ EA₂) (hfX : Set.MapsTo fX A₁ A₂)
    (hsq : p₂.comp fE = fX.comp p₁) (n : ℕ) :
    ConeCohom p₂ hA₂ n →ₗ[ZMod 2] ConeCohom p₁ hA₁ n :=
  have hpull_comm : ∀ (k : ℕ) (ω : RelSingCochain X₂ A₂ k),
      relCochainPullback fE hfE k (relCochainPullback p₂ hA₂ k ω) =
        relCochainPullback p₁ hA₁ k (relCochainPullback fX hfX k ω) := by
    intro k ω; apply Subtype.ext; funext σ
    change ω.1 ((p₂.comp fE).comp σ) = ω.1 ((fX.comp p₁).comp σ)
    rw [hsq]
  let f : LinearMap.ker (coneCoboundary p₂ hA₂ (n + 1)) →ₗ[ZMod 2]
      LinearMap.ker (coneCoboundary p₁ hA₁ (n + 1)) :=
    { toFun := fun z =>
        ⟨(relCochainPullback fX hfX (n + 2) z.1.1,
          relCochainPullback fE hfE (n + 1) z.1.2), by
          have hz1 : relCoboundary X₂ A₂ (n + 2) z.1.1 = 0 := congrArg Prod.fst z.2
          have hz2 : relCochainPullback p₂ hA₂ (n + 2) z.1.1 +
              relCoboundary E₂ EA₂ (n + 1) z.1.2 = 0 := congrArg Prod.snd z.2
          apply Prod.ext
          · change relCoboundary X₁ A₁ (n + 2) (relCochainPullback fX hfX (n + 2) z.1.1) = 0
            rw [relCoboundary_relCochainPullback, hz1, map_zero]
          · change relCochainPullback p₁ hA₁ (n + 2) (relCochainPullback fX hfX (n + 2) z.1.1) +
              relCoboundary E₁ EA₁ (n + 1) (relCochainPullback fE hfE (n + 1) z.1.2) = 0
            rw [← hpull_comm, relCoboundary_relCochainPullback, ← map_add, hz2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  Submodule.liftQ (LinearMap.range (coneCoboundaryToKer p₂ hA₂ n))
    ((LinearMap.range (coneCoboundaryToKer p₁ hA₁ n)).mkQ.comp f)
    (by
      rintro _ ⟨⟨η, ζ⟩, rfl⟩
      change Submodule.Quotient.mk (f (coneCoboundaryToKer p₂ hA₂ n (η, ζ))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(relCochainPullback fX hfX (n + 1) η, relCochainPullback fE hfE n ζ),
        Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (relCoboundary_relCochainPullback fX hfX (n + 1) η).symm
      · change relCochainPullback p₁ hA₁ (n + 1) (relCochainPullback fX hfX (n + 1) η) +
          relCoboundary E₁ EA₁ n (relCochainPullback fE hfE n ζ) =
          relCochainPullback fE hfE (n + 1) (relCochainPullback p₂ hA₂ (n + 1) η +
            relCoboundary E₂ EA₂ n ζ)
        rw [map_add, hpull_comm, relCoboundary_relCochainPullback])

/-- Triple exactness for `ConeCohom`: if `z ∈ ConeCohom (X, C)` restricts to `0` on `(A, C)`,
then `z` lifts to `ConeCohom (X, A)`. -/
lemma cone_triple_exact {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {E_A E_C : Set E} {A C : Set X} (hCA : C ⊆ A) (hECA : E_C ⊆ E_A)
    (p : C(E, X)) (hA : Set.MapsTo p E_A A) (hC : Set.MapsTo p E_C C) (n : ℕ)
    (z : ConeCohom p hC n)
    (hz : coneMap
      (p₁ := (⟨fun a => ⟨p a.1, hA a.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥E_A, ↥A)))
      (p₂ := p)
      (EA₁ := { a : ↥E_A | a.1 ∈ E_C }) (A₁ := { a : ↥A | a.1 ∈ C })
      (fun _ ha => hC ha) hC (subtypeIncl E_A) (subtypeIncl A)
      (fun _ ha => ha) (fun _ ha => ha) rfl n z = 0) :
    ∃ w : ConeCohom p hA n,
      coneMap hC hA (ContinuousMap.id E) (ContinuousMap.id X) hECA hCA rfl n w = z := by
  obtain ⟨⟨⟨ω, θ⟩, hωθ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hz' := (Submodule.Quotient.mk_eq_zero _).mp hz
  rcases hz' with ⟨⟨η, ζ⟩, hηζ⟩
  let η' : RelSingCochain X C (n + 1) :=
    ⟨fun τ => if h : Set.range τ ⊆ A then
        η.1 ⟨fun t => ⟨τ t, h ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩ else 0,
     fun τ hτ => by
      have hA_sub : Set.range τ ⊆ A := hτ.trans hCA
      dsimp only; rw [dif_pos hA_sub]
      exact η.2 _ (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hτ ⟨t, rfl⟩)⟩
  let ζ' : RelSingCochain E E_C n :=
    ⟨fun σ => if h : Set.range σ ⊆ E_A then
        ζ.1 ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ else 0,
     fun σ hσ => by
      have hEA_sub : Set.range σ ⊆ E_A := hσ.trans hECA
      dsimp only; rw [dif_pos hEA_sub]
      exact ζ.2 _ (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hσ ⟨t, rfl⟩)⟩
  have h1 : ∀ τ : SingSimplex X (n + 2), Set.range τ ⊆ A →
      (ω + relCoboundary X C (n + 1) η').1 τ = 0 := by
    intro τ hτ
    let τA : SingSimplex (↥A) (n + 2) := ⟨fun t => ⟨τ t, hτ ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩
    have hη_eq : (relCoboundary (↥A) { a : ↥A | a.1 ∈ C } (n + 1) η).1 τA = ω.1 τ :=
      congrFun (congrArg (fun t => t.1.1.1) hηζ) τA
    have hcob_eq : (relCoboundary X C (n + 1) η').1 τ =
        (relCoboundary (↥A) { a : ↥A | a.1 ∈ C } (n + 1) η).1 τA := by
      change ∑ i : Fin (n + 3), η'.1 (τ.comp (faceMap i)) =
        ∑ i : Fin (n + 3), η.1 (τA.comp (faceMap i))
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : Set.range (τ.comp (faceMap i)) ⊆ A := fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hτ ⟨faceMap i t, rfl⟩
      dsimp only [η']; rw [dif_pos hi]; rfl
    change ω.1 τ + (relCoboundary X C (n + 1) η').1 τ = 0
    rw [hcob_eq, hη_eq]; exact CharTwo.add_self_eq_zero _
  have h2 : ∀ σ : SingSimplex E (n + 1), Set.range σ ⊆ E_A →
      (θ + (relCochainPullback p hC (n + 1) η' + relCoboundary E E_C n ζ')).1 σ = 0 := by
    intro σ hσ
    let σE : SingSimplex (↥E_A) (n + 1) := ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    have hζ_eq : (relCochainPullback
        (⟨fun a => ⟨p a.1, hA a.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥E_A, ↥A))
        (E_A := { a : ↥E_A | a.1 ∈ E_C }) (A := { a : ↥A | a.1 ∈ C }) (fun _ ha => hC ha) (n + 1) η +
        relCoboundary (↥E_A) { a : ↥E_A | a.1 ∈ E_C } n ζ).1 σE = θ.1 σ :=
      congrFun (congrArg (fun t => t.1.2.1) hηζ) σE
    have hpull_eq : (relCochainPullback p hC (n + 1) η').1 σ =
        (relCochainPullback
          (⟨fun a => ⟨p a.1, hA a.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥E_A, ↥A))
          (fun _ ha => hC ha) (n + 1) η).1 σE := by
      have hpσ : Set.range (p.comp σ) ⊆ A := fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hA (hσ ⟨t, rfl⟩)
      change η'.1 (p.comp σ) = _
      dsimp only [η']; rw [dif_pos hpσ]; rfl
    have hcob_eq : (relCoboundary E E_C n ζ').1 σ =
        (relCoboundary (↥E_A) { a : ↥E_A | a.1 ∈ E_C } n ζ).1 σE := by
      change ∑ i : Fin (n + 2), ζ'.1 (σ.comp (faceMap i)) =
        ∑ i : Fin (n + 2), ζ.1 (σE.comp (faceMap i))
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : Set.range (σ.comp (faceMap i)) ⊆ E_A := fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hσ ⟨faceMap i t, rfl⟩
      dsimp only [ζ']; rw [dif_pos hi]; rfl
    change θ.1 σ + ((relCochainPullback p hC (n + 1) η').1 σ + (relCoboundary E E_C n ζ').1 σ) = 0
    rw [hpull_eq, hcob_eq]
    change θ.1 σ + (relCochainPullback
        (⟨fun a => ⟨p a.1, hA a.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥E_A, ↥A))
        (E_A := { a : ↥E_A | a.1 ∈ E_C }) (A := { a : ↥A | a.1 ∈ C }) (fun _ ha => hC ha) (n + 1) η +
        relCoboundary (↥E_A) { a : ↥E_A | a.1 ∈ E_C } n ζ).1 σE = 0
    rw [hζ_eq]; exact CharTwo.add_self_eq_zero _
  let ωA : RelSingCochain X A (n + 2) := ⟨(ω + relCoboundary X C (n + 1) η').1, h1⟩
  let θA : RelSingCochain E E_A (n + 1) :=
    ⟨(θ + (relCochainPullback p hC (n + 1) η' + relCoboundary E E_C n ζ')).1, h2⟩
  have hcycA : coneCoboundary p hA (n + 1) (ωA, θA) = 0 := by
    have hbdry := coneCoboundary_comp p hC n (η', ζ')
    have hsum : coneCoboundary p hC (n + 1) ((ω, θ) + coneCoboundary p hC n (η', ζ')) = 0 := by
      rw [map_add, hωθ, hbdry, add_zero]
    apply Prod.ext
    · apply Subtype.ext; exact congrArg (fun t => t.1.1) hsum
    · apply Subtype.ext; exact congrArg (fun t => t.2.1) hsum
  refine ⟨Submodule.Quotient.mk ⟨(ωA, θA), hcycA⟩, ?_⟩
  apply (Submodule.Quotient.eq (LinearMap.range (coneCoboundaryToKer p hC n))).mpr
  refine ⟨(η', ζ'), Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply Subtype.ext; funext τ
    change (relCoboundary X C (n + 1) η').1 τ = (ω.1 τ + (relCoboundary X C (n + 1) η').1 τ) - ω.1 τ
    rw [add_sub_cancel_left]
  · apply Subtype.ext; funext σ
    change (relCochainPullback p hC (n + 1) η' + relCoboundary E E_C n ζ').1 σ =
      (θ.1 σ + (relCochainPullback p hC (n + 1) η' + relCoboundary E E_C n ζ').1 σ) - θ.1 σ
    rw [add_sub_cancel_left]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.ConeSlant

/-!
# Mod 2 Slant Product on Relative Cohomology and Mapping Cones

For any mod 2 singular 2-cycle `c₂ : LinearMap.ker (boundary Y 1)`:
1. Proves `cycle2_sum_eq_zero`: every mod 2 2-cycle has even augmentation `∑ c₂(τ) = 0`.
2. Defines `pureSlantCochain` and `pureSlantCohom : H^{m+3}(E × Y, E_A × Y) →ₗ H^{m+1}(E, E_A)`
   using the Eilenberg–Zilber shuffle product `ezShuffle`.
3. Shows `pureSlantCochain` vanishes identically on `fst^* ψ` (no normalization needed).
4. Defines `slantConeMap : ConeCohom p hA 5 →ₗ H^3(E, E_A)` for any fiber-preserving action
   `μ : (E × Y, E_A × Y) → (E, E_A)` with `p ∘ μ = p ∘ fst`, and proves strict naturality
   and compatibility with `coneIota`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary

/-- Every mod 2 singular 2-cycle has even augmentation (`∑ c₂(τ) = 0` in `ℤ₂`). -/
lemma cycle2_sum_eq_zero {Y : Type} [TopologicalSpace Y]
    (c₂ : LinearMap.ker (boundary Y 1)) :
    c₂.1.sum (fun _ a => a) = 0 := by
  have haug : ∀ c : SingChain Y 2,
      (boundary Y 1 c).sum (fun _ a => a) = c.sum (fun _ a => a) := by
    intro c
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha, hb]
    | hsingle τ r =>
      have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, boundary_single, Finset.smul_sum]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsum : (∑ i : Fin 3, Finsupp.single (τ.comp (faceMap i)) r).sum (fun _ a => a) =
          ∑ _i : Fin 3, r := by
        have hlin : ∀ (s : Finset (Fin 3)),
            (∑ i ∈ s, Finsupp.single (τ.comp (faceMap i)) r).sum (fun _ a => a) =
              ∑ _i ∈ s, r := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
              Finsupp.sum_single_index rfl]
        exact hlin Finset.univ
      rw [hsum, Finsupp.sum_single_index rfl]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (3 : ZMod 2) * r = r
      have h3 : (3 : ZMod 2) = 1 := by decide
      rw [h3, one_mul]
  rw [← haug c₂.1, c₂.2, Finsupp.sum_zero_index]

/-- Slant product at the relative cochain level against a mod 2 singular 2-cycle `c₂`. -/
noncomputable def pureSlantCochain {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {E_A : Set E} (c₂ : LinearMap.ker (boundary Y 1)) (n : ℕ) :
    RelSingCochain (E × Y) (E_A ×ˢ Set.univ) (n + 2) →ₗ[ZMod 2] RelSingCochain E E_A n where
  toFun ψ :=
    ⟨fun σ => evalCochain (E × Y) (n + 2) ψ.1 (ezShuffle n 2 (Finsupp.single σ 1) c₂.1),
     fun σ hσ => by
      have hvan : ∀ c : SingChain Y 2,
          evalCochain (E × Y) (n + 2) ψ.1 (ezShuffle n 2 (Finsupp.single σ 1) c) = 0 := by
        intro c
        induction c using Finsupp.induction_linear with
        | h0 => simp
        | hadd a b ha hb => simp [map_add, ha, hb]
        | hsingle τ r =>
          have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
            simp [Finsupp.smul_single]
          rw [h1, map_smul, map_smul, ezShuffle_single, map_sum, smul_eq_mul]
          suffices h0 : ∑ π : {π : Fin (n + 2) → Bool // IsShuffle2 n 2 π},
              evalCochain (E × Y) (n + 2) ψ.1
                (Finsupp.single (shuffleSimplex n 2 σ τ π.1 π.2) 1) = 0 by
            rw [h0, mul_zero]
          apply Finset.sum_eq_zero; intro π _
          rw [evalCochain_single]
          apply ψ.2
          rintro _ ⟨t, rfl⟩
          exact ⟨hσ ⟨_, rfl⟩, trivial⟩
      exact hvan c₂.1⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; funext σ
    exact evalCochain_add_cochain (E × Y) (n + 2) ψ₁.1 ψ₂.1 _
  map_smul' r ψ := by
    apply Subtype.ext; funext σ
    simpa [smul_eq_mul] using evalCochain_smul_cochain (E × Y) (n + 2) r ψ.1 _

/-- Slant product with a 2-cycle vanishes identically on pullbacks along `fst`. -/
lemma pureSlantCochain_pullback_fst {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {E_A : Set E} (c₂ : LinearMap.ker (boundary Y 1)) (n : ℕ)
    (ψ : RelSingCochain E E_A (n + 2)) :
    pureSlantCochain c₂ n
      (relCochainPullback (ContinuousMap.fst : C(E × Y, E)) (fun _ h => h.1) (n + 2) ψ) = 0 := by
  apply Subtype.ext; funext σ
  let K : ZMod 2 := ∑ π : {π : Fin (n + 2) → Bool // IsShuffle2 n 2 π},
    ψ.1 (σ.comp (SimplexCategory.toTop.map (shuffleProjL n 2 π.1 π.2)))
  have hval : ∀ c : SingChain Y 2,
      evalCochain (E × Y) (n + 2) (cochainPullback ContinuousMap.fst (n + 2) ψ.1)
        (ezShuffle n 2 (Finsupp.single σ 1) c) = (c.sum (fun _ a => a)) * K := by
    intro c
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb =>
      rw [map_add, map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        ha, hb, add_mul]
    | hsingle τ r =>
      have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, ezShuffle_single, map_sum, smul_eq_mul,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index rfl]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [evalCochain_single]
      rfl
  change evalCochain (E × Y) (n + 2) (cochainPullback ContinuousMap.fst (n + 2) ψ.1)
    (ezShuffle n 2 (Finsupp.single σ 1) c₂.1) = 0
  rw [hval c₂.1, cycle2_sum_eq_zero c₂, zero_mul]

/-- Slant product commutes with `relCoboundary` in degrees `m + 1 ≥ 1`. -/
lemma relCoboundary_pureSlantCochain {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {E_A : Set E} (c₂ : LinearMap.ker (boundary Y 1)) (m : ℕ)
    (ψ : RelSingCochain (E × Y) (E_A ×ˢ Set.univ) ((m + 1) + 2)) :
    relCoboundary E E_A (m + 1) (pureSlantCochain c₂ (m + 1) ψ) =
      pureSlantCochain c₂ (m + 2) (relCoboundary (E × Y) (E_A ×ˢ Set.univ) ((m + 1) + 2) ψ) := by
  apply Subtype.ext; funext σ
  change ∑ i : Fin (m + 3),
      evalCochain (E × Y) (m + 3) ψ.1 (ezShuffle (m + 1) 2 (Finsupp.single (σ.comp (faceMap i)) 1) c₂.1) =
    evalCochain (E × Y) (m + 4) (coboundary (E × Y) (m + 3) ψ.1)
      (ezShuffle (m + 2) 2 (Finsupp.single σ 1) c₂.1)
  rw [evalCochain_coboundary]
  have hleib : ∀ d : SingChain Y 2,
      boundary (E × Y) (m + 3) (ezShuffle (m + 2) 2 (Finsupp.single σ 1) d) =
        ezShuffle (m + 1) 2 (boundary E (m + 1) (Finsupp.single σ 1)) d +
        ezShuffle (m + 2) 1 (Finsupp.single σ 1) (boundary Y 1 d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
    | hsingle τ r =>
      have hr : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [hr, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      congr 1
      exact boundary_ezShuffle_single (m + 1) 1 σ τ
  rw [hleib c₂.1, c₂.2, map_zero, add_zero, boundary_single, map_sum, LinearMap.sum_apply, map_sum]

/-- Pure slant product on relative singular cohomology:
`H^{m+4}(E × Y, E_A × Y; ℤ₂) →ₗ[ZMod 2] H^{m+2}(E, E_A; ℤ₂)`. -/
noncomputable def pureSlantCohom {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {E_A : Set E} (c₂ : LinearMap.ker (boundary Y 1)) (m : ℕ) :
    RelSingCohomology (E × Y) (E_A ×ˢ Set.univ) (m + 4) →ₗ[ZMod 2]
      RelSingCohomology E E_A (m + 2) :=
  let f : LinearMap.ker (relCoboundary (E × Y) (E_A ×ˢ Set.univ) (m + 4)) →ₗ[ZMod 2]
      LinearMap.ker (relCoboundary E E_A (m + 2)) :=
    { toFun := fun ψ => ⟨pureSlantCochain c₂ (m + 2) ψ.1, by
        change relCoboundary E E_A (m + 2) (pureSlantCochain c₂ (m + 2) ψ.1) = 0
        rw [relCoboundary_pureSlantCochain c₂ (m + 1) ψ.1, ψ.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  Submodule.liftQ (LinearMap.range (relCoboundaryToKer (E × Y) (E_A ×ˢ Set.univ) (m + 3)))
    ((LinearMap.range (relCoboundaryToKer E E_A (m + 1))).mkQ.comp f)
    (by
      rintro _ ⟨η, rfl⟩
      change Submodule.Quotient.mk (f (relCoboundaryToKer (E × Y) (E_A ×ˢ Set.univ) (m + 3) η)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨pureSlantCochain c₂ (m + 1) η, Subtype.ext ?_⟩
      exact relCoboundary_pureSlantCochain c₂ m η)

/-- Naturality of `pureSlantCochain` under `f × id_Y`. -/
lemma pureSlantCochain_natural {E₁ E₂ Y : Type}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace Y]
    {EA₁ : Set E₁} {EA₂ : Set E₂}
    (fE : C(E₁, E₂)) (hfE : Set.MapsTo fE EA₁ EA₂)
    (c₂ : LinearMap.ker (boundary Y 1)) (n : ℕ)
    (ψ : RelSingCochain (E₂ × Y) (EA₂ ×ˢ Set.univ) (n + 2)) :
    relCochainPullback fE hfE n (pureSlantCochain c₂ n ψ) =
      pureSlantCochain c₂ n
        (relCochainPullback (fE.prodMap (ContinuousMap.id Y))
          (E_A := EA₁ ×ˢ (Set.univ : Set Y)) (A := EA₂ ×ˢ (Set.univ : Set Y))
          (fun _ h => ⟨hfE h.1, trivial⟩) (n + 2) ψ) := by
  apply Subtype.ext; funext σ
  change evalCochain (E₂ × Y) (n + 2) ψ.1 (ezShuffle n 2 (Finsupp.single (fE.comp σ) 1) c₂.1) =
    evalCochain (E₁ × Y) (n + 2)
      (cochainPullback (fE.prodMap (ContinuousMap.id Y)) (n + 2) ψ.1)
      (ezShuffle n 2 (Finsupp.single σ 1) c₂.1)
  have hgen : ∀ d : SingChain Y 2,
      evalCochain (E₂ × Y) (n + 2) ψ.1 (ezShuffle n 2 (Finsupp.single (fE.comp σ) 1) d) =
        evalCochain (E₁ × Y) (n + 2)
          (cochainPullback (fE.prodMap (ContinuousMap.id Y)) (n + 2) ψ.1)
          (ezShuffle n 2 (Finsupp.single σ 1) d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hsingle τ r =>
      have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, ezShuffle_single, ezShuffle_single,
        map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [evalCochain_single, evalCochain_single]
      rfl
  exact hgen c₂.1

/-- Naturality of `pureSlantCohom` under `f × id_Y`. -/
lemma pureSlantCohom_natural {E₁ E₂ Y : Type}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace Y]
    {EA₁ : Set E₁} {EA₂ : Set E₂}
    (fE : C(E₁, E₂)) (hfE : Set.MapsTo fE EA₁ EA₂)
    (c₂ : LinearMap.ker (boundary Y 1)) (m : ℕ)
    (α : RelSingCohomology (E₂ × Y) (EA₂ ×ˢ Set.univ) (m + 4)) :
    relCohomologyMap fE hfE (m + 2) (pureSlantCohom c₂ m α) =
      pureSlantCohom c₂ m
        (relCohomologyMap (fE.prodMap (ContinuousMap.id Y))
          (A := EA₁ ×ˢ (Set.univ : Set Y)) (B := EA₂ ×ˢ (Set.univ : Set Y))
          (fun _ h => ⟨hfE h.1, trivial⟩) (m + 4) α) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  exact congrArg Submodule.Quotient.mk (Subtype.ext (pureSlantCochain_natural fE hfE c₂ (m + 2) ψ.1))

/-- Slant product on `ConeCohom p hA 4` (`H^6(Cone(p^*))`) landing in `H^3(E, E_A; ℤ₂)`.
For `[(ω₆, θ₅)]`, sends it to `[pureSlantCochain c₂ 3 (μ^* θ₅)]`. -/
noncomputable def slantConeMap {E X Y : Type}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A)
    (μ : C(E × Y, E)) (hμ : Set.MapsTo μ (E_A ×ˢ Set.univ) E_A)
    (hμp : p.comp μ = p.comp ContinuousMap.fst)
    (c₂ : LinearMap.ker (boundary Y 1)) :
    ConeCohom p hA 4 →ₗ[ZMod 2] RelSingCohomology E E_A 3 :=
  have hpull_eq : ∀ (k : ℕ) (ω : RelSingCochain X A k),
      relCochainPullback μ hμ k (relCochainPullback p hA k ω) =
        relCochainPullback (ContinuousMap.fst : C(E × Y, E)) (fun _ h => h.1) k
          (relCochainPullback p hA k ω) := by
    intro k ω; apply Subtype.ext; funext σ
    change ω.1 ((p.comp μ).comp σ) = ω.1 ((p.comp ContinuousMap.fst).comp σ)
    rw [hμp]
  let f : LinearMap.ker (coneCoboundary p hA 5) →ₗ[ZMod 2]
      LinearMap.ker (relCoboundary E E_A 3) :=
    { toFun := fun z =>
        ⟨pureSlantCochain c₂ 3 (relCochainPullback μ hμ 5 z.1.2), by
          change relCoboundary E E_A 3 (pureSlantCochain c₂ 3 (relCochainPullback μ hμ 5 z.1.2)) = 0
          rw [relCoboundary_pureSlantCochain c₂ 2,
            relCoboundary_relCochainPullback μ hμ 5 z.1.2]
          have hz2 : relCochainPullback p hA 6 z.1.1 + relCoboundary E E_A 5 z.1.2 = 0 :=
            congrArg Prod.snd z.2
          have hrel : relCoboundary E E_A 5 z.1.2 = relCochainPullback p hA 6 z.1.1 := by
            apply Subtype.ext; funext σ
            have hσ := congrFun (congrArg Subtype.val hz2) σ
            change (relCochainPullback p hA 6 z.1.1).1 σ + (relCoboundary E E_A 5 z.1.2).1 σ = 0 at hσ
            have := eq_neg_of_add_eq_zero_right hσ
            rw [CharTwo.neg_eq] at this; exact this
          rw [hrel, hpull_eq 6 z.1.1]
          exact pureSlantCochain_pullback_fst c₂ 4 (relCochainPullback p hA 6 z.1.1)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
  Submodule.liftQ (LinearMap.range (coneCoboundaryToKer p hA 4))
    ((LinearMap.range (relCoboundaryToKer E E_A 2)).mkQ.comp f)
    (by
      rintro _ ⟨⟨η, ζ⟩, rfl⟩
      change Submodule.Quotient.mk (f (coneCoboundaryToKer p hA 4 (η, ζ))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨pureSlantCochain c₂ 2 (relCochainPullback μ hμ 4 ζ), Subtype.ext ?_⟩
      change relCoboundary E E_A 2 (pureSlantCochain c₂ 2 (relCochainPullback μ hμ 4 ζ)) =
        pureSlantCochain c₂ 3 (relCochainPullback μ hμ 5
          (relCochainPullback p hA 5 η + relCoboundary E E_A 4 ζ))
      rw [map_add, map_add, hpull_eq 5 η, pureSlantCochain_pullback_fst c₂ 3, zero_add,
        relCoboundary_pureSlantCochain c₂ 1, relCoboundary_relCochainPullback μ hμ 4 ζ])

lemma slantConeMap_comp_coneIota {E X Y : Type}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {E_A : Set E} {A : Set X} (p : C(E, X)) (hA : Set.MapsTo p E_A A)
    (μ : C(E × Y, E)) (hμ : Set.MapsTo μ (E_A ×ˢ Set.univ) E_A)
    (hμp : p.comp μ = p.comp ContinuousMap.fst)
    (c₂ : LinearMap.ker (boundary Y 1))
    (α : RelSingCohomology E E_A 5) :
    slantConeMap p hA μ hμ hμp c₂ (coneIota p hA 4 α) =
      pureSlantCohom c₂ 1 (relCohomologyMap μ hμ 5 α) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  rfl

/-- Strict naturality of `slantConeMap` for equivariant maps of pairs. -/
lemma slantConeMap_natural {E₁ X₁ E₂ X₂ Y : Type}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    [TopologicalSpace Y]
    {EA₁ : Set E₁} {A₁ : Set X₁} {EA₂ : Set E₂} {A₂ : Set X₂}
    {p₁ : C(E₁, X₁)} {p₂ : C(E₂, X₂)}
    (hA₁ : Set.MapsTo p₁ EA₁ A₁) (hA₂ : Set.MapsTo p₂ EA₂ A₂)
    (μ₁ : C(E₁ × Y, E₁)) (hμ₁ : Set.MapsTo μ₁ (EA₁ ×ˢ Set.univ) EA₁)
    (hμp₁ : p₁.comp μ₁ = p₁.comp ContinuousMap.fst)
    (μ₂ : C(E₂ × Y, E₂)) (hμ₂ : Set.MapsTo μ₂ (EA₂ ×ˢ Set.univ) EA₂)
    (hμp₂ : p₂.comp μ₂ = p₂.comp ContinuousMap.fst)
    (fE : C(E₁, E₂)) (fX : C(X₁, X₂))
    (hfE : Set.MapsTo fE EA₁ EA₂) (hfX : Set.MapsTo fX A₁ A₂)
    (hsq : p₂.comp fE = fX.comp p₁)
    (heq : fE.comp μ₁ = μ₂.comp (fE.prodMap (ContinuousMap.id Y)))
    (c₂ : LinearMap.ker (boundary Y 1))
    (z : ConeCohom p₂ hA₂ 4) :
    relCohomologyMap fE hfE 3 (slantConeMap p₂ hA₂ μ₂ hμ₂ hμp₂ c₂ z) =
      slantConeMap p₁ hA₁ μ₁ hμ₁ hμp₁ c₂ (coneMap hA₁ hA₂ fE fX hfE hfX hsq 4 z) := by
  obtain ⟨⟨⟨ω, θ⟩, hωθ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  apply congrArg Submodule.Quotient.mk; apply Subtype.ext
  change relCochainPullback fE hfE 3 (pureSlantCochain c₂ 3 (relCochainPullback μ₂ hμ₂ 5 θ)) =
    pureSlantCochain c₂ 3 (relCochainPullback μ₁ hμ₁ 5 (relCochainPullback fE hfE 5 θ))
  rw [pureSlantCochain_natural fE hfE c₂ 3]
  congr 1; apply Subtype.ext; funext σ
  change θ.1 ((μ₂.comp (fE.prodMap (ContinuousMap.id Y))).comp σ) =
    θ.1 ((fE.comp μ₁).comp σ)
  rw [heq]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

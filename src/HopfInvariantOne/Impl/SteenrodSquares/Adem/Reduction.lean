import HopfInvariantOne.Impl.SteenrodSquares.Adem.Aux
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Reduction of the Adem Relations to BMM Theorem 0.3 (`M4D`)

Implements §5.3.1 of Brumfiel–Medina-Mardones–Morgan (2021, arXiv:2006.09354):
derives `SteenrodAdemAxiom S` from `BMMTheorem03 S` using:
1. Mod 2 Lucas binomial identities (`choose_two_pow_sub_one_sub_mod2`, `choose_add_two_pow_mod2`);
2. An injective suspension homomorphism `σ : H^k(X; ℤ₂) → H^{k+1}(Σ X; ℤ₂)` (`k ≥ 1`)
   commuting with all Steenrod squares `S.sq r` (proved directly at the cochain level
   from `CupIBasicBundle` and `CupICoboundaryBundle`).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

/-! ### Part 1: Mod 2 Lucas binomial lemmas -/

private lemma choose_mod2_zmod (a b : ℕ) :
    ((Nat.choose a b : ℕ) : ZMod 2) =
      ((Nat.choose (a % 2) (b % 2) : ℕ) : ZMod 2) *
      ((Nat.choose (a / 2) (b / 2) : ℕ) : ZMod 2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := a) (k := b)
  have hz : ((Nat.choose a b : ℕ) : ZMod 2) =
      (((Nat.choose (a % 2) (b % 2) * Nat.choose (a / 2) (b / 2) : ℕ) : ZMod 2)) :=
    (ZMod.natCast_eq_natCast_iff _ _ 2).mpr h
  simpa [Nat.cast_mul] using hz

lemma choose_two_pow_sub_one_mod2 :
    ∀ (m ℓ : ℕ), 1 ≤ ℓ → 2 * ℓ ≤ 2 ^ m - 1 →
      ((Nat.choose (2 ^ m - 1 - ℓ) ℓ : ℕ) : ZMod 2) = 0
  | 0, ℓ, hℓ, hle => by simp at hle; omega
  | m + 1, ℓ, hℓ, hle => by
    rw [choose_mod2_zmod]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    by_cases hodd : ℓ % 2 = 1
    · have heven : (2 ^ (m + 1) - 1 - ℓ) % 2 = 0 := by omega
      rw [heven, hodd]
      simp
    · have heven_l : ℓ % 2 = 0 := by omega
      have hdiv : (2 ^ (m + 1) - 1 - ℓ) / 2 = 2 ^ m - 1 - ℓ / 2 := by omega
      rw [hdiv]
      have ih := choose_two_pow_sub_one_mod2 m (ℓ / 2) (by omega) (by omega)
      rw [ih, mul_zero]

lemma choose_two_pow_sub_one_sub_mod2 (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hle : 2 * ℓ ≤ 2 ^ m - 1) :
    ((Nat.choose (2 ^ m - 1 - ℓ) (2 ^ m - 1 - 2 * ℓ) : ℕ) : ZMod 2) = 0 := by
  have hsymm : Nat.choose (2 ^ m - 1 - ℓ) (2 ^ m - 1 - 2 * ℓ) =
      Nat.choose (2 ^ m - 1 - ℓ) ℓ := by
    have hsub : 2 ^ m - 1 - ℓ - ℓ = 2 ^ m - 1 - 2 * ℓ := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  rw [hsymm]
  exact choose_two_pow_sub_one_mod2 m ℓ hℓ hle

lemma choose_add_two_pow_mod2 :
    ∀ (m r k : ℕ), k < 2 ^ m →
      ((Nat.choose (2 ^ m + r) k : ℕ) : ZMod 2) = ((Nat.choose r k : ℕ) : ZMod 2)
  | 0, r, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | m + 1, r, k, hk => by
    rw [choose_mod2_zmod (2 ^ (m + 1) + r) k, choose_mod2_zmod r k]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hmod : (2 ^ (m + 1) + r) % 2 = r % 2 := by omega
    have hdiv : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by omega
    rw [hmod, hdiv]
    rw [choose_add_two_pow_mod2 m (r / 2) (k / 2) (by omega)]

/-! ### Part 2: `cohomologyCast`, `cochainCast`, and naturality helpers -/

private lemma cochainCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (φ : SingCochain X a) :
    cochainCast h₂ (cochainCast h₁ φ) = cochainCast (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

private lemma cochain_add_self {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) : φ + φ = 0 := by
  ext σ
  exact CharTwo.add_self_eq_zero (φ σ)

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma sq_cohomologyCast (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    S.sq k n (cohomologyCast h x) = cohomologyCast (congrArg (· + k) h) (S.sq k m x) := by
  subst h; rfl

private lemma sq2_cast_congr (S : SteenrodSquareOperations) {Y : Type} [TopologicalSpace Y]
    {n r₁ r₂ r₁' r₂' M : ℕ} (h1 : r₁ = r₁') (h2 : r₂ = r₂')
    (hp : (n + r₁) + r₂ = M) (hp' : (n + r₁') + r₂' = M) (y : SingCohomology Y n) :
    cohomologyCast hp (S.sq r₂ (n + r₁) (S.sq r₁ n y)) =
      cohomologyCast hp' (S.sq r₂' (n + r₁') (S.sq r₁' n y)) := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_toCohomologyClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : LinearMap.ker (coboundary Y n)) :
    cohomologyMap f n (toCohomologyClass n φ) =
      toCohomologyClass n ⟨cochainPullback f n φ.1, by
        change coboundary X n (cochainPullback f n φ.1) = 0
        rw [coboundary_pullback, φ.2, map_zero]⟩ := by
  cases n <;> rfl

private lemma exists_cocycle_rep {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    ∃ α : LinearMap.ker (coboundary X n), toCohomologyClass n α = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ α => exact ⟨α, rfl⟩

private lemma cochainCast_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (φ : SingCochain Y m) :
    cochainPullback f n (cochainCast h φ) = cochainCast h (cochainPullback f m φ) := by
  subst h; rfl

/-! ### Part 3: Suspension geometry and the equatorial projection -/

private lemma suspRel_snd_eq {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b) :
    a.2 = b.2 := by
  induction h with
  | rel _ _ hr =>
    cases hr with
    | zero _ _ => rfl
    | one _ _ => rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma suspRel_eq_of_open {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b)
    (h0 : 0 < (a.2 : ℝ)) (h1 : (a.2 : ℝ) < 1) :
    a = b := by
  induction h with
  | rel x y hr =>
    cases hr with
    | zero _ _ => simp at h0
    | one _ _ => simp at h1
  | refl _ => rfl
  | symm x y hxy ih =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih1 h0 h1).trans (ih2 (ht ▸ h0) (ht ▸ h1))

private lemma quot_mk_eq_of_open {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) :
    x₁ = x₂ ∧ t₁ = t₂ := by
  have heqv : Relation.EqvGen (SuspRel (X := X)) (x₁, t₁) (x₂, t₂) :=
    Quot.eqvGen_exact h
  have hp := suspRel_eq_of_open heqv h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The equatorial band `U ∩ V` viewed as a subset of `suspOpenUpper X`. -/
private def suspBand (X : Type*) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | (z : Suspension X) ∈ suspOpenLower X }

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def suspEqIncl (X : Type) [TopologicalSpace X] :
    C(X, ↥(suspBand X)) where
  toFun x :=
    ⟨⟨Quot.mk (SuspRel (X := X)) (x, halfUnit), by
      change (1 / 3 : ℝ) < (1 / 2 : ℝ); norm_num⟩, by
      change (1 / 2 : ℝ) < (2 / 3 : ℝ); norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_quot_mk.comp (continuous_id.prod_mk continuous_const)

private lemma suspBand_exists_rep {X : Type} [TopologicalSpace X] (z : ↥(suspBand X)) :
    ∃ x : X, ∃ t : unitInterval,
      1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = z.1.1 := by
  rcases Quot.exists_rep z.1.1 with ⟨⟨x, t⟩, hxt⟩
  have h1 : (1 / 3 : ℝ) < (t : ℝ) := by
    have hz : (1 / 3 : ℝ) < suspHeight z.1.1 := z.1.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  have h2 : (t : ℝ) < (2 / 3 : ℝ) := by
    have hz : suspHeight z.1.1 < (2 / 3 : ℝ) := z.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  exact ⟨x, t, h1, h2, hxt⟩

private noncomputable def suspEqProjFun (X : Type) [TopologicalSpace X]
    (z : ↥(suspBand X)) : X :=
  (suspBand_exists_rep z).choose

private lemma suspEqProjFun_mk {X : Type} [TopologicalSpace X]
    (z : ↥(suspBand X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFun X z = x := by
  have hspec := (suspBand_exists_rep z).choose_spec
  rcases hspec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFun X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_open heq (by linarith) (by linarith)).1

private noncomputable def suspEqProj (X : Type) [TopologicalSpace X] :
    C(↥(suspBand X), X) where
  toFun := suspEqProjFun X
  continuous_toFun := by
    rw [continuous_def]
    intro O hO
    let S_O : Set (Suspension X) :=
      { w | ∃ x ∈ O, ∃ t : unitInterval,
        1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = w }
    have hS_open : IsOpen S_O := by
      rw [isOpen_coinduced]
      have hpre : (Quot.mk (SuspRel (X := X))) ⁻¹' S_O =
          O ×ˢ { t : unitInterval | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · rintro ⟨x', hx', t', h1', h2', hmk⟩
          have hpair := quot_mk_eq_of_open hmk (by linarith) (by linarith)
          rw [← hpair.1, ← hpair.2]
          exact ⟨hx', h1', h2'⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      refine hO.prod ?_
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hpre_eq : suspEqProjFun X ⁻¹' O =
        (fun z : ↥(suspBand X) => z.1.1) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hzO
        rcases suspBand_exists_rep z with ⟨x, t, h1, h2, hmk⟩
        have hx : suspEqProjFun X z = x := suspEqProjFun_mk z x t h1 h2 hmk
        rw [hx] at hzO
        exact ⟨x, hzO, t, h1, h2, hmk⟩
      · rintro ⟨x, hxO, t, h1, h2, hmk⟩
        rw [suspEqProjFun_mk z x t h1 h2 hmk]
        exact hxO
    rw [hpre_eq]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

private lemma suspEqProj_comp_incl (X : Type) [TopologicalSpace X] :
    (suspEqProj X).comp (suspEqIncl X) = ContinuousMap.id X := by
  ext x
  exact suspEqProjFun_mk (suspEqIncl X x) x halfUnit
    (by change (1 / 3 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 2 / 3; norm_num) rfl

private lemma cohomologyMap_suspEqProj_injective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Injective (cohomologyMap (suspEqProj X) k) := by
  intro a b hab
  have hcomp : ∀ u : SingCohomology X k,
      cohomologyMap (suspEqIncl X) k (cohomologyMap (suspEqProj X) k u) = u := by
    intro u
    rcases exists_cocycle_rep k u with ⟨α, rfl⟩
    rw [cohomologyMap_toCohomologyClass, cohomologyMap_toCohomologyClass]
    congr 1
    apply Subtype.ext
    ext σ
    change α.1 (((suspEqProj X).comp (suspEqIncl X)).comp σ) = α.1 σ
    rw [suspEqProj_comp_incl]
    rfl
  rw [← hcomp a, ← hcomp b, hab]

/-! ### Part 4: The suspension homomorphism `σ : H^k(X) → H^{k+1}(Σ X)` -/

private lemma relCohomologyMap_bijective_of_set_eq {Y : Type} [TopologicalSpace Y]
    {S₁ S₂ B : Set Y} (hS : S₁ = S₂) (k : ℕ)
    (hbij : Function.Bijective
      (relCohomologyMap (X := ↥S₁) (Y := Y)
        (A := { x : ↥S₁ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₁) (fun _ hx => hx) k)) :
    Function.Bijective
      (relCohomologyMap (X := ↥S₂) (Y := Y)
        (A := { x : ↥S₂ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₂) (fun _ hx => hx) k) := by
  subst hS; exact hbij

private lemma suspOpenUpper_excision_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
        (A := suspBand X) (B := suspOpenLower X)
        (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k) := by
  let U : Set (Suspension X) := (suspOpenUpper X)ᶜ
  have hcl : closure U ⊆ interior (suspOpenLower X) := by
    rw [(isOpen_suspOpenUpper X).isClosed_compl.closure_eq,
      (isOpen_suspOpenLower X).interior_eq]
    intro z hz
    change ¬ (1 / 3 < suspHeight z) at hz
    change suspHeight z < 2 / 3
    linarith
  have hexc := HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
    U (suspOpenLower X) hcl k
  exact relCohomologyMap_bijective_of_set_eq (compl_compl (suspOpenUpper X)) k hexc

private noncomputable def suspExcisionEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    RelSingCohomology (Suspension X) (suspOpenLower X) k ≃ₗ[ZMod 2]
      RelSingCohomology ↥(suspOpenUpper X) (suspBand X) k :=
  LinearEquiv.ofBijective
    (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
      (A := suspBand X) (B := suspOpenLower X)
      (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k)
    (suspOpenUpper_excision_bijective X k)

private lemma connectingMap_suspBand_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (connectingMap ↥(suspOpenUpper X) (suspBand X) k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) (k' + 1)) :=
    subsingleton_coho_suspOpenUpper x₀ k'
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) (k' + 2)) :=
    subsingleton_coho_suspOpenUpper x₀ (k' + 1)
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [← range_pullback_eq_ker_connectingMap] at hy
    rcases hy with ⟨z, rfl⟩
    rw [Subsingleton.elim z 0, map_zero]
  · intro w
    have hw : w ∈ LinearMap.ker (relToAbsMap ↥(suspOpenUpper X) (suspBand X) (k' + 2)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    exact hw

private lemma relToAbsMap_suspLower_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  haveI : Subsingleton (SingCohomology ↥(suspOpenLower X) (k' + 1)) :=
    subsingleton_coho_suspOpenLower x₀ k'
  haveI : Subsingleton (SingCohomology ↥(suspOpenLower X) (k' + 2)) :=
    subsingleton_coho_suspOpenLower x₀ (k' + 1)
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    rcases hw with ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl (suspOpenLower X)) (k' + 2)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hu
    exact hu

/-- The suspension homomorphism `σ : H^k(X; ℤ₂) → H^{k+1}(Σ X; ℤ₂)` (`k ≥ 1`). -/
noncomputable def suspCohomMap {X : Type} [TopologicalSpace X] (k : ℕ) :
    SingCohomology X k →ₗ[ZMod 2] SingCohomology (Suspension X) (k + 1) :=
  (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)).comp
    ((suspExcisionEquiv X (k + 1)).symm.toLinearMap.comp
      ((connectingMap ↥(suspOpenUpper X) (suspBand X) k).comp
        (cohomologyMap (suspEqProj X) k)))

lemma suspCohomMap_injective {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (suspCohomMap (X := X) k) := by
  have h1 := (relToAbsMap_suspLower_bijective x₀ k hk).1
  have h2 := (suspExcisionEquiv X (k + 1)).symm.injective
  have h3 := (connectingMap_suspBand_bijective x₀ k hk).1
  have h4 := cohomologyMap_suspEqProj_injective X k
  exact h1.comp (h2.comp (h3.comp h4))

/-! ### Part 5: Commutativity of `S.sq` with `suspCohomMap` -/

private lemma cupI_self_coboundary {X : Type} [TopologicalSpace X]
    (hc : CupICoboundaryBundle) (i n : ℕ) (hi : i ≤ 2 * n) (β : SingCochain X n) :
    coboundary X (n + n - i) (cupI i n n β β) =
      cochainCast (by omega : (n + 1) + n - i = n + n - i + 1)
        (cupI i (n + 1) n (coboundary X n β) β) +
      cochainCast (by omega : n + (n + 1) - i = n + n - i + 1)
        (cupI i n (n + 1) β (coboundary X n β)) := by
  cases i with
  | zero =>
    simpa using hc.coboundary_zero n n β β
  | succ j =>
    have h := hc.coboundary_succ j n n (by omega) β β
    have hself : cupI j n n β β +
        cochainCast (by omega : n + n - j = n + n - j) (cupI j n n β β) = 0 := by
      simpa using cochain_add_self (cupI j n n β β)
    rw [add_assoc, hself, add_zero] at h
    have h2 : coboundary X (n + n - (j + 1)) (cupI (j + 1) n n β β) =
        cochainCast (by omega : n + n - j = n + n - (j + 1) + 1)
          (cochainCast (by omega : n + n - (j + 1) + 1 = n + n - j)
            (coboundary X (n + n - (j + 1)) (cupI (j + 1) n n β β))) := by
      rw [cochainCast_trans]; rfl
    rw [h2, h, map_add, cochainCast_trans, cochainCast_trans]

private lemma cupI_cast_congr {X : Type} [TopologicalSpace X]
    {i₁ i₂ p q M : ℕ} (hi : i₁ = i₂)
    (h1 : p + q - i₁ = M) (h2 : p + q - i₂ = M)
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    cochainCast h1 (cupI i₁ p q φ ψ) = cochainCast h2 (cupI i₂ p q φ ψ) := by
  subst hi; rfl

private lemma coboundary_cupI_cast_congr {X : Type} [TopologicalSpace X]
    {i₁ i₂ p q M : ℕ} (hi : i₁ = i₂)
    (h1 : p + q - i₁ + 1 = M) (h2 : p + q - i₂ + 1 = M)
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    cochainCast h1 (coboundary X (p + q - i₁) (cupI i₁ p q φ ψ)) =
      cochainCast h2 (coboundary X (p + q - i₂) (cupI i₂ p q φ ψ)) := by
  subst hi; rfl

private lemma cupI_coboundary_self_eq_coboundary {X : Type} [TopologicalSpace X]
    (hc : CupICoboundaryBundle) (n r : ℕ) (hr : r ≤ n) (β : SingCochain X n) :
    cochainCast (cupISqDeg (n := n + 1) (k := r) (by omega))
      (cupI (n + 1 - r) (n + 1) (n + 1) (coboundary X n β) (coboundary X n β)) =
    cochainCast (by omega : (n + r) + 1 = (n + 1) + r)
      (coboundary X (n + r)
        (cochainCast (cupISqDeg hr) (cupI (n - r) n n β β) +
         cochainCast (by omega : n + (n + 1) - (n + 1 - r) = n + r)
           (cupI (n + 1 - r) n (n + 1) β (coboundary X n β)))) := by
  have hi : n - r + 1 = n + 1 - r := by omega
  have hsucc := hc.coboundary_succ (n - r) n (n + 1) (by omega) β (coboundary X n β)
  have hdd : coboundary X (n + 1) (coboundary X n β) = 0 := by
    change ((coboundary X (n + 1)).comp (coboundary X n)) β = 0
    rw [coboundary_comp_coboundary]; rfl
  rw [hdd, map_zero, LinearEquiv.map_zero, add_zero] at hsucc
  have hself := cupI_self_coboundary hc (n - r) n (by omega) β
  have hcast_d : ∀ {a b : ℕ} (hab : a = b) (φ : SingCochain X a),
      coboundary X b (cochainCast hab φ) = cochainCast (congrArg (· + 1) hab) (coboundary X a φ) := by
    intro a b hab φ; subst hab; rfl
  rw [map_add, hcast_d, hcast_d, hself, map_add, map_add,
    cochainCast_trans, cochainCast_trans, cochainCast_trans]
  have h1 : cochainCast (by omega : n + (n + 1) - (n + 1 - r) + 1 = (n + 1) + r)
      (coboundary X (n + (n + 1) - (n + 1 - r))
        (cupI (n + 1 - r) n (n + 1) β (coboundary X n β))) =
      cochainCast (by omega : n + (n + 1) - (n - r) = (n + 1) + r)
        (cochainCast (by omega : n + (n + 1) - (n - r + 1) + 1 = n + (n + 1) - (n - r))
          (coboundary X (n + (n + 1) - (n - r + 1))
            (cupI (n - r + 1) n (n + 1) β (coboundary X n β)))) := by
    rw [cochainCast_trans]
    exact coboundary_cupI_cast_congr hi.symm _ _ β (coboundary X n β)
  rw [h1, hsucc]
  simp only [map_add, cochainCast_trans]
  have hmain :
      cochainCast (cupISqDeg (n := n + 1) (k := r) (by omega))
        (cupI (n + 1 - r) (n + 1) (n + 1) (coboundary X n β) (coboundary X n β)) =
      cochainCast (by omega : (n + 1) + (n + 1) - (n - r + 1) = (n + 1) + r)
        (cupI (n - r + 1) (n + 1) (n + 1) (coboundary X n β) (coboundary X n β)) :=
    cupI_cast_congr hi.symm _ _ (coboundary X n β) (coboundary X n β)
  rw [hmain]
  have h2m : ∀ v : SingCochain X ((n + 1) + r), 2 * v = 0 := fun v => by
    rw [two_mul]; exact cochain_add_self v
  abel_nf
  simp [h2m]

private lemma cupI_zero_coboundary_self_eq_coboundary {X : Type} [TopologicalSpace X]
    (hc : CupICoboundaryBundle) (n : ℕ) (β : SingCochain X n) :
    cochainCast (by omega : (n + 1) + (n + 1) - 0 = (n + 1) + (n + 1))
      (cupI 0 (n + 1) (n + 1) (coboundary X n β) (coboundary X n β)) =
    cochainCast (by omega : (n + (n + 1)) + 1 = (n + 1) + (n + 1))
      (coboundary X (n + (n + 1)) (cupI 0 n (n + 1) β (coboundary X n β))) := by
  have h0 := hc.coboundary_zero n (n + 1) β (coboundary X n β)
  have hdd : coboundary X (n + 1) (coboundary X n β) = 0 := by
    change ((coboundary X (n + 1)).comp (coboundary X n)) β = 0
    rw [coboundary_comp_coboundary]; rfl
  rw [hdd, map_zero, LinearEquiv.map_zero, add_zero] at h0
  rw [h0, cochainCast_trans]

private noncomputable def toRelCohomologyClass {X : Type} [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, LinearMap.ker (relCoboundary X A n) →ₗ[ZMod 2] RelSingCohomology X A n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))

private lemma relToAbsMap_toRelCohomologyClass {X : Type} [TopologicalSpace X] (A : Set X)
    (n : ℕ) (z : LinearMap.ker (relCoboundary X A n)) :
    relToAbsMap X A n (toRelCohomologyClass A n z) =
      toCohomologyClass n ⟨z.1.1, congrArg Subtype.val z.2⟩ := by
  cases n <;> rfl

private lemma relCohomologyMap_toRelCohomologyClass {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (n : ℕ) (z : LinearMap.ker (relCoboundary Y B n)) :
    relCohomologyMap f hf n (toRelCohomologyClass B n z) =
      toRelCohomologyClass A n
        ⟨⟨cochainPullback f n z.1.1, by
            intro σ hσ; apply z.1.2; rintro _ ⟨t, rfl⟩; exact hf (hσ ⟨t, rfl⟩)⟩, by
          apply Subtype.ext
          change coboundary X n (cochainPullback f n z.1.1) = 0
          have hz : coboundary Y n z.1.1 = 0 := congrArg Subtype.val z.2
          rw [coboundary_pullback, hz, map_zero]⟩ := by
  cases n <;> rfl

private lemma suspCohomMap_sq_top_coboundary (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (X : Type) [TopologicalSpace X] (k : ℕ)
    (β : SingCochain ↥(suspOpenUpper X) k)
    (g : SingCochain (Suspension X) (k + 1))
    (hβ_cob : coboundary ↥(suspOpenUpper X) k β =
      cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) g) :
    coboundary ↥(suspOpenUpper X) ((k + 1) + k)
        (cochainCast (by omega : k + (k + 1) = (k + 1) + k)
          (cupI 0 k (k + 1) β (coboundary ↥(suspOpenUpper X) k β))) =
      cochainPullback (subtypeIncl (suspOpenUpper X)) ((k + 1) + (k + 1))
        (cochainCast (cupISqDeg (n := k + 1) (k := k + 1) (le_refl _))
          (cupI (k + 1 - (k + 1)) (k + 1) (k + 1) g g)) := by
  have hcast_d : ∀ {a b : ℕ} (hab : a = b) (φ : SingCochain ↥(suspOpenUpper X) a),
      coboundary ↥(suspOpenUpper X) b (cochainCast hab φ) =
        cochainCast (congrArg (· + 1) hab) (coboundary ↥(suspOpenUpper X) a φ) := by
    intro a b hab φ; subst hab; rfl
  have hcast_pb : ∀ {a b : ℕ} (hab : a = b) (φ : SingCochain (Suspension X) a),
      cochainCast hab (cochainPullback (subtypeIncl (suspOpenUpper X)) a φ) =
        cochainPullback (subtypeIncl (suspOpenUpper X)) b (cochainCast hab φ) := by
    intro a b hab φ; subst hab; rfl
  rw [hcast_d]
  have h0eq := cupI_zero_coboundary_self_eq_coboundary hc k β
  refine h0eq.symm.trans ?_
  rw [hβ_cob]
  have h0cast := cupI_cast_congr (by omega : 0 = k + 1 - (k + 1))
    (by omega : (k + 1) + (k + 1) - 0 = (k + 1) + (k + 1))
    (cupISqDeg (n := k + 1) (k := k + 1) (le_refl _))
    (cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) g)
    (cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) g)
  rw [h0cast, hb.natural, hcast_pb]

/-- `S.sq r` commutes with the suspension homomorphism `suspCohomMap` in all degrees `k`. -/
lemma suspCohomMap_sq (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    {X : Type} [TopologicalSpace X] (k : ℕ) (r : ℕ) (x : SingCohomology X k) :
    S.sq r (k + 1) (suspCohomMap (X := X) k x) =
      cohomologyCast (by omega : (k + r) + 1 = (k + 1) + r)
        (suspCohomMap (X := X) (k + r) (S.sq r k x)) := by
  by_cases hr_gt : k + 1 < r
  · have h1 : S.sq r (k + 1) (suspCohomMap (X := X) k x) = 0 := hS.1 r (k + 1) hr_gt _
    have h2 : S.sq r k x = 0 := hS.1 r k (by omega) x
    rw [h1, h2, LinearMap.map_zero, LinearEquiv.map_zero]
  · have hr_le : r ≤ k + 1 := Nat.le_of_not_lt hr_gt
    let zq : RelSingCohomology (Suspension X) (suspOpenLower X) (k + 1) :=
      (suspExcisionEquiv X (k + 1)).symm
        (connectingMap ↥(suspOpenUpper X) (suspBand X) k (cohomologyMap (suspEqProj X) k x))
    have hzq_exc : suspExcisionEquiv X (k + 1) zq =
        connectingMap ↥(suspOpenUpper X) (suspBand X) k (cohomologyMap (suspEqProj X) k x) :=
      (suspExcisionEquiv X (k + 1)).apply_symm_apply _
    obtain ⟨γ, hγ⟩ := Submodule.Quotient.mk_surjective
      (p := LinearMap.range (relCoboundaryToKer (Suspension X) (suspOpenLower X) k)) zq
    have hLHS_rel : suspCohomMap (X := X) k x =
        toCohomologyClass (k + 1) ⟨γ.1.1, congrArg Subtype.val γ.2⟩ := by
      change relToAbsMap (Suspension X) (suspOpenLower X) (k + 1) zq = _
      rw [← hγ]; rfl
    let γAbs : LinearMap.ker (coboundary (Suspension X) (k + 1)) :=
      ⟨γ.1.1, congrArg Subtype.val γ.2⟩
    have hγSq_rel : (cupISqCocycle hc (k + 1) r hr_le γAbs).1 ∈
        RelSingCochain (Suspension X) (suspOpenLower X) ((k + 1) + r) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero]
      change cochainPullback (subtypeIncl (suspOpenLower X)) ((k + 1) + r)
        (cochainCast (cupISqDeg hr_le) (cupI (k + 1 - r) (k + 1) (k + 1) γ.1.1 γ.1.1)) = 0
      rw [cochainCast_pullback, ← hb.natural]
      have hγ0 : cochainPullback (subtypeIncl (suspOpenLower X)) (k + 1) γ.1.1 = 0 :=
        (mem_relSingCochain_iff_pullback_eq_zero _ _ _).mp γ.1.2
      rw [hγ0, map_zero, map_zero]
    let γSq : LinearMap.ker (relCoboundary (Suspension X) (suspOpenLower X) ((k + 1) + r)) :=
      ⟨⟨(cupISqCocycle hc (k + 1) r hr_le γAbs).1, hγSq_rel⟩,
       Subtype.ext (cupISqCocycle hc (k + 1) r hr_le γAbs).2⟩
    have hLHS_eq : S.sq r (k + 1) (suspCohomMap (X := X) k x) =
        relToAbsMap (Suspension X) (suspOpenLower X) ((k + 1) + r)
          (toRelCohomologyClass (suspOpenLower X) ((k + 1) + r) γSq) := by
      rw [hLHS_rel, hS.2 r (k + 1) hr_le γAbs, relToAbsMap_toRelCohomologyClass]
    rcases exists_cocycle_rep k x with ⟨αX, rfl⟩
    let α : LinearMap.ker (coboundary ↥(suspBand X) k) :=
      ⟨cochainPullback (suspEqProj X) k αX.1, by
        change coboundary ↥(suspBand X) k (cochainPullback (suspEqProj X) k αX.1) = 0
        rw [coboundary_pullback, αX.2, map_zero]⟩
    have hα_eq : cohomologyMap (suspEqProj X) k (toCohomologyClass k αX) =
        toCohomologyClass k α := cohomologyMap_toCohomologyClass _ k αX
    have hδ_eq : (Submodule.Quotient.mk (⟨⟨cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1,
          by intro σ hσ; apply γ.1.2; rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩⟩, by
          apply Subtype.ext
          change coboundary ↥(suspOpenUpper X) (k + 1)
            (cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1) = 0
          have hγc : coboundary (Suspension X) (k + 1) γ.1.1 = 0 := congrArg Subtype.val γ.2
          rw [coboundary_pullback, hγc, map_zero]⟩ :
          LinearMap.ker (relCoboundary ↥(suspOpenUpper X) (suspBand X) (k + 1))) :
          RelSingCohomology ↥(suspOpenUpper X) (suspBand X) (k + 1)) =
        Submodule.Quotient.mk (connectingCocycle ↥(suspOpenUpper X) (suspBand X) k α) := by
      have hmk : connectingMap ↥(suspOpenUpper X) (suspBand X) k (toCohomologyClass k α) =
          Submodule.Quotient.mk (connectingCocycle ↥(suspOpenUpper X) (suspBand X) k α) := by
        cases k <;> rfl
      rw [← hmk, ← hα_eq, ← hzq_exc, ← hγ]
      rfl
    rw [Submodule.Quotient.eq] at hδ_eq
    rcases hδ_eq with ⟨ρ, hρ⟩
    have hρ_val : coboundary ↥(suspOpenUpper X) k ρ.1 =
        cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1 -
          coboundary ↥(suspOpenUpper X) k (extendCochain ↥(suspOpenUpper X) (suspBand X) k α.1) :=
      congrArg (fun t => t.1.1) hρ
    let β : SingCochain ↥(suspOpenUpper X) k :=
      extendCochain ↥(suspOpenUpper X) (suspBand X) k α.1 + ρ.1
    have hβ_pull : cochainPullback (subtypeIncl (suspBand X)) k β = α.1 := by
      simp only [β, map_add, pullback_extendCochain,
        (mem_relSingCochain_iff_pullback_eq_zero _ _ _).mp ρ.2, add_zero]
    have hβ_cob : coboundary ↥(suspOpenUpper X) k β =
        cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1 := by
      simp only [β, map_add, hρ_val, add_sub_cancel]
    by_cases hrk : r ≤ k
    · have hdeg : (k + r) + 1 = (k + 1) + r := by omega
      let zq_rhs : RelSingCohomology (Suspension X) (suspOpenLower X) ((k + r) + 1) :=
        (suspExcisionEquiv X ((k + r) + 1)).symm
          (connectingMap ↥(suspOpenUpper X) (suspBand X) (k + r)
            (cohomologyMap (suspEqProj X) (k + r) (S.sq r k (toCohomologyClass k αX))))
      have hrel_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (w : RelSingCohomology (Suspension X) (suspOpenLower X) m₁),
          cohomologyCast hm (relToAbsMap (Suspension X) (suspOpenLower X) m₁ w) =
            relToAbsMap (Suspension X) (suspOpenLower X) m₂ (hm ▸ w) := by
        intro m₁ m₂ hm w; subst hm; rfl
      rw [hLHS_eq]
      change relToAbsMap (Suspension X) (suspOpenLower X) ((k + 1) + r)
          (toRelCohomologyClass (suspOpenLower X) ((k + 1) + r) γSq) =
        cohomologyCast hdeg (relToAbsMap (Suspension X) (suspOpenLower X) ((k + r) + 1) zq_rhs)
      rw [hrel_cast hdeg zq_rhs]
      congr 1
      apply (suspExcisionEquiv X ((k + 1) + r)).injective
      have h_exc_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (w : RelSingCohomology (Suspension X) (suspOpenLower X) m₁),
          suspExcisionEquiv X m₂ (hm ▸ w) = hm ▸ (suspExcisionEquiv X m₁ w) := by
        intro m₁ m₂ hm w; subst hm; rfl
      rw [h_exc_cast hdeg zq_rhs]
      dsimp only [zq_rhs]
      rw [(suspExcisionEquiv X ((k + r) + 1)).apply_symm_apply]
      rw [hS.2 r k hrk αX, cohomologyMap_toCohomologyClass]
      let αSq : LinearMap.ker (coboundary ↥(suspBand X) (k + r)) :=
        ⟨cochainPullback (suspEqProj X) (k + r) (cupISqCocycle hc k r hrk αX).1, by
          change coboundary ↥(suspBand X) (k + r) _ = 0
          rw [coboundary_pullback, (cupISqCocycle hc k r hrk αX).2, map_zero]⟩
      let lift_β : SingCochain ↥(suspOpenUpper X) (k + r) :=
        cochainCast (cupISqDeg hrk) (cupI (k - r) k k β β) +
        cochainCast (by omega : k + (k + 1) - (k + 1 - r) = k + r)
          (cupI (k + 1 - r) k (k + 1) β (coboundary ↥(suspOpenUpper X) k β))
      have hlift_pull : cochainPullback (subtypeIncl (suspBand X)) (k + r) lift_β = αSq.1 := by
        simp only [lift_β, αSq, map_add, cochainCast_pullback, ← hb.natural, hβ_pull]
        have hδβ0 : cochainPullback (subtypeIncl (suspBand X)) (k + 1)
            (coboundary ↥(suspOpenUpper X) k β) = 0 := by
          rw [← coboundary_pullback, hβ_pull, α.2]
        rw [hδβ0, map_zero, map_zero, add_zero]
        change cochainCast (cupISqDeg hrk) (cupI (k - r) k k α.1 α.1) =
          cochainPullback (suspEqProj X) (k + r)
            (cochainCast (cupISqDeg hrk) (cupI (k - r) k k αX.1 αX.1))
        rw [cochainCast_pullback, ← hb.natural]
      have hlift_cob_eq : coboundary ↥(suspOpenUpper X) (k + r) lift_β =
          cochainCast hdeg.symm
            (cochainPullback (subtypeIncl (suspOpenUpper X)) ((k + 1) + r) γSq.1.1) := by
        have hcup := cupI_coboundary_self_eq_coboundary hc k r hrk β
        have hcup' : coboundary ↥(suspOpenUpper X) (k + r) lift_β =
            cochainCast hdeg.symm
              (cochainCast (cupISqDeg (n := k + 1) (k := r) hr_le)
                (cupI (k + 1 - r) (k + 1) (k + 1)
                  (coboundary ↥(suspOpenUpper X) k β) (coboundary ↥(suspOpenUpper X) k β))) := by
          rw [hcup, cochainCast_trans]; rfl
        rw [hcup', hβ_cob]
        change cochainCast hdeg.symm
          (cochainCast (cupISqDeg (n := k + 1) (k := r) hr_le)
            (cupI (k + 1 - r) (k + 1) (k + 1)
              (cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1)
              (cochainPullback (subtypeIncl (suspOpenUpper X)) (k + 1) γ.1.1))) =
          cochainCast hdeg.symm
            (cochainPullback (subtypeIncl (suspOpenUpper X)) ((k + 1) + r)
              (cochainCast (cupISqDeg hr_le) (cupI (k + 1 - r) (k + 1) (k + 1) γ.1.1 γ.1.1)))
        rw [hb.natural, cochainCast_pullback]
      have hlift_rel : coboundary ↥(suspOpenUpper X) (k + r) lift_β ∈
          RelSingCochain ↥(suspOpenUpper X) (suspBand X) ((k + r) + 1) := by
        rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hlift_pull, αSq.2]
      have hlift_cocyc : relCoboundary ↥(suspOpenUpper X) (suspBand X) ((k + r) + 1)
          ⟨coboundary ↥(suspOpenUpper X) (k + r) lift_β, hlift_rel⟩ = 0 := by
        apply Subtype.ext
        change ((coboundary ↥(suspOpenUpper X) ((k + r) + 1)).comp
          (coboundary ↥(suspOpenUpper X) (k + r))) lift_β = 0
        rw [coboundary_comp_coboundary]; rfl
      rw [connectingMap_toCohomologyClass_eq_of_lift _ _ (k + r) αSq lift_β
        hlift_pull hlift_rel hlift_cocyc]
      change relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) ((k + 1) + r)
          (toRelCohomologyClass (suspOpenLower X) ((k + 1) + r) γSq) = _
      rw [relCohomologyMap_toRelCohomologyClass]
      have hcast_toRel : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (w₁ : LinearMap.ker (relCoboundary ↥(suspOpenUpper X) (suspBand X) m₁))
          (w₂ : LinearMap.ker (relCoboundary ↥(suspOpenUpper X) (suspBand X) m₂))
          (hw : w₁.1.1 = cochainCast hm.symm w₂.1.1),
          toRelCohomologyClass (suspBand X) m₂ w₂ =
            hm ▸ toRelCohomologyClass (suspBand X) m₁ w₁ := by
        intro m₁ m₂ hm w₁ w₂ hw
        subst hm
        congr 1; apply Subtype.ext; apply Subtype.ext; exact hw.symm
      exact hcast_toRel hdeg
        ⟨⟨coboundary ↥(suspOpenUpper X) (k + r) lift_β, hlift_rel⟩, hlift_cocyc⟩ _ hlift_cob_eq
    · have hr_eq : r = k + 1 := by omega
      subst hr_eq
      rw [hS.1 (k + 1) k (by omega) (toCohomologyClass k αX), map_zero, map_zero, hLHS_eq]
      suffices h0 : toRelCohomologyClass (suspOpenLower X) ((k + 1) + (k + 1)) γSq = 0 by
        rw [h0, map_zero]
      apply (suspExcisionEquiv X ((k + 1) + (k + 1))).injective
      rw [map_zero]
      change relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) ((k + 1) + (k + 1))
        (toRelCohomologyClass (suspOpenLower X) ((k + 1) + (k + 1)) γSq) = 0
      rw [relCohomologyMap_toRelCohomologyClass]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      let wit : SingCochain ↥(suspOpenUpper X) (k + (k + 1)) :=
        cupI 0 k (k + 1) β (coboundary ↥(suspOpenUpper X) k β)
      have hwit_rel : wit ∈ RelSingCochain ↥(suspOpenUpper X) (suspBand X) (k + (k + 1)) := by
        rw [mem_relSingCochain_iff_pullback_eq_zero]
        change cochainPullback (subtypeIncl (suspBand X)) (k + (k + 1) - 0)
          (cupI 0 k (k + 1) β (coboundary ↥(suspOpenUpper X) k β)) = 0
        rw [← hb.natural]
        have hδβ0 : cochainPullback (subtypeIncl (suspBand X)) (k + 1)
            (coboundary ↥(suspOpenUpper X) k β) = 0 := by
          rw [← coboundary_pullback, hβ_pull, α.2]
        rw [hδβ0, map_zero]
      have hcast_pb : ∀ {a b : ℕ} (hab : a = b) (φ : SingCochain ↥(suspOpenUpper X) a),
          cochainPullback (subtypeIncl (suspBand X)) b (cochainCast hab φ) =
            cochainCast hab (cochainPullback (subtypeIncl (suspBand X)) a φ) := by
        intro a b hab φ; subst hab; rfl
      refine ⟨⟨cochainCast (by omega : k + (k + 1) = (k + 1) + k) wit, by
        rw [mem_relSingCochain_iff_pullback_eq_zero]
        change cochainPullback (subtypeIncl (suspBand X)) ((k + 1) + k)
          (cochainCast (by omega : k + (k + 1) = (k + 1) + k) wit) = 0
        rw [hcast_pb, (mem_relSingCochain_iff_pullback_eq_zero _ _ _).mp hwit_rel, map_zero]⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact suspCohomMap_sq_top_coboundary hb hc X k β γ.1.1 hβ_cob

/-! ### Part 6: Existential iterated suspension (opaque target space) -/

private lemma exists_iterSusp_map (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    {X : Type} [TopologicalSpace X] (x₀ : X) :
    ∀ d : ℕ, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : Y)
      (f : ∀ k : ℕ, SingCohomology X k →ₗ[ZMod 2] SingCohomology Y (k + d)),
      (∀ k : ℕ, 1 ≤ k → Function.Injective (f k)) ∧
      (∀ (k r : ℕ) (x : SingCohomology X k),
        S.sq r (k + d) (f k x) =
          cohomologyCast (by omega : (k + r) + d = (k + d) + r) (f (k + r) (S.sq r k x)))
  | 0 => ⟨X, inferInstance, x₀, fun _ => LinearMap.id,
      fun _ _ => Function.injective_id, fun _ _ _ => rfl⟩
  | d + 1 => by
    rcases exists_iterSusp_map hb hc S hS x₀ d with ⟨Y, instY, y₀, f, hf_inj, hf_sq⟩
    refine ⟨Suspension Y, inferInstance, suspSouthPole y₀,
      fun k => (suspCohomMap (X := Y) (k + d)).comp (f k), ?_, ?_⟩
    · intro k hk
      exact (suspCohomMap_injective y₀ (k + d) (by omega)).comp (hf_inj k hk)
    · intro k r x
      change S.sq r ((k + d) + 1) (suspCohomMap (X := Y) (k + d) (f k x)) = _
      rw [suspCohomMap_sq hb hc S hS (k + d) r (f k x), hf_sq k r x]
      have hcast_susp : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : SingCohomology Y m₁),
          suspCohomMap (X := Y) m₂ (cohomologyCast hm u) =
            cohomologyCast (congrArg (· + 1) hm) (suspCohomMap (X := Y) m₁ u) := by
        intro m₁ m₂ hm u; subst hm; rfl
      rw [hcast_susp (by omega : (k + r) + d = (k + d) + r), cohomologyCast_trans]
      rfl

/-! ### Part 7: Main reduction theorem `BMMTheorem03 S → SteenrodAdemAxiom S` -/

private lemma singCohomology_subsingleton_of_isEmpty {X : Type} [TopologicalSpace X]
    (hX : IsEmpty X) (k : ℕ) : Subsingleton (SingCohomology X k) := by
  have hco : ∀ m : ℕ, Subsingleton (SingCochain X m) := fun m =>
    ⟨fun φ ψ => by
      ext σ
      let v0 : StdSimplex m := ⟨fun i : Fin (m + 1) => if i = 0 then 1 else 0, by
        change ∑ i : Fin (m + 1), (if i = (0 : Fin (m + 1)) then (1 : NNReal) else 0) = 1
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
      exact hX.elim (σ v0)⟩
  cases k with
  | zero =>
    haveI := hco 0
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  | succ k =>
    haveI := hco (k + 1)
    exact ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with
      | _ φ =>
        induction b using Submodule.Quotient.induction_on with
        | _ ψ =>
          congr 1; exact Subtype.ext (Subsingleton.elim φ.1 ψ.1)⟩

/-- Pure algebraic specialization of `BMMTheorem03 S` at degree `N = 2^m - 1 + b`
with `p = 2^m - 1` and `q = 2 * N - a`. -/
private lemma bmm03_to_adem_at_N (S : SteenrodSquareOperations) (hBMM : BMMTheorem03 S)
    {Y : Type} [TopologicalSpace Y] {a b m N p q : ℕ}
    (ha : 0 < a) (hab : a < 2 * b) (hm : a + b < 2 ^ m)
    (hN : N = 2 ^ m - 1 + b) (hp : p = 2 ^ m - 1) (hq : q = 2 * N - a)
    (y : SingCohomology Y N) :
    S.sq a (N + b) (S.sq b N y) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        if hc_le : c ≤ a / 2 then
          ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (N + c) + (a + b - c) = (N + b) + a)
              (S.sq (a + b - c) (N + c) (S.sq c N y))
        else 0 := by
  have hsym := hBMM N p q (by omega) (by omega) y
  have hdeg_out : 4 * N - p - q = (N + b) + a := by omega
  have hsum2 :
      (∑ ℓ ∈ Finset.range (p / 2 + 1),
        if hℓ : q + ℓ ≤ 2 * N then
          ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (N + (N - p + ℓ)) + (2 * N - q - ℓ) = 4 * N - p - q)
              (S.sq (2 * N - q - ℓ) (N + (N - p + ℓ)) (S.sq (N - p + ℓ) N y))
        else 0) =
      cohomologyCast hdeg_out.symm (S.sq a (N + b) (S.sq b N y)) := by
    rw [Finset.sum_eq_single 0]
    · have hq0 : q + 0 ≤ 2 * N := by omega
      rw [dif_pos hq0]
      simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_self, Nat.cast_one, one_smul, add_zero]
      exact sq2_cast_congr S (by omega : N - p = b) (by omega : 2 * N - q = a) _ _ y
    · intro ℓ hℓ_mem hℓ0
      have hℓ_le : ℓ ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem)
      split_ifs with hcond
      · have hch : ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) = 0 := by
          rw [hp]
          exact choose_two_pow_sub_one_sub_mod2 m ℓ (by omega) (by omega)
        rw [hch, zero_smul]
      · rfl
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  have hsum1 :
      (∑ ℓ ∈ Finset.range (q / 2 + 1),
        if hℓ : q ≤ N + ℓ ∧ p + ℓ ≤ 2 * N then
          ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (N + (N + ℓ - q)) + (2 * N - p - ℓ) = 4 * N - p - q)
              (S.sq (2 * N - p - ℓ) (N + (N + ℓ - q)) (S.sq (N + ℓ - q) N y))
        else 0) =
      cohomologyCast hdeg_out.symm
        (∑ c ∈ Finset.range (a / 2 + 1),
          if hc_le : c ≤ a / 2 then
            ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
              cohomologyCast (by omega : (N + c) + (a + b - c) = (N + b) + a)
                (S.sq (a + b - c) (N + c) (S.sq c N y))
          else 0) := by
    rw [map_sum]
    have hsplit :
        (∑ ℓ ∈ Finset.range (q / 2 + 1),
          if hℓ : q ≤ N + ℓ ∧ p + ℓ ≤ 2 * N then
            ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
              cohomologyCast (by omega : (N + (N + ℓ - q)) + (2 * N - p - ℓ) = 4 * N - p - q)
                (S.sq (2 * N - p - ℓ) (N + (N + ℓ - q)) (S.sq (N + ℓ - q) N y))
          else 0) =
        ∑ ℓ ∈ (Finset.range (q / 2 + 1)).filter (fun ℓ => q ≤ N + ℓ ∧ p + ℓ ≤ 2 * N),
          if hℓ : q ≤ N + ℓ ∧ p + ℓ ≤ 2 * N then
            ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
              cohomologyCast (by omega : (N + (N + ℓ - q)) + (2 * N - p - ℓ) = 4 * N - p - q)
                (S.sq (2 * N - p - ℓ) (N + (N + ℓ - q)) (S.sq (N + ℓ - q) N y))
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs <;> rfl
    rw [hsplit]
    refine Finset.sum_nbij (fun ℓ => N + ℓ - q) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      have h2 := (Finset.mem_filter.mp hℓ).2
      have hle : ℓ ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro ℓ₁ h₁ ℓ₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      change N + ℓ₁ - q = N + ℓ₂ - q at heq
      omega
    · intro c hc
      have hcle : c ≤ a / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      refine ⟨N - a + c, ?_, by dsimp only; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      have hcond := (Finset.mem_filter.mp hℓ).2
      have hle : ℓ ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
      have hc_le : N + ℓ - q ≤ a / 2 := by omega
      dsimp only
      rw [dif_pos hcond, dif_pos hc_le, map_smul, cohomologyCast_trans]
      have hqℓ : q - ℓ = 2 ^ m + (b - (N + ℓ - q) - 1) := by omega
      have hq2ℓ : q - 2 * ℓ = a - 2 * (N + ℓ - q) := by omega
      have hch : ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) =
          ((Nat.choose (b - (N + ℓ - q) - 1) (a - 2 * (N + ℓ - q)) : ℕ) : ZMod 2) := by
        rw [hqℓ, hq2ℓ]
        exact choose_add_two_pow_mod2 m (b - (N + ℓ - q) - 1) (a - 2 * (N + ℓ - q)) (by omega)
      have hsq :
          cohomologyCast (by omega : (N + (N + ℓ - q)) + (2 * N - p - ℓ) = 4 * N - p - q)
            (S.sq (2 * N - p - ℓ) (N + (N + ℓ - q)) (S.sq (N + ℓ - q) N y)) =
          cohomologyCast
            ((by omega : (N + (N + ℓ - q)) + (a + b - (N + ℓ - q)) = (N + b) + a).trans
              hdeg_out.symm)
            (S.sq (a + b - (N + ℓ - q)) (N + (N + ℓ - q)) (S.sq (N + ℓ - q) N y)) :=
        sq2_cast_congr S rfl (by omega : 2 * N - p - ℓ = a + b - (N + ℓ - q)) _ _ y
      exact congrArg₂ (HSMul.hSMul) hch hsq
  rw [hsum1, hsum2, ← map_add] at hsym
  have hsum_eq0 :
      (∑ c ∈ Finset.range (a / 2 + 1),
        if hc_le : c ≤ a / 2 then
          ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (N + c) + (a + b - c) = (N + b) + a)
              (S.sq (a + b - c) (N + c) (S.sq c N y))
        else 0) +
      S.sq a (N + b) (S.sq b N y) = 0 := by
    apply (cohomologyCast hdeg_out.symm).injective
    rw [map_zero]
    exact hsym
  have hv2 : S.sq a (N + b) (S.sq b N y) + S.sq a (N + b) (S.sq b N y) = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have h2 : ((1 : ZMod 2) + 1) • S.sq a (N + b) (S.sq b N y) = 0 := by
      rw [h11, zero_smul]
    simpa [add_smul] using h2
  calc S.sq a (N + b) (S.sq b N y)
      = 0 + S.sq a (N + b) (S.sq b N y) := (zero_add _).symm
    _ = _ + S.sq a (N + b) (S.sq b N y) := by rw [← hsum_eq0]
    _ = _ + (S.sq a (N + b) (S.sq b N y) + S.sq a (N + b) (S.sq b N y)) := add_assoc _ _ _
    _ = _ := by rw [hv2, add_zero]

/-- BMM (2021) §5.3.1: the symmetric Adem identity `BMMTheorem03 S` implies the
standard Adem relations `SteenrodAdemAxiom S`. -/
theorem adem_from_bmm03 (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    (hBMM : BMMTheorem03 S) : SteenrodAdemAxiom S := by
  intro a b ha hab X _ n x
  by_cases hX : IsEmpty X
  · haveI := singCohomology_subsingleton_of_isEmpty hX ((n + b) + a)
    exact Subsingleton.elim _ _
  rw [not_isEmpty_iff] at hX
  obtain ⟨x₀⟩ := hX
  by_cases hn0 : n = 0
  · subst hn0
    have hb_pos : 0 < b := by omega
    rw [hS.1 b 0 hb_pos x, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with hc_le
    · by_cases hc0 : c = 0
      · subst hc0
        rw [hS.1 (a + b - 0) (0 + 0) (by omega) _, map_zero, smul_zero]
      · rw [hS.1 c 0 (by omega) x, map_zero, map_zero, smul_zero]
    · rfl
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, hm_lt⟩ : ∃ m : ℕ, a + b + n < 2 ^ m :=
    ⟨a + b + n + 1, lt_trans (by omega : a + b + n < a + b + n + 1) Nat.lt_two_pow_self⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ m - 1 + b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n + d = N := ⟨N - n, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ m - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * N - a := ⟨_, rfl⟩
  rcases exists_iterSusp_map hb hc S hS x₀ d with ⟨Y, instY, _, f, hf_inj, hf_sq⟩
  obtain ⟨y, hy⟩ : ∃ y : SingCohomology Y N, y = cohomologyCast hd (f n x) := ⟨_, rfl⟩
  have hN_eq := bmm03_to_adem_at_N S hBMM ha hab (by omega) hN hp hq y
  have hsq2_susp : ∀ (r₁ r₂ : ℕ),
      S.sq r₂ (N + r₁) (S.sq r₁ N y) =
        cohomologyCast (by omega : ((n + r₁) + r₂) + d = (N + r₁) + r₂)
          (f ((n + r₁) + r₂) (S.sq r₂ (n + r₁) (S.sq r₁ n x))) := by
    intro r₁ r₂
    rw [hy, sq_cohomologyCast S r₁ hd, hf_sq n r₁ x,
      cohomologyCast_trans, sq_cohomologyCast S r₂,
      hf_sq (n + r₁) r₂ (S.sq r₁ n x),
      cohomologyCast_trans]
  have hf_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (u : SingCohomology X k₁),
      f k₂ (cohomologyCast hk u) = cohomologyCast (congrArg (· + d) hk) (f k₁ u) := by
    intro k₁ k₂ hk u; subst hk; rfl
  have hLHS_push : S.sq a (N + b) (S.sq b N y) =
      cohomologyCast (by omega : ((n + b) + a) + d = (N + b) + a)
        (f ((n + b) + a) (S.sq a (n + b) (S.sq b n x))) :=
    hsq2_susp b a
  have hRHS_push :
      (∑ c ∈ Finset.range (a / 2 + 1),
        if hc_le : c ≤ a / 2 then
          ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (N + c) + (a + b - c) = (N + b) + a)
              (S.sq (a + b - c) (N + c) (S.sq c N y))
        else 0) =
      cohomologyCast (by omega : ((n + b) + a) + d = (N + b) + a)
        (f ((n + b) + a)
          (∑ c ∈ Finset.range (a / 2 + 1),
            if hc_le : c ≤ a / 2 then
              ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
                cohomologyCast (by omega : (n + c) + (a + b - c) = (n + b) + a)
                  (S.sq (a + b - c) (n + c) (S.sq c n x))
            else 0)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc_le
    · rw [hsq2_susp c (a + b - c), cohomologyCast_trans, map_smul, map_smul,
        hf_cast (by omega : (n + c) + (a + b - c) = (n + b) + a),
        cohomologyCast_trans]
    · simp
  rw [hLHS_push, hRHS_push] at hN_eq
  exact hf_inj ((n + b) + a) (by omega)
    ((cohomologyCast (by omega : ((n + b) + a) + d = (N + b) + a)).injective hN_eq)

end HopfInvariantOne.Impl.SteenrodSquares.Adem

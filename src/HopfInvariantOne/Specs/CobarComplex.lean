import HopfInvariantOne.Specs.SteenrodAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cobar Construction `F(A*)` on the Milnor Dual Hopf Algebra

Strict formalization of the cobar complex `F(A*)` (dual to the bar resolution `B̄(A)`),
its coboundary `δ`, cohomology `H*(A) = Ext_A(ℤ₂, ℤ₂)`, concatenation cup product,
and the fundamental classes `h_i = {[ξ₁^{2^i}]} ∈ H¹(A)`, following
J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics, Vol. 72, No. 1 (1960), §§2.2, 2.4–2.5 (pp. 33–35, 42–45).
-/

namespace HopfInvariantOne.Specs.CobarComplex

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Elementary characteristic-2 Frobenius identity `(x + y)^2 = x^2 + y^2` in any
commutative `ℤ₂`-algebra. -/
private theorem add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private theorem add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private theorem sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_zmod2, ih]

/-- Projection `A* → Ā*` subtracting the constant term `ε(p) · 1`. -/
noncomputable def augProj : MilnorDual →ₗ[ZMod 2] milnorAugIdeal where
  toFun p := ⟨p - algebraMap (ZMod 2) MilnorDual (milnorCounit p), by
    change milnorCounit (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p)) = 0
    simp⟩
  map_add' p q := by
    ext
    simp [map_add, sub_add_sub_comm]
  map_smul' r p := by
    ext
    simp [map_smul, Algebra.smul_def, mul_sub]

@[simp]
theorem augProj_one : augProj 1 = 0 := by
  ext
  simp [augProj]

@[simp]
theorem augProj_algebraMap (r : ZMod 2) : augProj (algebraMap (ZMod 2) MilnorDual r) = 0 := by
  ext
  simp [augProj]

@[simp]
theorem augProj_subtype (x : milnorAugIdeal) : augProj x.1 = x := by
  ext
  have hx : milnorCounit x.1 = 0 := x.2
  simp [augProj, hx]

/-- Reduced coproduct `φ̄* : Ā* → Ā* ⊗ Ā*`, given by `(augProj ⊗ augProj) ∘ φ*`. -/
noncomputable def milnorBarComul :
    milnorAugIdeal →ₗ[ZMod 2] TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal :=
  (TensorProduct.map augProj augProj).comp
    (milnorComul.toLinearMap.comp milnorAugIdeal.subtype)

/-- Coassociativity of `milnorComul` on `MilnorDual`. -/
theorem milnorComul_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorComul (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorComul).comp milnorComul := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hpow : ∀ (n m : ℕ),
      milnorComul (xi n ^ (2 ^ m)) =
        ∑ j ∈ Finset.range (n + 1),
          (xi (n - j) ^ (2 ^ (j + m))) ⊗ₜ[ZMod 2] (xi j ^ (2 ^ m)) := by
    intro n m
    rw [map_pow]
    by_cases hn : n = 0
    · subst hn
      simp [xi_zero, Algebra.TensorProduct.one_def]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [xi_pos hnpos]
      simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
      rw [sum_pow_two_pow_zmod2]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]
  have hmilnor_xi : ∀ (r : ℕ),
      milnorComul (xi r) =
        ∑ c ∈ Finset.range (r + 1), (xi (r - c) ^ (2 ^ c)) ⊗ₜ[ZMod 2] xi c := by
    intro r
    by_cases hr : r = 0
    · subst hr
      simp [xi_zero, Algebra.TensorProduct.one_def]
    · rw [xi_pos (Nat.pos_of_ne_zero hr)]
      simp [milnorComul]
  have hL :
      (∑ i ∈ Finset.range ((k : ℕ) + 1),
        (Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual)
          ((milnorComul (xi ((k : ℕ) - i) ^ 2 ^ i)) ⊗ₜ[ZMod 2] xi i)) =
      ∑ i ∈ Finset.range ((k : ℕ) + 1), ∑ j ∈ Finset.range ((k : ℕ) - i + 1),
        (xi ((k : ℕ) - i - j) ^ (2 ^ (j + i))) ⊗ₜ[ZMod 2]
          ((xi j ^ (2 ^ i)) ⊗ₜ[ZMod 2] xi i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hpow, TensorProduct.sum_tmul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hR :
      (∑ r ∈ Finset.range ((k : ℕ) + 1),
        (xi ((k : ℕ) - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] (milnorComul (xi r))) =
      ∑ r ∈ Finset.range ((k : ℕ) + 1), ∑ c ∈ Finset.range (r + 1),
        (xi ((k : ℕ) - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2]
          ((xi (r - c) ^ (2 ^ c)) ⊗ₜ[ZMod 2] xi c) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hmilnor_xi, TensorProduct.tmul_sum]
  change (∑ i ∈ Finset.range ((k : ℕ) + 1),
      (Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual)
        ((milnorComul (xi ((k : ℕ) - i) ^ 2 ^ i)) ⊗ₜ[ZMod 2] xi i)) =
    ∑ r ∈ Finset.range ((k : ℕ) + 1),
      (xi ((k : ℕ) - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] (milnorComul (xi r))
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hsum, hfst⟩
    have h1 : p₁.1 = p₂.1 := by simpa using hfst
    have h2 : p₁.2 = p₂.2 := by omega
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · refine Sigma.ext (by dsimp only; omega) ?_
      exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : (k : ℕ) - p.1 - p.2 = (k : ℕ) - (p.1 + p.2) := by omega
    have h2 : p.2 + p.1 = p.1 + p.2 := Nat.add_comm p.2 p.1
    have h3 : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
    rw [h1, h2, h3]

/-- Coassociativity of the reduced coproduct `milnorBarComul` on `milnorAugIdeal`. -/
theorem milnorBarComul_coassoc :
    (TensorProduct.assoc (ZMod 2) milnorAugIdeal milnorAugIdeal milnorAugIdeal).toLinearMap.comp
      ((TensorProduct.map milnorBarComul LinearMap.id).comp milnorBarComul) =
    (TensorProduct.map LinearMap.id milnorBarComul).comp milnorBarComul := by
  have hproj_comp :
      (TensorProduct.map augProj augProj).comp
        (milnorComul.toLinearMap.comp (milnorAugIdeal.subtype.comp augProj)) =
      (TensorProduct.map augProj augProj).comp milnorComul.toLinearMap := by
    apply LinearMap.ext
    intro p
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype]
    change (TensorProduct.map augProj augProj)
        (milnorComul (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p))) =
      (TensorProduct.map augProj augProj) (milnorComul p)
    rw [map_sub, map_sub, AlgHom.commutes]
    have h1 : (TensorProduct.map augProj augProj)
        (algebraMap (ZMod 2) (TensorProduct (ZMod 2) MilnorDual MilnorDual) (milnorCounit p)) = 0 := by
      rw [Algebra.TensorProduct.algebraMap_apply, TensorProduct.map_tmul]
      simp
    rw [h1, sub_zero]
  apply LinearMap.ext
  intro x
  have hco := AlgHom.congr_fun milnorComul_coassoc x.1
  let proj3 : TensorProduct (ZMod 2) MilnorDual (TensorProduct (ZMod 2) MilnorDual MilnorDual) →ₗ[ZMod 2]
      TensorProduct (ZMod 2) milnorAugIdeal (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :=
    TensorProduct.map augProj (TensorProduct.map augProj augProj)
  let assocAug := (TensorProduct.assoc (ZMod 2) milnorAugIdeal milnorAugIdeal milnorAugIdeal).toLinearMap
  have hmap := congrArg proj3 hco
  have hL_aux : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      assocAug
        ((TensorProduct.map milnorBarComul LinearMap.id) ((TensorProduct.map augProj augProj) t)) =
      proj3 ((Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual)
        ((Algebra.TensorProduct.map milnorComul (AlgHom.id (ZMod 2) MilnorDual)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [LinearMap.map_zero, map_zero]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply]
      have ha : (TensorProduct.map augProj augProj) (milnorComul (augProj a).1) =
          (TensorProduct.map augProj augProj) (milnorComul a) :=
        LinearMap.congr_fun hproj_comp a
      rw [ha]
      generalize milnorComul a = u
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.zero_tmul, LinearMap.map_zero, map_zero]
      | tmul c d =>
        simp only [assocAug, proj3, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
          TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_tmul]
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add, map_add, ih₁, ih₂]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [LinearMap.map_add, map_add, ih₁, ih₂]
  have hR_aux : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      (TensorProduct.map LinearMap.id milnorBarComul) ((TensorProduct.map augProj augProj) t) =
      proj3 ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorComul) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [LinearMap.map_zero, map_zero]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, proj3]
      have hb : (TensorProduct.map augProj augProj) (milnorComul (augProj b).1) =
          (TensorProduct.map augProj augProj) (milnorComul b) :=
        LinearMap.congr_fun hproj_comp b
      rw [hb]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [LinearMap.map_add, map_add, ih₁, ih₂]
  calc
    ((TensorProduct.assoc (ZMod 2) milnorAugIdeal milnorAugIdeal milnorAugIdeal).toLinearMap.comp
        ((TensorProduct.map milnorBarComul LinearMap.id).comp milnorBarComul)) x
      = assocAug ((TensorProduct.map milnorBarComul LinearMap.id)
            ((TensorProduct.map augProj augProj) (milnorComul x.1))) := rfl
    _ = proj3 ((Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual)
          ((Algebra.TensorProduct.map milnorComul (AlgHom.id (ZMod 2) MilnorDual))
            (milnorComul x.1))) := hL_aux (milnorComul x.1)
    _ = proj3 ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorComul)
          (milnorComul x.1)) := hmap
    _ = (TensorProduct.map LinearMap.id milnorBarComul)
          ((TensorProduct.map augProj augProj) (milnorComul x.1)) := (hR_aux (milnorComul x.1)).symm
    _ = ((TensorProduct.map LinearMap.id milnorBarComul).comp milnorBarComul) x := rfl

/-! ### The Cobar Complex `F(A*) = ⨁_s (Ā*)^{⊗ s}` -/

/-- Bundled `ℤ₂`-module helper to define iterated tensor powers without mutual-recursion
typeclass cycles. -/
structure ZMod2Module where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (ZMod 2) carrier]

attribute [instance] ZMod2Module.addCommGroup ZMod2Module.module

/-- Recursive `ℤ₂`-module tower for the cobar complex `F^s(A*) = (Ā*)^{⊗ s}`. -/
noncomputable abbrev cobarModule : ℕ → ZMod2Module
  | 0 => ⟨ZMod 2⟩
  | s + 1 => ⟨TensorProduct (ZMod 2) (cobarModule s).carrier milnorAugIdeal⟩

/-- The `s`-th term `F^s(A*) = (Ā*)^{⊗ s}` of the cobar complex, built by right tensoring so
that `CobarTerm (p + (q + 1))` is definitionally `CobarTerm (p + q) ⊗ Ā*`. -/
abbrev CobarTerm (s : ℕ) : Type := (cobarModule s).carrier

/-- Cobar differential `δ^s : F^s(A*) → F^{s+1}(A*)` (Adams 1960, §2.2, p. 33, mod 2). -/
noncomputable def cobarDiff : ∀ s : ℕ, CobarTerm s →ₗ[ZMod 2] CobarTerm (s + 1)
  | 0 => 0
  | s + 1 =>
      (TensorProduct.map (cobarDiff s)
          (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) :
        CobarTerm (s + 1) →ₗ[ZMod 2] CobarTerm (s + 2)) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
          (TensorProduct.map (LinearMap.id : CobarTerm s →ₗ[ZMod 2] CobarTerm s) milnorBarComul) :
        CobarTerm (s + 1) →ₗ[ZMod 2] CobarTerm (s + 2))

private theorem add_self_zmod2_mod {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

/-- Fundamental identity `δ^{s+1} ∘ δ^s = 0` on the cobar complex `F(A*)`. -/
theorem cobarDiff_comp_cobarDiff : ∀ s : ℕ, (cobarDiff (s + 1)).comp (cobarDiff s) = 0
  | 0 => by simp [cobarDiff]
  | s + 1 => by
    have ih := cobarDiff_comp_cobarDiff s
    apply TensorProduct.ext'
    intro x a
    let assocS :=
      (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
    let assocS1 :=
      (TensorProduct.assoc (ZMod 2) (CobarTerm (s + 1)) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
    let assocSMid :=
      (TensorProduct.assoc (ZMod 2) (CobarTerm s)
        (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) milnorAugIdeal).symm.toLinearMap
    let assocAugSymm :=
      (TensorProduct.assoc (ZMod 2) milnorAugIdeal milnorAugIdeal milnorAugIdeal).symm.toLinearMap
    have hstep1 : cobarDiff (s + 1) (x ⊗ₜ[ZMod 2] a) =
        ((cobarDiff s x) ⊗ₜ[ZMod 2] a : CobarTerm (s + 2)) +
        (assocS (x ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 2)) := rfl
    have hstep2_left :
        cobarDiff (s + 2) ((cobarDiff s x) ⊗ₜ[ZMod 2] a : CobarTerm (s + 2)) =
        (assocS1 ((cobarDiff s x) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 3)) := by
      change ((cobarDiff (s + 1) (cobarDiff s x)) ⊗ₜ[ZMod 2] a : CobarTerm (s + 3)) +
          (assocS1 ((cobarDiff s x) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 3)) = _
      have hx : cobarDiff (s + 1) (cobarDiff s x) = 0 := LinearMap.congr_fun ih x
      rw [hx, TensorProduct.zero_tmul, zero_add]
    have hsplit : ∀ (u : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
        (TensorProduct.map (cobarDiff (s + 1))
            (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) :
          CobarTerm (s + 2) →ₗ[ZMod 2] CobarTerm (s + 3))
          (assocS (x ⊗ₜ[ZMod 2] u)) =
        (assocS1 ((cobarDiff s x) ⊗ₜ[ZMod 2] u) : CobarTerm (s + 3)) +
        ((assocS.rTensor milnorAugIdeal)
          (assocSMid (x ⊗ₜ[ZMod 2] (TensorProduct.map milnorBarComul LinearMap.id u))) :
          CobarTerm (s + 3)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.tmul_zero, LinearMap.map_zero, add_zero]
      | tmul b c =>
        simp only [assocS, assocS1, assocSMid, LinearEquiv.coe_toLinearMap,
          TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.rTensor_tmul]
        change (((cobarDiff s x) ⊗ₜ[ZMod 2] b) +
            (assocS (x ⊗ₜ[ZMod 2] milnorBarComul b))) ⊗ₜ[ZMod 2] c = _
        rw [TensorProduct.add_tmul]
        rfl
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, LinearMap.map_add, ih₁, ih₂]
        abel
    have hterm2 : ∀ (u : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
        (assocS1 ((TensorProduct.map (LinearMap.id : CobarTerm (s + 1) →ₗ[ZMod 2] CobarTerm (s + 1))
            milnorBarComul) (assocS (x ⊗ₜ[ZMod 2] u))) : CobarTerm (s + 3)) =
        ((assocS.rTensor milnorAugIdeal)
          (assocSMid (x ⊗ₜ[ZMod 2] (assocAugSymm (TensorProduct.map LinearMap.id milnorBarComul u)))) :
          CobarTerm (s + 3)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
      | tmul b c =>
        simp only [assocS, assocS1, assocSMid, assocAugSymm, LinearEquiv.coe_toLinearMap,
          TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        generalize milnorBarComul c = w
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
        | tmul d e =>
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
            LinearEquiv.coe_toLinearMap]
        | add w₁ w₂ ih₁ ih₂ =>
          simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, ih₁, ih₂]
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, ih₁, ih₂]
    have hco_a :
        assocAugSymm (TensorProduct.map LinearMap.id milnorBarComul (milnorBarComul a)) =
        TensorProduct.map milnorBarComul LinearMap.id (milnorBarComul a) := by
      have h := LinearMap.congr_fun milnorBarComul_coassoc a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      change (TensorProduct.assoc (ZMod 2) milnorAugIdeal milnorAugIdeal milnorAugIdeal).symm _ = _
      rw [← h, LinearEquiv.symm_apply_apply]
    change cobarDiff (s + 2) (cobarDiff (s + 1) (x ⊗ₜ[ZMod 2] a)) = 0
    rw [hstep1, LinearMap.map_add, hstep2_left]
    have hstep2_right :
        cobarDiff (s + 2) (assocS (x ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 2)) =
        (assocS1 ((cobarDiff s x) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 3)) := by
      change
        (TensorProduct.map (cobarDiff (s + 1))
            (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) :
          CobarTerm (s + 2) →ₗ[ZMod 2] CobarTerm (s + 3))
          (assocS (x ⊗ₜ[ZMod 2] milnorBarComul a)) +
        (assocS1 ((TensorProduct.map (LinearMap.id : CobarTerm (s + 1) →ₗ[ZMod 2] CobarTerm (s + 1))
            milnorBarComul) (assocS (x ⊗ₜ[ZMod 2] milnorBarComul a))) : CobarTerm (s + 3)) = _
      rw [hsplit, hterm2, hco_a, add_assoc, add_self_zmod2_mod, add_zero]
    rw [hstep2_right, add_self_zmod2_mod]

/-- Cobar differential restricted into the submodule of `(s+1)`-cocycles. -/
noncomputable def cobarDiffToKer (s : ℕ) :
    CobarTerm s →ₗ[ZMod 2] LinearMap.ker (cobarDiff (s + 1)) where
  toFun x := ⟨cobarDiff s x, by
    change ((cobarDiff (s + 1)).comp (cobarDiff s)) x = 0
    rw [cobarDiff_comp_cobarDiff]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; exact LinearMap.map_add _ _ _
  map_smul' _ _ := by apply Subtype.ext; exact LinearMap.map_smul _ _ _

/-- The `s`-th cohomology `H^s(A) = H^s(F(A*))` of the cobar complex (Adams 1960, §§2.2, 2.5). -/
noncomputable def CobarCohomology : ℕ → Type
  | 0 => LinearMap.ker (cobarDiff 0)
  | s + 1 => LinearMap.ker (cobarDiff (s + 1)) ⧸ LinearMap.range (cobarDiffToKer s)

noncomputable instance instAddCommGroupCobarCohomology : ∀ s : ℕ, AddCommGroup (CobarCohomology s)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (cobarDiff 0)))
  | s + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (cobarDiff (s + 1)) ⧸ LinearMap.range (cobarDiffToKer s)))

noncomputable instance instModuleCobarCohomology : ∀ s : ℕ, Module (ZMod 2) (CobarCohomology s)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (cobarDiff 0)))
  | s + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (cobarDiff (s + 1)) ⧸ LinearMap.range (cobarDiffToKer s)))

/-- Quotient projection sending a cobar cocycle to its class in `H^s(A)`. -/
noncomputable def toCobarClass : ∀ s : ℕ, LinearMap.ker (cobarDiff s) →ₗ[ZMod 2] CobarCohomology s
  | 0 => LinearMap.id
  | s + 1 => Submodule.mkQ (LinearMap.range (cobarDiffToKer s))

/-- Chain-level concatenation cup product `[α₁|...|α_p] · [β₁|...|β_q] = [α₁|...|α_p|β₁|...|β_q]`
(Adams 1960, §2.2, p. 33). -/
noncomputable def cobarMul :
    ∀ (p q : ℕ), CobarTerm p →ₗ[ZMod 2] CobarTerm q →ₗ[ZMod 2] CobarTerm (p + q)
  | p, 0 =>
      ({ toFun := fun x =>
          ({ toFun := fun (c : ZMod 2) => c • x
             map_add' := fun (c₁ c₂ : ZMod 2) => add_smul c₁ c₂ x
             map_smul' := fun (r c : ZMod 2) => mul_smul r c x } :
            ZMod 2 →ₗ[ZMod 2] CobarTerm p)
         map_add' := fun x₁ x₂ => by
           apply LinearMap.ext; intro (c : ZMod 2); exact smul_add c x₁ x₂
         map_smul' := fun r x => by
           apply LinearMap.ext; intro (c : ZMod 2); exact smul_comm c r x } :
        CobarTerm p →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] CobarTerm p)
  | p, q + 1 =>
      { toFun := fun x =>
          TensorProduct.map (cobarMul p q x)
            (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal)
        map_add' := fun x₁ x₂ => by
          apply TensorProduct.ext'; intro y a
          change ((cobarMul p q (x₁ + x₂)) y) ⊗ₜ[ZMod 2] a =
            ((cobarMul p q x₁) y) ⊗ₜ[ZMod 2] a + ((cobarMul p q x₂) y) ⊗ₜ[ZMod 2] a
          rw [LinearMap.map_add, LinearMap.add_apply, TensorProduct.add_tmul]
        map_smul' := fun r x => by
          apply TensorProduct.ext'; intro y a
          change ((cobarMul p q (r • x)) y) ⊗ₜ[ZMod 2] a =
            r • (((cobarMul p q x) y) ⊗ₜ[ZMod 2] a)
          rw [LinearMap.map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul'] }

/-- Cast a cobar cochain along a homological degree equality `m = n`. -/
noncomputable def cobarTermCast {m n : ℕ} (h : m = n) :
    CobarTerm m ≃ₗ[ZMod 2] CobarTerm n :=
  h ▸ LinearEquiv.refl (ZMod 2) (CobarTerm m)

theorem cobarTermCast_symm_apply {m n : ℕ} (h : m = n) (x : CobarTerm m) :
    cobarTermCast h.symm (cobarTermCast h x) = x := by
  subst h; rfl

/-- Cast a cobar cohomology class along `m = n`. -/
noncomputable def cobarCohomologyCast {m n : ℕ} (h : m = n) :
    CobarCohomology m ≃ₗ[ZMod 2] CobarCohomology n :=
  h ▸ LinearEquiv.refl (ZMod 2) (CobarCohomology m)

/-- Leibniz rule for the cobar concatenation product (Adams 1960, §2.2, p. 33, mod 2):
`δ(x · y) = (δ x) · y + x · (δ y)`. -/
theorem cobarDiff_cobarMul :
    ∀ (p q : ℕ) (x : CobarTerm p) (y : CobarTerm q),
      cobarDiff (p + q) (cobarMul p q x y) =
        cobarTermCast (by omega : (p + 1) + q = p + (q + 1))
          (cobarMul (p + 1) q (cobarDiff p x) y) +
        cobarMul p (q + 1) x (cobarDiff q y)
  | p, 0, x, (c : ZMod 2) => by
      change cobarDiff p (c • x) = c • (cobarDiff p x) + cobarMul p 1 x 0
      rw [LinearMap.map_smul, LinearMap.map_zero, add_zero]
  | p, q + 1, x, y => by
      induction y using TensorProduct.induction_on with
      | zero =>
        simp only [LinearMap.map_zero, LinearEquiv.map_zero, add_zero]
      | tmul y' a =>
        have ih := cobarDiff_cobarMul p q x y'
        have hcast_tmul :
            ∀ {m n : ℕ} (h : m = n) (u : CobarTerm m) (b : milnorAugIdeal),
              (cobarTermCast (congrArg (· + 1) h)) (u ⊗ₜ[ZMod 2] b) =
                (cobarTermCast h u) ⊗ₜ[ZMod 2] b := by
          intro m n h u b; subst h; rfl
        have h1 : (p + 1) + q = p + (q + 1) := by omega
        have h2 : (p + 1) + (q + 1) = p + (q + 2) := by omega
        let assocPQ :=
          (TensorProduct.assoc (ZMod 2) (CobarTerm (p + q)) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
        let assocQ :=
          (TensorProduct.assoc (ZMod 2) (CobarTerm q) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
        have htmul_assoc :
            (assocPQ ((cobarMul p q x y') ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (p + (q + 2))) =
            cobarMul p (q + 2) x (assocQ (y' ⊗ₜ[ZMod 2] milnorBarComul a)) := by
          generalize milnorBarComul a = v
          induction v using TensorProduct.induction_on with
          | zero =>
            simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
          | tmul b c =>
            change ((cobarMul p q x y') ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c =
              (TensorProduct.map (TensorProduct.map (cobarMul p q x) LinearMap.id) LinearMap.id)
                ((y' ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c)
            simp only [TensorProduct.map_tmul, LinearMap.id_apply]
          | add v₁ v₂ ih₁ ih₂ =>
            simp only [TensorProduct.tmul_add, LinearMap.map_add, ih₁, ih₂]
        have hstepL :
            cobarDiff (p + (q + 1)) (cobarMul p (q + 1) x (y' ⊗ₜ[ZMod 2] a)) =
            ((cobarDiff (p + q) (cobarMul p q x y')) ⊗ₜ[ZMod 2] a : CobarTerm (p + (q + 2))) +
            (assocPQ ((cobarMul p q x y') ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (p + (q + 2))) :=
          rfl
        have hstepR :
            cobarMul p (q + 2) x (cobarDiff (q + 1) (y' ⊗ₜ[ZMod 2] a)) =
            ((cobarMul p (q + 1) x (cobarDiff q y')) ⊗ₜ[ZMod 2] a : CobarTerm (p + (q + 2))) +
            cobarMul p (q + 2) x (assocQ (y' ⊗ₜ[ZMod 2] milnorBarComul a)) := by
          change cobarMul p (q + 2) x
            (((cobarDiff q y') ⊗ₜ[ZMod 2] a : CobarTerm (q + 2)) +
              (assocQ (y' ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (q + 2))) = _
          rw [LinearMap.map_add]
          rfl
        rw [hstepL, ih, TensorProduct.add_tmul, htmul_assoc, hstepR]
        have hcast_eq :
            ((cobarTermCast h1 (cobarMul (p + 1) q (cobarDiff p x) y')) ⊗ₜ[ZMod 2] a :
              CobarTerm (p + (q + 2))) =
            cobarTermCast h2 (cobarMul (p + 1) (q + 1) (cobarDiff p x) (y' ⊗ₜ[ZMod 2] a)) := by
          rw [← hcast_tmul h1]
          rfl
        rw [hcast_eq]
        abel
      | add y₁ y₂ ih₁ ih₂ =>
        simp only [LinearMap.map_add, LinearEquiv.map_add, ih₁, ih₂]
        abel

private noncomputable def cobarCupCocycle (p q : ℕ) :
    LinearMap.ker (cobarDiff p) →ₗ[ZMod 2]
      LinearMap.ker (cobarDiff q) →ₗ[ZMod 2]
        LinearMap.ker (cobarDiff (p + q)) where
  toFun x :=
    { toFun := fun y => ⟨cobarMul p q x.1 y.1, by
        change cobarDiff (p + q) (cobarMul p q x.1 y.1) = 0
        rw [cobarDiff_cobarMul, x.2, y.2, LinearMap.map_zero, LinearMap.zero_apply,
          LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext; exact LinearMap.map_add (cobarMul p q x.1) y₁.1 y₂.1
      map_smul' := fun r y => by
        apply Subtype.ext; exact LinearMap.map_smul (cobarMul p q x.1) r y.1 }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_add (cobarMul p q) x₁.1 x₂.1) y.1
  map_smul' r x := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_smul (cobarMul p q) r x.1) y.1

private lemma toCobarClass_eq_zero_of_cast {k n : ℕ} (hn : n + 1 = k)
    (c : LinearMap.ker (cobarDiff (n + 1))) (hc : c.1 ∈ LinearMap.range (cobarDiff n)) :
    toCobarClass k (hn ▸ c) = 0 := by
  subst hn
  rcases hc with ⟨b, hb⟩
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨b, Subtype.ext hb⟩

private lemma cobarCupCocycle_left_coboundary (p q : ℕ) (a : CobarTerm p)
    (y : LinearMap.ker (cobarDiff q)) :
    toCobarClass ((p + 1) + q) (cobarCupCocycle (p + 1) q (cobarDiffToKer p a) y) = 0 := by
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  have hrel := cobarDiff_cobarMul p q a y.1
  rw [y.2, LinearMap.map_zero, add_zero] at hrel
  have h2 : cobarMul (p + 1) q (cobarDiff p a) y.1 =
      cobarTermCast h1.symm (cobarDiff (p + q) (cobarMul p q a y.1)) := by
    rw [hrel, cobarTermCast_symm_apply]
  have hcast_eq : ∀ {m k : ℕ} (hm : m = k) (z : LinearMap.ker (cobarDiff m)),
      (hm ▸ z : LinearMap.ker (cobarDiff k)).1 = cobarTermCast hm z.1 := by
    intro m k hm z; subst hm; rfl
  let c : LinearMap.ker (cobarDiff (p + q + 1)) :=
    ⟨cobarDiff (p + q) (cobarMul p q a y.1), by
      change ((cobarDiff (p + q + 1)).comp (cobarDiff (p + q))) _ = 0
      rw [cobarDiff_comp_cobarDiff]; rfl⟩
  have hceq : (h1.symm ▸ c : LinearMap.ker (cobarDiff ((p + 1) + q))) =
      cobarCupCocycle (p + 1) q (cobarDiffToKer p a) y := by
    apply Subtype.ext
    rw [hcast_eq]
    exact h2.symm
  rw [← hceq]
  exact toCobarClass_eq_zero_of_cast h1.symm c ⟨cobarMul p q a y.1, rfl⟩

private lemma cobarCupCocycle_right_coboundary (p q : ℕ)
    (x : LinearMap.ker (cobarDiff p)) (b : CobarTerm q) :
    toCobarClass (p + (q + 1)) (cobarCupCocycle p (q + 1) x (cobarDiffToKer q b)) = 0 := by
  have hrel := cobarDiff_cobarMul p q x.1 b
  rw [x.2, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add] at hrel
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨cobarMul p q x.1 b, Subtype.ext hrel⟩

/-- The induced cup product `H^p(A) →ₗ H^q(A) →ₗ H^{p+q}(A)` (Adams 1960, §2.2, p. 33). -/
noncomputable def cobarCup :
    ∀ (p q : ℕ), CobarCohomology p →ₗ[ZMod 2] CobarCohomology q →ₗ[ZMod 2] CobarCohomology (p + q)
  | 0, 0 =>
      (LinearMap.llcomp (ZMod 2) _ _ _ (toCobarClass 0)).comp (cobarCupCocycle 0 0)
  | 0, q + 1 =>
      { toFun := fun x =>
          Submodule.liftQ (LinearMap.range (cobarDiffToKer q))
            ((toCobarClass (0 + (q + 1))).comp (cobarCupCocycle 0 (q + 1) x))
            (by
              rintro y ⟨b, rfl⟩
              exact cobarCupCocycle_right_coboundary 0 q x b)
        map_add' := fun x₁ x₂ => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
          change toCobarClass _ (cobarCupCocycle 0 (q + 1) (x₁ + x₂) y) =
            toCobarClass _ (cobarCupCocycle 0 (q + 1) x₁ y) +
            toCobarClass _ (cobarCupCocycle 0 (q + 1) x₂ y)
          rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add]
        map_smul' := fun r x => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
          change toCobarClass _ (cobarCupCocycle 0 (q + 1) (r • x) y) =
            r • toCobarClass _ (cobarCupCocycle 0 (q + 1) x y)
          rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul] }
  | p + 1, 0 =>
      Submodule.liftQ (LinearMap.range (cobarDiffToKer p))
        ((LinearMap.llcomp (ZMod 2) _ _ _ (toCobarClass ((p + 1) + 0))).comp
          (cobarCupCocycle (p + 1) 0))
        (by
          rintro x ⟨a, rfl⟩
          apply LinearMap.ext; intro y
          exact cobarCupCocycle_left_coboundary p 0 a y)
  | p + 1, q + 1 =>
      Submodule.liftQ (LinearMap.range (cobarDiffToKer p))
        { toFun := fun x =>
            Submodule.liftQ (LinearMap.range (cobarDiffToKer q))
              ((toCobarClass ((p + 1) + (q + 1))).comp (cobarCupCocycle (p + 1) (q + 1) x))
              (by
                rintro y ⟨b, rfl⟩
                exact cobarCupCocycle_right_coboundary (p + 1) q x b)
          map_add' := fun x₁ x₂ => by
            apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
            change toCobarClass _ (cobarCupCocycle (p + 1) (q + 1) (x₁ + x₂) y) =
              toCobarClass _ (cobarCupCocycle (p + 1) (q + 1) x₁ y) +
              toCobarClass _ (cobarCupCocycle (p + 1) (q + 1) x₂ y)
            rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add]
          map_smul' := fun r x => by
            apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
            change toCobarClass _ (cobarCupCocycle (p + 1) (q + 1) (r • x) y) =
              r • toCobarClass _ (cobarCupCocycle (p + 1) (q + 1) x y)
            rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul] }
        (by
          rintro x ⟨a, rfl⟩
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
          exact cobarCupCocycle_left_coboundary p (q + 1) a y)

/-- The unit class `1 ∈ H^0(A)` (Adams 1960, Theorem 2.5.1(0)). -/
noncomputable def cobarOne : CobarCohomology 0 :=
  ⟨(1 : ZMod 2), by simp [cobarDiff]⟩

/-- The element `ξ₁^{2^i} ∈ Ā*` for `i : ℕ`. -/
noncomputable def xiOnePowTwo (i : ℕ) : milnorAugIdeal :=
  ⟨xi 1 ^ (2 ^ i), by
    change milnorCounit (xi 1 ^ (2 ^ i)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero i (by decide))⟩

/-- `ξ₁^{2^i}` is primitive under `milnorBarComul` (its reduced coproduct is `0`). -/
theorem milnorBarComul_xiOnePowTwo (i : ℕ) : milnorBarComul (xiOnePowTwo i) = 0 := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
    xiOnePowTwo]
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_one]
  simp

/-- The cohomology class `h_i = {[ξ₁^{2^i}]} ∈ H¹(A)` (Adams 1960, Theorem 2.5.1(1), p. 44). -/
noncomputable def hClass (i : ℕ) : CobarCohomology 1 :=
  toCobarClass 1 ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1), by
    change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
    change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
    exact TensorProduct.zero_tmul _ _⟩

/-! ### Positive and Negative Witnesses (Non-vacuity & Formula Verification) -/

/-- Positive witness: `1 ∈ H^0(A)` is nonzero. -/
theorem cobarOne_ne_zero : cobarOne ≠ 0 := by
  intro h
  have h0 : (1 : ZMod 2) = 0 := congrArg Subtype.val h
  exact one_ne_zero h0

/-- Non-trivial coboundary witness (Adams 1960, Lemma 2.5.4 proof, p. 47):
`h_{i+1} h_i = 0` in `H²(A)`, witnessed directly by `δ[ξ₂^{2^i}] = [ξ₁^{2^{i+1}} | ξ₁^{2^i}]`. -/
theorem cobarCup_h_succ_h (i : ℕ) :
    cobarCup 1 1 (hClass (i + 1)) (hClass i) = 0 := by
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  let xi2Pow : milnorAugIdeal := ⟨xi 2 ^ (2 ^ i), by
    change milnorCounit (xi 2 ^ (2 ^ i)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero i (by decide))⟩
  refine ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] xi2Pow : CobarTerm 1), Subtype.ext ?_⟩
  change cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xi2Pow : CobarTerm 1) =
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2)
  have hbar : milnorBarComul xi2Pow = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
    simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, xi2Pow]
    rw [map_pow]
    have hxi2_eq : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
    have hxi2 : milnorComul (xi 2) =
        xi 2 ⊗ₜ[ZMod 2] 1 + (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 + 1 ⊗ₜ[ZMod 2] xi 2 := by
      rw [hxi2_eq]
      simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      simp [xi_zero, hxi2_eq]
    rw [hxi2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
    have hexp : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
    rw [hexp, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, augProj_one]
    simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
    congr 1
    · exact augProj_subtype (xiOnePowTwo (i + 1))
    · exact augProj_subtype (xiOnePowTwo i)
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xi2Pow : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul xi2Pow) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, hbar, TensorProduct.assoc_symm_tmul]

end HopfInvariantOne.Specs.CobarComplex

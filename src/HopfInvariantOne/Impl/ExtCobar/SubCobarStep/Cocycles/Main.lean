import HopfInvariantOne.Specs.SubCobarStepQn

/-!
# Transgressive Cocycles `g_{n,i}` and `f_{n,i}` in `F(A_n*)` (Adams 1960, Lemma 2.5.2)

Proves `AdamsTransgressiveCocycles`: for `n ≥ 1`, `g_{n,i} ∈ subCobar2 n`,
`f_{n,i} ∈ subCobar3 n`, `hPairCocycle i j ∈ subCobar2 n`, `hTripleCocycle ∈ subCobar3 n`,
`gHCocycle n j i ∈ subCobar3 n`, and all of them are cocycles.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Cocycles

open scoped TensorProduct BigOperators
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Specs.TripleIndex

/-! ### Elementary characteristic-2 helpers -/

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private lemma sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_zmod2, ih]

/-! ### Sub-Hopf algebra closure under `milnorComul` and `milnorBarComul` -/

/-- `A_n* ⊗ A_n* ⊆ A* ⊗ A*`. -/
private noncomputable def subMilnorTen (n : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) MilnorDual MilnorDual) :=
  Submodule.span (ZMod 2)
    { t | ∃ a b : MilnorDual, a ∈ milnorSubalg n ∧ b ∈ milnorSubalg n ∧ t = a ⊗ₜ[ZMod 2] b }

/-- `Ā_n* ⊗ Ā_n* ⊆ Ā* ⊗ Ā*`. -/
private noncomputable def subAugTen (n : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :=
  Submodule.span (ZMod 2)
    { t | ∃ a b : milnorAugIdeal, a.1 ∈ milnorSubalg n ∧ b.1 ∈ milnorSubalg n ∧
        t = a ⊗ₜ[ZMod 2] b }

private lemma xi_mem_milnorSubalg {n k : ℕ} (hk : k ≤ n) : xi k ∈ milnorSubalg n := by
  by_cases h0 : k = 0
  · subst h0; rw [xi_zero]; exact Subalgebra.one_mem _
  · exact Algebra.subset_adjoin ⟨k, Nat.pos_of_ne_zero h0, hk, rfl⟩

private lemma xiOnePowTwo_mem_milnorSubalg {n i : ℕ} (hn : 1 ≤ n) :
    (xiOnePowTwo i).1 ∈ milnorSubalg n :=
  Subalgebra.pow_mem _ (xi_mem_milnorSubalg hn) _

private lemma subMilnorTen_mul {n : ℕ} {t₁ t₂ : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (h₁ : t₁ ∈ subMilnorTen n) (h₂ : t₂ ∈ subMilnorTen n) :
    t₁ * t₂ ∈ subMilnorTen n := by
  refine Submodule.span_induction (p := fun x _ => x * t₂ ∈ subMilnorTen n) ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    refine Submodule.span_induction (p := fun y _ => (a₁ ⊗ₜ[ZMod 2] b₁) * y ∈ subMilnorTen n)
      ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span
        ⟨a₁ * a₂, b₁ * b₂, Subalgebra.mul_mem _ ha₁ ha₂, Subalgebra.mul_mem _ hb₁ hb₂, rfl⟩
    · dsimp only; rw [mul_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ hy₁ hy₂; rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
    · intro r y _ hy; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  · dsimp only; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
  · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

private lemma milnorComul_mem_subMilnorTen {n : ℕ} {p : MilnorDual} (hp : p ∈ milnorSubalg n) :
    milnorComul p ∈ subMilnorTen n := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, hk1, hkn, rfl⟩
    rw [xi_pos hk1]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
    apply Submodule.sum_mem
    intro r hr
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Submodule.subset_span ⟨xi (k - r) ^ (2 ^ r), xi r, ?_, ?_, rfl⟩
    · exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega)) _
    · exact xi_mem_milnorSubalg (by omega)
  · intro r
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    exact Submodule.subset_span
      ⟨algebraMap (ZMod 2) MilnorDual r, 1, Subalgebra.algebraMap_mem _ r,
        Subalgebra.one_mem _, rfl⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact subMilnorTen_mul hx hy

private lemma augProj_mem_milnorSubalg {n : ℕ} {p : MilnorDual} (hp : p ∈ milnorSubalg n) :
    (augProj p).1 ∈ milnorSubalg n :=
  Subalgebra.sub_mem _ hp (Subalgebra.algebraMap_mem _ (milnorCounit p))

private lemma milnorBarComul_mem_subAugTen {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg n) :
    milnorBarComul a ∈ subAugTen n := by
  change TensorProduct.map augProj augProj (milnorComul a.1) ∈ subAugTen n
  have hcomul : milnorComul a.1 ∈ subMilnorTen n := milnorComul_mem_subMilnorTen ha
  refine Submodule.span_induction
    (p := fun t _ => TensorProduct.map augProj augProj t ∈ subAugTen n) ?_ ?_ ?_ ?_ hcomul
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    rw [TensorProduct.map_tmul]
    exact Submodule.subset_span
      ⟨augProj p, augProj q, augProj_mem_milnorSubalg hp, augProj_mem_milnorSubalg hq, rfl⟩
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Reduced coproduct of `ξ_{n+1}^{2^i}` lands in `Ā_n* ⊗ Ā_n*` (Adams 1960, Lemma 2.5.2). -/
private lemma milnorBarComul_xiSuccPowTwo_mem_subAugTen (n i : ℕ) :
    milnorBarComul (xiSuccPowTwo n i) ∈ subAugTen n := by
  have hcomul : milnorComul (xi (n + 1) ^ (2 ^ i)) =
      ∑ r ∈ Finset.range (n + 2),
        (xi (n + 1 - r) ^ (2 ^ (r + i))) ⊗ₜ[ZMod 2] (xi r ^ (2 ^ i)) := by
    rw [map_pow, xi_pos (Nat.succ_pos n)]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
    rw [sum_pow_two_pow_zmod2]
    apply Finset.sum_congr rfl
    intro r _
    rw [Algebra.TensorProduct.tmul_pow]
    congr 1
    rw [← pow_mul, ← pow_add]
  have hbar : milnorBarComul (xiSuccPowTwo n i) =
      TensorProduct.map augProj augProj (milnorComul (xi (n + 1) ^ (2 ^ i))) := rfl
  rw [hbar, hcomul, map_sum]
  apply Submodule.sum_mem
  intro r hr
  have hrle : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [TensorProduct.map_tmul]
  by_cases hr0 : r = 0
  · subst hr0
    rw [xi_zero, one_pow, augProj_one, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  · by_cases hrtop : r = n + 1
    · subst hrtop
      rw [Nat.sub_self, xi_zero, one_pow, augProj_one, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · have h1 : n + 1 - r ≤ n := by omega
      have h2 : r ≤ n := by omega
      refine Submodule.subset_span
        ⟨augProj (xi (n + 1 - r) ^ (2 ^ (r + i))), augProj (xi r ^ (2 ^ i)), ?_, ?_, rfl⟩
      · exact augProj_mem_milnorSubalg (Subalgebra.pow_mem _ (xi_mem_milnorSubalg h1) _)
      · exact augProj_mem_milnorSubalg (Subalgebra.pow_mem _ (xi_mem_milnorSubalg h2) _)

/-! ### Counit axiom and reduced coproduct of a product -/

private lemma counit_left_comul (p : MilnorDual) :
    (TensorProduct.map milnorCounit.toLinearMap LinearMap.id) (milnorComul p) =
      (1 : ZMod 2) ⊗ₜ[ZMod 2] p := by
  let f : MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) (ZMod 2) MilnorDual :=
    (Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul
  let g : MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) (ZMod 2) MilnorDual :=
    Algebra.TensorProduct.includeRight
  change f p = g p
  have hfg : f = g := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [f, g, AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Finset.sum_eq_single (k : ℕ)]
    · simp only [Nat.sub_self, xi_zero, one_pow, map_one, xi_pos k.pos]
      rfl
    · intro r hr hne
      have hrle : r ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpos : 0 < (k : ℕ) - r := by omega
      rw [map_pow, xi_pos hpos, milnorCounit_xi_pos, zero_pow (pow_ne_zero r (by decide)),
        TensorProduct.zero_tmul]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (k : ℕ)))).elim
  exact AlgHom.congr_fun hfg p

private lemma counit_right_comul (p : MilnorDual) :
    (TensorProduct.map LinearMap.id milnorCounit.toLinearMap) (milnorComul p) =
      p ⊗ₜ[ZMod 2] (1 : ZMod 2) := by
  let f : MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) MilnorDual (ZMod 2) :=
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit).comp milnorComul
  let g : MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) MilnorDual (ZMod 2) :=
    Algebra.TensorProduct.includeLeft
  change f p = g p
  have hfg : f = g := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [f, g, AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, pow_zero, pow_one, xi_zero, map_one, xi_pos k.pos]
      rfl
    · intro r _ hne
      have hpos : 0 < r := Nat.pos_of_ne_zero hne
      rw [xi_pos hpos, milnorCounit_xi_pos, TensorProduct.tmul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  exact AlgHom.congr_fun hfg p

/-- Inclusion `Ā* ⊗ Ā* → A* ⊗ A*`. -/
private noncomputable def inAug :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2]
      TensorProduct (ZMod 2) MilnorDual MilnorDual :=
  TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype

/-- Expansion `φ*(u) = u ⊗ 1 + 1 ⊗ u + inAug (φ̄*(u))` for `u ∈ Ā*`. -/
private lemma milnorComul_eq_prim_add_bar (u : milnorAugIdeal) :
    milnorComul u.1 =
      u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) + (1 : MilnorDual) ⊗ₜ[ZMod 2] u.1 +
        inAug (milnorBarComul u) := by
  let pi0 : MilnorDual →ₗ[ZMod 2] MilnorDual :=
    (Algebra.linearMap (ZMod 2) MilnorDual).comp milnorCounit.toLinearMap
  have hsub : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      TensorProduct.map (milnorAugIdeal.subtype.comp augProj)
          (milnorAugIdeal.subtype.comp augProj) t =
        t - TensorProduct.map pi0 LinearMap.id t - TensorProduct.map LinearMap.id pi0 t +
          TensorProduct.map pi0 pi0 t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.id_apply]
        change (p - pi0 p) ⊗ₜ[ZMod 2] (q - pi0 q) = _
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
        abel
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
        abel
  have hbar : inAug (milnorBarComul u) =
      TensorProduct.map (milnorAugIdeal.subtype.comp augProj)
        (milnorAugIdeal.subtype.comp augProj) (milnorComul u.1) := by
    have hcomp :
        TensorProduct.map (milnorAugIdeal.subtype.comp augProj)
          (milnorAugIdeal.subtype.comp augProj) =
        (TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype).comp
          (TensorProduct.map augProj augProj) :=
      TensorProduct.map_comp _ _ _ _
    exact (LinearMap.congr_fun hcomp (milnorComul u.1)).symm
  have hpi0_L : TensorProduct.map pi0 LinearMap.id (milnorComul u.1) =
      (1 : MilnorDual) ⊗ₜ[ZMod 2] u.1 := by
    have hcomp : TensorProduct.map pi0 LinearMap.id =
        (TensorProduct.map (Algebra.linearMap (ZMod 2) MilnorDual) LinearMap.id).comp
          (TensorProduct.map milnorCounit.toLinearMap LinearMap.id) :=
      TensorProduct.map_comp (Algebra.linearMap (ZMod 2) MilnorDual) milnorCounit.toLinearMap
        (LinearMap.id : MilnorDual →ₗ[ZMod 2] MilnorDual)
        (LinearMap.id : MilnorDual →ₗ[ZMod 2] MilnorDual)
    rw [hcomp, LinearMap.comp_apply, counit_left_comul, TensorProduct.map_tmul]
    simp
  have hpi0_R : TensorProduct.map LinearMap.id pi0 (milnorComul u.1) =
      u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) := by
    have hcomp : TensorProduct.map LinearMap.id pi0 =
        (TensorProduct.map LinearMap.id (Algebra.linearMap (ZMod 2) MilnorDual)).comp
          (TensorProduct.map LinearMap.id milnorCounit.toLinearMap) :=
      TensorProduct.map_comp
        (LinearMap.id : MilnorDual →ₗ[ZMod 2] MilnorDual)
        (LinearMap.id : MilnorDual →ₗ[ZMod 2] MilnorDual)
        (Algebra.linearMap (ZMod 2) MilnorDual) milnorCounit.toLinearMap
    rw [hcomp, LinearMap.comp_apply, counit_right_comul, TensorProduct.map_tmul]
    simp
  have hpi0_LR : TensorProduct.map pi0 pi0 (milnorComul u.1) = 0 := by
    have hcomp : TensorProduct.map pi0 pi0 =
        (TensorProduct.map LinearMap.id pi0).comp (TensorProduct.map pi0 LinearMap.id) := by
      rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
    rw [hcomp, LinearMap.comp_apply, hpi0_L, TensorProduct.map_tmul]
    have hu : milnorCounit u.1 = 0 := u.2
    simp only [pi0, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hu, map_zero,
      TensorProduct.tmul_zero]
  rw [hbar, hsub, hpi0_L, hpi0_R, hpi0_LR, add_zero]
  have hsub_eq_add : ∀ x y : TensorProduct (ZMod 2) MilnorDual MilnorDual, x - y = x + y := by
    intro x y
    rw [sub_eq_add_neg]
    congr 1
    exact (add_eq_zero_iff_eq_neg.mp (add_self_zmod2 y)).symm
  rw [hsub_eq_add, hsub_eq_add]
  have h1 := add_self_zmod2 (u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual))
  have h2 := add_self_zmod2 ((1 : MilnorDual) ⊗ₜ[ZMod 2] u.1)
  calc
    milnorComul u.1 = milnorComul u.1 + 0 + 0 := by simp
    _ = milnorComul u.1 + (u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) + u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) +
          ((1 : MilnorDual) ⊗ₜ[ZMod 2] u.1 + (1 : MilnorDual) ⊗ₜ[ZMod 2] u.1) := by rw [h1, h2]
    _ = u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) + (1 : MilnorDual) ⊗ₜ[ZMod 2] u.1 +
          (milnorComul u.1 + (1 : MilnorDual) ⊗ₜ[ZMod 2] u.1 +
            u.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) := by abel

/-- Componentwise multiplication on `Ā* ⊗ Ā*`. -/
private noncomputable def augTenMul :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2]
      TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2]
        TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            TensorProduct.map (augMul a) (augMul b)
          map_add' := fun b₁ b₂ => by
            apply TensorProduct.ext'; intro c d
            simp [TensorProduct.map_tmul, map_add, TensorProduct.tmul_add]
          map_smul' := fun r b => by
            apply TensorProduct.ext'; intro c d
            simp [TensorProduct.map_tmul, map_smul, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        simp [TensorProduct.map_tmul, map_add, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        simp [TensorProduct.map_tmul, map_smul, TensorProduct.smul_tmul'] }

private lemma augProj_inAug_mul (t₁ t₂ : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map augProj augProj (inAug t₁ * inAug t₂) = augTenMul t₁ t₂ := by
  induction t₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
          simp only [inAug, TensorProduct.map_tmul, Submodule.coe_subtype,
            Algebra.TensorProduct.tmul_mul_tmul, augTenMul, TensorProduct.lift.tmul,
            LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          · exact augProj_subtype (augMul a₁ a₂)
          · exact augProj_subtype (augMul b₁ b₂)
      | add x y ihx ihy =>
          simp only [map_add, mul_add, ihx, ihy]
  | add x y ihx ihy =>
      simp only [map_add, add_mul, ihx, ihy, LinearMap.add_apply]

private lemma augProj_tmul_one_mul (a : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map augProj augProj ((a.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) * inAug t) =
      TensorProduct.map (augMul a) LinearMap.id t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [inAug, TensorProduct.map_tmul, Submodule.coe_subtype,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.id_apply]
      congr 1
      · exact augProj_subtype (augMul a u)
      · exact augProj_subtype v
  | add x y ihx ihy =>
      simp only [map_add, mul_add, ihx, ihy]

private lemma augProj_one_tmul_mul (a : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map augProj augProj (((1 : MilnorDual) ⊗ₜ[ZMod 2] a.1) * inAug t) =
      TensorProduct.map LinearMap.id (augMul a) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [inAug, TensorProduct.map_tmul, Submodule.coe_subtype,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.id_apply]
      congr 1
      · exact augProj_subtype u
      · exact augProj_subtype (augMul a v)
  | add x y ihx ihy =>
      simp only [map_add, mul_add, ihx, ihy]

/-- Reduced coproduct of a product `a · x` in `Ā*`. -/
private lemma milnorBarComul_augMul (a x : milnorAugIdeal) :
    milnorBarComul (augMul a x) =
      a ⊗ₜ[ZMod 2] x + x ⊗ₜ[ZMod 2] a +
      TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x) +
      TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x) +
      TensorProduct.map (augMul x) LinearMap.id (milnorBarComul a) +
      TensorProduct.map LinearMap.id (augMul x) (milnorBarComul a) +
      augTenMul (milnorBarComul a) (milnorBarComul x) := by
  change TensorProduct.map augProj augProj (milnorComul (a.1 * x.1)) = _
  rw [map_mul, milnorComul_eq_prim_add_bar a, milnorComul_eq_prim_add_bar x]
  have h1 :
      (a.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) + (1 : MilnorDual) ⊗ₜ[ZMod 2] a.1 +
          inAug (milnorBarComul a)) *
        (x.1 ⊗ₜ[ZMod 2] (1 : MilnorDual) + (1 : MilnorDual) ⊗ₜ[ZMod 2] x.1 +
          inAug (milnorBarComul x)) =
      (a.1 * x.1) ⊗ₜ[ZMod 2] (1 : MilnorDual) +
      (1 : MilnorDual) ⊗ₜ[ZMod 2] (a.1 * x.1) +
      a.1 ⊗ₜ[ZMod 2] x.1 +
      x.1 ⊗ₜ[ZMod 2] a.1 +
      (a.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) * inAug (milnorBarComul x) +
      ((1 : MilnorDual) ⊗ₜ[ZMod 2] a.1) * inAug (milnorBarComul x) +
      (x.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) * inAug (milnorBarComul a) +
      ((1 : MilnorDual) ⊗ₜ[ZMod 2] x.1) * inAug (milnorBarComul a) +
      inAug (milnorBarComul a) * inAug (milnorBarComul x) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hc1 : inAug (milnorBarComul a) * (x.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) =
        (x.1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) * inAug (milnorBarComul a) := mul_comm _ _
    have hc2 : inAug (milnorBarComul a) * ((1 : MilnorDual) ⊗ₜ[ZMod 2] x.1) =
        ((1 : MilnorDual) ⊗ₜ[ZMod 2] x.1) * inAug (milnorBarComul a) := mul_comm _ _
    rw [hc1, hc2]
    abel
  rw [h1]
  simp only [map_add, augProj_tmul_one_mul, augProj_one_tmul_mul, augProj_inAug_mul]
  simp only [TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, augProj_subtype]

/-! ### `cobarDiff 2 (cobarCup1Right x z)` decomposition -/

private lemma augMul_comm (a b : milnorAugIdeal) : augMul a b = augMul b a := by
  apply Subtype.ext
  exact mul_comm a.1 b.1

private noncomputable def mulSlot1 (x : milnorAugIdeal) :
    CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map
    (TensorProduct.map
      (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augMul x))
      LinearMap.id)
    LinearMap.id

private noncomputable def mulSlot2 (x : milnorAugIdeal) :
    CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map
    (TensorProduct.map (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1) (augMul x))
    LinearMap.id

private noncomputable def mulSlot3 (x : milnorAugIdeal) :
    CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (LinearMap.id : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2) (augMul x)

/-- Embed `z ⊗ₜ x` for `z : CobarTerm 2` into `CobarTerm 3` (right concatenation). -/
private noncomputable def rightConcat (x : milnorAugIdeal) :
    CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.mk (ZMod 2) (CobarTerm 2) milnorAugIdeal |>.flip x

/-- Embed `[x | z]` for `z : CobarTerm 2` into `CobarTerm 3` (left concatenation). -/
private noncomputable def leftConcat (x : milnorAugIdeal) :
    CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
    ((TensorProduct.mk (ZMod 2) (CobarTerm 1)
        (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal)
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1)).comp
      (TensorProduct.map (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap LinearMap.id))

private lemma map_augMul_left_add (a₁ a₂ : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map (augMul (a₁ + a₂)) LinearMap.id t =
      TensorProduct.map (augMul a₁) LinearMap.id t +
      TensorProduct.map (augMul a₂) LinearMap.id t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add, LinearMap.add_apply,
        TensorProduct.add_tmul]
  | add s t ihs iht =>
      rw [LinearMap.map_add (TensorProduct.map (augMul (a₁ + a₂)) LinearMap.id),
        LinearMap.map_add (TensorProduct.map (augMul a₁) LinearMap.id),
        LinearMap.map_add (TensorProduct.map (augMul a₂) LinearMap.id), ihs, iht]
      abel

private lemma map_augMul_right_add (a₁ a₂ : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map LinearMap.id (augMul (a₁ + a₂)) t =
      TensorProduct.map LinearMap.id (augMul a₁) t +
      TensorProduct.map LinearMap.id (augMul a₂) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add, LinearMap.add_apply,
        TensorProduct.tmul_add]
  | add s t ihs iht =>
      rw [LinearMap.map_add (TensorProduct.map LinearMap.id (augMul (a₁ + a₂))),
        LinearMap.map_add (TensorProduct.map LinearMap.id (augMul a₁)),
        LinearMap.map_add (TensorProduct.map LinearMap.id (augMul a₂)), ihs, iht]
      abel

private lemma map_augMul_left_smul (r : ZMod 2) (a : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map (augMul (r • a)) LinearMap.id t =
      r • TensorProduct.map (augMul a) LinearMap.id t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_smul, LinearMap.smul_apply]
      rw [← TensorProduct.smul_tmul']
  | add s t ihs iht =>
      rw [map_add, map_add, smul_add, ihs, iht]

private lemma map_augMul_right_smul (r : ZMod 2) (a : milnorAugIdeal)
    (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    TensorProduct.map LinearMap.id (augMul (r • a)) t =
      r • TensorProduct.map LinearMap.id (augMul a) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_smul, LinearMap.smul_apply,
        TensorProduct.tmul_smul]
  | add s t ihs iht =>
      rw [map_add, map_add, smul_add, ihs, iht]

/-- The `A_n*`-pure remainder of `δ²(z ∪₁ [x])`, involving only `z`, `Δ̄(z)`, and `Δ̄(x)`. -/
private noncomputable def pureCup1Rem (x : milnorAugIdeal) :
    CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  let mkALin : milnorAugIdeal →ₗ[ZMod 2] TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal :=
    { toFun := fun a =>
        TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x) +
        TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x) +
        augTenMul (milnorBarComul a) (milnorBarComul x)
      map_add' := fun a₁ a₂ => by
        dsimp only
        rw [map_augMul_left_add, map_augMul_right_add, map_add, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r a => by
        dsimp only
        rw [map_augMul_left_smul, map_augMul_right_smul, map_smul, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add, smul_add] }
  TensorProduct.map (assoc1.comp (TensorProduct.map LinearMap.id mkALin)) LinearMap.id +
  assoc2.comp (TensorProduct.map LinearMap.id mkALin)

set_option maxHeartbeats 2000000 in
/-- Core Leibniz identity for `δ²(z ∪₁ [x])` on any `z : CobarTerm 2`. -/
private lemma cobarDiff_cobarCup1Right (x : milnorAugIdeal) (z : CobarTerm 2) :
    cobarDiff 2 (cobarCup1Right x z) =
      mulSlot1 x (cobarDiff 2 z) + mulSlot2 x (cobarDiff 2 z) + mulSlot3 x (cobarDiff 2 z) +
      rightConcat x z + leftConcat x z + pureCup1Rem x z := by
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  have hmul1_assoc1 : ∀ (r : ZMod 2) (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal)
      (b : milnorAugIdeal),
      (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map (augMul x) LinearMap.id t) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
        mulSlot1 x (assoc1 (r ⊗ₜ[ZMod 2] t) ⊗ₜ[ZMod 2] b : CobarTerm 3) := by
    intro r t b
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc1, mulSlot1, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.assoc_symm_tmul]
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ih₁, ih₂]
  have hmul2_assoc1 : ∀ (r : ZMod 2) (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal)
      (b : milnorAugIdeal),
      (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul x) t) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
        mulSlot2 x (assoc1 (r ⊗ₜ[ZMod 2] t) ⊗ₜ[ZMod 2] b : CobarTerm 3) := by
    intro r t b
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc1, mulSlot2, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.assoc_symm_tmul]
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ih₁, ih₂]
  have hmul1_assoc2 : ∀ (r : ZMod 2) (a : milnorAugIdeal)
      (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
      (assoc2 ((r ⊗ₜ[ZMod 2] augMul a x) ⊗ₜ[ZMod 2] t) : CobarTerm 3) =
        mulSlot1 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] t) : CobarTerm 3) := by
    intro r a t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc2, mulSlot1, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul,
          augMul_comm a x]
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]
  have hmul3_assoc1 : ∀ (r : ZMod 2) (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal)
      (b : milnorAugIdeal),
      (assoc1 (r ⊗ₜ[ZMod 2] t) ⊗ₜ[ZMod 2] augMul b x : CobarTerm 3) =
        mulSlot3 x (assoc1 (r ⊗ₜ[ZMod 2] t) ⊗ₜ[ZMod 2] b : CobarTerm 3) := by
    intro r t b
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc1, mulSlot3, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul,
          augMul_comm b x]
        rw [TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ih₁, ih₂]
  have hmul2_assoc2 : ∀ (y : CobarTerm 1) (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
      (assoc2 (y ⊗ₜ[ZMod 2] TensorProduct.map (augMul x) LinearMap.id t) : CobarTerm 3) =
        mulSlot2 x (assoc2 (y ⊗ₜ[ZMod 2] t) : CobarTerm 3) := by
    intro y t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc2, mulSlot2, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.assoc_symm_tmul]
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]
  have hmul3_assoc2 : ∀ (y : CobarTerm 1) (t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
      (assoc2 (y ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul x) t) : CobarTerm 3) =
        mulSlot3 x (assoc2 (y ⊗ₜ[ZMod 2] t) : CobarTerm 3) := by
    intro y t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp only [assoc2, mulSlot3, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.assoc_symm_tmul]
        rw [TensorProduct.map_tmul]
        rfl
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, add_zero]
  | add z₁ z₂ ih₁ ih₂ =>
      simp only [LinearMap.map_add, ih₁, ih₂]
      abel
  | tmul y b =>
      induction y using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.zero_tmul]
          simp only [LinearMap.map_zero, add_zero]
      | add y₁ y₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul]
          simp only [LinearMap.map_add, ih₁, ih₂]
          abel
      | tmul r a =>
          dsimp only [cobarModule] at r
          have hcup : cobarCup1Right x (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
              (((r ⊗ₜ[ZMod 2] augMul a x) ⊗ₜ[ZMod 2] b : CobarTerm 2)) +
              (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augMul b x : CobarTerm 2)) := by
            dsimp only [cobarCup1Right]
            rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
              TensorProduct.map_tmul]
            rfl
          have hdiff1 : ∀ (c : milnorAugIdeal),
              cobarDiff 1 (r ⊗ₜ[ZMod 2] c : CobarTerm 1) =
                assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul c) := by
            intro c
            change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] c : CobarTerm 2) +
              (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul c) : CobarTerm 2) = _
            rw [TensorProduct.zero_tmul, zero_add]
          have hdiff2 : ∀ (c d : milnorAugIdeal),
              cobarDiff 2 (((r ⊗ₜ[ZMod 2] c) ⊗ₜ[ZMod 2] d : CobarTerm 2)) =
                (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul c) ⊗ₜ[ZMod 2] d : CobarTerm 3) +
                (assoc2 ((r ⊗ₜ[ZMod 2] c) ⊗ₜ[ZMod 2] milnorBarComul d) : CobarTerm 3) := by
            intro c d
            change ((cobarDiff 1 (r ⊗ₜ[ZMod 2] c : CobarTerm 1)) ⊗ₜ[ZMod 2] d : CobarTerm 3) +
              (assoc2 ((r ⊗ₜ[ZMod 2] c) ⊗ₜ[ZMod 2] milnorBarComul d) : CobarTerm 3) = _
            rw [hdiff1]
          have hleft_concat :
              leftConcat x (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
                ((((r ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 3)) := by
            have h1 : TensorProduct.map (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
                (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal)
                (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
                (r • a) ⊗ₜ[ZMod 2] b := by
              rw [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
                LinearMap.id_apply]
            have h2 : leftConcat x (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
                ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] (r • a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) := by
              dsimp only [leftConcat]
              rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, TensorProduct.mk_apply,
                LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul]
            rw [h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hright_concat :
              rightConcat x (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
                ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] x : CobarTerm 3)) := rfl
          have hpure :
              pureCup1Rem x (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
                ((assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
                 (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
                 (assoc1 (r ⊗ₜ[ZMod 2] augTenMul (milnorBarComul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b)) +
                (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map (augMul b) LinearMap.id (milnorBarComul x)) +
                 assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul b) (milnorBarComul x)) +
                 assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augTenMul (milnorBarComul b) (milnorBarComul x))) := by
            dsimp only [pureCup1Rem]
            rw [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
            dsimp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add,
              TensorProduct.add_tmul, TensorProduct.add_tmul,
              TensorProduct.tmul_add, TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add]
          have ha1 : ∀ u v : milnorAugIdeal,
              assoc1 (r ⊗ₜ[ZMod 2] (u ⊗ₜ[ZMod 2] v)) = (r ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v :=
            fun _ _ => TensorProduct.assoc_symm_tmul r _ _
          have ha2 : ∀ u v : milnorAugIdeal,
              assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] (u ⊗ₜ[ZMod 2] v)) =
                ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v :=
            fun _ _ => TensorProduct.assoc_symm_tmul (r ⊗ₜ[ZMod 2] a) _ _
          have hA :
              (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul (augMul a x)) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
                ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b : CobarTerm 3)) +
                (((r ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
                (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
                (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
                mulSlot1 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                mulSlot2 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                (assoc1 (r ⊗ₜ[ZMod 2] augTenMul (milnorBarComul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) := by
            rw [milnorBarComul_augMul a x]
            repeat rw [TensorProduct.tmul_add]
            repeat rw [LinearMap.map_add assoc1]
            repeat rw [TensorProduct.add_tmul]
            rw [ha1, ha1, hmul1_assoc1, hmul2_assoc1]
          have hB :
              (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul (augMul b x)) : CobarTerm 3) =
                ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] x : CobarTerm 3)) +
                (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b) +
                assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map (augMul b) LinearMap.id (milnorBarComul x)) +
                assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul b) (milnorBarComul x)) +
                mulSlot2 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
                mulSlot3 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
                assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augTenMul (milnorBarComul b) (milnorBarComul x)) := by
            rw [milnorBarComul_augMul b x]
            repeat rw [TensorProduct.tmul_add]
            repeat rw [LinearMap.map_add assoc2]
            rw [ha2, ha2, hmul2_assoc2, hmul3_assoc2]
          rw [hcup, LinearMap.map_add, hdiff2 (augMul a x) b, hdiff2 a (augMul b x),
            hA, hB, hmul1_assoc2, hmul3_assoc1]
          rw [hdiff2 a b, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
            hright_concat, hleft_concat, hpure]
          have hcancel := add_self_zmod2 ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b : CobarTerm 3))
          calc
            ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b : CobarTerm 3)) +
              (((r ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
              (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
              (assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
              mulSlot1 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
              mulSlot2 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
              (assoc1 (r ⊗ₜ[ZMod 2] augTenMul (milnorBarComul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
              mulSlot1 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
              (mulSlot3 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] x) +
                  (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b) +
                  assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map (augMul b) LinearMap.id (milnorBarComul x)) +
                  assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul b) (milnorBarComul x)) +
                  mulSlot2 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
                  mulSlot3 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
                  assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augTenMul (milnorBarComul b) (milnorBarComul x))))
              = (((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b : CobarTerm 3)) +
                  ((((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] b : CobarTerm 3))) +
                (mulSlot1 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                  mulSlot1 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) +
                  (mulSlot2 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                    mulSlot2 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b))) +
                  (mulSlot3 x (assoc1 (r ⊗ₜ[ZMod 2] milnorBarComul a) ⊗ₜ[ZMod 2] b) +
                    mulSlot3 x (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b))) +
                  (((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] x) +
                  (((r ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
                  ((assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x)) ⊗ₜ[ZMod 2] b +
                    assoc1 (r ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b +
                    assoc1 (r ⊗ₜ[ZMod 2] augTenMul (milnorBarComul a) (milnorBarComul x)) ⊗ₜ[ZMod 2] b) +
                   (assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map (augMul b) LinearMap.id (milnorBarComul x)) +
                    assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] TensorProduct.map LinearMap.id (augMul b) (milnorBarComul x)) +
                    assoc2 ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augTenMul (milnorBarComul b) (milnorBarComul x))))) := by
                abel
            _ = _ := by rw [hcancel, zero_add]

/-! ### Membership in `subCobar2 n` and `subCobar3 n` -/

private lemma assoc1_mem_subCobar2 {n : ℕ}
    {t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (ht : t ∈ subAugTen n) :
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] t) : CobarTerm 2) ∈ subCobar2 n := by
  refine Submodule.span_induction
    (p := fun w _ => ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] w) : CobarTerm 2) ∈ subCobar2 n) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [TensorProduct.assoc_symm_tmul]
    exact Submodule.subset_span ⟨a, b, ha, hb, rfl⟩
  · dsimp only
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [TensorProduct.tmul_add, LinearEquiv.map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [TensorProduct.tmul_smul, LinearEquiv.map_smul]
    exact Submodule.smul_mem _ r hx

private lemma subAugTen_map_left {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg n)
    {t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (ht : t ∈ subAugTen n) :
    TensorProduct.map (augMul a) LinearMap.id t ∈ subAugTen n := by
  refine Submodule.span_induction
    (p := fun w _ => TensorProduct.map (augMul a) LinearMap.id w ∈ subAugTen n) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact Submodule.subset_span ⟨augMul a u, v, Subalgebra.mul_mem _ ha hu, hv, rfl⟩
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

private lemma subAugTen_map_right {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg n)
    {t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (ht : t ∈ subAugTen n) :
    TensorProduct.map LinearMap.id (augMul a) t ∈ subAugTen n := by
  refine Submodule.span_induction
    (p := fun w _ => TensorProduct.map LinearMap.id (augMul a) w ∈ subAugTen n) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact Submodule.subset_span ⟨u, augMul a v, hu, Subalgebra.mul_mem _ ha hv, rfl⟩
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

private lemma subAugTen_augTenMul {n : ℕ}
    {t₁ t₂ : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal}
    (h₁ : t₁ ∈ subAugTen n) (h₂ : t₂ ∈ subAugTen n) :
    augTenMul t₁ t₂ ∈ subAugTen n := by
  refine Submodule.span_induction (p := fun x _ => augTenMul x t₂ ∈ subAugTen n) ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => augTenMul (a₁ ⊗ₜ[ZMod 2] b₁) y ∈ subAugTen n) ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      simp only [augTenMul, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul]
      exact Submodule.subset_span
        ⟨augMul a₁ a₂, augMul b₁ b₂, Subalgebra.mul_mem _ ha₁ ha₂, Subalgebra.mul_mem _ hb₁ hb₂, rfl⟩
    · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
  · dsimp only; rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

private lemma tmul_subCobar2_mem_subCobar3 {n : ℕ} {z : CobarTerm 2} (hz : z ∈ subCobar2 n)
    {c : milnorAugIdeal} (hc : c.1 ∈ milnorSubalg n) :
    (z ⊗ₜ[ZMod 2] c : CobarTerm 3) ∈ subCobar3 n := by
  refine Submodule.span_induction (p := fun w _ => (w ⊗ₜ[ZMod 2] c : CobarTerm 3) ∈ subCobar3 n)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact Submodule.subset_span ⟨a, b, c, ha, hb, hc, rfl⟩
  · dsimp only; rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r hx

private lemma assoc2_mem_subCobar3 {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg n)
    {t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (ht : t ∈ subAugTen n) :
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] t) : CobarTerm 3) ∈ subCobar3 n := by
  refine Submodule.span_induction
    (p := fun w _ =>
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] w) : CobarTerm 3) ∈ subCobar3 n)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    rw [TensorProduct.assoc_symm_tmul]
    exact Submodule.subset_span ⟨a, b, c, ha, hb, hc, rfl⟩
  · dsimp only
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [TensorProduct.tmul_add, LinearEquiv.map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [TensorProduct.tmul_smul, LinearEquiv.map_smul]
    exact Submodule.smul_mem _ r hx

private lemma pureCup1Rem_mem_subCobar3 {n : ℕ} {x : milnorAugIdeal}
    (hx : milnorBarComul x ∈ subAugTen n) {z : CobarTerm 2} (hz : z ∈ subCobar2 n) :
    pureCup1Rem x z ∈ subCobar3 n := by
  refine Submodule.span_induction (p := fun w _ => pureCup1Rem x w ∈ subCobar3 n) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    have hma : milnorBarComul a ∈ subAugTen n := milnorBarComul_mem_subAugTen ha
    have hmb : milnorBarComul b ∈ subAugTen n := milnorBarComul_mem_subAugTen hb
    have hta :
        TensorProduct.map (augMul a) LinearMap.id (milnorBarComul x) +
        TensorProduct.map LinearMap.id (augMul a) (milnorBarComul x) +
        augTenMul (milnorBarComul a) (milnorBarComul x) ∈ subAugTen n :=
      Submodule.add_mem _
        (Submodule.add_mem _ (subAugTen_map_left ha hx) (subAugTen_map_right ha hx))
        (subAugTen_augTenMul hma hx)
    have htb :
        TensorProduct.map (augMul b) LinearMap.id (milnorBarComul x) +
        TensorProduct.map LinearMap.id (augMul b) (milnorBarComul x) +
        augTenMul (milnorBarComul b) (milnorBarComul x) ∈ subAugTen n :=
      Submodule.add_mem _
        (Submodule.add_mem _ (subAugTen_map_left hb hx) (subAugTen_map_right hb hx))
        (subAugTen_augTenMul hmb hx)
    simp only [pureCup1Rem, LinearMap.add_apply, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.add_mem _
      (tmul_subCobar2_mem_subCobar3 (assoc1_mem_subCobar2 hta) hb)
      (assoc2_mem_subCobar3 ha htb)
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

/-! ### Main theorem `adams_transgressive_cocycles` (Adams 1960, Lemma 2.5.2) -/

private lemma gCocycle_eq_assoc (n i : ℕ) :
    gCocycle n i =
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n i)) : CobarTerm 2) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n i)) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add]

private lemma g_mem_proof (n i : ℕ) (_hn : 1 ≤ n) : gCocycle n i ∈ subCobar2 n := by
  rw [gCocycle_eq_assoc]
  exact assoc1_mem_subCobar2 (milnorBarComul_xiSuccPowTwo_mem_subAugTen n i)

private lemma g_cocycle_proof (n i : ℕ) : cobarDiff 2 (gCocycle n i) = 0 := by
  change ((cobarDiff 2).comp (cobarDiff 1))
    ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 1) = 0
  rw [cobarDiff_comp_cobarDiff 1]
  rfl

private lemma f_cocycle_proof (n i : ℕ) : cobarDiff 3 (fCocycle n i) = 0 := by
  change ((cobarDiff 3).comp (cobarDiff 2)) (fWitness n i) = 0
  rw [cobarDiff_comp_cobarDiff 2]
  rfl

private lemma f_mem_proof (n i : ℕ) (hn : 1 ≤ n) : fCocycle n i ∈ subCobar3 n := by
  let x := xiSuccPowTwo n i
  have hcup1 : cobarCup1_21 (gCocycle n i) ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) =
      cobarCup1Right x (gCocycle n i) := by
    simp only [cobarCup1_21, TensorProduct.lid_tmul, one_smul]
  have hf_eq : fCocycle n i = pureCup1Rem x (gCocycle n i) := by
    change cobarDiff 2
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] x : CobarTerm 2) +
        cobarCup1_21 (gCocycle n i) ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1)) = _
    rw [hcup1, map_add, cobarDiff_cobarCup1Right x (gCocycle n i),
      g_cocycle_proof n i, map_zero, map_zero, map_zero, zero_add, zero_add, zero_add]
    have hleft_g :
        leftConcat x (gCocycle n i) =
          ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul x) :
            CobarTerm 3) := by
      rw [gCocycle_eq_assoc]
      generalize milnorBarComul x = t
      induction t using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero,
            LinearEquiv.map_zero, map_zero]
      | tmul u v =>
          simp only [leftConcat, LinearMap.comp_apply, TensorProduct.assoc_symm_tmul,
            LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
          rw [TensorProduct.map_tmul]
          simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul,
            LinearMap.id_apply, TensorProduct.assoc_symm_tmul]
      | add t₁ t₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearEquiv.map_add,
            LinearEquiv.map_add, map_add, ih₁, ih₂]
    have hdiff_xx :
        cobarDiff 2 ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] x : CobarTerm 2)) =
          rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i) := by
      rw [hleft_g]
      rfl
    rw [hdiff_xx]
    have hcancel := add_self_zmod2 (rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i))
    calc
      (rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i)) +
          (rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i) +
            pureCup1Rem x (gCocycle n i))
        = ((rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i)) +
            (rightConcat x (gCocycle n i) + leftConcat x (gCocycle n i))) +
            pureCup1Rem x (gCocycle n i) := by abel
      _ = pureCup1Rem x (gCocycle n i) := by rw [hcancel, zero_add]
  rw [hf_eq]
  exact pureCup1Rem_mem_subCobar3 (milnorBarComul_xiSuccPowTwo_mem_subAugTen n i)
    (g_mem_proof n i hn)

/-- Adams (1960), Lemma 2.5.2 (pp. 45–46): transgressive cocycles `g_{n,i}` and `f_{n,i}`
and the named `H²`/`H³` representatives lie in `F(A_n*)` and are cocycles. -/
theorem adams_transgressive_cocycles : AdamsTransgressiveCocycles where
  g_mem := g_mem_proof
  f_mem := f_mem_proof
  g_cocycle := g_cocycle_proof
  f_cocycle := f_cocycle_proof
  hPair_mem := fun n i j hn =>
    Submodule.subset_span
      ⟨xiOnePowTwo j, xiOnePowTwo i,
        xiOnePowTwo_mem_milnorSubalg hn, xiOnePowTwo_mem_milnorSubalg hn, rfl⟩
  hTriple_mem := fun n t hn =>
    Submodule.subset_span
      ⟨xiOnePowTwo t.1.2.2, xiOnePowTwo t.1.2.1, xiOnePowTwo t.1.1,
        xiOnePowTwo_mem_milnorSubalg hn, xiOnePowTwo_mem_milnorSubalg hn,
        xiOnePowTwo_mem_milnorSubalg hn, rfl⟩
  gH_mem := fun n j i hn => by
    have hmul : gHCocycle n j i = (gCocycle n j ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 3) := by
      change (TensorProduct.map (cobarMul 2 0 (gCocycle n j)) LinearMap.id)
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i) = _
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      change ((1 : ZMod 2) • gCocycle n j) ⊗ₜ[ZMod 2] xiOnePowTwo i = _
      rw [one_smul]
    rw [hmul]
    exact tmul_subCobar2_mem_subCobar3 (g_mem_proof n j hn) (xiOnePowTwo_mem_milnorSubalg hn)
  hPair_cocycle := fun i j => by
    have h1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 1) = 0 := by
      change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) +
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo j)) : CobarTerm 2) = 0
      rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
        TensorProduct.zero_tmul, add_zero]
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 1)) ⊗ₜ[ZMod 2]
        xiOnePowTwo i : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2]
          milnorBarComul (xiOnePowTwo i)) : CobarTerm 3) = 0
    rw [h1, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      LinearEquiv.map_zero, add_zero]
  gH_cocycle := fun n j i => by
    have h1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) = 0 := by
      change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) = 0
      rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
        TensorProduct.zero_tmul, add_zero]
    change cobarDiff (2 + 1)
      (cobarMul 2 1 (gCocycle n j) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)) = 0
    rw [cobarDiff_cobarMul, g_cocycle_proof n j, h1, map_zero, LinearMap.zero_apply,
      LinearEquiv.map_zero, map_zero, add_zero]

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Cocycles

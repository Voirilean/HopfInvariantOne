import HopfInvariantOne.Specs.CobarComplex
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear Independence of `{h_j h_i | i ≤ j, j ≠ i + 1}` in `H²(A)` (Adams 1960, Theorem 2.5.1(2))

Assuming every product `h_j h_i` with `i ≤ j`, `j ≠ i + 1` is nonzero in `H²(A)`, proves that the
family `p ↦ h_{p.2} h_{p.1}` indexed by `{p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1}` is linearly
independent over `ℤ₂`.

This is the linear-independence part of Adams (1960), Theorem 2.5.1(2), p. 45, corresponding to
Lemma 2.5.3(iii) and Lemma 2.5.5(iii) (linear independence in the `E_∞` and limit spectral
sequence). The proof sets up the internal-degree (weight) grading on the Milnor dual
`A* = ℤ₂[ξ₁, ξ₂, …]` with `deg(ξ_k) = 2^k - 1`, shows that the Milnor coproduct and the cobar
differential preserve total weight, and that `h_j h_i` has weight `2^j + 2^i`. Since the map
`(i, j) ↦ 2^j + 2^i` is injective on pairs `i ≤ j` by uniqueness of binary expansions, distinct
products have pairwise distinct weights, and nonvanishing plus the weight decomposition yields
linear independence.

## Main result

* `linearIndependent_of_nonvanishing` — the required implication.
-/

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex

namespace HopfInvariantOne.Impl.ExtCobar.Part2LinInd

private abbrev R : Type := ZMod 2
private abbrev A : Type := MilnorDual
private abbrev T : Type := TensorProduct R A A
private abbrev wt : ℕ+ → ℕ := milnorVarDeg

private noncomputable abbrev whc (d : ℕ) : A →ₗ[R] A :=
  MvPolynomial.weightedHomogeneousComponent wt d

private lemma xi_isWeightedHomogeneous (k : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt (xi k) (2 ^ k - 1) := by
  by_cases hk : k = 0
  · subst hk
    simpa using MvPolynomial.isWeightedHomogeneous_one R wt
  · rw [xi_pos (Nat.pos_of_ne_zero hk)]
    exact MvPolynomial.isWeightedHomogeneous_X R wt ⟨k, Nat.pos_of_ne_zero hk⟩

private lemma xiOnePowTwo_isWeightedHomogeneous (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt (xiOnePowTwo i).1 (2 ^ i) := by
  change MvPolynomial.IsWeightedHomogeneous wt (xi 1 ^ (2 ^ i)) (2 ^ i)
  have h := (xi_isWeightedHomogeneous 1).pow (2 ^ i)
  simpa [wt, milnorVarDeg, smul_eq_mul] using h

private lemma whc_xiOnePowTwo (i d : ℕ) :
    whc d (xiOnePowTwo i).1 = if d = 2 ^ i then (xiOnePowTwo i).1 else 0 := by
  by_cases h : d = 2 ^ i
  · subst h
    rw [if_pos rfl]
    exact (xiOnePowTwo_isWeightedHomogeneous i).weightedHomogeneousComponent_same
  · rw [if_neg h]
    exact (xiOnePowTwo_isWeightedHomogeneous i).weightedHomogeneousComponent_ne d h

/-! ### Tensor weight submodules -/

private noncomputable def TSub (d : ℕ) : Submodule R T :=
  Submodule.span R
    {x : T | ∃ (u v : A) (a b : ℕ),
      MvPolynomial.IsWeightedHomogeneous wt u a ∧
      MvPolynomial.IsWeightedHomogeneous wt v b ∧ a + b = d ∧ x = u ⊗ₜ[R] v}

private lemma tmul_mem_TSub {u v : A} {a b d : ℕ}
    (hu : MvPolynomial.IsWeightedHomogeneous wt u a)
    (hv : MvPolynomial.IsWeightedHomogeneous wt v b) (h : a + b = d) :
    u ⊗ₜ[R] v ∈ TSub d :=
  Submodule.subset_span ⟨u, v, a, b, hu, hv, h, rfl⟩

private lemma TSub_mono {d e : ℕ} (hde : d = e) {x : T} (hx : x ∈ TSub d) : x ∈ TSub e := by
  subst hde; exact hx

private lemma TSub_add {d : ℕ} {x y : T} (hx : x ∈ TSub d) (hy : y ∈ TSub d) :
    x + y ∈ TSub d :=
  (TSub d).add_mem hx hy

private lemma TSub_smul {d : ℕ} (r : R) {x : T} (hx : x ∈ TSub d) : r • x ∈ TSub d :=
  (TSub d).smul_mem r hx

private lemma TSub_sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → T}
    (hf : ∀ i ∈ s, f i ∈ TSub d) : ∑ i ∈ s, f i ∈ TSub d :=
  Submodule.sum_mem (TSub d) hf

private lemma TSub_mul_span_right {a b : ℕ} {x : T} (hx : x ∈ TSub a)
    {u v : A} {b₁ b₂ : ℕ}
    (hu : MvPolynomial.IsWeightedHomogeneous wt u b₁)
    (hv : MvPolynomial.IsWeightedHomogeneous wt v b₂) (hb : b₁ + b₂ = b) :
    x * (u ⊗ₜ[R] v) ∈ TSub (a + b) := by
  refine Submodule.span_induction (p := fun y _ => y * (u ⊗ₜ[R] v) ∈ TSub (a + b)) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u', v', a₁, a₂, hu', hv', rfl, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_TSub (hu'.mul hu) (hv'.mul hv) (by omega)
  · simp only [zero_mul]
    exact (TSub (a + b)).zero_mem
  · intro y z hy hz ihy ihz
    rw [add_mul]
    exact (TSub (a + b)).add_mem ihy ihz
  · intro r y hy ihy
    rw [smul_mul_assoc]
    exact (TSub (a + b)).smul_mem r ihy

private lemma TSub_mul {a b : ℕ} {x y : T} (hx : x ∈ TSub a) (hy : y ∈ TSub b) :
    x * y ∈ TSub (a + b) := by
  refine Submodule.span_induction (p := fun z _ => x * z ∈ TSub (a + b)) ?_ ?_ ?_ ?_ hy
  · rintro z ⟨u, v, b₁, b₂, hu, hv, rfl, rfl⟩
    exact TSub_mul_span_right hx hu hv rfl
  · simp only [mul_zero]
    exact (TSub (a + b)).zero_mem
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
    rw [mul_add]
    exact (TSub (a + b)).add_mem ih₁ ih₂
  · intro r y hy ihy
    rw [mul_smul_comm]
    exact (TSub (a + b)).smul_mem r ihy

private lemma TSub_one : (1 : T) ∈ TSub 0 := by
  rw [Algebra.TensorProduct.one_def]
  exact tmul_mem_TSub (MvPolynomial.isWeightedHomogeneous_one R wt)
    (MvPolynomial.isWeightedHomogeneous_one R wt) rfl

private lemma TSub_pow {a : ℕ} {x : T} (hx : x ∈ TSub a) (n : ℕ) :
    x ^ n ∈ TSub (n • a) := by
  induction n with
  | zero => simpa using TSub_one
  | succ n ih =>
      rw [pow_succ, succ_nsmul]
      exact TSub_mul ih hx

private lemma TSub_prod {ι : Type*} (s : Finset ι) {f : ι → T} {a : ι → ℕ}
    (hf : ∀ i ∈ s, f i ∈ TSub (a i)) :
    ∏ i ∈ s, f i ∈ TSub (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using TSub_one
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact TSub_mul (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-! ### Tensor weight components -/

private noncomputable def twhc (d : ℕ) : T →ₗ[R] T :=
  ∑ a ∈ Finset.range (d + 1), TensorProduct.map (whc a) (whc (d - a))

private lemma twhc_tmul_eq {u v : A} {a b d : ℕ}
    (hu : MvPolynomial.IsWeightedHomogeneous wt u a)
    (hv : MvPolynomial.IsWeightedHomogeneous wt v b) (h : a + b = d) :
    twhc d (u ⊗ₜ[R] v) = u ⊗ₜ[R] v := by
  classical
  unfold twhc
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single a]
  · rw [TensorProduct.map_tmul]
    simp only [whc]
    rw [hu.weightedHomogeneousComponent_same]
    have hda : d - a = b := by omega
    rw [hda, hv.weightedHomogeneousComponent_same]
  · intro i hi hia
    rw [TensorProduct.map_tmul]
    simp only [whc]
    rw [hu.weightedHomogeneousComponent_ne i hia]
    simp
  · intro ha
    exfalso
    exact ha (Finset.mem_range.mpr (by omega))

private lemma twhc_tmul_ne {u v : A} {a b d : ℕ}
    (hu : MvPolynomial.IsWeightedHomogeneous wt u a)
    (hv : MvPolynomial.IsWeightedHomogeneous wt v b) (h : a + b ≠ d) :
    twhc d (u ⊗ₜ[R] v) = 0 := by
  classical
  unfold twhc
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [TensorProduct.map_tmul]
  simp only [whc]
  by_cases hia : i = a
  · subst hia
    have hne : d - i ≠ b := by omega
    rw [hv.weightedHomogeneousComponent_ne (d - i) hne]
    simp
  · rw [hu.weightedHomogeneousComponent_ne i hia]
    simp

private lemma twhc_eq_self_of_mem {d : ℕ} {x : T} (hx : x ∈ TSub d) : twhc d x = x := by
  refine Submodule.span_induction (p := fun y _ => twhc d y = y) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, v, a, b, hu, hv, hab, rfl⟩
    exact twhc_tmul_eq hu hv hab
  · simp
  · intro y z hy hz ihy ihz
    rw [map_add, ihy, ihz]
  · intro r y hy ihy
    rw [map_smul, ihy]

private lemma twhc_eq_zero_of_mem {d e : ℕ} {x : T} (hx : x ∈ TSub d) (hde : e ≠ d) :
    twhc e x = 0 := by
  refine Submodule.span_induction (p := fun y _ => twhc e y = 0) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, v, a, b, hu, hv, hab, rfl⟩
    exact twhc_tmul_ne hu hv (by omega)
  · simp
  · intro y z hy hz ihy ihz
    rw [map_add, ihy, ihz, add_zero]
  · intro r y hy ihy
    rw [map_smul, ihy, smul_zero]

private lemma TSub_disjoint {d e : ℕ} {x : T} (hx : x ∈ TSub d) (hy : x ∈ TSub e)
    (hde : d ≠ e) : x = 0 := by
  have h1 : twhc e x = 0 := twhc_eq_zero_of_mem hx hde.symm
  have h2 : twhc e x = x := twhc_eq_self_of_mem hy
  rw [h2] at h1
  exact h1



/-! ### Gradedness of `milnorComul` -/

private lemma weight_xi_term (k i : ℕ) (hi : i ≤ k) :
    (2 ^ i) • (2 ^ (k - i) - 1) + (2 ^ i - 1) = 2 ^ k - 1 := by
  have h2i : 0 < 2 ^ i := Nat.two_pow_pos i
  have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hi
  have hsplit : 2 ^ i * 2 ^ (k - i) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hmul : 2 ^ i * (2 ^ (k - i) - 1) = 2 ^ k - 2 ^ i := by
    rw [Nat.mul_sub_left_distrib, mul_one, hsplit]
  rw [smul_eq_mul]
  omega

private lemma milnorComul_xi_mem (k : ℕ) :
    milnorComul (xi k) ∈ TSub (2 ^ k - 1) := by
  by_cases hk : k = 0
  · subst hk
    have h1 : xi 0 = (1 : A) := xi_zero
    rw [h1, map_one]
    simpa using (TSub_one : (1 : T) ∈ TSub 0)
  · have hval : milnorComul (xi k) =
        ∑ i ∈ Finset.range (k + 1), ((xi (k - i)) ^ (2 ^ i)) ⊗ₜ[R] (xi i) := by
      rw [xi_pos (Nat.pos_of_ne_zero hk)]
      simp [milnorComul, MvPolynomial.aeval_X]
    rw [hval]
    refine TSub_sum _ ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have hik : i ≤ k := by omega
    have hpow1 : MvPolynomial.IsWeightedHomogeneous wt ((xi (k - i)) ^ (2 ^ i))
        ((2 ^ i) • (2 ^ (k - i) - 1)) := by
      simpa [wt] using (xi_isWeightedHomogeneous (k - i)).pow (2 ^ i)
    have hpow2 : MvPolynomial.IsWeightedHomogeneous wt (xi i) (2 ^ i - 1) :=
      xi_isWeightedHomogeneous i
    exact tmul_mem_TSub hpow1 hpow2 (weight_xi_term k i hik)

private lemma monomial_eq_prod_X (s : ℕ+ →₀ ℕ) :
    (MvPolynomial.monomial s) (1 : R) =
      ∏ k ∈ s.support, MvPolynomial.X k ^ s k :=
  MvPolynomial.prod_X_pow_eq_monomial.symm

private lemma milnorComul_monomial_mem (s : ℕ+ →₀ ℕ) :
    milnorComul ((MvPolynomial.monomial s) (1 : R)) ∈ TSub ((Finsupp.weight wt) s) := by
  rw [monomial_eq_prod_X, map_prod]
  have hterm : ∀ k ∈ s.support,
      milnorComul (MvPolynomial.X k ^ s k) ∈ TSub (s k • wt k) := by
    intro k hk
    have hXk : MvPolynomial.X k = xi (k : ℕ) := (xi_pos k.2).symm
    rw [map_pow, hXk]
    have hbase : milnorComul (xi (k : ℕ)) ∈ TSub (wt k) := by
      have h := milnorComul_xi_mem (k : ℕ)
      simpa [wt, milnorVarDeg] using h
    exact TSub_pow hbase (s k)
  convert TSub_prod s.support hterm using 2


private lemma twhc_milnorComul (d : ℕ) (p : A) :
    twhc d (milnorComul p) = milnorComul (whc d p) := by
  classical
  have hp : p = ∑ s ∈ p.support, (MvPolynomial.monomial s) (p.coeff s) :=
    MvPolynomial.as_sum p
  have hcoef : ∀ (s : ℕ+ →₀ ℕ) (c : R),
      (MvPolynomial.monomial s) c = c • (MvPolynomial.monomial s) (1 : R) := by
    intro s c
    calc (MvPolynomial.monomial s) c
        = MvPolynomial.C c * (MvPolynomial.monomial s) (1 : R) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
      _ = c • (MvPolynomial.monomial s) (1 : R) := MvPolynomial.C_mul' 
  have hstep : ∀ s : ℕ+ →₀ ℕ,
      twhc d (milnorComul ((MvPolynomial.monomial s) (1 : R))) =
        if (Finsupp.weight wt) s = d then
          milnorComul ((MvPolynomial.monomial s) (1 : R)) else 0 := by
    intro s
    by_cases h : (Finsupp.weight wt) s = d
    · rw [if_pos h]
      exact twhc_eq_self_of_mem (h ▸ milnorComul_monomial_mem s)
    · rw [if_neg h]
      exact twhc_eq_zero_of_mem (milnorComul_monomial_mem s) (Ne.symm h)
  have hL : twhc d (milnorComul p) =
      ∑ s ∈ p.support, (p.coeff s) •
        (if (Finsupp.weight wt) s = d then
          milnorComul ((MvPolynomial.monomial s) (1 : R)) else 0) := by
    conv_lhs => rw [hp]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hcoef s (p.coeff s)]
    simp only [map_smul]
    rw [hstep s]
  have hR : milnorComul (whc d p) =
      ∑ s ∈ p.support, (p.coeff s) •
        (if (Finsupp.weight wt) s = d then
          milnorComul ((MvPolynomial.monomial s) (1 : R)) else 0) := by
    change milnorComul (MvPolynomial.weightedHomogeneousComponent wt d p) = _
    rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hP : (Finsupp.weight wt) s = d
    · rw [if_pos hP, if_pos hP]
      rw [hcoef s (p.coeff s)]
      simp only [map_smul]
    · rw [if_neg hP, if_neg hP, smul_zero]
  rw [hL, hR]


/-! ### The augmentation projection and its compatibility with weights -/

private lemma milnorCounit_eq_coeff_zero (p : A) :
    milnorCounit p = p.coeff 0 := by
  change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) p = p.coeff 0
  rw [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
  simp

private noncomputable def ap : A →ₗ[R] A :=
  milnorAugIdeal.subtype.comp augProj

private lemma ap_apply (p : A) : ap p = p - MvPolynomial.C (p.coeff 0) := by
  change (augProj p).1 = _
  simp [augProj, MvPolynomial.algebraMap_eq, milnorCounit_eq_coeff_zero]

private lemma coeff_zero_whc (d : ℕ) (p : A) :
    (whc d p).coeff 0 = if d = 0 then p.coeff 0 else 0 := by
  rw [show whc d p = MvPolynomial.weightedHomogeneousComponent wt d p from rfl]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  have h0 : (Finsupp.weight wt) (0 : ℕ+ →₀ ℕ) = 0 := map_zero _
  rw [h0]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg (Ne.symm hd), if_neg hd]

private lemma whc_C (d : ℕ) (c : R) :
    whc d (MvPolynomial.C c) = if d = 0 then MvPolynomial.C c else 0 := by
  by_cases h : d = 0
  · subst h
    rw [if_pos rfl]
    exact (MvPolynomial.isWeightedHomogeneous_C wt c).weightedHomogeneousComponent_same
  · rw [if_neg h]
    exact (MvPolynomial.isWeightedHomogeneous_C wt c).weightedHomogeneousComponent_ne d h

private lemma whc_comm_ap (d : ℕ) (p : A) : whc d (ap p) = ap (whc d p) := by
  rw [ap_apply, map_sub, whc_C]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, ap_apply, coeff_zero_whc 0 p, if_pos rfl]
  · rw [if_neg hd, sub_zero, ap_apply, coeff_zero_whc d p, if_neg hd]
    simp

private lemma twhc_comm_ap (d : ℕ) (x : T) :
    twhc d (TensorProduct.map ap ap x) = TensorProduct.map ap ap (twhc d x) := by
  unfold twhc
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change (TensorProduct.map (whc a) (whc (d - a))).comp (TensorProduct.map ap ap) x =
    (TensorProduct.map ap ap).comp (TensorProduct.map (whc a) (whc (d - a))) x
  have h1 : whc a ∘ₗ ap = ap ∘ₗ whc a := by
    apply LinearMap.ext; intro y; exact whc_comm_ap a y
  have h2 : whc (d - a) ∘ₗ ap = ap ∘ₗ whc (d - a) := by
    apply LinearMap.ext; intro y; exact whc_comm_ap (d - a) y
  rw [← TensorProduct.map_comp (f₂ := whc a) (f₁ := ap) (g₂ := whc (d - a)) (g₁ := ap),
    ← TensorProduct.map_comp (f₂ := ap) (f₁ := whc a) (g₂ := ap) (g₁ := whc (d - a)),
    h1, h2]

private lemma whc_mem_augIdeal (d : ℕ) {p : A} (hp : p ∈ milnorAugIdeal) :
    whc d p ∈ milnorAugIdeal := by
  change milnorCounit (whc d p) = 0
  rw [milnorCounit_eq_coeff_zero, coeff_zero_whc]
  have hp0 : p.coeff 0 = 0 := by
    have h0 : milnorCounit p = 0 := hp
    rwa [milnorCounit_eq_coeff_zero] at h0
  split_ifs with h
  · rw [hp0]
  · rfl

private lemma map_subtype_milnorBarComul (a : milnorAugIdeal) :
    TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype (milnorBarComul a) =
      TensorProduct.map ap ap (milnorComul a.1) := by
  change TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype
      (TensorProduct.map augProj augProj (milnorComul a.1)) =
    TensorProduct.map (milnorAugIdeal.subtype.comp augProj)
      (milnorAugIdeal.subtype.comp augProj) (milnorComul a.1)
  rw [TensorProduct.map_comp]
  rfl


/-! ### Uniqueness of binary weights -/

private lemma two_pow_dvd_of_le {m n : ℕ} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n :=
  Nat.pow_dvd_pow 2 h

private lemma not_two_pow_succ_dvd_self (a : ℕ) : ¬ (2 ^ (a + 1) ∣ 2 ^ a) := by
  intro h
  have hle : 2 ^ (a + 1) ≤ 2 ^ a := Nat.le_of_dvd (Nat.two_pow_pos a) h
  have hlt : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  omega

private lemma eq_of_two_pow_add_eq {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ (a + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have h2 : 2 ^ (a + 1) ∣ 2 ^ c := two_pow_dvd_of_le (by omega)
      have h3 : 2 ^ (a + 1) ∣ 2 ^ d := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (a + 1) ∣ 2 ^ a + 2 ^ b := heq ▸ Nat.dvd_add h2 h3
      exact not_two_pow_succ_dvd_self a ((Nat.dvd_add_left h1).mp hsum)
    · have h1 : 2 ^ (c + 1) ∣ 2 ^ d := two_pow_dvd_of_le (by omega)
      have h2 : 2 ^ (c + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
      have h3 : 2 ^ (c + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (c + 1) ∣ 2 ^ c + 2 ^ d := heq.symm ▸ Nat.dvd_add h2 h3
      exact not_two_pow_succ_dvd_self c ((Nat.dvd_add_left h1).mp hsum)
  subst hac
  have hbd_pow : 2 ^ b = 2 ^ d := by omega
  have hbd : b = d := Nat.pow_right_injective (by decide : 1 < 2) hbd_pow
  exact ⟨rfl, hbd⟩

private lemma two_pow_add_self (a : ℕ) : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by
  rw [Nat.pow_succ]; omega

private lemma two_pow_add_lt_ne (a b c : ℕ) (hab : a < b) : 2 ^ a + 2 ^ b ≠ 2 ^ c := by
  intro heq
  rcases lt_or_ge c a with hca | hca
  · have hlt : 2 ^ c < 2 ^ a := Nat.pow_lt_pow_right (by decide) hca
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  · rcases lt_or_eq_of_le hca with hlt | heq2
    · have hdiv : 2 ^ (a + 1) ∣ 2 ^ c := two_pow_dvd_of_le (by omega)
      have hdiv2 : 2 ^ (a + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (a + 1) ∣ 2 ^ a + 2 ^ b := heq ▸ hdiv
      exact not_two_pow_succ_dvd_self a ((Nat.dvd_add_left hdiv2).mp hsum)
    · subst heq2
      have hlt : 2 ^ a < 2 ^ a + 2 ^ b := Nat.lt_add_of_pos_right (Nat.two_pow_pos b)
      omega

private lemma two_pow_add_inj {i j i' j' : ℕ} (hi : i ≤ j) (hi' : i' ≤ j')
    (heq : 2 ^ j + 2 ^ i = 2 ^ j' + 2 ^ i') : i = i' ∧ j = j' := by
  by_cases hdiag : i = j
  · subst hdiag
    by_cases hdiag' : i' = j'
    · subst hdiag'
      have h : 2 ^ (i + 1) = 2 ^ (i' + 1) := by
        rw [← two_pow_add_self i, ← two_pow_add_self i']; exact heq
      have h2 := Nat.pow_right_injective (by decide : 1 < 2) h
      omega
    · have hlt : i' < j' := lt_of_le_of_ne hi' hdiag'
      have hEq2 : 2 ^ i' + 2 ^ j' = 2 ^ (i + 1) := by
        rw [add_comm, ← heq, two_pow_add_self i]
      exact absurd hEq2 (two_pow_add_lt_ne i' j' (i + 1) hlt)
  · have hlt : i < j := lt_of_le_of_ne hi hdiag
    by_cases hdiag' : i' = j'
    · subst hdiag'
      have hEq2 : 2 ^ i + 2 ^ j = 2 ^ (i' + 1) := by
        rw [add_comm (2 ^ i) (2 ^ j), heq, two_pow_add_self i']
      exact absurd hEq2 (two_pow_add_lt_ne i j (i' + 1) hlt)
    · have hlt' : i' < j' := lt_of_le_of_ne hi' hdiag'
      have heq' : 2 ^ i + 2 ^ j = 2 ^ i' + 2 ^ j' := by
        rw [add_comm (2 ^ i) (2 ^ j), add_comm (2 ^ i') (2 ^ j')]; exact heq
      exact eq_of_two_pow_add_eq hlt hlt' heq'


/-! ### Cobar level representatives -/

private abbrev AI : Type := TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal

private noncomputable def x1 (i : ℕ) : CobarTerm 1 :=
  ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)

private lemma cobarDiff_one_tmul_xi (i : ℕ) :
    cobarDiff 1 (x1 i) = 0 := by
  unfold x1
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

private noncomputable def c1 (i : ℕ) : LinearMap.ker (cobarDiff 1) :=
  ⟨x1 i, cobarDiff_one_tmul_xi i⟩

private lemma hClass_eq_toCobarClass (i : ℕ) :
    hClass i = toCobarClass 1 (c1 i) := rfl

private lemma cobarMul_one_one (j i : ℕ) :
    cobarMul 1 1 (x1 j) (x1 i) =
      ((x1 j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) := by
  unfold x1
  simp only [cobarMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TensorProduct.map_tmul]
  simp

private lemma cobarDiff_cobarMul_x1 (i j : ℕ) :
    cobarDiff 2 (cobarMul 1 1 (x1 j) (x1 i)) = 0 := by
  have h := cobarDiff_cobarMul 1 1 (x1 j) (x1 i)
  rw [cobarDiff_one_tmul_xi j, cobarDiff_one_tmul_xi i] at h
  simp only [LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
    add_zero] at h
  simpa using h

private noncomputable def zbar (i j : ℕ) : LinearMap.ker (cobarDiff 2) :=
  ⟨cobarMul 1 1 (x1 j) (x1 i), cobarDiff_cobarMul_x1 i j⟩

private lemma cobarCup_hClass_eq (i j : ℕ) :
    cobarCup 1 1 (hClass j) (hClass i) = toCobarClass 2 (zbar i j) := by
  rw [hClass_eq_toCobarClass, hClass_eq_toCobarClass]
  rw [cobarCup.eq_4]
  rw [toCobarClass.eq_2 0]
  erw [Submodule.liftQ_apply]

private lemma cobarDiff_one_tmul (a : milnorAugIdeal) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add]

/-! ### Tensor weight of the basic tensors -/

private lemma twhc_xi_tmul (i j d : ℕ) :
    twhc d ((xiOnePowTwo j).1 ⊗ₜ[R] (xiOnePowTwo i).1) =
      if 2 ^ j + 2 ^ i = d then
        (xiOnePowTwo j).1 ⊗ₜ[R] (xiOnePowTwo i).1 else 0 := by
  by_cases h : 2 ^ j + 2 ^ i = d
  · rw [if_pos h]
    exact twhc_tmul_eq (xiOnePowTwo_isWeightedHomogeneous j)
      (xiOnePowTwo_isWeightedHomogeneous i) h
  · rw [if_neg h]
    exact twhc_tmul_ne (xiOnePowTwo_isWeightedHomogeneous j)
      (xiOnePowTwo_isWeightedHomogeneous i) h

/-! ### The equivalence identifying `CobarTerm 2` with `Ā* ⊗ Ā*` -/

private noncomputable def e2 : CobarTerm 2 ≃ₗ[R] AI :=
  (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).trans
    (TensorProduct.lid (ZMod 2) AI)

private lemma e2_assoc_symm_apply (x : TensorProduct (ZMod 2) (ZMod 2) AI) :
    e2 ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm x) =
      TensorProduct.lid (ZMod 2) AI x := by
  change TensorProduct.lid (ZMod 2) AI
    (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm x)) = _
  rw [LinearEquiv.apply_symm_apply]

private lemma e2_one_tmul (j i : ℕ) :
    e2 ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i :
        CobarTerm 2)) =
      xiOnePowTwo j ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change TensorProduct.lid (ZMod 2) AI
    (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i)) = _
  rw [TensorProduct.assoc_tmul, TensorProduct.lid_tmul, one_smul]

private lemma e2_x1_tmul (j i : ℕ) :
    e2 ((x1 j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) =
      xiOnePowTwo j ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  simpa [x1] using e2_one_tmul j i

/-! ### Cancelling the subtype inclusion on tensor products -/

private lemma map_subtype_cancel {u v : AI}
    (h : TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype u =
      TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype v) : u = v := by
  have hcomp : (TensorProduct.map augProj augProj).comp
      (TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype) = LinearMap.id := by
    rw [← TensorProduct.map_comp]
    have h1 : augProj ∘ₗ milnorAugIdeal.subtype = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact augProj_subtype x
    rw [h1, TensorProduct.map_id]
  have hu : TensorProduct.map augProj augProj
      (TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype u) = u := by
    have := LinearMap.congr_fun hcomp u
    simpa [LinearMap.comp_apply] using this
  have hv : TensorProduct.map augProj augProj
      (TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype v) = v := by
    have := LinearMap.congr_fun hcomp v
    simpa [LinearMap.comp_apply] using this
  rw [← hu, ← hv, h]


/-! ### The main linear independence theorem -/

private abbrev Idx := { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 }

private def wdeg (p : Idx) : ℕ := 2 ^ p.1.2 + 2 ^ p.1.1

private lemma wdeg_injective {p q : Idx} (h : wdeg p = wdeg q) : p = q := by
  obtain ⟨hi, hj⟩ := two_pow_add_inj p.2.1 q.2.1 h
  exact Subtype.ext (Prod.ext hi hj)

private lemma sum_twhc (l : Idx →₀ ZMod 2) (q : Idx) (hq : l q = 1) :
    twhc (wdeg q)
      (∑ i ∈ l.support, l i • ((xiOnePowTwo i.1.2).1 ⊗ₜ[R] (xiOnePowTwo i.1.1).1)) =
      (xiOnePowTwo q.1.2).1 ⊗ₜ[R] (xiOnePowTwo q.1.1).1 := by
  classical
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single q]
  · rw [twhc_xi_tmul]
    have hw : 2 ^ q.1.2 + 2 ^ q.1.1 = wdeg q := rfl
    rw [if_pos hw, hq, one_smul]
  · intro i hi hne
    rw [twhc_xi_tmul]
    have hne' : ¬ (2 ^ i.1.2 + 2 ^ i.1.1 = wdeg q) := by
      intro heq
      exact hne (wdeg_injective heq)
    rw [if_neg hne', smul_zero]
  · intro hqmem
    exfalso
    exact hqmem (Finsupp.mem_support_iff.mpr (by rw [hq]; exact one_ne_zero))

theorem linearIndependent_of_nonvanishing
    (h : ∀ p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 },
      cobarCup 1 1 (hClass p.1.2) (hClass p.1.1) ≠ 0) :
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  rw [Finsupp.linearCombination_apply] at hl
  have hl' : ∑ i ∈ l.support, l i • cobarCup 1 1 (hClass i.1.2) (hClass i.1.1) = 0 := by
    simpa [Finsupp.sum] using hl
  have hl_cup : ∑ i ∈ l.support, l i • toCobarClass 2 (zbar i.1.1 i.1.2) = 0 := by
    rw [← hl']
    apply Finset.sum_congr rfl
    intro i hi
    rw [cobarCup_hClass_eq]
  have hmem : (∑ i ∈ l.support, l i • zbar i.1.1 i.1.2) ∈
      LinearMap.range (cobarDiffToKer 1) := by
    have h0 : toCobarClass 2 (∑ i ∈ l.support, l i • zbar i.1.1 i.1.2) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hl_cup
    rw [toCobarClass.eq_2 1] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  rcases hmem with ⟨w, hw⟩
  let a : milnorAugIdeal := TensorProduct.lid (ZMod 2) milnorAugIdeal w
  have hw_eq : w = (1 : ZMod 2) ⊗ₜ[ZMod 2] a := by
    rw [← LinearEquiv.symm_apply_apply (TensorProduct.lid (ZMod 2) milnorAugIdeal) w]
    exact TensorProduct.lid_symm_apply a
  have hwval : cobarDiff 1 w = (∑ i ∈ l.support, l i • zbar i.1.1 i.1.2).1 := by
    have := congrArg Subtype.val hw
    simpa using this
  have hchain : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      ∑ i ∈ l.support, l i • ((x1 i.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo i.1.1 : CobarTerm 2) := by
    rw [← hw_eq, hwval]
    simp only [Submodule.coe_sum, Submodule.coe_smul, zbar]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cobarMul_one_one]
  have hchain3 : ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) =
      ∑ i ∈ l.support, l i •
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo i.1.1) := by
    rw [← cobarDiff_one_tmul a]
    exact hchain
  have hbar : milnorBarComul a =
      ∑ i ∈ l.support, l i • (xiOnePowTwo i.1.2 ⊗ₜ[ZMod 2] xiOnePowTwo i.1.1) := by
    have hh := congrArg e2 hchain3
    rw [e2_assoc_symm_apply, TensorProduct.lid_tmul, one_smul] at hh
    rw [hh]
    change (e2 : CobarTerm 2 →ₗ[R] AI)
        (∑ i ∈ l.support, l i •
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo i.1.1 :
            CobarTerm 2)) =
      ∑ i ∈ l.support, l i • (xiOnePowTwo i.1.2 ⊗ₜ[ZMod 2] xiOnePowTwo i.1.1)
    rw [map_sum (g := (e2 : CobarTerm 2 →ₗ[R] AI))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [LinearMap.map_smul]
    congr 1
    exact e2_one_tmul i.1.2 i.1.1
  have hbar_amb : TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype
        (milnorBarComul a) =
      ∑ i ∈ l.support, l i • ((xiOnePowTwo i.1.2).1 ⊗ₜ[R] (xiOnePowTwo i.1.1).1) := by
    rw [hbar]
    rw [map_sum (g := TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype)]
    simp only [map_smul, TensorProduct.map_tmul]
    rfl
  have hamb : TensorProduct.map ap ap (milnorComul a.1) =
      ∑ i ∈ l.support, l i • ((xiOnePowTwo i.1.2).1 ⊗ₜ[R] (xiOnePowTwo i.1.1).1) := by
    rw [← map_subtype_milnorBarComul a]
    exact hbar_amb
  apply Finsupp.ext
  intro q
  by_contra hne
  have hq1 : l q = 1 := by
    have hval : (l q).val < 2 := ZMod.val_lt (l q)
    have hpos : (l q).val ≠ 0 := by
      intro hv
      apply hne
      rw [← ZMod.natCast_zmod_val (l q), hv]
      simp
    have h1 : (l q).val = 1 := by omega
    rw [← ZMod.natCast_zmod_val (l q), h1]
    simp
  let a' : milnorAugIdeal := ⟨whc (wdeg q) a.1, whc_mem_augIdeal (wdeg q) a.2⟩
  have hLHS : twhc (wdeg q) (TensorProduct.map ap ap (milnorComul a.1)) =
      TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype (milnorBarComul a') := by
    rw [twhc_comm_ap, twhc_milnorComul]
    exact (map_subtype_milnorBarComul a').symm
  have htw := congrArg (twhc (wdeg q)) hamb
  rw [hLHS, sum_twhc l q hq1] at htw
  have htw2 : TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype
        (milnorBarComul a') =
      TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype
        (xiOnePowTwo q.1.2 ⊗ₜ[R] xiOnePowTwo q.1.1) := by
    rw [htw, TensorProduct.map_tmul]
    rfl
  have hbarq : milnorBarComul a' = xiOnePowTwo q.1.2 ⊗ₜ[R] xiOnePowTwo q.1.1 :=
    map_subtype_cancel htw2
  have hzmem : zbar q.1.1 q.1.2 ∈ LinearMap.range (cobarDiffToKer 1) := by
    refine ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1), Subtype.ext ?_⟩
    change cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1) =
      cobarMul 1 1 (x1 q.1.2) (x1 q.1.1)
    rw [cobarDiff_one_tmul, hbarq, cobarMul_one_one, TensorProduct.assoc_symm_tmul]
    rfl
  have hcup0 : cobarCup 1 1 (hClass q.1.2) (hClass q.1.1) = 0 := by
    rw [cobarCup_hClass_eq, toCobarClass.eq_2 1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hzmem
  exact h q hcup0

end HopfInvariantOne.Impl.ExtCobar.Part2LinInd



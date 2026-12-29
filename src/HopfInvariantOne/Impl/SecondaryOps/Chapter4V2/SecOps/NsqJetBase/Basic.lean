import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux

/-!
# Jet lifting for `J = 1` (`M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_BASE`)

Proves the `J = 1` base case of the jet lifting theorem in the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`:
every `∂²`-cycle `q ∈ A*_d` lifts to a `∂¹`-cycle `P ∈ A*_{d+2}` with `∂² P = q`.

## Proof architecture

We introduce the degree-preserving triangular algebra automorphism `φ : A* ≃ₐ[ℤ₂] A*`
(with inverse `ψ`) sending:
* `X 1 ↦ ξ₁`,
* `X j ↦ ξ_j + ξ₁ · ξ_{j-1}²` for `j ≥ 2`.

Under `φ`, the derivation `d₁ = ψ ∘ ∂¹ ∘ φ` is simply `∂/∂(X 1)`, so
`ker(d₁) = Even1 = { f | ∀ s ∈ f.support, s 1 % 2 = 0 } = ℤ₂[(X 1)², X 2, X 3, …]`.
On `Even1`, the transported second contraction `d₂ = ψ ∘ ∂² ∘ φ` is a derivation that splits
into its `X 1`-even and `X 1`-odd parts:
`d₂ f = dx f + X 1 * D f`,
where `dx = ∂/∂((X 1)²)` and `D` is the derivation with `D (X 1) = 0`, `D (X 2) = 1`, and
`D (X j) = (ψ (ξ_{j-2}))⁴` for `j ≥ 3`.

Because `dx` and `D` are commuting square-zero derivations on `Even1`, any `q' = q₀ + X 1 * q₁`
(`q₀, q₁ ∈ Even1`) with `d₂ q' = 0` satisfies `dx q₀ + (X 1)² * D q₁ = 0` and
`D q₀ + dx q₁ = 0`, which forces `D q₁ = 0` and `dx q₀ = 0`.
Using the contracting homotopies `H_x` (for `dx`) and `H_D` (for `D`), the explicit closed form
`P' = H_x q₀ + H_D (q₁ + H_x (dx q₁))`
lies in `Even1 ∩ A*_{d+2}` and satisfies `dx P' = q₀` and `D P' = q₁`.
Setting `P = φ P'` yields `P ∈ A*_{d+2}`, `∂¹ P = 0`, and `∂² P = q`.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan
open MvPolynomial

/-! ### Characteristic 2 helpers -/

private lemma add_self_zmod2 (a : MilnorDual) : a + a = 0 := by
  have h : (2 : ZMod 2) • a = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  simpa [two_smul] using h

private lemma add_eq_zero_iff_eq (a b : MilnorDual) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b + b) := by rw [add_self_zmod2]
      _ = (a + b) + b := by rw [add_assoc]
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · rintro rfl
    exact add_self_zmod2 a

private lemma sq_add_zmod2 (a b : MilnorDual) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + 0 + b ^ 2 := by rw [add_self_zmod2]
    _ = a ^ 2 + b ^ 2 := by rw [add_zero]

private lemma pow_four_add_zmod2 (a b : MilnorDual) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have h4 : ∀ x : MilnorDual, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  rw [h4 (a + b), sq_add_zmod2, sq_add_zmod2, ← h4 a, ← h4 b]

private lemma support_one_eq_zero {s : ℕ+ →₀ ℕ} (hs : s ∈ (1 : MilnorDual).support) : s = 0 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hs
  by_contra hne
  exact hs (if_neg (Ne.symm hne))

private lemma one_eq_monomial_zero : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := by
  simp [MvPolynomial.monomial_zero']

/-! ### Triangular automorphism `φ` and its inverse `ψ` -/

/-- Image of `X j` under the change-of-variables homomorphism `φ`:
`φ(X 1) = ξ₁` and `φ(X j) = ξ_j + ξ₁ · ξ_{j-1}²` for `j ≥ 2`. -/
private noncomputable def phiGen (j : ℕ+) : MilnorDual :=
  if (j : ℕ) = 1 then xi 1 else xi (j : ℕ) + xi 1 * (xi ((j : ℕ) - 1)) ^ 2

/-- The algebra homomorphism `φ : A* →ₐ[ℤ₂] A*` sending `X j ↦ phiGen j`. -/
private noncomputable def phi : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval phiGen

/-- Recursive definition of `ψ(X j)` by natural number index `n`. -/
private noncomputable def psiGenNat : ℕ → MilnorDual
  | 0 => 1
  | 1 => X (1 : ℕ+)
  | n + 2 => X ⟨n + 2, Nat.succ_pos _⟩ + X (1 : ℕ+) * (psiGenNat (n + 1)) ^ 2

private noncomputable def psiGen (j : ℕ+) : MilnorDual :=
  psiGenNat (j : ℕ)

/-- The inverse algebra homomorphism `ψ : A* →ₐ[ℤ₂] A*` sending `X j ↦ psiGen j`. -/
private noncomputable def psi : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval psiGen

private lemma phi_X (j : ℕ+) : phi (X j) = phiGen j := by
  simp [phi]

private lemma psi_X (j : ℕ+) : psi (X j) = psiGen j := by
  simp [psi]

private lemma phi_X_one : phi (X (1 : ℕ+)) = xi 1 := by
  simp [phi, phiGen]

private lemma psi_X_one : psi (X (1 : ℕ+)) = X (1 : ℕ+) := by
  simp [psi, psiGen, psiGenNat]

private lemma psi_xi_one : psi (xi 1) = X (1 : ℕ+) := by
  rw [xi_pos Nat.one_pos]
  exact psi_X_one

private lemma phi_psiGenNat : ∀ n : ℕ, 1 ≤ n → phi (psiGenNat n) = xi n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro _
      cases m with
      | zero =>
          simp [psiGenNat, phi_X_one]
      | succ k =>
          have hih := ih (by omega)
          simp only [psiGenNat, map_add, map_mul, map_pow, phi_X_one, hih]
          rw [phi_X]
          simp only [phiGen, PNat.mk_coe, show k + 2 ≠ 1 by omega, ↓reduceIte]
          rw [show k + 2 - 1 = k + 1 by omega, add_assoc, add_self_zmod2, add_zero]

private lemma psi_phiGen (j : ℕ+) : psi (phiGen j) = X j := by
  cases hj : (j : ℕ) with
  | zero => exact absurd hj (PNat.ne_zero j)
  | succ m =>
      cases m with
      | zero =>
          have hj1 : j = 1 := Subtype.ext hj
          subst hj1
          simpa [phiGen] using psi_xi_one
      | succ k =>
          have hne : (j : ℕ) ≠ 1 := by omega
          have hjmk : j = ⟨k + 2, Nat.succ_pos _⟩ := Subtype.ext hj
          simp only [phiGen, hj]
          rw [if_neg (by omega : k + 1 + 1 ≠ 1)]
          rw [show k + 1 + 1 - 1 = k + 1 by omega]
          rw [xi_pos (Nat.succ_pos (k + 1)), xi_pos (Nat.succ_pos k)]
          rw [map_add, map_mul, map_pow, psi_xi_one]
          rw [psi_X ⟨k + 2, Nat.succ_pos _⟩, psi_X ⟨k + 1, Nat.succ_pos _⟩]
          change psiGenNat (k + 2) + X 1 * (psiGenNat (k + 1)) ^ 2 = X j
          rw [psiGenNat, add_assoc, add_self_zmod2, add_zero, ← hjmk]

private lemma phi_psi (f : MilnorDual) : phi (psi f) = f := by
  have hcomp : phi.comp psi = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, psi_X, psiGen]
    rw [phi_psiGenNat (j : ℕ) (PNat.pos j), xi_pos (PNat.pos j)]
    congr 1
  exact AlgHom.congr_fun hcomp f

private lemma psi_phi (f : MilnorDual) : psi (phi f) = f := by
  have hcomp : psi.comp phi = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, phi_X]
    exact psi_phiGen j
  exact AlgHom.congr_fun hcomp f

/-! ### Grading preservation of `φ` and `ψ` -/

private lemma mem_milnorDegreePiece_iff (d : ℕ) (f : MilnorDual) :
    f ∈ milnorDegreePiece d ↔ f.IsWeightedHomogeneous milnorVarDeg d :=
  MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) milnorVarDeg d f

private lemma isWeightedHomogeneous_X (j : ℕ+) :
    (X j : MilnorDual).IsWeightedHomogeneous milnorVarDeg (milnorVarDeg j) :=
  MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg j

private lemma isWeightedHomogeneous_xi (n : ℕ) (hn : 1 ≤ n) :
    (xi n).IsWeightedHomogeneous milnorVarDeg (2 ^ n - 1) := by
  rw [xi_pos hn]
  exact isWeightedHomogeneous_X ⟨n, hn⟩

private lemma milnorVarDeg_rec (k : ℕ) :
    1 + 2 * (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  omega

private lemma isWeightedHomogeneous_phiGen (j : ℕ+) :
    (phiGen j).IsWeightedHomogeneous milnorVarDeg (milnorVarDeg j) := by
  cases hj : (j : ℕ) with
  | zero => exact absurd hj (PNat.ne_zero j)
  | succ m =>
      cases m with
      | zero =>
          have hj1 : j = 1 := Subtype.ext hj
          subst hj1
          simpa [phiGen, milnorVarDeg] using isWeightedHomogeneous_xi 1 (by omega)
      | succ k =>
          have hne : (j : ℕ) ≠ 1 := by omega
          simp only [phiGen, hne, ↓reduceIte, hj, Nat.add_sub_cancel, milnorVarDeg]
          apply MvPolynomial.IsWeightedHomogeneous.add
          · exact isWeightedHomogeneous_xi (k + 2) (by omega)
          · have h1 := isWeightedHomogeneous_xi 1 (by omega)
            have h2 := (isWeightedHomogeneous_xi (k + 1) (by omega)).pow 2
            have hm := h1.mul h2
            simpa [milnorVarDeg_rec k] using hm

private lemma isWeightedHomogeneous_psiGenNat :
    ∀ n : ℕ, 1 ≤ n → (psiGenNat n).IsWeightedHomogeneous milnorVarDeg (2 ^ n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro _
      cases m with
      | zero =>
          simpa [psiGenNat, milnorVarDeg] using isWeightedHomogeneous_X (1 : ℕ+)
      | succ k =>
          simp only [psiGenNat]
          apply MvPolynomial.IsWeightedHomogeneous.add
          · simpa [milnorVarDeg] using isWeightedHomogeneous_X ⟨k + 2, Nat.succ_pos _⟩
          · have h1 : (X (1 : ℕ+) : MilnorDual).IsWeightedHomogeneous milnorVarDeg 1 := by
              simpa [milnorVarDeg] using isWeightedHomogeneous_X (1 : ℕ+)
            have h2 := (ih (by omega)).pow 2
            have hm := h1.mul h2
            simpa [milnorVarDeg_rec k] using hm

private lemma isWeightedHomogeneous_aeval {g : ℕ+ → MilnorDual}
    (hg : ∀ j : ℕ+, (g j).IsWeightedHomogeneous milnorVarDeg (milnorVarDeg j))
    {d : ℕ} {f : MilnorDual} (hf : f.IsWeightedHomogeneous milnorVarDeg d) :
    (MvPolynomial.aeval g f).IsWeightedHomogeneous milnorVarDeg d := by
  rw [f.as_sum, map_sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro s hs
  have hdeg : Finsupp.weight milnorVarDeg s = d := hf (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  have hC : ((MvPolynomial.C (MvPolynomial.coeff s f) : MilnorDual)).IsWeightedHomogeneous
      milnorVarDeg 0 := MvPolynomial.isWeightedHomogeneous_C milnorVarDeg _
  have hprod : (∏ i ∈ s.support, (MvPolynomial.aeval g) ((X i : MilnorDual) ^ s i)).IsWeightedHomogeneous
      milnorVarDeg (∑ i ∈ s.support, s i * milnorVarDeg i) := by
    induction s.support using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha' : ((MvPolynomial.aeval g) ((X a : MilnorDual) ^ s a)).IsWeightedHomogeneous
            milnorVarDeg (s a * milnorVarDeg a) := by
          rw [map_pow, MvPolynomial.aeval_X]
          simpa [Nat.mul_comm] using (hg a).pow (s a)
        exact ha'.mul ih
  have hsum_eq : ∑ i ∈ s.support, s i * milnorVarDeg i = d := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_mul]
  rw [hsum_eq] at hprod
  simpa [zero_add] using hC.mul hprod

private lemma phi_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    phi f ∈ milnorDegreePiece d := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  exact isWeightedHomogeneous_aeval isWeightedHomogeneous_phiGen hf

private lemma psi_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    psi f ∈ milnorDegreePiece d := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  exact isWeightedHomogeneous_aeval
    (fun j => isWeightedHomogeneous_psiGenNat (j : ℕ) (PNat.pos j)) hf

/-! ### Transported contractions `d₁` and `d₂` -/

private noncomputable def d1 (f : MilnorDual) : MilnorDual :=
  psi (dualContraction 1 (phi f))

private noncomputable def d2 (f : MilnorDual) : MilnorDual :=
  psi (dualContraction 2 (phi f))

private lemma d1_add (a b : MilnorDual) : d1 (a + b) = d1 a + d1 b := by
  simp [d1, map_add]

private lemma d2_add (a b : MilnorDual) : d2 (a + b) = d2 a + d2 b := by
  simp [d2, map_add]

private lemma d1_zero : d1 0 = 0 := by simp [d1]
private lemma d2_zero : d2 0 = 0 := by simp [d2]

private lemma d1_one (hf : NsqFrob) : d1 1 = 0 := by
  have h1 : dualContraction 1 (1 : MilnorDual) = 0 := by
    simpa using hf.one_sq 1
  simp [d1, h1]

private lemma d1_mul (hf : NsqFrob) (a b : MilnorDual) :
    d1 (a * b) = d1 a * b + a * d1 b := by
  simp only [d1, map_mul, hf.one_derivation, map_add, psi_phi]

private lemma d1_X_one (hc : DualCalc) : d1 (X (1 : ℕ+)) = 1 := by
  simp only [d1, phi_X_one]
  rw [hc.xi_apply 1 1 (by omega)]
  simp

private lemma d1_X_of_ge_two (hc : DualCalc) (hf : NsqFrob) (j : ℕ+) (hj : 2 ≤ (j : ℕ)) :
    d1 (X j) = 0 := by
  simp only [d1, phi_X, phiGen, show (j : ℕ) ≠ 1 by omega, ↓reduceIte]
  rw [map_add, hf.one_derivation, hf.one_sq, mul_zero, add_zero]
  rw [hc.xi_apply (j : ℕ) 1 (by omega), hc.xi_apply 1 1 (by omega)]
  simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self, xi_zero, one_pow, one_mul]
  rw [add_self_zmod2, map_zero]

/-! ### Explicit `X 1`-derivative `p1` and `Even1` predicate -/

private def Even1 (f : MilnorDual) : Prop :=
  ∀ s ∈ f.support, s (1 : ℕ+) % 2 = 0

private lemma even1_zero : Even1 0 := by
  intro s hs; simp at hs

private lemma even1_one : Even1 1 := by
  intro s hs
  have hs0 := support_one_eq_zero hs
  subst hs0; simp

private lemma even1_add {a b : MilnorDual} (ha : Even1 a) (hb : Even1 b) : Even1 (a + b) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact ha s h
  · exact hb s h

private lemma even1_mul {a b : MilnorDual} (ha : Even1 a) (hb : Even1 b) : Even1 (a * b) := by
  intro s hs
  rcases Finset.mem_add.mp (MvPolynomial.support_mul a b hs) with ⟨t, ht, u, hu, rfl⟩
  have h1 := ha t ht
  have h2 := hb u hu
  simp only [Finsupp.add_apply]
  omega

private lemma even1_X_one_sq : Even1 ((X (1 : ℕ+)) ^ 2) := by
  intro s hs
  rw [show (X (1 : ℕ+) : MilnorDual) ^ 2 = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 2) 1 by
    simp [MvPolynomial.X_pow_eq_monomial]] at hs
  have hst : s = Finsupp.single (1 : ℕ+) 2 := by
    have := MvPolynomial.support_monomial_subset hs
    simpa using this
  subst hst; simp

private lemma even1_X_of_ge_two (j : ℕ+) (hj : 2 ≤ (j : ℕ)) : Even1 (X j) := by
  intro s hs
  have hst : s = Finsupp.single j 1 := by
    simpa [MvPolynomial.support_X] using hs
  subst hst
  have hne : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj; simp at hj
  simp [Finsupp.single_apply, hne]

private lemma even1_sq (a : MilnorDual) : Even1 (a ^ 2) := by
  induction a using MvPolynomial.induction_on' with
  | h1 s c =>
      intro t ht
      rw [MvPolynomial.monomial_pow] at ht
      have hts := MvPolynomial.support_monomial_subset ht
      simp only [Finset.mem_singleton] at hts
      subst hts
      simp
  | h2 p q ihp ihq =>
      rw [sq_add_zmod2]
      exact even1_add ihp ihq

private lemma even1_pow_four (a : MilnorDual) : Even1 (a ^ 4) := by
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]
  exact even1_sq (a ^ 2)

/-- Explicit `X 1`-partial derivative in characteristic 2. -/
private noncomputable def p1 (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ f.support,
    if s (1 : ℕ+) % 2 = 1 then
      MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 1) (MvPolynomial.coeff s f)
    else 0

private lemma p1_sum_subset {f : MilnorDual} {T : Finset (ℕ+ →₀ ℕ)} (hsub : f.support ⊆ T) :
    p1 f = ∑ s ∈ T,
      if s (1 : ℕ+) % 2 = 1 then
        MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 1) (MvPolynomial.coeff s f)
      else 0 := by
  unfold p1
  apply Finset.sum_subset hsub
  intro s _ hs
  have hc : MvPolynomial.coeff s f = 0 := MvPolynomial.not_mem_support_iff.mp hs
  simp [hc]

private lemma p1_add (a b : MilnorDual) : p1 (a + b) = p1 a + p1 b := by
  let T := a.support ∪ b.support
  have h1 : (a + b).support ⊆ T := MvPolynomial.support_add
  rw [p1_sum_subset h1, p1_sum_subset Finset.subset_union_left,
    p1_sum_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [MvPolynomial.coeff_add, map_add]
  · simp

private lemma p1_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    p1 (MvPolynomial.monomial s c) =
      if s (1 : ℕ+) % 2 = 1 then
        MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 1) c
      else 0 := by
  rw [p1_sum_subset (MvPolynomial.support_monomial_subset (s := s) (a := c))]
  simp

private lemma p1_zero : p1 0 = 0 := by simp [p1]

private lemma p1_one : p1 1 = 0 := by
  rw [one_eq_monomial_zero, p1_monomial]
  simp

private lemma p1_X_one : p1 (X (1 : ℕ+)) = 1 := by
  rw [MvPolynomial.X, p1_monomial]
  simp [MvPolynomial.monomial_zero']

private lemma p1_X_of_ge_two (j : ℕ+) (hj : 2 ≤ (j : ℕ)) : p1 (X j) = 0 := by
  rw [MvPolynomial.X, p1_monomial]
  have hne : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj; simp at hj
  simp [Finsupp.single_apply, hne]

private lemma p1_mul_monomial (s t : ℕ+ →₀ ℕ) (c d : ZMod 2) :
    p1 (MvPolynomial.monomial s c * MvPolynomial.monomial t d) =
      p1 (MvPolynomial.monomial s c) * MvPolynomial.monomial t d +
      MvPolynomial.monomial s c * p1 (MvPolynomial.monomial t d) := by
  rw [MvPolynomial.monomial_mul, p1_monomial, p1_monomial, p1_monomial]
  have hst : (s + t) (1 : ℕ+) = s (1 : ℕ+) + t (1 : ℕ+) := Finsupp.add_apply s t 1
  by_cases hs : s (1 : ℕ+) % 2 = 1 <;> by_cases ht : t (1 : ℕ+) % 2 = 1
  · have hsum : ¬ ((s + t) (1 : ℕ+) % 2 = 1) := by omega
    simp only [hs, ht, hsum, ↓reduceIte, MvPolynomial.monomial_mul]
    have heq1 : (s - Finsupp.single (1 : ℕ+) 1) + t = s + (t - Finsupp.single (1 : ℕ+) 1) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq1, add_self_zmod2]
  · have hsum : (s + t) (1 : ℕ+) % 2 = 1 := by omega
    simp only [hs, ht, hsum, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul]
    have heq : s + t - Finsupp.single (1 : ℕ+) 1 = (s - Finsupp.single (1 : ℕ+) 1) + t := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq]
  · have hsum : (s + t) (1 : ℕ+) % 2 = 1 := by omega
    simp only [hs, ht, hsum, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul]
    have heq : s + t - Finsupp.single (1 : ℕ+) 1 = s + (t - Finsupp.single (1 : ℕ+) 1) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq]
  · have hsum : ¬ ((s + t) (1 : ℕ+) % 2 = 1) := by omega
    simp only [hs, ht, hsum, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma p1_mul (a b : MilnorDual) : p1 (a * b) = p1 a * b + a * p1 b := by
  induction a using MvPolynomial.induction_on' with
  | h1 s c =>
      induction b using MvPolynomial.induction_on' with
      | h1 t d => exact p1_mul_monomial s t c d
      | h2 p q ihp ihq =>
          rw [mul_add, p1_add, ihp, ihq, p1_add, mul_add, mul_add]
          ring
  | h2 p q ihp ihq =>
      rw [add_mul, p1_add, ihp, ihq, p1_add, add_mul, add_mul]
      ring

private lemma d1_eq_p1 (hc : DualCalc) (hf : NsqFrob) (f : MilnorDual) : d1 f = p1 f := by
  induction f using MvPolynomial.induction_on with
  | h_C c =>
      fin_cases c
      · simp [d1_zero, p1_zero]
      · simp [d1_one hf, MvPolynomial.C_1, p1_one]
  | h_add p q ihp ihq =>
      rw [d1_add, p1_add, ihp, ihq]
  | h_X p j ih =>
      rw [d1_mul hf, p1_mul, ih]
      by_cases hj : (j : ℕ) = 1
      · have hj1 : j = 1 := Subtype.ext hj
        subst hj1
        rw [d1_X_one hc, p1_X_one]
      · have hj2 : 2 ≤ (j : ℕ) := by
          have := PNat.pos j; omega
        rw [d1_X_of_ge_two hc hf j hj2, p1_X_of_ge_two j hj2]

private lemma even1_p1 (f : MilnorDual) : Even1 (p1 f) := by
  intro s hs
  unfold p1 at hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨t, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with hodd
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · exact absurd rfl hne
  · simp at hne

private lemma even1_iff_p1_eq_zero (f : MilnorDual) : Even1 f ↔ p1 f = 0 := by
  constructor
  · intro hev
    unfold p1
    apply Finset.sum_eq_zero
    intro s hs
    have h0 := hev s hs
    simp [show ¬ (s (1 : ℕ+) % 2 = 1) by omega]
  · intro h0 s hs
    by_contra hne
    have hodd : s (1 : ℕ+) % 2 = 1 := by omega
    have hcoeff : MvPolynomial.coeff (s - Finsupp.single (1 : ℕ+) 1) (p1 f) = 0 := by
      rw [h0, MvPolynomial.coeff_zero]
    unfold p1 at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsingle :
        ∑ t ∈ f.support, MvPolynomial.coeff (s - Finsupp.single (1 : ℕ+) 1)
          (if t (1 : ℕ+) % 2 = 1 then
            MvPolynomial.monomial (t - Finsupp.single (1 : ℕ+) 1) (MvPolynomial.coeff t f)
          else 0) = MvPolynomial.coeff s f := by
      rw [Finset.sum_eq_single s]
      · simp [hodd]
      · intro t _ hts
        split_ifs with htodd
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            apply hts
            ext i
            have hi := Finsupp.ext_iff.mp heq i
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
            split_ifs at hi with hi1
            · subst hi1; omega
            · omega
          · rfl
        · simp
      · intro hnot; exact absurd hs hnot
    rw [hsingle] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hs hcoeff

private lemma even1_of_add_X_one_p1 (f : MilnorDual) : Even1 (f + X (1 : ℕ+) * p1 f) := by
  rw [even1_iff_p1_eq_zero, p1_add, p1_mul, p1_X_one, one_mul]
  have hp1 : p1 (p1 f) = 0 := (even1_iff_p1_eq_zero (p1 f)).mp (even1_p1 f)
  rw [hp1, mul_zero, add_zero, add_self_zmod2]

private lemma even1_split_eq_zero {a b : MilnorDual} (ha : Even1 a) (hb : Even1 b)
    (h : a + X (1 : ℕ+) * b = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    have hp := congrArg p1 h
    rw [p1_add, p1_zero, (even1_iff_p1_eq_zero a).mp ha, zero_add,
      p1_mul, p1_X_one, one_mul, (even1_iff_p1_eq_zero b).mp hb, mul_zero, add_zero] at hp
    exact hp
  rw [hb0, mul_zero, add_zero] at h
  exact ⟨h, hb0⟩

/-! ### Explicit derivations `dx` and `D` on `Even1` -/

/-- Fourth-power coefficient `gVal j = (ψ (ξ_{j-2}))⁴` for `j ≥ 2` (with `gVal 2 = 1`). -/
private noncomputable def gVal (j : ℕ+) : MilnorDual :=
  if (j : ℕ) ≤ 2 then 1 else (psi (xi ((j : ℕ) - 2))) ^ 4

private lemma gVal_two : gVal (2 : ℕ+) = 1 := by
  simp [gVal]

private lemma pow_four_mod4 (h : MilnorDual) :
    ∀ s ∈ (h ^ 4).support, ∀ i : ℕ+, s i % 4 = 0 := by
  induction h using MvPolynomial.induction_on' with
  | h1 t c =>
      intro s hs i
      rw [MvPolynomial.monomial_pow] at hs
      have hst := MvPolynomial.support_monomial_subset hs
      simp only [Finset.mem_singleton] at hst
      subst hst
      simp
  | h2 p q ihp ihq =>
      intro s hs i
      rw [pow_four_add_zmod2] at hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hp | hq
      · exact ihp s hp i
      · exact ihq s hq i

private lemma gVal_mod4 (j : ℕ+) : ∀ s ∈ (gVal j).support, ∀ i : ℕ+, s i % 4 = 0 := by
  unfold gVal
  split_ifs
  · intro s hs i
    have hs0 := support_one_eq_zero hs
    subst hs0; simp
  · exact pow_four_mod4 _

private lemma gVal_even1 (j : ℕ+) : Even1 (gVal j) := by
  intro s hs
  have h4 := gVal_mod4 j s hs 1
  omega

/-- Explicit `∂/∂((X 1)²)` operator on `MilnorDual`. -/
private noncomputable def dx (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ f.support,
    if (s (1 : ℕ+) / 2) % 2 = 1 then
      MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 2) (MvPolynomial.coeff s f)
    else 0

private lemma dx_sum_subset {f : MilnorDual} {T : Finset (ℕ+ →₀ ℕ)} (hsub : f.support ⊆ T) :
    dx f = ∑ s ∈ T,
      if (s (1 : ℕ+) / 2) % 2 = 1 then
        MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 2) (MvPolynomial.coeff s f)
      else 0 := by
  unfold dx
  apply Finset.sum_subset hsub
  intro s _ hs
  have hc : MvPolynomial.coeff s f = 0 := MvPolynomial.not_mem_support_iff.mp hs
  simp [hc]

private lemma dx_add (a b : MilnorDual) : dx (a + b) = dx a + dx b := by
  let T := a.support ∪ b.support
  rw [dx_sum_subset (MvPolynomial.support_add : (a + b).support ⊆ T),
    dx_sum_subset Finset.subset_union_left,
    dx_sum_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [MvPolynomial.coeff_add, map_add]
  · simp

private lemma dx_zero : dx 0 = 0 := by simp [dx]

private lemma dx_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    dx (MvPolynomial.monomial s c) =
      if (s (1 : ℕ+) / 2) % 2 = 1 then
        MvPolynomial.monomial (s - Finsupp.single (1 : ℕ+) 2) c
      else 0 := by
  rw [dx_sum_subset (MvPolynomial.support_monomial_subset (s := s) (a := c))]
  simp

private lemma dx_one : dx 1 = 0 := by
  rw [one_eq_monomial_zero, dx_monomial]
  simp

private lemma dx_X_one_sq : dx ((X (1 : ℕ+)) ^ 2) = 1 := by
  rw [show (X (1 : ℕ+) : MilnorDual) ^ 2 = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 2) 1 by
    simp [MvPolynomial.X_pow_eq_monomial], dx_monomial]
  simp [MvPolynomial.monomial_zero']

private lemma dx_X_of_ge_two (j : ℕ+) (hj : 2 ≤ (j : ℕ)) : dx (X j) = 0 := by
  rw [MvPolynomial.X, dx_monomial]
  have hne : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj; simp at hj
  simp [Finsupp.single_apply, hne]

private lemma dx_even1 {f : MilnorDual} (hf : Even1 f) : Even1 (dx f) := by
  intro s hs
  unfold dx at hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with hodd
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      have hte := hf t ht
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · exact absurd rfl hne
  · simp at hne

private lemma dx_dx (f : MilnorDual) : dx (dx f) = 0 := by
  rw [f.as_sum]
  induction f.support using Finset.induction_on with
  | empty => simp [dx_zero]
  | @insert s t hs ih =>
      rw [Finset.sum_insert hs, dx_add, dx_add, ih, add_zero, dx_monomial]
      split_ifs with h1
      · rw [dx_monomial]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have h2 : ¬ ((s (1 : ℕ+) - 2) / 2 % 2 = 1) := by omega
        simp [h2]
      · exact dx_zero

private lemma dx_mul_monomial_of_even1 {s t : ℕ+ →₀ ℕ} (hs : s (1 : ℕ+) % 2 = 0)
    (ht : t (1 : ℕ+) % 2 = 0) (c d : ZMod 2) :
    dx (MvPolynomial.monomial s c * MvPolynomial.monomial t d) =
      dx (MvPolynomial.monomial s c) * MvPolynomial.monomial t d +
      MvPolynomial.monomial s c * dx (MvPolynomial.monomial t d) := by
  rw [MvPolynomial.monomial_mul, dx_monomial, dx_monomial, dx_monomial]
  have hst : (s + t) (1 : ℕ+) = s (1 : ℕ+) + t (1 : ℕ+) := Finsupp.add_apply s t 1
  by_cases ha : (s (1 : ℕ+) / 2) % 2 = 1 <;> by_cases hb : (t (1 : ℕ+) / 2) % 2 = 1
  · have hsum : ¬ (((s + t) (1 : ℕ+) / 2) % 2 = 1) := by omega
    simp only [ha, hb, hsum, ↓reduceIte, MvPolynomial.monomial_mul]
    have heq : (s - Finsupp.single (1 : ℕ+) 2) + t = s + (t - Finsupp.single (1 : ℕ+) 2) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq, add_self_zmod2]
  · have hsum : ((s + t) (1 : ℕ+) / 2) % 2 = 1 := by omega
    simp only [ha, hb, hsum, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul]
    have heq : s + t - Finsupp.single (1 : ℕ+) 2 = (s - Finsupp.single (1 : ℕ+) 2) + t := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq]
  · have hsum : ((s + t) (1 : ℕ+) / 2) % 2 = 1 := by omega
    simp only [ha, hb, hsum, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul]
    have heq : s + t - Finsupp.single (1 : ℕ+) 2 = s + (t - Finsupp.single (1 : ℕ+) 2) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [heq]
  · have hsum : ¬ (((s + t) (1 : ℕ+) / 2) % 2 = 1) := by omega
    simp only [ha, hb, hsum, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma dx_mul_of_even1 {a b : MilnorDual} (ha : Even1 a) (hb : Even1 b) :
    dx (a * b) = dx a * b + a * dx b := by
  have hsum_dx : ∀ (T : Finset (ℕ+ →₀ ℕ)) (f : (ℕ+ →₀ ℕ) → MilnorDual),
      dx (∑ x ∈ T, f x) = ∑ x ∈ T, dx (f x) := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp [dx_zero]
    | @insert x T hx ih => rw [Finset.sum_insert hx, dx_add, ih, Finset.sum_insert hx]
  rw [a.as_sum, b.as_sum, Finset.sum_mul]
  have hL : ∀ s ∈ a.support,
      dx (MvPolynomial.monomial s (MvPolynomial.coeff s a) *
          ∑ t ∈ b.support, MvPolynomial.monomial t (MvPolynomial.coeff t b)) =
      dx (MvPolynomial.monomial s (MvPolynomial.coeff s a)) *
          (∑ t ∈ b.support, MvPolynomial.monomial t (MvPolynomial.coeff t b)) +
      MvPolynomial.monomial s (MvPolynomial.coeff s a) *
          dx (∑ t ∈ b.support, MvPolynomial.monomial t (MvPolynomial.coeff t b)) := by
    intro s hs
    rw [Finset.mul_sum, hsum_dx, hsum_dx, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    exact dx_mul_monomial_of_even1 (ha s hs) (hb t ht) _ _
  rw [hsum_dx, Finset.sum_congr rfl hL, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← hsum_dx]

/-- Explicit derivation `D = ∑_{j ≥ 2} gVal j * ∂/∂(X j)` on `MilnorDual`. -/
private noncomputable def D (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ f.support, ∑ j ∈ s.support,
    if 2 ≤ (j : ℕ) then
      gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
        ((s j : ZMod 2) * MvPolynomial.coeff s f)
    else 0

private lemma D_sum_subset {f : MilnorDual} {T : Finset (ℕ+ →₀ ℕ)} (hsub : f.support ⊆ T) :
    D f = ∑ s ∈ T, ∑ j ∈ s.support,
      if 2 ≤ (j : ℕ) then
        gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
          ((s j : ZMod 2) * MvPolynomial.coeff s f)
      else 0 := by
  unfold D
  apply Finset.sum_subset hsub
  intro s _ hs
  have hc : MvPolynomial.coeff s f = 0 := MvPolynomial.not_mem_support_iff.mp hs
  simp [hc]

private lemma D_add (a b : MilnorDual) : D (a + b) = D a + D b := by
  let T := a.support ∪ b.support
  rw [D_sum_subset (MvPolynomial.support_add : (a + b).support ⊆ T),
    D_sum_subset Finset.subset_union_left,
    D_sum_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rw [MvPolynomial.coeff_add, mul_add, map_add, mul_add]
  · simp

private lemma D_zero : D 0 = 0 := by simp [D]

private lemma D_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    D (MvPolynomial.monomial s c) =
      ∑ j ∈ s.support,
        if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (s - Finsupp.single j 1) ((s j : ZMod 2) * c)
        else 0 := by
  rw [D_sum_subset (MvPolynomial.support_monomial_subset (s := s) (a := c))]
  simp

private lemma D_one : D 1 = 0 := by
  rw [one_eq_monomial_zero, D_monomial]
  simp

private lemma D_X_one : D (X (1 : ℕ+)) = 0 := by
  rw [MvPolynomial.X, D_monomial]
  simp [Finsupp.support_single_ne_zero (1 : ℕ+) (by omega : (1 : ℕ) ≠ 0)]

private lemma D_X_of_ge_two (j : ℕ+) (hj : 2 ≤ (j : ℕ)) : D (X j) = gVal j := by
  rw [MvPolynomial.X, D_monomial]
  simp [Finsupp.support_single_ne_zero j (by omega : (1 : ℕ) ≠ 0), hj,
    MvPolynomial.monomial_zero']

private lemma D_mul_monomial (s t : ℕ+ →₀ ℕ) (c d : ZMod 2) :
    D (MvPolynomial.monomial s c * MvPolynomial.monomial t d) =
      D (MvPolynomial.monomial s c) * MvPolynomial.monomial t d +
      MvPolynomial.monomial s c * D (MvPolynomial.monomial t d) := by
  rw [MvPolynomial.monomial_mul, D_monomial, D_monomial, D_monomial,
    Finset.sum_mul, Finset.mul_sum]
  let U := s.support ∪ t.support
  have h1 : (s + t).support ⊆ U := Finsupp.support_add
  have hLHS :
      ∑ j ∈ (s + t).support,
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (s + t - Finsupp.single j 1)
            (((s + t) j : ZMod 2) * (c * d))
        else 0) =
      ∑ j ∈ U,
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (s + t - Finsupp.single j 1)
            (((s + t) j : ZMod 2) * (c * d))
        else 0) := by
    apply Finset.sum_subset h1
    intro j _ hj
    have h0 : (s + t) j = 0 := Finsupp.not_mem_support_iff.mp hj
    simp [h0]
  have hR1 :
      ∑ j ∈ s.support,
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (s - Finsupp.single j 1) ((s j : ZMod 2) * c)
        else 0) * MvPolynomial.monomial t d =
      ∑ j ∈ U,
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (s - Finsupp.single j 1) ((s j : ZMod 2) * c)
        else 0) * MvPolynomial.monomial t d := by
    apply Finset.sum_subset Finset.subset_union_left
    intro j _ hj
    have h0 : s j = 0 := Finsupp.not_mem_support_iff.mp hj
    simp [h0]
  have hR2 :
      ∑ j ∈ t.support,
        MvPolynomial.monomial s c *
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (t - Finsupp.single j 1) ((t j : ZMod 2) * d)
        else 0) =
      ∑ j ∈ U,
        MvPolynomial.monomial s c *
        (if 2 ≤ (j : ℕ) then
          gVal j * MvPolynomial.monomial (t - Finsupp.single j 1) ((t j : ZMod 2) * d)
        else 0) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro j _ hj
    have h0 : t j = 0 := Finsupp.not_mem_support_iff.mp hj
    simp [h0]
  rw [hLHS, hR1, hR2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · simp only [Finsupp.add_apply, Nat.cast_add, add_mul, map_add, mul_add]
    congr 1
    · by_cases hsj : s j = 0
      · simp [hsj]
      · rw [mul_assoc, MvPolynomial.monomial_mul]
        have heq : (s - Finsupp.single j 1) + t = s + t - Finsupp.single j 1 := by
          ext i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hi
          · subst hi; omega
          · omega
        rw [heq, mul_assoc]
    · by_cases htj : t j = 0
      · simp [htj]
      · rw [mul_left_comm (MvPolynomial.monomial s c) (gVal j), MvPolynomial.monomial_mul]
        have heq : s + (t - Finsupp.single j 1) = s + t - Finsupp.single j 1 := by
          ext i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hi
          · subst hi; omega
          · omega
        rw [heq]
        congr 2
        ring
  · simp

private lemma D_mul (a b : MilnorDual) : D (a * b) = D a * b + a * D b := by
  induction a using MvPolynomial.induction_on' with
  | h1 s c =>
      induction b using MvPolynomial.induction_on' with
      | h1 t d => exact D_mul_monomial s t c d
      | h2 p q ihp ihq =>
          rw [mul_add, D_add, ihp, ihq, D_add, mul_add, mul_add]
          ring
  | h2 p q ihp ihq =>
      rw [add_mul, D_add, ihp, ihq, D_add, add_mul, add_mul]
      ring

private lemma D_sq (a : MilnorDual) : D (a ^ 2) = 0 := by
  rw [pow_two, D_mul, mul_comm a (D a), add_self_zmod2]

private lemma D_pow_four (a : MilnorDual) : D (a ^ 4) = 0 := by
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]
  exact D_sq (a ^ 2)

private lemma D_gVal (j : ℕ+) : D (gVal j) = 0 := by
  unfold gVal
  split_ifs
  · exact D_one
  · exact D_pow_four _

private lemma D_D (f : MilnorDual) : D (D f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | h_C c =>
      fin_cases c
      · simp [D_zero]
      · simp [MvPolynomial.C_1, D_one, D_zero]
  | h_add p q ihp ihq =>
      rw [D_add, D_add, ihp, ihq, add_zero]
  | h_X p j ih =>
      rw [D_mul, D_add, D_mul, D_mul, ih, zero_mul, zero_add]
      have hDj : D (D (X j)) = 0 := by
        by_cases hj : (j : ℕ) = 1
        · have hj1 : j = 1 := Subtype.ext hj
          subst hj1; simp [D_X_one, D_zero]
        · have hj2 : 2 ≤ (j : ℕ) := by have := PNat.pos j; omega
          rw [D_X_of_ge_two j hj2, D_gVal]
      rw [hDj, mul_zero, add_zero, add_self_zmod2]

private lemma D_even1 {f : MilnorDual} (hf : Even1 f) : Even1 (D f) := by
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)), (∀ s ∈ T, s (1 : ℕ+) % 2 = 0) →
      Even1 (D (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [D_zero, even1_zero]
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, D_add]
        apply even1_add _ (ih (fun u hu => hT u (Finset.mem_insert_of_mem hu)))
        rw [D_monomial]
        have hse := hT s (Finset.mem_insert_self s U)
        have hinner : ∀ (V : Finset ℕ+),
            Even1 (∑ j ∈ V,
              if 2 ≤ (j : ℕ) then
                gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
                  ((s j : ZMod 2) * MvPolynomial.coeff s f)
              else 0) := by
          intro V
          induction V using Finset.induction_on with
          | empty => simp [even1_zero]
          | @insert j W hjW ihW =>
              rw [Finset.sum_insert hjW]
              apply even1_add _ ihW
              split_ifs with hj2
              · apply even1_mul (gVal_even1 j)
                intro u hu
                have hus := MvPolynomial.support_monomial_subset hu
                simp only [Finset.mem_singleton] at hus
                subst hus
                have hne : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj2; simp at hj2
                simp [Finsupp.tsub_apply, Finsupp.single_apply, hne, hse]
              · exact even1_zero
        exact hinner s.support
  exact hsum f.support hf

private lemma dx_gVal (j : ℕ+) : dx (gVal j) = 0 := by
  unfold dx
  apply Finset.sum_eq_zero
  intro s hs
  have h4 := gVal_mod4 j s hs 1
  simp [show ¬ ((s (1 : ℕ+) / 2) % 2 = 1) by omega]

/-! ### Induction principle on `Even1` and identification `d₂ = dx + X 1 * D` -/

private lemma even1_monomial_eq_prod (s : ℕ+ →₀ ℕ) (hs : s (1 : ℕ+) % 2 = 0) :
    MvPolynomial.monomial s (1 : ZMod 2) =
      ((X (1 : ℕ+)) ^ 2) ^ (s (1 : ℕ+) / 2) *
      ∏ j ∈ s.support.erase (1 : ℕ+), (X j : MilnorDual) ^ (s j) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  by_cases h1 : (1 : ℕ+) ∈ s.support
  · rw [← Finset.mul_prod_erase s.support _ h1, ← pow_mul]
    congr 2
    omega
  · have hs1 : s (1 : ℕ+) = 0 := Finsupp.not_mem_support_iff.mp h1
    rw [Finset.erase_eq_of_not_mem h1, hs1]
    simp

private lemma even1_sum_monomials (f : MilnorDual) (T : Finset (ℕ+ →₀ ℕ))
    (hT : ∀ s ∈ T, s (1 : ℕ+) % 2 = 0) :
    Even1 (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
  induction T using Finset.induction_on with
  | empty => simpa using even1_zero
  | @insert s U hs ih =>
      rw [Finset.sum_insert hs]
      apply even1_add
      · intro t ht
        have hts := MvPolynomial.support_monomial_subset ht
        simp only [Finset.mem_singleton] at hts
        rw [hts]
        exact hT s (Finset.mem_insert_self s U)
      · exact ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))

private lemma even1_induction {P : MilnorDual → Prop}
    (h0 : P 0) (h1 : P 1)
    (hadd : ∀ a b, Even1 a → Even1 b → P a → P b → P (a + b))
    (hmul : ∀ a b, Even1 a → Even1 b → P a → P b → P (a * b))
    (hX1 : P ((X (1 : ℕ+)) ^ 2))
    (hXj : ∀ j : ℕ+, 2 ≤ (j : ℕ) → P (X j)) :
    ∀ f : MilnorDual, Even1 f → P f := by
  have hpow : ∀ a : MilnorDual, Even1 a → P a → ∀ n : ℕ, P (a ^ n) := by
    intro a ha hPa n
    induction n with
    | zero => simpa using h1
    | succ k ih =>
        rw [pow_succ]
        have ha_pow : Even1 (a ^ k) := by
          clear ih
          induction k with
          | zero => simpa using even1_one
          | succ m ihm => rw [pow_succ]; exact even1_mul ihm ha
        exact hmul _ _ ha_pow ha ih hPa
  intro f hf
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)), (∀ s ∈ T, s (1 : ℕ+) % 2 = 0) →
      P (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs]
        have hmon : P (MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
          generalize MvPolynomial.coeff s f = c
          fin_cases c
          · simpa using h0
          · change P (MvPolynomial.monomial s (1 : ZMod 2))
            rw [even1_monomial_eq_prod s (hT s (Finset.mem_insert_self s U))]
            have hleft : P (((X (1 : ℕ+)) ^ 2) ^ (s (1 : ℕ+) / 2)) :=
              hpow _ even1_X_one_sq hX1 _
            have hleftE : Even1 (((X (1 : ℕ+)) ^ 2) ^ (s (1 : ℕ+) / 2)) := by
              generalize s (1 : ℕ+) / 2 = n
              induction n with
              | zero => simpa using even1_one
              | succ m ihm => rw [pow_succ]; exact even1_mul ihm even1_X_one_sq
            have hright : ∀ (V : Finset ℕ+), (∀ j ∈ V, 2 ≤ (j : ℕ)) →
                Even1 (∏ j ∈ V, (X j : MilnorDual) ^ s j) ∧
                P (∏ j ∈ V, (X j : MilnorDual) ^ s j) := by
              intro V hV
              induction V using Finset.induction_on with
              | empty => exact ⟨by simpa using even1_one, by simpa using h1⟩
              | @insert j W hj ihW =>
                  rw [Finset.prod_insert hj]
                  have hj2 := hV j (Finset.mem_insert_self j W)
                  have hW := ihW (fun k hk => hV k (Finset.mem_insert_of_mem hk))
                  have hXjE : Even1 ((X j : MilnorDual) ^ s j) := by
                    generalize s j = n
                    induction n with
                    | zero => simpa using even1_one
                    | succ m ihm => rw [pow_succ]; exact even1_mul ihm (even1_X_of_ge_two j hj2)
                  exact ⟨even1_mul hXjE hW.1,
                    hmul _ _ hXjE hW.1 (hpow _ (even1_X_of_ge_two j hj2) (hXj j hj2) _) hW.2⟩
            have hV2 : ∀ j ∈ s.support.erase (1 : ℕ+), 2 ≤ (j : ℕ) := by
              intro j hj
              have hne : j ≠ 1 := (Finset.mem_erase.mp hj).1
              have hpos := PNat.pos j
              have hval : (j : ℕ) ≠ 1 := fun h => hne (Subtype.ext h)
              omega
            have hr := hright _ hV2
            exact hmul _ _ hleftE hr.1 hleft hr.2
        have hmonE : Even1 (MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
          intro t ht
          have hts := MvPolynomial.support_monomial_subset ht
          simp only [Finset.mem_singleton] at hts
          rw [hts]
          exact hT s (Finset.mem_insert_self s U)
        have hUE := even1_sum_monomials f U (fun x hx => hT x (Finset.mem_insert_of_mem hx))
        exact hadd _ _ hmonE hUE hmon
          (ih (fun y hy => hT y (Finset.mem_insert_of_mem hy)))
  exact hsum f.support hf

private lemma dx_D_comm {f : MilnorDual} (hf : Even1 f) : dx (D f) = D (dx f) := by
  refine even1_induction (P := fun g => dx (D g) = D (dx g)) ?_ ?_ ?_ ?_ ?_ ?_ f hf
  · simp [dx_zero, D_zero]
  · simp [dx_one, D_one, dx_zero, D_zero]
  · intro a b _ _ iha ihb
    rw [D_add, dx_add, dx_add, D_add, iha, ihb]
  · intro a b ha hb iha ihb
    rw [D_mul, dx_add, dx_mul_of_even1 (D_even1 ha) hb, dx_mul_of_even1 ha (D_even1 hb),
      dx_mul_of_even1 ha hb, D_add, D_mul, D_mul, iha, ihb]
    ring
  · dsimp only
    rw [dx_X_one_sq, D_one, D_sq, dx_zero]
  · intro j hj
    rw [dx_X_of_ge_two j hj, D_zero, D_X_of_ge_two j hj, dx_gVal]

private lemma d2_one (hf : NsqFrob) : d2 1 = 0 := by
  have h1 : dualContraction 2 (1 : MilnorDual) = 0 := by
    have := hf.even_sq 1 1
    have h1' : dualContraction 1 (1 : MilnorDual) = 0 := by simpa using hf.one_sq 1
    simpa [h1'] using this
  simp [d2, h1]

private lemma d2_mul_of_even1 (hc : DualCalc) (hf : NsqFrob) {a b : MilnorDual}
    (ha : Even1 a) (hb : Even1 b) : d2 (a * b) = d2 a * b + a * d2 b := by
  have hda : dualContraction 1 (phi a) = 0 := by
    have h0 : d1 a = 0 := by rw [d1_eq_p1 hc hf]; exact (even1_iff_p1_eq_zero a).mp ha
    have := congrArg phi h0
    simpa [d1, phi_psi] using this
  have hdb : dualContraction 1 (phi b) = 0 := by
    have h0 : d1 b = 0 := by rw [d1_eq_p1 hc hf]; exact (even1_iff_p1_eq_zero b).mp hb
    have := congrArg phi h0
    simpa [d1, phi_psi] using this
  simp only [d2, map_mul]
  rw [hc.mul_apply 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by omega, Nat.sub_self,
    hf.zero_apply, hda, hdb, zero_mul, add_zero, map_add, map_mul, psi_phi]
  ring

private lemma d2_X_one_sq (hc : DualCalc) (hf : NsqFrob) : d2 ((X (1 : ℕ+)) ^ 2) = 1 := by
  simp only [d2, map_pow, phi_X_one]
  have hsq : dualContraction 2 ((xi 1) ^ 2) = (dualContraction 1 (xi 1)) ^ 2 := hf.even_sq 1 (xi 1)
  rw [hsq, hc.xi_apply 1 1 (by omega)]
  simp

private lemma d2_X_of_ge_two (hc : DualCalc) (hf : NsqFrob) (j : ℕ+) (hj : 2 ≤ (j : ℕ)) :
    d2 (X j) = X (1 : ℕ+) * gVal j := by
  simp only [d2, phi_X, phiGen, show (j : ℕ) ≠ 1 by omega, ↓reduceIte]
  rw [map_add, hc.xi_apply (j : ℕ) 2 (by omega)]
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add]
  rw [hc.mul_apply 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by omega, Nat.sub_self,
    hf.zero_apply, hf.one_sq, mul_zero, add_zero]
  rw [hc.xi_apply 1 2 (by omega)]
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
  have hsq : dualContraction 2 ((xi ((j : ℕ) - 1)) ^ 2) =
      (dualContraction 1 (xi ((j : ℕ) - 1))) ^ 2 := hf.even_sq 1 (xi ((j : ℕ) - 1))
  rw [hsq, hc.xi_apply ((j : ℕ) - 1) 1 (by omega)]
  simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  rw [map_mul, map_pow, map_pow, psi_xi_one]
  congr 1
  unfold gVal
  by_cases hj2 : (j : ℕ) ≤ 2
  · have hjeq : (j : ℕ) = 2 := by omega
    simp [hj2, hjeq]
  · simp only [hj2, ↓reduceIte, show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega]
    ring

private lemma d2_eq_dx_add_X_one_D (hc : DualCalc) (hf : NsqFrob) {f : MilnorDual}
    (he : Even1 f) : d2 f = dx f + X (1 : ℕ+) * D f := by
  refine even1_induction (P := fun g => d2 g = dx g + X (1 : ℕ+) * D g) ?_ ?_ ?_ ?_ ?_ ?_ f he
  · simp [d2_zero, dx_zero, D_zero]
  · simp [d2_one hf, dx_one, D_one]
  · intro a b _ _ iha ihb
    rw [d2_add, dx_add, D_add, iha, ihb]
    ring
  · intro a b ha hb iha ihb
    rw [d2_mul_of_even1 hc hf ha hb, dx_mul_of_even1 ha hb, D_mul, iha, ihb]
    ring
  · dsimp only
    rw [d2_X_one_sq hc hf, dx_X_one_sq, D_sq, mul_zero, add_zero]
  · intro j hj
    rw [d2_X_of_ge_two hc hf j hj, dx_X_of_ge_two j hj, zero_add, D_X_of_ge_two j hj]

private lemma d2_X_one_mul_of_even1 (hc : DualCalc) (hf : NsqFrob) {f : MilnorDual}
    (he : Even1 f) : d2 (X (1 : ℕ+) * f) = X (1 : ℕ+) * d2 f := by
  have hdf : dualContraction 1 (phi f) = 0 := by
    have h0 : d1 f = 0 := by rw [d1_eq_p1 hc hf]; exact (even1_iff_p1_eq_zero f).mp he
    have := congrArg phi h0
    simpa [d1, phi_psi] using this
  simp only [d2, map_mul, phi_X_one]
  rw [hc.mul_apply 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by omega, Nat.sub_self,
    hf.zero_apply, hdf, mul_zero, add_zero]
  rw [hc.xi_apply 1 2 (by omega)]
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
  rw [map_mul, psi_xi_one]

/-! ### Contracting homotopies `H_x` (for `dx`) and `H_D` (for `D`) -/

private noncomputable def even4Part (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ f.support,
    if s (1 : ℕ+) % 4 = 0 then MvPolynomial.monomial s (MvPolynomial.coeff s f) else 0

private noncomputable def Hx (f : MilnorDual) : MilnorDual :=
  (X (1 : ℕ+)) ^ 2 * even4Part f

private lemma even4Part_add (a b : MilnorDual) :
    even4Part (a + b) = even4Part a + even4Part b := by
  let T := a.support ∪ b.support
  have hsub : ∀ (g : MilnorDual), g.support ⊆ T →
      even4Part g = ∑ s ∈ T,
        if s (1 : ℕ+) % 4 = 0 then MvPolynomial.monomial s (MvPolynomial.coeff s g) else 0 := by
    intro g hg
    unfold even4Part
    apply Finset.sum_subset hg
    intro s _ hs
    simp [MvPolynomial.not_mem_support_iff.mp hs]
  rw [hsub (a + b) MvPolynomial.support_add, hsub a Finset.subset_union_left,
    hsub b Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [MvPolynomial.coeff_add, map_add]
  · simp

private lemma Hx_add (a b : MilnorDual) : Hx (a + b) = Hx a + Hx b := by
  simp [Hx, even4Part_add, mul_add]

private lemma Hx_zero : Hx 0 = 0 := by simp [Hx, even4Part]

private lemma even4Part_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    even4Part (MvPolynomial.monomial s c) =
      if s (1 : ℕ+) % 4 = 0 then MvPolynomial.monomial s c else 0 := by
  unfold even4Part
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := s) (a := c))]
  · simp
  · intro t _ ht
    simp [MvPolynomial.not_mem_support_iff.mp ht]

private lemma Hx_even1 (f : MilnorDual) : Even1 (Hx f) := by
  apply even1_mul even1_X_one_sq
  intro s hs
  unfold even4Part at hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨t, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with h4
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; omega
    · exact absurd rfl hne
  · simp at hne

private lemma dx_Hx_homotopy {f : MilnorDual} (hf : Even1 f) :
    dx (Hx f) + Hx (dx f) = f := by
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)), (∀ s ∈ T, s (1 : ℕ+) % 2 = 0) →
      dx (Hx (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
      Hx (dx (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
      ∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [Hx_zero, dx_zero]
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, Hx_add, dx_add, dx_add, Hx_add]
        have hstep :
            dx (Hx (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
            Hx (dx (MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
            MvPolynomial.monomial s (MvPolynomial.coeff s f) := by
          have hse := hT s (Finset.mem_insert_self s U)
          simp only [Hx, even4Part_monomial, dx_monomial]
          by_cases h4 : s (1 : ℕ+) % 4 = 0
          · have hodd : ¬ ((s (1 : ℕ+) / 2) % 2 = 1) := by omega
            simp only [h4, hodd, ↓reduceIte, even4Part_monomial, mul_zero, add_zero]
            rw [show (X (1 : ℕ+) : MilnorDual) ^ 2 = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 2) 1 by
              simp [MvPolynomial.X_pow_eq_monomial], MvPolynomial.monomial_mul, one_mul, dx_monomial]
            have h4' : (((Finsupp.single (1 : ℕ+) 2 + s : ℕ+ →₀ ℕ) (1 : ℕ+)) / 2) % 2 = 1 := by
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            simp only [h4', ↓reduceIte]
            have heq : Finsupp.single (1 : ℕ+) 2 + s - Finsupp.single (1 : ℕ+) 2 = s := by
              ext i
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              split_ifs with hi
              · subst hi; omega
              · omega
            rw [heq]
            simp [even4Part]
          · have hodd : (s (1 : ℕ+) / 2) % 2 = 1 := by omega
            have h4' : (s - Finsupp.single (1 : ℕ+) 2 : ℕ+ →₀ ℕ) (1 : ℕ+) % 4 = 0 := by
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            simp only [h4, hodd, ↓reduceIte, mul_zero, dx_zero, zero_add,
              even4Part_monomial, h4']
            rw [show (X (1 : ℕ+) : MilnorDual) ^ 2 = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 2) 1 by
              simp [MvPolynomial.X_pow_eq_monomial], MvPolynomial.monomial_mul, one_mul]
            have heq : Finsupp.single (1 : ℕ+) 2 + (s - Finsupp.single (1 : ℕ+) 2) = s := by
              ext i
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hi
              · subst hi; omega
              · omega
            rw [heq]
        calc dx (Hx (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
              dx (Hx (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))) +
              (Hx (dx (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
               Hx (dx (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))))
            = (dx (Hx (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
               Hx (dx (MvPolynomial.monomial s (MvPolynomial.coeff s f)))) +
              (dx (Hx (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))) +
               Hx (dx (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f)))) := by ring
          _ = MvPolynomial.monomial s (MvPolynomial.coeff s f) +
              ∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f) := by
              rw [hstep, ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
  exact hsum f.support hf

private lemma even4Part_eq_self {f : MilnorDual} (hf : ∀ s ∈ f.support, s (1 : ℕ+) % 4 = 0) :
    even4Part f = f := by
  conv_rhs => rw [f.as_sum]
  unfold even4Part
  apply Finset.sum_congr rfl
  intro s hs
  simp [hf s hs]

private lemma even4Part_eq_zero {f : MilnorDual} (hf : ∀ s ∈ f.support, s (1 : ℕ+) % 4 ≠ 0) :
    even4Part f = 0 := by
  unfold even4Part
  apply Finset.sum_eq_zero
  intro s hs
  simp [hf s hs]

private lemma D_Hx_comm (f : MilnorDual) : D (Hx f) = Hx (D f) := by
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)),
      D (Hx (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
      Hx (D (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Hx_zero, D_zero]
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, Hx_add, D_add, D_add, Hx_add, ih]
        congr 1
        simp only [Hx, even4Part_monomial]
        by_cases h4 : s (1 : ℕ+) % 4 = 0
        · simp only [h4, ↓reduceIte]
          rw [D_mul, D_sq, zero_mul, zero_add]
          congr 1
          symm
          apply even4Part_eq_self
          intro t ht
          rw [D_monomial] at ht
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
          obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
          split_ifs at hne with hj2
          · have hmem : t ∈ (gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
                ((s j : ZMod 2) * MvPolynomial.coeff s f)).support :=
              MvPolynomial.mem_support_iff.mpr hne
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨u, hu, v, hv, rfl⟩
            have hu4 := gVal_mod4 j u hu 1
            have hvs := MvPolynomial.support_monomial_subset hv
            simp only [Finset.mem_singleton] at hvs
            subst hvs
            have hj1 : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj2; simp at hj2
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              if_neg hj1, Nat.sub_zero]
            omega
          · simp at hne
        · simp only [h4, ↓reduceIte, mul_zero, D_zero]
          symm
          have h0 : even4Part (D (MvPolynomial.monomial s (MvPolynomial.coeff s f))) = 0 := by
            apply even4Part_eq_zero
            intro t ht
            rw [D_monomial] at ht
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
            obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
            split_ifs at hne with hj2
            · have hmem : t ∈ (gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
                  ((s j : ZMod 2) * MvPolynomial.coeff s f)).support :=
                MvPolynomial.mem_support_iff.mpr hne
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨u, hu, v, hv, rfl⟩
              have hu4 := gVal_mod4 j u hu 1
              have hvs := MvPolynomial.support_monomial_subset hv
              simp only [Finset.mem_singleton] at hvs
              subst hvs
              have hj1 : j ≠ (1 : ℕ+) := fun h => by rw [h] at hj2; simp at hj2
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                if_neg hj1, Nat.sub_zero]
              omega
            · simp at hne
          rw [h0, mul_zero]
  exact hsum f.support

private noncomputable def even2Part (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ f.support,
    if s (2 : ℕ+) % 2 = 0 then MvPolynomial.monomial s (MvPolynomial.coeff s f) else 0

private noncomputable def HD (f : MilnorDual) : MilnorDual :=
  X (2 : ℕ+) * even2Part f

private lemma even2Part_add (a b : MilnorDual) :
    even2Part (a + b) = even2Part a + even2Part b := by
  let T := a.support ∪ b.support
  have hsub : ∀ (g : MilnorDual), g.support ⊆ T →
      even2Part g = ∑ s ∈ T,
        if s (2 : ℕ+) % 2 = 0 then MvPolynomial.monomial s (MvPolynomial.coeff s g) else 0 := by
    intro g hg
    unfold even2Part
    apply Finset.sum_subset hg
    intro s _ hs
    simp [MvPolynomial.not_mem_support_iff.mp hs]
  rw [hsub (a + b) MvPolynomial.support_add, hsub a Finset.subset_union_left,
    hsub b Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [MvPolynomial.coeff_add, map_add]
  · simp

private lemma HD_add (a b : MilnorDual) : HD (a + b) = HD a + HD b := by
  simp [HD, even2Part_add, mul_add]

private lemma HD_zero : HD 0 = 0 := by simp [HD, even2Part]

private lemma even2Part_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    even2Part (MvPolynomial.monomial s c) =
      if s (2 : ℕ+) % 2 = 0 then MvPolynomial.monomial s c else 0 := by
  unfold even2Part
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := s) (a := c))]
  · simp
  · intro t _ ht
    simp [MvPolynomial.not_mem_support_iff.mp ht]

private lemma even2Part_eq_self {f : MilnorDual} (hf : ∀ s ∈ f.support, s (2 : ℕ+) % 2 = 0) :
    even2Part f = f := by
  conv_rhs => rw [f.as_sum]
  unfold even2Part
  apply Finset.sum_congr rfl
  intro s hs
  simp [hf s hs]

private lemma even2Part_eq_zero {f : MilnorDual} (hf : ∀ s ∈ f.support, s (2 : ℕ+) % 2 ≠ 0) :
    even2Part f = 0 := by
  unfold even2Part
  apply Finset.sum_eq_zero
  intro s hs
  simp [hf s hs]

private lemma HD_even1 {f : MilnorDual} (hf : Even1 f) : Even1 (HD f) := by
  apply even1_mul (even1_X_of_ge_two (2 : ℕ+) (by decide))
  intro s hs
  unfold even2Part at hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with h2
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; exact hf t ht
    · exact absurd rfl hne
  · simp at hne

private lemma dx_HD_comm {f : MilnorDual} (hf : Even1 f) : dx (HD f) = HD (dx f) := by
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)), (∀ s ∈ T, s (1 : ℕ+) % 2 = 0) →
      dx (HD (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
      HD (dx (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [HD_zero, dx_zero]
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, HD_add, dx_add, dx_add, HD_add,
          ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
        congr 1
        simp only [HD, even2Part_monomial, dx_monomial]
        have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
        have hsub2 : (s - Finsupp.single (1 : ℕ+) 2 : ℕ+ →₀ ℕ) (2 : ℕ+) = s (2 : ℕ+) := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, h12]
        by_cases h2 : s (2 : ℕ+) % 2 = 0
        · simp only [h2, ↓reduceIte]
          have hmonE : Even1 (MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
            intro t ht
            have hts := MvPolynomial.support_monomial_subset ht
            simp only [Finset.mem_singleton] at hts
            rw [hts]
            exact hT s (Finset.mem_insert_self s U)
          rw [dx_mul_of_even1 (even1_X_of_ge_two (2 : ℕ+) (by decide)) hmonE,
            dx_X_of_ge_two (2 : ℕ+) (by decide), zero_mul, zero_add, dx_monomial]
          by_cases h1 : (s (1 : ℕ+) / 2) % 2 = 1
          · simp [h1, even2Part_monomial, hsub2, h2]
          · simp [h1, even2Part]
        · simp only [h2, ↓reduceIte, mul_zero, dx_zero]
          by_cases h1 : (s (1 : ℕ+) / 2) % 2 = 1
          · simp [h1, even2Part_monomial, hsub2, h2]
          · simp [h1, even2Part]
  exact hsum f.support hf

private lemma D_monomial_even2 {s : ℕ+ →₀ ℕ} (hs2 : s (2 : ℕ+) % 2 = 0) (c : ZMod 2) :
    ∀ t ∈ (D (MvPolynomial.monomial s c)).support, t (2 : ℕ+) % 2 = 0 := by
  intro t ht
  rw [D_monomial] at ht
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
  obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  split_ifs at hne with hj2
  · by_cases hj_eq : j = (2 : ℕ+)
    · subst hj_eq
      have h0 : (s (2 : ℕ+) : ZMod 2) = 0 := by
        rw [← Nat.div_add_mod (s (2 : ℕ+)) 2, hs2, add_zero, Nat.cast_mul,
          show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      simp [h0] at hne
    · have hmem : t ∈ (gVal j * MvPolynomial.monomial (s - Finsupp.single j 1)
          ((s j : ZMod 2) * c)).support := MvPolynomial.mem_support_iff.mpr hne
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨u, hu, v, hv, rfl⟩
      have hu4 := gVal_mod4 j u hu 2
      have hvs := MvPolynomial.support_monomial_subset hv
      simp only [Finset.mem_singleton] at hvs
      subst hvs
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        if_neg hj_eq, Nat.sub_zero]
      omega
  · simp at hne

private lemma D_HD_homotopy (f : MilnorDual) : D (HD f) + HD (D f) = f := by
  rw [f.as_sum]
  have hsum : ∀ (T : Finset (ℕ+ →₀ ℕ)),
      D (HD (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
      HD (D (∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
      ∑ s ∈ T, MvPolynomial.monomial s (MvPolynomial.coeff s f) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [HD_zero, D_zero]
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, HD_add, D_add, D_add, HD_add]
        have hstep :
            D (HD (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
            HD (D (MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
            MvPolynomial.monomial s (MvPolynomial.coeff s f) := by
          simp only [HD, even2Part_monomial]
          by_cases h2 : s (2 : ℕ+) % 2 = 0
          · simp only [h2, ↓reduceIte]
            rw [D_mul, D_X_of_ge_two (2 : ℕ+) (by decide), gVal_two, one_mul]
            rw [even2Part_eq_self (D_monomial_even2 h2 _)]
            rw [add_assoc, add_self_zmod2, add_zero]
          · simp only [h2, ↓reduceIte, mul_zero, D_zero, zero_add]
            have hs_ge : 1 ≤ s (2 : ℕ+) := by omega
            have hfac : MvPolynomial.monomial s (MvPolynomial.coeff s f) =
                X (2 : ℕ+) * MvPolynomial.monomial (s - Finsupp.single (2 : ℕ+) 1)
                  (MvPolynomial.coeff s f) := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
              have heq : s = Finsupp.single (2 : ℕ+) 1 + (s - Finsupp.single (2 : ℕ+) 1) := by
                ext i
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs with hi
                · subst hi; omega
                · omega
              rw [← heq]
            rw [hfac, D_mul, D_X_of_ge_two (2 : ℕ+) (by decide), gVal_two, one_mul,
              even2Part_add]
            have hs'2 : (s - Finsupp.single (2 : ℕ+) 1 : ℕ+ →₀ ℕ) (2 : ℕ+) % 2 = 0 := by
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [even2Part_monomial, if_pos hs'2]
            have hodd : even2Part (X (2 : ℕ+) *
                D (MvPolynomial.monomial (s - Finsupp.single (2 : ℕ+) 1)
                  (MvPolynomial.coeff s f))) = 0 := by
              apply even2Part_eq_zero
              intro t ht
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨u, hu, v, hv, rfl⟩
              have hu2 : u = Finsupp.single (2 : ℕ+) 1 := by
                simpa [MvPolynomial.support_X] using hu
              subst hu2
              have hv2 := D_monomial_even2 hs'2 _ v hv
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            rw [hodd, add_zero]
        calc D (HD (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
              D (HD (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))) +
              (HD (D (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
               HD (D (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))))
            = (D (HD (MvPolynomial.monomial s (MvPolynomial.coeff s f))) +
               HD (D (MvPolynomial.monomial s (MvPolynomial.coeff s f)))) +
              (D (HD (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f))) +
               HD (D (∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f)))) := by ring
          _ = MvPolynomial.monomial s (MvPolynomial.coeff s f) +
              ∑ x ∈ U, MvPolynomial.monomial x (MvPolynomial.coeff x f) := by
              rw [hstep, ih]
  exact hsum f.support

/-! ### Degree shift lemmas for `p1`, `dx`, `Hx`, `HD` -/

private lemma weight_sub_single_one {s : ℕ+ →₀ ℕ} (h1 : 1 ≤ s (1 : ℕ+)) :
    Finsupp.weight milnorVarDeg (s - Finsupp.single (1 : ℕ+) 1) + 1 =
      Finsupp.weight milnorVarDeg s := by
  have hadd : (s - Finsupp.single (1 : ℕ+) 1) + Finsupp.single (1 : ℕ+) 1 = s := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hi
    · subst hi; omega
    · omega
  have hw := congrArg (Finsupp.weight milnorVarDeg) hadd
  rw [map_add] at hw
  have hs1 : Finsupp.weight milnorVarDeg (Finsupp.single (1 : ℕ+) 1) = 1 := by
    simp [Finsupp.weight_apply, milnorVarDeg]
  omega

private lemma weight_sub_single_two {s : ℕ+ →₀ ℕ} (h2 : 2 ≤ s (1 : ℕ+)) :
    Finsupp.weight milnorVarDeg (s - Finsupp.single (1 : ℕ+) 2) + 2 =
      Finsupp.weight milnorVarDeg s := by
  have hadd : (s - Finsupp.single (1 : ℕ+) 2) + Finsupp.single (1 : ℕ+) 2 = s := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hi
    · subst hi; omega
    · omega
  have hw := congrArg (Finsupp.weight milnorVarDeg) hadd
  rw [map_add] at hw
  have hs2 : Finsupp.weight milnorVarDeg (Finsupp.single (1 : ℕ+) 2) = 2 := by
    simp [Finsupp.weight_apply, milnorVarDeg]
  omega

private lemma p1_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    p1 f ∈ milnorDegreePiece (d - 1) := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  intro s hs
  unfold p1 at hs
  rw [MvPolynomial.coeff_sum] at hs
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with hodd
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      have htd : Finsupp.weight milnorVarDeg t = d := hf (MvPolynomial.mem_support_iff.mp ht)
      have hw := weight_sub_single_one (s := t) (by omega)
      omega
    · exact absurd rfl hne
  · simp at hne

private lemma p1_eq_zero_of_deg_zero {f : MilnorDual} (hf : f ∈ milnorDegreePiece 0) :
    p1 f = 0 := by
  rw [mem_milnorDegreePiece_iff] at hf
  unfold p1
  apply Finset.sum_eq_zero
  intro s hs
  have hsd : Finsupp.weight milnorVarDeg s = 0 := hf (MvPolynomial.mem_support_iff.mp hs)
  split_ifs with hodd
  · exfalso
    have hw := weight_sub_single_one (s := s) (by omega)
    omega
  · rfl

private lemma dx_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    dx f ∈ milnorDegreePiece (d - 2) := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  intro s hs
  unfold dx at hs
  rw [MvPolynomial.coeff_sum] at hs
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  split_ifs at hne with hodd
  · rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      have htd : Finsupp.weight milnorVarDeg t = d := hf (MvPolynomial.mem_support_iff.mp ht)
      have hw := weight_sub_single_two (s := t) (by omega)
      omega
    · exact absurd rfl hne
  · simp at hne

private lemma dx_eq_zero_of_deg_lt_two {d : ℕ} (hd : d < 2) {f : MilnorDual}
    (hf : f ∈ milnorDegreePiece d) : dx f = 0 := by
  rw [mem_milnorDegreePiece_iff] at hf
  unfold dx
  apply Finset.sum_eq_zero
  intro s hs
  have hsd : Finsupp.weight milnorVarDeg s = d := hf (MvPolynomial.mem_support_iff.mp hs)
  split_ifs with hodd
  · exfalso
    have hw := weight_sub_single_two (s := s) (by omega)
    omega
  · rfl

private lemma Hx_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    Hx f ∈ milnorDegreePiece (d + 2) := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  have h1 : ((X (1 : ℕ+) : MilnorDual) ^ 2).IsWeightedHomogeneous milnorVarDeg 2 := by
    simpa [milnorVarDeg] using (isWeightedHomogeneous_X (1 : ℕ+)).pow 2
  have h2 : (even4Part f).IsWeightedHomogeneous milnorVarDeg d := by
    intro s hs
    unfold even4Part at hs
    rw [MvPolynomial.coeff_sum] at hs
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    split_ifs at hne with h4
    · rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq; exact hf (MvPolynomial.mem_support_iff.mp ht)
      · exact absurd rfl hne
    · simp at hne
  simpa [Hx, Nat.add_comm] using h1.mul h2

private lemma HD_mem_degreePiece {d : ℕ} {f : MilnorDual} (hf : f ∈ milnorDegreePiece d) :
    HD f ∈ milnorDegreePiece (d + 3) := by
  rw [mem_milnorDegreePiece_iff] at hf ⊢
  have h1 : (X (2 : ℕ+) : MilnorDual).IsWeightedHomogeneous milnorVarDeg 3 := by
    simpa [milnorVarDeg] using isWeightedHomogeneous_X (2 : ℕ+)
  have h2 : (even2Part f).IsWeightedHomogeneous milnorVarDeg d := by
    intro s hs
    unfold even2Part at hs
    rw [MvPolynomial.coeff_sum] at hs
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    split_ifs at hne with h2'
    · rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq; exact hf (MvPolynomial.mem_support_iff.mp ht)
      · exact absurd rfl hne
    · simp at hne
  simpa [HD, Nat.add_comm] using h1.mul h2

/-! ### Main Theorem -/

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_BASE`**: Jet lifting for `J = 1`.
Every `∂²`-cycle `q ∈ A*_d` lifts to a `∂¹`-cycle `P ∈ A*_{d+2}` with `∂² P = q`
(Adams 1960, §4.2 pp. 87–89, Lemma 2.2.1 dual form). -/
theorem base (hc : DualCalc) (_h : MonoCalc) (_hk : NsqKosz) (hf : NsqFrob) :
    ∀ (d : ℕ) (q : MilnorDual),
      q ∈ milnorDegreePiece d →
      dualContraction 2 q = 0 →
      ∃ P : MilnorDual,
        P ∈ milnorDegreePiece (d + 2) ∧
        (∀ k : ℕ, 1 ≤ k → k < 2 → dualContraction k P = 0) ∧
        dualContraction 2 P = q := by
  intro d q hq_deg hq_cyc
  let q' : MilnorDual := psi q
  have hq'_deg : q' ∈ milnorDegreePiece d := psi_mem_degreePiece hq_deg
  have hq'_d2 : d2 q' = 0 := by
    simp [d2, q', phi_psi, hq_cyc]
  let q1 : MilnorDual := p1 q'
  let q0 : MilnorDual := q' + X (1 : ℕ+) * q1
  have hq1_e : Even1 q1 := even1_p1 q'
  have hq0_e : Even1 q0 := even1_of_add_X_one_p1 q'
  have hq'_split : q' = q0 + X (1 : ℕ+) * q1 := by
    simp only [q0]
    rw [add_assoc, add_self_zmod2, add_zero]
  -- Extract the two coupled equations from `d2 q' = 0`
  have hd2_split :
      (dx q0 + (X (1 : ℕ+)) ^ 2 * D q1) + X (1 : ℕ+) * (D q0 + dx q1) = 0 := by
    have h0 := hq'_d2
    rw [hq'_split, d2_add, d2_X_one_mul_of_even1 hc hf hq1_e,
      d2_eq_dx_add_X_one_D hc hf hq0_e, d2_eq_dx_add_X_one_D hc hf hq1_e] at h0
    calc (dx q0 + (X (1 : ℕ+)) ^ 2 * D q1) + X (1 : ℕ+) * (D q0 + dx q1)
        = (dx q0 + X (1 : ℕ+) * D q0) + X (1 : ℕ+) * (dx q1 + X (1 : ℕ+) * D q1) := by ring
      _ = 0 := h0
  have ⟨heq1, heq2⟩ := even1_split_eq_zero
    (even1_add (dx_even1 hq0_e) (even1_mul even1_X_one_sq (D_even1 hq1_e)))
    (even1_add (D_even1 hq0_e) (dx_even1 hq1_e))
    hd2_split
  -- Deduce `D q1 = 0` and `dx q0 = 0`
  have hdxDq1 : dx (D q1) = 0 := by
    have hD2 := congrArg D heq2
    rw [D_add, D_zero, D_D, zero_add, ← dx_D_comm hq1_e] at hD2
    exact hD2
  have hDq1 : D q1 = 0 := by
    have hdx1 := congrArg dx heq1
    rw [dx_add, dx_zero, dx_dx, zero_add,
      dx_mul_of_even1 even1_X_one_sq (D_even1 hq1_e),
      dx_X_one_sq, one_mul, hdxDq1, mul_zero, add_zero] at hdx1
    exact hdx1
  have hdxq0 : dx q0 = 0 := by
    simpa [hDq1, mul_zero, add_zero] using heq1
  have hDq0_eq : D q0 = dx q1 := (add_eq_zero_iff_eq _ _).mp heq2
  -- Closed-form lift `P' = Hx q0 + HD (q1 + Hx (dx q1))`
  let q1' : MilnorDual := q1 + Hx (dx q1)
  let P' : MilnorDual := Hx q0 + HD q1'
  have hq1'_e : Even1 q1' := even1_add hq1_e (Hx_even1 (dx q1))
  have hP'_e : Even1 P' := even1_add (Hx_even1 q0) (HD_even1 hq1'_e)
  have hdx_q1' : dx q1' = 0 := by
    simp only [q1', dx_add]
    have hhom := dx_Hx_homotopy (dx_even1 hq1_e)
    rw [dx_dx, Hx_zero, add_zero] at hhom
    rw [hhom, add_self_zmod2]
  have hD_q1' : D q1' = 0 := by
    simp only [q1', D_add, hDq1, zero_add, D_Hx_comm, ← dx_D_comm hq1_e, hDq1, dx_zero, Hx_zero]
  have hdx_P' : dx P' = q0 := by
    simp only [P', dx_add, dx_HD_comm hq1'_e, hdx_q1', HD_zero, add_zero]
    have hhom := dx_Hx_homotopy hq0_e
    rw [hdxq0, Hx_zero, add_zero] at hhom
    exact hhom
  have hD_P' : D P' = q1 := by
    simp only [P', D_add, D_Hx_comm, hDq0_eq]
    have hhom := D_HD_homotopy q1'
    rw [hD_q1', HD_zero, add_zero] at hhom
    rw [hhom]
    simp only [q1']
    rw [add_left_comm, add_self_zmod2, add_zero]
  have hd2_P' : d2 P' = q' := by
    rw [d2_eq_dx_add_X_one_D hc hf hP'_e, hdx_P', hD_P', ← hq'_split]
  -- Homogeneity of `P'` in degree `d + 2`
  have hq0_deg : q0 ∈ milnorDegreePiece d := by
    by_cases hd0 : d = 0
    · subst hd0
      have hq10 : q1 = 0 := p1_eq_zero_of_deg_zero hq'_deg
      simpa [q0, hq10] using hq'_deg
    · have hq1_deg : q1 ∈ milnorDegreePiece (d - 1) := p1_mem_degreePiece hq'_deg
      have hX1q1 : X (1 : ℕ+) * q1 ∈ milnorDegreePiece d := by
        rw [mem_milnorDegreePiece_iff] at hq1_deg ⊢
        have hX1 : (X (1 : ℕ+) : MilnorDual).IsWeightedHomogeneous milnorVarDeg 1 := by
          simpa [milnorVarDeg] using isWeightedHomogeneous_X (1 : ℕ+)
        have hm := hX1.mul hq1_deg
        rwa [show 1 + (d - 1) = d by omega] at hm
      exact Submodule.add_mem _ hq'_deg hX1q1
  have hHxq0_deg : Hx q0 ∈ milnorDegreePiece (d + 2) := Hx_mem_degreePiece hq0_deg
  have hHDq1'_deg : HD q1' ∈ milnorDegreePiece (d + 2) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hq10 : q1 = 0 := p1_eq_zero_of_deg_zero hq'_deg
      have hq1'0 : q1' = 0 := by simp [q1', hq10, dx_zero, Hx_zero]
      rw [hq1'0, HD_zero]
      exact Submodule.zero_mem _
    · have hq1_deg : q1 ∈ milnorDegreePiece (d - 1) := p1_mem_degreePiece hq'_deg
      have hq1'_deg : q1' ∈ milnorDegreePiece (d - 1) := by
        apply Submodule.add_mem _ hq1_deg
        by_cases hd3 : d < 3
        · have hdx0 : dx q1 = 0 := dx_eq_zero_of_deg_lt_two (by omega) hq1_deg
          rw [hdx0, Hx_zero]
          exact Submodule.zero_mem _
        · have hdx_deg : dx q1 ∈ milnorDegreePiece (d - 1 - 2) := dx_mem_degreePiece hq1_deg
          have hHx_deg : Hx (dx q1) ∈ milnorDegreePiece (d - 1 - 2 + 2) :=
            Hx_mem_degreePiece hdx_deg
          rwa [show d - 1 - 2 + 2 = d - 1 by omega] at hHx_deg
      have hHD_deg := HD_mem_degreePiece hq1'_deg
      rwa [show d - 1 + 3 = d + 2 by omega] at hHD_deg
  have hP'_deg : P' ∈ milnorDegreePiece (d + 2) :=
    Submodule.add_mem _ hHxq0_deg hHDq1'_deg
  -- Transport back via `φ`
  refine ⟨phi P', phi_mem_degreePiece hP'_deg, ?_, ?_⟩
  · intro k hk1 hk2
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hd1_0 : d1 P' = 0 := by
      rw [d1_eq_p1 hc hf]
      exact (even1_iff_p1_eq_zero P').mp hP'_e
    have := congrArg phi hd1_0
    simpa [d1, phi_psi] using this
  · have := congrArg phi hd2_P'
    simpa [d2, q', phi_psi] using this

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase

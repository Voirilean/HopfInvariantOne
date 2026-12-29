import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodMilnorFacts

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h₁ h₂ : m = n) (x : SingCohomology X m) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

private lemma poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, poly_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_zmod2 {i j : ℕ} (hj0 : 0 < j) (hji : j < 2 ^ i) :
    ((Nat.choose (2 ^ i) j : ℕ) : ZMod 2) = 0 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) (X_add_one_pow_two_pow i)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one] at hcoeff
  have h1 : j ≠ 2 ^ i := Nat.ne_of_lt hji
  have h2 : j ≠ 0 := Nat.ne_of_gt hj0
  simp [h1, h2, h2.symm] at hcoeff
  exact hcoeff

private lemma choose_two_bits_zmod2 (k j : ℕ) (hk : 1 ≤ k)
    (hj0 : 0 < j) (hjl : j < 2 ^ (k - 1)) :
    ((Nat.choose (2 ^ k + 2 ^ (k - 1)) j : ℕ) : ZMod 2) = 0 := by
  have hmul : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k + 2 ^ (k - 1)) =
      (Polynomial.X ^ (2 ^ k) + 1) * (Polynomial.X ^ (2 ^ (k - 1)) + 1) := by
    rw [pow_add, X_add_one_pow_two_pow, X_add_one_pow_two_pow]
  have hexp : (Polynomial.X ^ (2 ^ k) + 1 : Polynomial (ZMod 2)) * (Polynomial.X ^ (2 ^ (k - 1)) + 1) =
      Polynomial.X ^ (2 ^ k + 2 ^ (k - 1)) + Polynomial.X ^ (2 ^ k) +
        Polynomial.X ^ (2 ^ (k - 1)) + 1 := by
    rw [pow_add]
    ring
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) (hmul.trans hexp)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  have hjne0 : j ≠ 0 := Nat.ne_of_gt hj0
  have hjlt1 : j ≠ 2 ^ (k - 1) := Nat.ne_of_lt hjl
  have hjlt2 : j ≠ 2 ^ k := by
    have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hjlt3 : j ≠ 2 ^ k + 2 ^ (k - 1) := by
    refine Nat.ne_of_lt ?_
    exact lt_of_lt_of_le hjl (Nat.le_add_left _ _)
  simp [hjne0, hjlt1, hjlt2, hjlt3] at hcoeff
  exact hcoeff

private lemma choose_two_bits_one_zmod2 (k : ℕ) (hk : 1 ≤ k) :
    ((Nat.choose (2 ^ k + 2 ^ (k - 1)) (2 ^ (k - 1)) : ℕ) : ZMod 2) = 1 := by
  have hmul : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k + 2 ^ (k - 1)) =
      (Polynomial.X ^ (2 ^ k) + 1) * (Polynomial.X ^ (2 ^ (k - 1)) + 1) := by
    rw [pow_add, X_add_one_pow_two_pow, X_add_one_pow_two_pow]
  have hexp : (Polynomial.X ^ (2 ^ k) + 1 : Polynomial (ZMod 2)) * (Polynomial.X ^ (2 ^ (k - 1)) + 1) =
      Polynomial.X ^ (2 ^ k + 2 ^ (k - 1)) + Polynomial.X ^ (2 ^ k) +
        Polynomial.X ^ (2 ^ (k - 1)) + 1 := by
    rw [pow_add]
    ring
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (2 ^ (k - 1))) (hmul.trans hexp)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  have hjne0 : 2 ^ (k - 1) ≠ 0 := by positivity
  have hjlt2 : 2 ^ (k - 1) ≠ 2 ^ k := by
    have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hjlt3 : 2 ^ (k - 1) ≠ 2 ^ k + 2 ^ (k - 1) := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  simp [hjne0, hjlt2, hjlt3] at hcoeff
  exact hcoeff

private lemma xi_one_pow_eq (n : ℕ) :
    (xi 1 : MilnorDual) ^ n = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) n) 1 := by
  rw [xi_pos Nat.one_pos]
  simp [MvPolynomial.X_pow_eq_monomial]

private lemma milnorComul_xi_one_pow (k : ℕ) :
    milnorComul ((xi 1 : MilnorDual) ^ (2 ^ k)) =
      ((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 +
        1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k)) := by
  induction k with
  | zero =>
    simpa using milnorComul_xi_one
  | succ k ih =>
    have hpow : (xi 1 : MilnorDual) ^ (2 ^ (k + 1)) =
        ((xi 1 : MilnorDual) ^ (2 ^ k)) ^ 2 := by
      rw [show 2 ^ (k + 1) = 2 ^ k * 2 from by rw [pow_succ], pow_mul]
    rw [hpow, map_pow, ih]
    let u : TensorProduct (ZMod 2) MilnorDual MilnorDual :=
      ((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1
    let v : TensorProduct (ZMod 2) MilnorDual MilnorDual :=
      1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k))
    have hchar : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      rw [pow_two, pow_two, pow_two]
      calc (u + v) * (u + v) = u * u + (u * v + v * u) + v * v := by ring
        _ = u * u + (u * v + u * v) + v * v := by rw [mul_comm v u]
        _ = u * u + 0 + v * v := by
          have h2 : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) = 0 := by
            have hmap := map_ofNat (algebraMap (ZMod 2)
              (TensorProduct (ZMod 2) MilnorDual MilnorDual)) 2
            rw [show (2 : ZMod 2) = 0 by decide] at hmap
            simpa using hmap.symm
          have hp : (u * v + u * v : TensorProduct (ZMod 2) MilnorDual MilnorDual) = 0 := by
            rw [← two_mul (u * v), h2, zero_mul]
          rw [hp]
        _ = u * u + v * v := by rw [add_zero]
    have hu : u ^ 2 = (((xi 1 : MilnorDual) ^ (2 ^ k)) *
        ((xi 1 : MilnorDual) ^ (2 ^ k))) ⊗ₜ[ZMod 2] 1 := by
      dsimp only [u]
      rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    have hv : v ^ 2 = 1 ⊗ₜ[ZMod 2] (((xi 1 : MilnorDual) ^ (2 ^ k)) *
        ((xi 1 : MilnorDual) ^ (2 ^ k))) := by
      dsimp only [v]
      rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    calc (((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 +
          1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k))) ^ 2
        = (u + v) ^ 2 := rfl
      _ = u ^ 2 + v ^ 2 := hchar
      _ = (((xi 1 : MilnorDual) ^ (2 ^ k)) * ((xi 1 : MilnorDual) ^ (2 ^ k))) ⊗ₜ[ZMod 2] 1 +
          1 ⊗ₜ[ZMod 2] (((xi 1 : MilnorDual) ^ (2 ^ k)) * ((xi 1 : MilnorDual) ^ (2 ^ k))) := by
            rw [hu, hv]
      _ = (((xi 1 : MilnorDual) ^ (2 ^ k)) ^ 2) ⊗ₜ[ZMod 2] 1 +
          1 ⊗ₜ[ZMod 2] (((xi 1 : MilnorDual) ^ (2 ^ k)) ^ 2) := by
            simp [pow_two]

private lemma evalTensorPairing_tmul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) (p q : MilnorDual) :
    evalTensorPairing P a b (p ⊗ₜ[ZMod 2] q) = P p a * P q b := rfl

private lemma one_mem_milnorDegreePiece_zero : (1 : MilnorDual) ∈ milnorDegreePiece 0 := by
  rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.ProjectiveSpaces

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ)
    (u : SingCohomology X m) :
    α.act d 0 m u = 0 := by
  have h := hα.act_add d 0 0 m u
  rw [add_zero] at h
  exact (add_left_eq_self.mp h.symm)

private lemma act_smul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (r : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    α.act d (r • a) m u = r • α.act d a m u := by
  fin_cases r
  · simp [act_zero_left hα]
  · simp

private lemma act_eq_of_val_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d : ℕ} {x y : SteenrodAlgebra} {hx : x ∈ steenrodDegreePiece d}
    {hy : y ∈ steenrodDegreePiece d} (h : x = y)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    α.act d ⟨x, hx⟩ m u = α.act d ⟨y, hy⟩ m u := by
  have hab : (⟨x, hx⟩ : ↥(steenrodDegreePiece d)) = ⟨y, hy⟩ := Subtype.ext h
  rw [hab]

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

private lemma steenrodDegreePiece_mul_mem {a b : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b) :
    x * y ∈ steenrodDegreePiece (a + b) := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ steenrodDegreePiece (a + b))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨I, rfl, rfl⟩
    refine Submodule.span_induction (p := fun y _ => sqMonomial I * y ∈ steenrodDegreePiece (I.sum + b))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨J, rfl, rfl⟩
      have hmul : sqMonomial I * sqMonomial J = sqMonomial (I ++ J) := by
        simp [sqMonomial, List.map_append, List.prod_append]
      rw [hmul, ← List.sum_append]
      exact sqMonomial_mem_degreePiece (I ++ J)
    · dsimp only; rw [mul_zero]; exact Submodule.zero_mem _
    · intro y1 y2 _ _ ih1 ih2; dsimp only; rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
    · intro r y1 _ ih1; dsimp only; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih1
  · dsimp only; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x1 x2 _ _ ih1 ih2; dsimp only; rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  · intro r x1 _ ih1; dsimp only; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih1

private lemma act_mul_eq_zero_of_second_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {a b d : ℕ} (hab : a + b = d)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (hxy : x * y ∈ steenrodDegreePiece d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hy0 : α.act b ⟨y, hy⟩ m u = 0) :
    α.act d ⟨x * y, hxy⟩ m u = 0 := by
  subst hab
  have hmul := hα.act_mul a b ⟨x, hx⟩ ⟨y, hy⟩ m u hxy
  rw [hy0, map_zero] at hmul
  exact (cohomologyCast (by omega : m + (a + b) = (m + b) + a)).injective
    (by rw [map_zero]; exact hmul)

private lemma act_zero_degree_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {m : ℕ} {u : SingCohomology X m}
    {x : SteenrodAlgebra} {d d' : ℕ} (h : d = d')
    (hx : x ∈ steenrodDegreePiece d) (hx' : x ∈ steenrodDegreePiece d')
    (hzero : α.act d ⟨x, hx⟩ m u = 0) : α.act d' ⟨x, hx'⟩ m u = 0 := by
  cases h
  exact hzero

/-- Special vanishing: for `u = y^{2^k+2^{k-1}}`, every single square `Sq^d` with
`0 < d < 2^k` kills `u`; hence every positive-degree element of degree `< 2^k` kills `u`. -/
private lemma act_eq_zero_of_lt_pow_two_special
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    (k : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hsq : ∀ d : ℕ, 0 < d → d < 2 ^ k → S.sq d m u = 0) :
    ∀ d : ℕ, 0 < d → d < 2 ^ k →
      ∀ x : SteenrodAlgebra, ∀ hx : x ∈ steenrodDegreePiece d,
        α.act d ⟨x, hx⟩ m u = 0 := by
  have hmon : ∀ (I : List ℕ) (d : ℕ), I.sum = d → 0 < d → d < 2 ^ k →
      ∀ hI : sqMonomial I ∈ steenrodDegreePiece d,
        α.act d ⟨sqMonomial I, hI⟩ m u = 0 := by
    intro I
    induction I with
    | nil =>
      intro d hsum hd0 _ _
      simp at hsum
      omega
    | cons a rest ih =>
      intro d hsum hd0 hdlt hI
      simp only [List.sum_cons] at hsum
      by_cases ha0 : a = 0
      · subst ha0
        have hrest_sum : rest.sum = d := by omega
        have heq : sqMonomial (0 :: rest) = sqMonomial rest := by
          simp [sqMonomial, sq_zero]
        have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece d :=
          hrest_sum ▸ sqMonomial_mem_degreePiece rest
        rw [act_eq_of_val_eq α (hy := hrest_mem) heq m u]
        exact ih d hrest_sum hd0 hdlt hrest_mem
      · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        by_cases hrest0 : rest.sum = 0
        · have hd : a = d := by
            have : a + rest.sum = d := hsum
            omega
          have ha_lt : a < 2 ^ k := by omega
          have heq : sqMonomial (a :: rest) = HopfInvariantOne.Specs.SteenrodAlgebra.sq a := by
            simp only [sqMonomial, List.map_cons, List.prod_cons]
            rw [show (rest.map HopfInvariantOne.Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
                sqMonomial_eq_one_of_sum_zero hrest0, mul_one]
          have hmem_sq_d : HopfInvariantOne.Specs.SteenrodAlgebra.sq a ∈ steenrodDegreePiece d :=
            hd ▸ sq_mem_degreePiece a
          rw [act_eq_of_val_eq α (hy := hmem_sq_d) heq m u]
          have hzero : α.act a ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq a,
              sq_mem_degreePiece a⟩ m u = 0 := by
            rw [hα.act_sq]
            exact hsq a hapos ha_lt
          exact act_zero_degree_eq (α := α) (x := HopfInvariantOne.Specs.SteenrodAlgebra.sq a)
            hd (sq_mem_degreePiece a) hmem_sq_d hzero
        · have hrestpos : 0 < rest.sum := Nat.pos_of_ne_zero hrest0
          have hrestlt : rest.sum < 2 ^ k := by
            have h1 : (a :: rest).sum = a + rest.sum := rfl
            omega
          have hact_rest : α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ m u = 0 :=
            ih rest.sum rfl hrestpos hrestlt (sqMonomial_mem_degreePiece rest)
          have hmul := act_mul_eq_zero_of_second_zero hα (a := a) (b := rest.sum) (d := d)
            hsum (sq_mem_degreePiece a) (sqMonomial_mem_degreePiece rest) hI m u hact_rest
          simpa [sqMonomial] using hmul
  intro d hd0 hdlt x hx
  refine Submodule.span_induction
    (p := fun x hx => α.act d ⟨x, hx⟩ m u = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨I, hIsum, rfl⟩
    exact hmon I d hIsum hd0 hdlt (hIsum ▸ sqMonomial_mem_degreePiece I)
  · exact act_zero_left hα d m u
  · intro x1 x2 hx1 hx2 ih1 ih2
    have hval : (⟨x1 + x2, Submodule.add_mem _ hx1 hx2⟩ : ↥(steenrodDegreePiece d)) =
        ⟨x1, hx1⟩ + ⟨x2, hx2⟩ := rfl
    rw [hval, hα.act_add, ih1, ih2, add_zero]
  · intro r x1 hx1 ih1
    have hval : (⟨r • x1, Submodule.smul_mem _ r hx1⟩ : ↥(steenrodDegreePiece d)) =
        r • ⟨x1, hx1⟩ := rfl
    rw [hval, act_smul_left hα, ih1, smul_zero]


/-- General vanishing (Adams §4.5, used for the second part of `CPActionStatement`):
every homogeneous element `x ∈ A_d` with `0 < d < 2^{k+1}` annihilates any cohomology class `u`
with `Sq^{2^r} u = 0` for all `0 ≤ r ≤ k`. -/
private lemma act_eq_zero_of_lt_pow_two_general
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    (k : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hdom : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) :
    ∀ d : ℕ, 0 < d → d < 2 ^ (k + 1) →
      ∀ x : SteenrodAlgebra, ∀ hx : x ∈ steenrodDegreePiece d,
        α.act d ⟨x, hx⟩ m u = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hdlt
    have hsq : α.act d ⟨Specs.SteenrodAlgebra.sq d, sq_mem_degreePiece d⟩ m u = 0 := by
      by_cases hpow : ∃ r : ℕ, d = 2 ^ r
      · rcases hpow with ⟨r, rfl⟩
        have hrk : r ≤ k := by
          by_contra h
          push_neg at h
          have : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h
          omega
        rw [hα.act_sq]
        exact hdom r hrk
      · push_neg at hpow
        have hdec : Specs.SteenrodAlgebra.sq d ∈ steenrodDecomposable d :=
          HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable.sq_mem_decomposable_of_not_pow_two d (by omega) hpow
        have hdec_zero : ∀ y : SteenrodAlgebra, y ∈ steenrodDecomposable d →
            ∀ hy : y ∈ steenrodDegreePiece d, α.act d ⟨y, hy⟩ m u = 0 := by
          intro y hy_dec
          refine Submodule.span_induction
            (p := fun y _ => ∀ hy : y ∈ steenrodDegreePiece d, α.act d ⟨y, hy⟩ m u = 0)
            ?_ ?_ ?_ ?_ hy_dec
          · rintro _ ⟨a, b, ha0, hb0, hab, w, hw, rfl⟩ hwb
            have hb_lt : b < d := by omega
            exact act_mul_eq_zero_of_second_zero hα hab hw (sq_mem_degreePiece b) hwb m u
              (ih b hb_lt hb0 (by omega) (Specs.SteenrodAlgebra.sq b) (sq_mem_degreePiece b))
          · intro hy; exact act_zero_left hα d m u
          · intro y1 y2 hy1_dec hy2_dec ih1 ih2 hy12
            have hdec_le : steenrodDecomposable d ≤ steenrodDegreePiece d := by
              rw [steenrodDecomposable, Submodule.span_le]
              rintro _ ⟨a, b, _, _, rfl, w, hw, rfl⟩
              exact steenrodDegreePiece_mul_mem hw (sq_mem_degreePiece b)
            have hy1 := hdec_le hy1_dec
            have hy2 := hdec_le hy2_dec
            have hval : (⟨y1 + y2, hy12⟩ : ↥(steenrodDegreePiece d)) = ⟨y1, hy1⟩ + ⟨y2, hy2⟩ := rfl
            rw [hval, hα.act_add, ih1 hy1, ih2 hy2, add_zero]
          · intro r y1 hy1_dec ih1 hry1
            have hdec_le : steenrodDecomposable d ≤ steenrodDegreePiece d := by
              rw [steenrodDecomposable, Submodule.span_le]
              rintro _ ⟨a, b, _, _, rfl, w, hw, rfl⟩
              exact steenrodDegreePiece_mul_mem hw (sq_mem_degreePiece b)
            have hy1 := hdec_le hy1_dec
            have hval : (⟨r • y1, hry1⟩ : ↥(steenrodDegreePiece d)) = r • ⟨y1, hy1⟩ := rfl
            rw [hval, act_smul_left hα, ih1 hy1, smul_zero]
        exact hdec_zero (Specs.SteenrodAlgebra.sq d) hdec (sq_mem_degreePiece d)
    have hmon : ∀ I : List ℕ, I.sum = d →
        ∀ hI : sqMonomial I ∈ steenrodDegreePiece d, α.act d ⟨sqMonomial I, hI⟩ m u = 0 := by
      intro I
      induction I with
      | nil => intro h; simp at h; omega
      | cons a rest ihL =>
        intro hsum hI
        simp only [List.sum_cons] at hsum
        by_cases ha0 : a = 0
        · subst ha0
          have hrest_sum : rest.sum = d := by omega
          have heq : sqMonomial (0 :: rest) = sqMonomial rest := by
            simp [sqMonomial, sq_zero]
          have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece d :=
            hrest_sum ▸ sqMonomial_mem_degreePiece rest
          rw [act_eq_of_val_eq α (hy := hrest_mem) heq m u]
          exact ihL hrest_sum hrest_mem
        · by_cases hrest0 : rest.sum = 0
          · have ha_eq : a = d := by omega
            have heq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq d := by
              simp only [sqMonomial, List.map_cons, List.prod_cons]
              rw [show (rest.map Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
                  sqMonomial_eq_one_of_sum_zero hrest0, mul_one, ha_eq]
            rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece d) heq m u]
            exact hsq
          · have hrest_pos : 0 < rest.sum := Nat.pos_of_ne_zero hrest0
            have hrest_lt : rest.sum < d := by omega
            have hmul_eq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := rfl
            have hmul_mem : Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈ steenrodDegreePiece d :=
              hmul_eq ▸ hI
            rw [act_eq_of_val_eq α (hy := hmul_mem) hmul_eq m u]
            exact act_mul_eq_zero_of_second_zero hα hsum (sq_mem_degreePiece a)
              (sqMonomial_mem_degreePiece rest) hmul_mem m u
              (ih rest.sum hrest_lt hrest_pos (by omega)
                (sqMonomial rest) (sqMonomial_mem_degreePiece rest))
    intro x hx
    refine Submodule.span_induction
      (p := fun x hx => α.act d ⟨x, hx⟩ m u = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨I, rfl, rfl⟩
      exact hmon I rfl (sqMonomial_mem_degreePiece I)
    · exact act_zero_left hα d m u
    · intro x1 x2 hx1 hx2 ih1 ih2
      have hval : (⟨x1 + x2, Submodule.add_mem _ hx1 hx2⟩ : ↥(steenrodDegreePiece d)) =
          ⟨x1, hx1⟩ + ⟨x2, hx2⟩ := rfl
      rw [hval, hα.act_add, ih1, ih2, add_zero]
    · intro r x1 hx1 ih1
      have hval : (⟨r • x1, Submodule.smul_mem _ r hx1⟩ : ↥(steenrodDegreePiece d)) =
          r • ⟨x1, hx1⟩ := rfl
      rw [hval, act_smul_left hα, ih1, smul_zero]



private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  cases h₁
  cases h₂
  rfl

private lemma cohomologyCast_symm_apply {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X a) :
    cohomologyCast h.symm (cohomologyCast h x) = x := by
  cases h
  rfl

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (fun t : ℕ => 2 * t) h) (cupPowEven y a) = cupPowEven y b := by
  cases h
  rfl

private lemma sq_index_cast (S : SteenrodSquareOperations) {a b : ℕ} (h : a = b)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    cohomologyCast (by rw [h] : n + a = n + b) (S.sq a n x) = S.sq b n x := by
  cases h
  rfl

private lemma two_pow_eq_two_mul_pred (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [show (k - 1) + 1 = k by omega]
    _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
    _ = 2 * 2 ^ (k - 1) := by ring

open HopfInvariantOne.Specs.ProjectiveSpaces in
private lemma sq_apply_cp_y_eq_zero
    (S : SteenrodSquareOperations) (CP : ComplexProjectiveSpaceData)
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (hk : 3 ≤ k)
    {d : ℕ} (hd0 : 0 < d) (hdlt : d < 2 ^ k) :
    S.sq d (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) = 0 := by
  rcases Nat.even_or_odd d with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hd_eq : d = 2 * s := by omega
    rw [hd_eq, hCP.sq_even (2 ^ k + 2 ^ (k - 1)) s]
    have hs0 : 0 < s := by omega
    have hk1 : 1 ≤ k := by omega
    have hsk : s < 2 ^ (k - 1) := by
      have h2 := two_pow_eq_two_mul_pred k hk1
      omega
    have hchoose := choose_two_bits_zmod2 k s hk1 hs0 hsk
    rw [hchoose, zero_smul, map_zero]
  · have hd_eq : d = 2 * s + 1 := by omega
    rw [hd_eq]
    exact hCP.sq_odd (2 ^ k + 2 ^ (k - 1)) s

open HopfInvariantOne.Specs.ProjectiveSpaces in
private lemma sq_pow_two_apply_cp_y
    (S : SteenrodSquareOperations) (CP : ComplexProjectiveSpaceData)
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (hk : 3 ≤ k) :
    S.sq (2 ^ k) (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) =
      cohomologyCast (by
        have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
          rw [← Nat.pow_succ]; congr 1; omega
        have h2 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [← Nat.pow_succ]
        calc 2 * 2 ^ (k + 1)
            = 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by rw [← h2]; ring
          _ = 2 ^ k * 2 + 2 ^ (k - 1) * 2 + 2 ^ k := by rw [h1, h2]
          _ = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k := by ring
        : 2 * 2 ^ (k + 1) = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k)
        (cupPowEven CP.y (2 ^ (k + 1))) := by
  have hk1 : 1 ≤ k := by omega
  have h2k := two_pow_eq_two_mul_pred k hk1
  have htadd : 2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ (k + 1) := by
    have ha : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by omega
    calc 2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1)
        = 2 ^ k + 2 ^ k := by rw [add_assoc, ha]
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hchoose := choose_two_bits_one_zmod2 k hk1
  have hs := hCP.sq_even (2 ^ k + 2 ^ (k - 1)) (2 ^ (k - 1))
  rw [hchoose, one_smul] at hs
  have h_in : 2 * (2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1)) = 2 * 2 ^ (k + 1) := by rw [htadd]
  have hcup : cohomologyCast h_in
      (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1))) =
        cupPowEven CP.y (2 ^ (k + 1)) := by
    simpa [h_in] using cupPowEven_cast CP.y htadd
  have hcup_rev : cupPowEven CP.y (2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1)) =
      cohomologyCast h_in.symm (cupPowEven CP.y (2 ^ (k + 1))) := by
    have h := congrArg (cohomologyCast h_in.symm) hcup
    rw [cohomologyCast_symm_apply] at h
    exact h
  rw [hcup_rev] at hs
  rw [cohomologyCast_trans] at hs
  have hgoalP : 2 * 2 ^ (k + 1) = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k := by
    have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    rw [h1]
    omega
  have hAB : 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k =
      2 * (2 ^ k + 2 ^ (k - 1)) + 2 * 2 ^ (k - 1) := by rw [h2k]
  have hcast1 := sq_index_cast S h2k (n := 2 * (2 ^ k + 2 ^ (k - 1)))
    (x := cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))
  have hchain : cohomologyCast hAB
      (S.sq (2 ^ k) (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))) =
      cohomologyCast hAB
        (cohomologyCast hgoalP (cupPowEven CP.y (2 ^ (k + 1)))) := by
    rw [hcast1]
    refine Eq.trans hs ?_
    rw [cohomologyCast_trans hgoalP hAB]
  have hmain := (cohomologyCast hAB).injective hchain
  exact hmain.trans (cohomologyCast_congr hgoalP _ _)



private lemma milnorComul_xi_monomial (k : ℕ) :
    milnorComul (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) 1 ⊗ₜ[ZMod 2] 1 +
        1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) 1 := by
  rw [← xi_one_pow_eq (2 ^ k)]
  exact milnorComul_xi_one_pow k

private lemma P_xi_sqMonomial_cons_eq_zero
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (k a : ℕ) (rest : List ℕ)
    (ha0 : 0 < a)
    (hIsum : (a :: rest).sum = 2 ^ k)
    (hrest0 : rest.sum ≠ 0) :
    P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
      (sqMonomial (a :: rest)) = 0 := by
  let ξ : MilnorDual := MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)
  have hcomul : milnorComul ξ = ξ ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] ξ := by
    dsimp only [ξ]
    exact milnorComul_xi_monomial k
  have hrestpos : 0 < rest.sum := Nat.pos_of_ne_zero hrest0
  have ha_lt : a < 2 ^ k := by
    simp only [List.sum_cons] at hIsum
    omega
  have hne : Finsupp.single (1 : ℕ+) (2 ^ k) ≠ Finsupp.single (1 : ℕ+) a := by
    intro h
    have hv := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
    simp at hv
    omega
  have hPxi_sq : P ξ (HopfInvariantOne.Specs.SteenrodAlgebra.sq a) = 0 := by
    rw [show ξ = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2) from rfl]
    rw [hP.monomial_sq]
    simp [hne]
  have h1deg : (1 : MilnorDual) ∈ milnorDegreePiece 0 := one_mem_milnorDegreePiece_zero
  have hP_one_rest : P (1 : MilnorDual) (sqMonomial rest) = 0 :=
    hP.graded 0 rest.sum (by omega) 1 h1deg (sqMonomial rest) (sqMonomial_mem_degreePiece rest)
  have hP_one_sq : P (1 : MilnorDual) (HopfInvariantOne.Specs.SteenrodAlgebra.sq a) = 0 :=
    hP.graded 0 a (by omega) 1 h1deg (HopfInvariantOne.Specs.SteenrodAlgebra.sq a)
      (sq_mem_degreePiece a)
  have hcop := hP.coprod ξ (HopfInvariantOne.Specs.SteenrodAlgebra.sq a) (sqMonomial rest)
  rw [hcomul, map_add, evalTensorPairing_tmul, evalTensorPairing_tmul,
      hPxi_sq, hP_one_rest, hP_one_sq] at hcop
  simp at hcop
  exact hcop



private lemma cpAction_cast_proof (k : ℕ) (hk : 3 ≤ k) :
    2 * 2 ^ (k + 1) = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k := by
  have hk1 : 1 ≤ k := by omega
  have h2k := two_pow_eq_two_mul_pred k hk1
  have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
  rw [h1]
  omega

open HopfInvariantOne.Specs.ProjectiveSpaces in
private lemma act_sqMonomial_eq
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (k : ℕ) (hk : 3 ≤ k) (CP : ComplexProjectiveSpaceData)
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    ∀ (I : List ℕ), I.sum = 2 ^ k →
      ∀ hI : sqMonomial I ∈ steenrodDegreePiece (2 ^ k),
        α.act (2 ^ k) ⟨sqMonomial I, hI⟩ (2 * (2 ^ k + 2 ^ (k - 1)))
            (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) =
          cohomologyCast (cpAction_cast_proof k hk)
            (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
                (sqMonomial I) • cupPowEven CP.y (2 ^ (k + 1))) := by
  intro I
  induction I with
  | nil =>
    intro hIsum hI
    have hpos := Nat.two_pow_pos k
    simp at hIsum
    omega
  | cons a rest ih =>
    intro hIsum hI
    simp only [List.sum_cons] at hIsum
    by_cases ha0 : a = 0
    · subst ha0
      have hrest_sum : rest.sum = 2 ^ k := by omega
      have heq : sqMonomial (0 :: rest) = sqMonomial rest := by
        simp [sqMonomial, sq_zero]
      have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece (2 ^ k) :=
        hrest_sum ▸ sqMonomial_mem_degreePiece rest
      rw [act_eq_of_val_eq α (hy := hrest_mem) heq
        (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))]
      have hPeq : P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
          (sqMonomial (0 :: rest)) =
          P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
            (sqMonomial rest) := by rw [heq]
      rw [hPeq]
      exact ih hrest_sum hrest_mem
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      by_cases hrest0 : rest.sum = 0
      · have hd : a = 2 ^ k := by omega
        have heq : sqMonomial (a :: rest) =
            HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k) := by
          simp only [sqMonomial, List.map_cons, List.prod_cons]
          rw [show (rest.map HopfInvariantOne.Specs.SteenrodAlgebra.sq).prod =
                sqMonomial rest from rfl,
              sqMonomial_eq_one_of_sum_zero hrest0, mul_one, hd]
        have hmem_sq : HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k) ∈
            steenrodDegreePiece (2 ^ k) := sq_mem_degreePiece (2 ^ k)
        rw [act_eq_of_val_eq α (hy := hmem_sq) heq
          (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))]
        have hPval : P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
            (sqMonomial (a :: rest)) =
            P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
              (HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k)) := by rw [heq]
        have hPone : P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
            (HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k)) = 1 := by
          rw [hP.monomial_sq]
          simp
        rw [hPval, hPone, one_smul]
        rw [hα.act_sq (2 ^ k) (2 * (2 ^ k + 2 ^ (k - 1)))
          (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))]
        exact (sq_pow_two_apply_cp_y S CP hCP k hk).trans
          (cohomologyCast_congr _ _ _)
      · have hrestpos : 0 < rest.sum := Nat.pos_of_ne_zero hrest0
        have hrestlt : rest.sum < 2 ^ k := by omega
        have hsq : ∀ d : ℕ, 0 < d → d < 2 ^ k →
            S.sq d (2 * (2 ^ k + 2 ^ (k - 1)))
              (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) = 0 :=
          fun d hd0 hdlt => sq_apply_cp_y_eq_zero S CP hCP k hk hd0 hdlt
        have hact_rest : α.act rest.sum
            ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
            (2 * (2 ^ k + 2 ^ (k - 1)))
            (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) = 0 :=
          act_eq_zero_of_lt_pow_two_special hα k
            (2 * (2 ^ k + 2 ^ (k - 1)))
            (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) hsq rest.sum hrestpos hrestlt
            (sqMonomial rest) (sqMonomial_mem_degreePiece rest)
        have hsum_add : a + rest.sum = 2 ^ k := hIsum
        have hmem_mul : HopfInvariantOne.Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈
            steenrodDegreePiece (2 ^ k) := by
          simpa [sqMonomial] using hI
        have hmul := act_mul_eq_zero_of_second_zero hα (a := a) (b := rest.sum)
          (d := 2 ^ k) hsum_add (sq_mem_degreePiece a)
          (sqMonomial_mem_degreePiece rest) hmem_mul
          (2 * (2 ^ k + 2 ^ (k - 1))) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) hact_rest
        have hLHS : α.act (2 ^ k) ⟨sqMonomial (a :: rest), hI⟩
            (2 * (2 ^ k + 2 ^ (k - 1)))
            (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) = 0 := by
          simpa [sqMonomial] using hmul
        have hPzero := P_xi_sqMonomial_cons_eq_zero P hP k a rest hapos hIsum hrest0
        have hRHS : cohomologyCast (cpAction_cast_proof k hk)
            (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))
                (sqMonomial (a :: rest)) •
              cupPowEven CP.y (2 ^ (k + 1))) = 0 := by
          rw [hPzero, zero_smul, map_zero]
        rw [hLHS, hRHS]



open HopfInvariantOne.Specs.ProjectiveSpaces in
private lemma act_eq_milnor_of_mem
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (k : ℕ) (hk : 3 ≤ k) (CP : ComplexProjectiveSpaceData)
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (2 ^ k)) :
    α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k + 2 ^ (k - 1)))
        (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) =
      cohomologyCast (cpAction_cast_proof k hk)
        (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) a •
          cupPowEven CP.y (2 ^ (k + 1))) := by
  refine Submodule.span_induction
    (p := fun a ha =>
      α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k + 2 ^ (k - 1)))
          (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) =
        cohomologyCast (cpAction_cast_proof k hk)
          (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) a •
            cupPowEven CP.y (2 ^ (k + 1))))
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, hIsum, rfl⟩
    exact act_sqMonomial_eq P hP S α hα k hk CP hCP I hIsum _
  · simp only [LinearMap.map_zero, zero_smul, map_zero]
    simpa using act_zero_left hα (2 ^ k) (2 * (2 ^ k + 2 ^ (k - 1)))
      (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))
  · intro x y hx hy ihx ihy
    have hval : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ↥(steenrodDegreePiece (2 ^ k))) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hval, hα.act_add, ihx, ihy]
    rw [map_add (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)))
      x y, add_smul]
    exact (map_add (cohomologyCast (cpAction_cast_proof k hk)) _ _).symm
  · intro r x hx ihx
    have hval : (⟨r • x, Submodule.smul_mem _ r hx⟩ : ↥(steenrodDegreePiece (2 ^ k))) =
        r • ⟨x, hx⟩ := rfl
    rw [hval, act_smul_left hα, ihx]
    rw [map_smul (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2))) r x]
    have hss : (r • P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) x) •
        cupPowEven CP.y (2 ^ (k + 1)) =
        r • (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) x •
          cupPowEven CP.y (2 ^ (k + 1))) := by
      rw [smul_eq_mul, smul_smul]
    rw [hss, map_smul (cohomologyCast (cpAction_cast_proof k hk)) r
      (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)) x •
        cupPowEven CP.y (2 ^ (k + 1)))]

theorem cpAction : HopfInvariantOne.Specs.Chapter4V2SecOpsAux.CPActionStatement := by
  intro P hP S hS α hα
  constructor
  · intro k hk CP hCP a ha
    exact (act_eq_milnor_of_mem P hP S α hα k hk CP hCP a ha).trans
      (cohomologyCast_congr _ _ _)
  · intro k hk e he0 helt CP hCP b hb
    have hdom : ∀ r : ℕ, r ≤ k →
        S.sq (2 ^ r) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
      intro r hr
      cases r with
      | zero =>
        have h1 : (2 ^ 0 : ℕ) = 2 * 0 + 1 := rfl
        rw [h1]
        exact hCP.sq_odd (2 ^ k) 0
      | succ r' =>
        have hr'_lt : r' < k := by omega
        have hpow_eq : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ, mul_comm]
        rw [hpow_eq, hCP.sq_even (2 ^ k) (2 ^ r')]
        have hlt : 2 ^ r' < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hr'_lt
        have hch : ((Nat.choose (2 ^ k) (2 ^ r') : ℕ) : ZMod 2) = 0 :=
          choose_two_pow_zmod2 (Nat.two_pow_pos r') hlt
        rw [hch, zero_smul, map_zero]
    exact act_eq_zero_of_lt_pow_two_general hα k (2 * 2 ^ k)
      (cupPowEven CP.y (2 ^ k)) hdom e he0 helt b hb


end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.CPAction

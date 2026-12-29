import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import HopfInvariantOne.Specs.Chapter4RelationSplit
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

/-!
# Algebraic Reduction for Adams Theorem 4.6.1 (`M10H_ALG`)

Proves `HopfInvariantOne.Specs.Chapter4RelationSplit.AlgebraicReductionStatement`:
1. Every homogeneous element `c ∈ A_{2^{k+1}}` (`k ≥ 3`) acts on any cohomology
   class `u` in the common domain (`Sq^{2^r} u = 0` for `0 ≤ r ≤ k`) as
   `λ • Sq^{2^{k+1}} u` for some `λ : ZMod 2`.
2. For any `ℂP^∞` model satisfying `ComplexProjectiveSpaceAxioms S CP`, the test
   class `y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)` lies in `InDomain S j (2·2^k)` for every
   pair `(i, j) : PairIdx k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.Alg

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsCore
open HopfInvariantOne.Specs.Chapter4RelationSplit
open HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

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

private lemma act_mul_eq_zero_of_first_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {a b d : ℕ} (hab : a + b = d)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (hxy : x * y ∈ steenrodDegreePiece d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hx0 : α.act a ⟨x, hx⟩ m u = 0) :
    α.act d ⟨x * y, hxy⟩ m u = 0 := by
  subst hab
  have hmul := hα.act_mul a b ⟨x, hx⟩ ⟨y, hy⟩ m u hxy
  rw [hx0, map_zero] at hmul
  exact (cohomologyCast (by omega : m + (a + b) = (m + a) + b)).injective
    (by rw [map_zero]; exact hmul)

/-- Every homogeneous element `x ∈ A_d` of degree `0 < d < 2^{k+1}` annihilates any
cohomology class `u` with `Sq^{2^r} u = 0` for all `0 ≤ r ≤ k`. -/
private lemma act_eq_zero_of_lt_pow_two (k : ℕ)
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hdom : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) :
    ∀ d : ℕ, 0 < d → d < 2 ^ (k + 1) →
      ∀ x : SteenrodAlgebra, ∀ hx : x ∈ steenrodDegreePiece d,
        α.act d ⟨x, hx⟩ m u = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hdlt
    -- First handle the single generator `sq d`.
    have hsq : α.act d ⟨sq d, sq_mem_degreePiece d⟩ m u = 0 := by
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
        have hdec : sq d ∈ steenrodDecomposable d :=
          sq_mem_decomposable_of_not_pow_two d (by omega) hpow
        have hdec_zero : ∀ y : SteenrodAlgebra, y ∈ steenrodDecomposable d →
            ∀ hy : y ∈ steenrodDegreePiece d, α.act d ⟨y, hy⟩ m u = 0 := by
          intro y hy_dec
          refine Submodule.span_induction
            (p := fun y _ => ∀ hy : y ∈ steenrodDegreePiece d, α.act d ⟨y, hy⟩ m u = 0)
            ?_ ?_ ?_ ?_ hy_dec
          · rintro _ ⟨a, b, ha0, hb0, hab, w, hw, rfl⟩ hwb
            have ha_lt : a < d := by omega
            exact act_mul_eq_zero_of_first_zero hα hab hw (sq_mem_degreePiece b) hwb m u
              (ih a ha_lt ha0 (by omega) w hw)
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
        exact hdec_zero (sq d) hdec (sq_mem_degreePiece d)
    -- Next handle any monomial `sqMonomial I` with `I.sum = d`.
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
          have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece d := hrest_sum ▸ sqMonomial_mem_degreePiece rest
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
          · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
            have ha_lt : a < d := by omega
            have hmul_eq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := rfl
            have hmul_mem : Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈ steenrodDegreePiece d := hmul_eq ▸ hI
            rw [act_eq_of_val_eq α (hy := hmul_mem) hmul_eq m u]
            exact act_mul_eq_zero_of_first_zero hα hsum (sq_mem_degreePiece a)
              (sqMonomial_mem_degreePiece rest) hmul_mem m u
              (ih a ha_lt ha_pos (by omega) (Specs.SteenrodAlgebra.sq a) (sq_mem_degreePiece a))
    -- Finally extend by linearity to all `x ∈ steenrodDegreePiece d`.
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

private lemma zmod2_poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

private lemma X_add_one_pow_two_pow' (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, zmod2_poly_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_zmod2 {i j : ℕ} (hj0 : 0 < j) (hji : j < 2 ^ i) :
    ((Nat.choose (2 ^ i) j : ℕ) : ZMod 2) = 0 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) (X_add_one_pow_two_pow' i)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one] at hcoeff
  have h1 : j ≠ 2 ^ i := Nat.ne_of_lt hji
  have h2 : j ≠ 0 := Nat.ne_of_gt hj0
  simp [h1, h2, h2.symm] at hcoeff
  exact hcoeff

/-- Proof of `AlgebraicReductionStatement` (`M10H_ALG`). -/
theorem algebraicReductionStatement : AlgebraicReductionStatement := by
  constructor
  · -- Part 1: every `c ∈ A_{2^{k+1}}` acts as `lam • Sq^{2^{k+1}}` on the common domain.
    intro k _hk c hc S α hα
    set D := 2 ^ (k + 1)
    have hD_pos : 0 < D := Nat.two_pow_pos (k + 1)
    have hmon : ∀ (I : List ℕ) (hIsum : I.sum = D),
        ∃ lam : ZMod 2,
          ∀ {X : Type} [TopologicalSpace X] (m : ℕ), 1 ≤ m →
            ∀ (u : SingCohomology X m),
              (∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) →
              α.act D ⟨sqMonomial I, hIsum ▸ sqMonomial_mem_degreePiece I⟩ m u =
                lam • S.sq D m u := by
      intro I
      induction I with
      | nil => intro h; simp at h; omega
      | cons a rest ihL =>
        intro hsum
        simp only [List.sum_cons] at hsum
        by_cases ha0 : a = 0
        · subst ha0
          have hrest_sum : rest.sum = D := by omega
          obtain ⟨lam, hlam⟩ := ihL hrest_sum
          refine ⟨lam, ?_⟩
          intro X _hX m hm u hdom
          have heq : sqMonomial (0 :: rest) = sqMonomial rest := by
            simp [sqMonomial, sq_zero]
          have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece D :=
            hrest_sum ▸ sqMonomial_mem_degreePiece rest
          rw [act_eq_of_val_eq α (hy := hrest_mem) heq m u]
          exact hlam m hm u hdom
        · by_cases hrest0 : rest.sum = 0
          · have ha_eq : a = D := by omega
            refine ⟨1, ?_⟩
            intro X _hX m _hm u _hdom
            have heq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq D := by
              simp only [sqMonomial, List.map_cons, List.prod_cons]
              rw [show (rest.map Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
                  sqMonomial_eq_one_of_sum_zero hrest0, mul_one, ha_eq]
            rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece D) heq m u, hα.act_sq, one_smul]
          · refine ⟨0, ?_⟩
            intro X _hX m _hm u hdom
            have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
            have ha_lt : a < D := by omega
            have hmul_eq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := rfl
            have hI_mem : sqMonomial (a :: rest) ∈ steenrodDegreePiece D := by
              rw [← hsum]; exact sqMonomial_mem_degreePiece (a :: rest)
            have hmul_mem : Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈ steenrodDegreePiece D :=
              hmul_eq ▸ hI_mem
            rw [act_eq_of_val_eq α (hy := hmul_mem) hmul_eq m u, zero_smul]
            exact act_mul_eq_zero_of_first_zero hα hsum (sq_mem_degreePiece a)
              (sqMonomial_mem_degreePiece rest) hmul_mem m u
              (act_eq_zero_of_lt_pow_two k S α hα m u hdom a ha_pos ha_lt
                (Specs.SteenrodAlgebra.sq a) (sq_mem_degreePiece a))
    refine Submodule.span_induction
      (p := fun c hc =>
        ∃ lam : ZMod 2,
          ∀ {X : Type} [TopologicalSpace X] (m : ℕ), 1 ≤ m →
            ∀ (u : SingCohomology X m),
              (∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) →
              α.act D ⟨c, hc⟩ m u = lam • S.sq D m u)
      ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨I, hI, rfl⟩
      exact hmon I hI
    · refine ⟨0, ?_⟩
      intro X _hX m _hm u _hdom
      rw [zero_smul]
      exact act_zero_left hα D m u
    · rintro x1 x2 hx1 hx2 ⟨lam1, h1⟩ ⟨lam2, h2⟩
      refine ⟨lam1 + lam2, ?_⟩
      intro X _hX m hm u hdom
      have hval : (⟨x1 + x2, Submodule.add_mem _ hx1 hx2⟩ : ↥(steenrodDegreePiece D)) =
          ⟨x1, hx1⟩ + ⟨x2, hx2⟩ := rfl
      rw [hval, hα.act_add, h1 m hm u hdom, h2 m hm u hdom, add_smul]
    · rintro r x1 hx1 ⟨lam1, h1⟩
      refine ⟨r * lam1, ?_⟩
      intro X _hX m hm u hdom
      have hval : (⟨r • x1, Submodule.smul_mem _ r hx1⟩ : ↥(steenrodDegreePiece D)) =
          r • ⟨x1, hx1⟩ := rfl
      rw [hval, act_smul_left hα, h1 m hm u hdom, smul_smul]
  · -- Part 2: `y^{2^k}` lies in `InDomain S j (2 · 2^k)` on `ℂP^∞`.
    intro S CP hCP k _hk p r hr
    have hrk : r ≤ k := le_trans hr (Nat.lt_succ_iff.mp p.1.2.isLt)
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

end HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.Alg

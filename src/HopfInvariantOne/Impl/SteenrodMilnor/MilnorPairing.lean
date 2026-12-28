import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.CobarComplex
import Mathlib.Data.Nat.Choose.Sum

/-!
# Existence of the Milnor Hopf Pairing (Adams 1960, Theorem 2.4.1(ii)–(iii))

Constructs the `ℤ₂`-bilinear pairing `P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2`
satisfying `MilnorPairingProps P`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex

/-! ### Part 1: Mod-2 Binomial Lemmas & The Adem Binomial Identity -/

private theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := by decide

private theorem add_self_zmod2 (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) * x = 0 := by rw [two_eq_zero_zmod2, zero_mul]
  rwa [two_mul] at h

private theorem choose_two_mul_add_one_eq_zero (n k : ℕ) :
    (Nat.choose (2 * n) (2 * k + 1) : ZMod 2) = 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.choose_one_right]
      push_cast
      rw [two_eq_zero_zmod2, zero_mul]
    | succ k =>
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h3 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ, Nat.choose_succ_succ, h3, Nat.choose_succ_succ]
      push_cast
      have ih1 := ih (k + 1)
      have ih0 := ih k
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega] at ih1
      have hmid : (Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2) +
          (Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2) = 0 := add_self_zmod2 _
      calc ((Nat.choose (2 * n) (2 * k + 1) : ZMod 2) +
              (Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2)) +
            ((Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2) +
              (Nat.choose (2 * n) ((2 * k + 1) + 1 + 1) : ZMod 2))
          = (Nat.choose (2 * n) (2 * k + 1) : ZMod 2) +
            ((Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2) +
              (Nat.choose (2 * n) (2 * k + 1 + 1) : ZMod 2)) +
            (Nat.choose (2 * n) ((2 * k + 1) + 1 + 1) : ZMod 2) := by ring
        _ = 0 + 0 + 0 := by rw [ih0, hmid, ih1]
        _ = 0 := by simp

private theorem choose_two_mul_two_mul (n k : ℕ) :
    (Nat.choose (2 * n) (2 * k) : ZMod 2) = (Nat.choose n k : ZMod 2) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ,
        Nat.choose_succ_succ]
      push_cast
      have ih1 := ih (k + 1)
      have ih0 := ih k
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at ih1
      have hmid := choose_two_mul_add_one_eq_zero n k
      rw [hmid, add_zero, zero_add, ih0, ih1]

private theorem choose_two_mul_add_one_two_mul (n k : ℕ) :
    (Nat.choose (2 * n + 1) (2 * k) : ZMod 2) = (Nat.choose n k : ZMod 2) := by
  cases k with
  | zero => simp
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, Nat.choose_succ_succ]
    push_cast
    rw [choose_two_mul_add_one_eq_zero, zero_add,
      show (2 * k + 1).succ = 2 * (k + 1) by omega, choose_two_mul_two_mul]

private theorem choose_two_mul_add_one_two_mul_add_one (n k : ℕ) :
    (Nat.choose (2 * n + 1) (2 * k + 1) : ZMod 2) = (Nat.choose n k : ZMod 2) := by
  rw [Nat.choose_succ_succ]
  push_cast
  rw [choose_two_mul_two_mul, choose_two_mul_add_one_eq_zero, add_zero]

/-- Core mod-2 Adem binomial identity: for `A < 2 * B` and `1 ≤ B`,
`C(A + B, A) ≡ ∑_{j=0}^{⌊A/2⌋} C(B - 1 - j, A - 2j) · C(A + B, j) (mod 2)`. -/
private theorem adem_binom_zmod2 :
    ∀ N : ℕ, ∀ A B : ℕ, A + B = N → 1 ≤ B → A < 2 * B →
      (Nat.choose (A + B) A : ZMod 2) =
        ∑ j ∈ Finset.range (A / 2 + 1),
          (Nat.choose (B - 1 - j) (A - 2 * j) : ZMod 2) * (Nat.choose (A + B) j : ZMod 2) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A B hN hB hAB
    by_cases hA0 : A = 0
    · subst hA0
      simp
    · rcases Nat.even_or_odd A with ⟨a0, ha⟩ | ⟨a0, ha⟩ <;>
      rcases Nat.even_or_odd B with ⟨b0, hb⟩ | ⟨b0, hb⟩
      · -- Case 1: A = 2*a0, B = 2*b0
        have ha' : A = 2 * a0 := by omega
        have hb' : B = 2 * b0 := by omega
        subst ha'; subst hb'
        have hb0 : 1 ≤ b0 := by omega
        have hab0 : a0 < 2 * b0 := by omega
        have hlt : a0 + b0 < N := by omega
        have hrec := ih (a0 + b0) hlt a0 b0 rfl hb0 hab0
        rw [show 2 * a0 + 2 * b0 = 2 * (a0 + b0) by omega, choose_two_mul_two_mul, hrec,
          show 2 * a0 / 2 + 1 = a0 + 1 by omega]
        refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * k) ?_ ?_ ?_ ?_
        · intro k hk _
          dsimp only; rw [Finset.mem_range] at hk ⊢; omega
        · intro k1 _ _ k2 _ _ h
          dsimp only at h; omega
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
          · refine ⟨k, ?_, ?_, by dsimp only; omega⟩
            · rw [Finset.mem_range]; omega
            · intro hzero
              apply hne
              have hj' : j = 2 * k := by omega
              subst hj'
              have h1 : 2 * b0 - 1 - 2 * k = 2 * (b0 - 1 - k) + 1 := by omega
              have h2 : 2 * a0 - 2 * (2 * k) = 2 * (a0 - 2 * k) := by omega
              rw [h1, h2, choose_two_mul_add_one_two_mul, choose_two_mul_two_mul]
              exact hzero
          · exfalso
            apply hne
            rw [show j = 2 * k + 1 by omega, choose_two_mul_add_one_eq_zero, mul_zero]
        · intro k hk _
          dsimp only
          rw [Finset.mem_range] at hk
          have h1 : 2 * b0 - 1 - 2 * k = 2 * (b0 - 1 - k) + 1 := by omega
          have h2 : 2 * a0 - 2 * (2 * k) = 2 * (a0 - 2 * k) := by omega
          rw [h1, h2, choose_two_mul_add_one_two_mul, choose_two_mul_two_mul]
      · -- Case 4: A = 2*a0, B = 2*b0 + 1
        have ha' : A = 2 * a0 := by omega
        have hb' : B = 2 * b0 + 1 := by omega
        subst ha'; subst hb'
        have hab0 : a0 ≤ 2 * b0 := by omega
        rw [show 2 * a0 + (2 * b0 + 1) = 2 * (a0 + b0) + 1 by omega,
          choose_two_mul_add_one_two_mul, show 2 * a0 / 2 + 1 = a0 + 1 by omega]
        by_cases htop : a0 = 2 * b0
        · subst htop
          rw [Finset.sum_eq_single (2 * b0)]
          · have h1 : 2 * b0 + 1 - 1 - 2 * b0 = 0 := by omega
            have h2 : 2 * (2 * b0) - 2 * (2 * b0) = 0 := by omega
            rw [h1, h2, Nat.choose_zero_right, Nat.cast_one, one_mul,
              choose_two_mul_add_one_two_mul]
            congr 1
            have hsym := Nat.choose_symm (show b0 ≤ 2 * b0 + b0 by omega)
            rw [show 2 * b0 + b0 - b0 = 2 * b0 by omega] at hsym
            exact hsym
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have hlt : 2 * b0 + 1 - 1 - j < 2 * (2 * b0) - 2 * j := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
          · intro hmem
            exfalso; apply hmem; rw [Finset.mem_range]; omega
        · have hb0 : 1 ≤ b0 := by omega
          have hab_lt : a0 < 2 * b0 := by omega
          have hlt : a0 + b0 < N := by omega
          have hrec := ih (a0 + b0) hlt a0 b0 rfl hb0 hab_lt
          rw [hrec]
          have hpair :
              (∑ k ∈ Finset.range (a0 / 2 + 1),
                (Nat.choose (b0 - 1 - k) (a0 - 2 * k) : ZMod 2) *
                (Nat.choose (a0 + b0) k : ZMod 2)) =
              ∑ k ∈ Finset.range (a0 / 2 + 1),
                ((Nat.choose (2 * b0 + 1 - 1 - 2 * k) (2 * a0 - 2 * (2 * k)) : ZMod 2) *
                  (Nat.choose (2 * (a0 + b0) + 1) (2 * k) : ZMod 2) +
                if 2 * k + 1 < a0 + 1 then
                  (Nat.choose (2 * b0 + 1 - 1 - (2 * k + 1)) (2 * a0 - 2 * (2 * k + 1)) : ZMod 2) *
                  (Nat.choose (2 * (a0 + b0) + 1) (2 * k + 1) : ZMod 2)
                else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have heven1 : 2 * b0 + 1 - 1 - 2 * k = 2 * (b0 - k) := by omega
            have heven2 : 2 * a0 - 2 * (2 * k) = 2 * (a0 - 2 * k) := by omega
            rw [heven1, heven2, choose_two_mul_two_mul, choose_two_mul_add_one_two_mul]
            by_cases hodd_in : 2 * k + 1 < a0 + 1
            · rw [if_pos hodd_in]
              have hodd1 : 2 * b0 + 1 - 1 - (2 * k + 1) = 2 * (b0 - 1 - k) + 1 := by omega
              have hodd2 : 2 * a0 - 2 * (2 * k + 1) = 2 * (a0 - 1 - 2 * k) := by omega
              rw [hodd1, hodd2, choose_two_mul_add_one_two_mul,
                choose_two_mul_add_one_two_mul_add_one, ← add_mul]
              congr 1
              have hbk : b0 - k = (b0 - 1 - k) + 1 := by omega
              have hak : a0 - 2 * k = (a0 - 1 - 2 * k) + 1 := by omega
              rw [hbk, hak, Nat.choose_succ_succ]
              push_cast
              have hcancel :
                  (Nat.choose (b0 - 1 - k) (a0 - 1 - 2 * k) : ZMod 2) +
                  (Nat.choose (b0 - 1 - k) ((a0 - 1 - 2 * k) + 1) : ZMod 2) +
                  (Nat.choose (b0 - 1 - k) (a0 - 1 - 2 * k) : ZMod 2) =
                  (Nat.choose (b0 - 1 - k) ((a0 - 1 - 2 * k) + 1) : ZMod 2) := by
                calc _ = ((Nat.choose (b0 - 1 - k) (a0 - 1 - 2 * k) : ZMod 2) +
                          (Nat.choose (b0 - 1 - k) (a0 - 1 - 2 * k) : ZMod 2)) +
                          (Nat.choose (b0 - 1 - k) ((a0 - 1 - 2 * k) + 1) : ZMod 2) := by ring
                  _ = _ := by rw [add_self_zmod2, zero_add]
              exact hcancel.symm
            · rw [if_neg hodd_in, add_zero]
              have ha2k : a0 - 2 * k = 0 := by omega
              rw [ha2k, Nat.choose_zero_right, Nat.choose_zero_right]
          rw [hpair]
          have hreindex : ∀ (f : ℕ → ZMod 2) (m : ℕ),
              (∑ k ∈ Finset.range (m / 2 + 1), (f (2 * k) + if 2 * k + 1 < m + 1 then f (2 * k + 1) else 0)) =
              ∑ j ∈ Finset.range (m + 1), f j := by
            intro f m
            induction m with
            | zero => simp
            | succ m ihm =>
              rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
              · have hdiv1 : m / 2 = r := by omega
                have hdiv2 : (m + 1) / 2 = r := by omega
                rw [hdiv2]
                rw [hdiv1] at ihm
                rw [Finset.sum_range_succ (f := f) (m + 1), ← ihm]
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                have hprev :
                    (∑ k ∈ Finset.range r, (f (2 * k) + if 2 * k + 1 < m + 1 + 1 then f (2 * k + 1) else 0)) =
                    ∑ k ∈ Finset.range r, (f (2 * k) + if 2 * k + 1 < m + 1 then f (2 * k + 1) else 0) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [Finset.mem_range] at hk
                  rw [if_pos (by omega), if_pos (by omega)]
                rw [hprev, if_pos (by omega), if_neg (by omega), add_zero,
                  show 2 * r + 1 = m + 1 by omega]
                ring
              · have hdiv1 : m / 2 = r := by omega
                have hdiv2 : (m + 1) / 2 = r + 1 := by omega
                rw [hdiv2]
                rw [hdiv1] at ihm
                rw [Finset.sum_range_succ (f := f) (m + 1), ← ihm]
                rw [Finset.sum_range_succ]
                have hprev :
                    (∑ k ∈ Finset.range (r + 1), (f (2 * k) + if 2 * k + 1 < m + 1 + 1 then f (2 * k + 1) else 0)) =
                    ∑ k ∈ Finset.range (r + 1), (f (2 * k) + if 2 * k + 1 < m + 1 then f (2 * k + 1) else 0) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [Finset.mem_range] at hk
                  rw [if_pos (by omega), if_pos (by omega)]
                rw [hprev, if_neg (by omega), add_zero, show 2 * (r + 1) = m + 1 by omega]
          exact hreindex (fun j =>
            (Nat.choose (2 * b0 + 1 - 1 - j) (2 * a0 - 2 * j) : ZMod 2) *
            (Nat.choose (2 * (a0 + b0) + 1) j : ZMod 2)) a0
      · -- Case 2: A = 2*a0 + 1, B = 2*b0
        have ha' : A = 2 * a0 + 1 := by omega
        have hb' : B = 2 * b0 := by omega
        subst ha'; subst hb'
        have hb0 : 1 ≤ b0 := by omega
        have hab0 : a0 < 2 * b0 := by omega
        have hlt : a0 + b0 < N := by omega
        have hrec := ih (a0 + b0) hlt a0 b0 rfl hb0 hab0
        rw [show 2 * a0 + 1 + 2 * b0 = 2 * (a0 + b0) + 1 by omega,
          choose_two_mul_add_one_two_mul_add_one, hrec, show (2 * a0 + 1) / 2 + 1 = a0 + 1 by omega]
        refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * k) ?_ ?_ ?_ ?_
        · intro k hk _
          dsimp only; rw [Finset.mem_range] at hk ⊢; omega
        · intro k1 _ _ k2 _ _ h
          dsimp only at h; omega
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
          · refine ⟨k, ?_, ?_, by dsimp only; omega⟩
            · rw [Finset.mem_range]; omega
            · intro hzero
              apply hne
              have hj' : j = 2 * k := by omega
              subst hj'
              have h1 : 2 * b0 - 1 - 2 * k = 2 * (b0 - 1 - k) + 1 := by omega
              have h2 : 2 * a0 + 1 - 2 * (2 * k) = 2 * (a0 - 2 * k) + 1 := by omega
              rw [h1, h2, choose_two_mul_add_one_two_mul_add_one, choose_two_mul_add_one_two_mul]
              exact hzero
          · exfalso
            apply hne
            have hj' : j = 2 * k + 1 := by omega
            subst hj'
            have h1 : 2 * b0 - 1 - (2 * k + 1) = 2 * (b0 - 1 - k) := by omega
            have h2 : 2 * a0 + 1 - 2 * (2 * k + 1) = 2 * (a0 - 1 - 2 * k) + 1 := by omega
            rw [h1, h2, choose_two_mul_add_one_eq_zero, zero_mul]
        · intro k hk _
          dsimp only
          rw [Finset.mem_range] at hk
          have h1 : 2 * b0 - 1 - 2 * k = 2 * (b0 - 1 - k) + 1 := by omega
          have h2 : 2 * a0 + 1 - 2 * (2 * k) = 2 * (a0 - 2 * k) + 1 := by omega
          rw [h1, h2, choose_two_mul_add_one_two_mul_add_one, choose_two_mul_add_one_two_mul]
      · -- Case 3: A = 2*a0 + 1, B = 2*b0 + 1
        have ha' : A = 2 * a0 + 1 := by omega
        have hb' : B = 2 * b0 + 1 := by omega
        subst ha'; subst hb'
        rw [show 2 * a0 + 1 + (2 * b0 + 1) = 2 * (a0 + b0 + 1) by omega,
          choose_two_mul_add_one_eq_zero]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hj' : j = 2 * k := by omega
          subst hj'
          by_cases hkb : k ≤ b0
          · have h1 : 2 * b0 + 1 - 1 - 2 * k = 2 * (b0 - k) := by omega
            have h2 : 2 * a0 + 1 - 2 * (2 * k) = 2 * (a0 - 2 * k) + 1 := by omega
            rw [h1, h2, choose_two_mul_add_one_eq_zero, zero_mul]
          · have h1 : 2 * b0 + 1 - 1 - 2 * k = 0 := by omega
            have h2 : 0 < 2 * a0 + 1 - 2 * (2 * k) := by omega
            rw [h1, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_mul]
        · rw [show j = 2 * k + 1 by omega, choose_two_mul_add_one_eq_zero, mul_zero]

/-! ### Part 2: Convolution Algebra on `MilnorDual →ₗ[ZMod 2] ZMod 2` -/

private structure MilnorConv where
  toLinearMap : MilnorDual →ₗ[ZMod 2] ZMod 2

private theorem MilnorConv.ext {f g : MilnorConv} (h : ∀ p, f.toLinearMap p = g.toLinearMap p) :
    f = g := by
  cases f; cases g; congr; exact LinearMap.ext h

private noncomputable def evalConvPair (f g : MilnorConv) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun p₁ p₂ => f.toLinearMap p₁ * g.toLinearMap p₂)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

@[simp]
private theorem evalConvPair_tmul (f g : MilnorConv) (p₁ p₂ : MilnorDual) :
    evalConvPair f g (p₁ ⊗ₜ[ZMod 2] p₂) = f.toLinearMap p₁ * g.toLinearMap p₂ := rfl

private theorem milnorComul_left_counit :
    (Algebra.TensorProduct.lid (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul) =
    AlgHom.id (ZMod 2) MilnorDual := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  rw [Finset.sum_eq_single (k : ℕ)]
  · rw [Nat.sub_self, xi_zero, one_pow, map_one, xi_pos k.pos,
      Algebra.TensorProduct.lid_tmul, one_smul]
    exact congrArg MvPolynomial.X (Subtype.ext rfl)
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hpos : 0 < (k : ℕ) - i := by omega
    rw [xi_pos hpos, map_pow, milnorCounit_xi_pos, zero_pow (pow_ne_zero i (by decide)),
      Algebra.TensorProduct.lid_tmul, zero_smul]
  · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega

private theorem milnorComul_right_counit :
    (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit).comp milnorComul) =
    AlgHom.id (ZMod 2) MilnorDual := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, pow_zero, pow_one, xi_zero, map_one, xi_pos k.pos,
      Algebra.TensorProduct.rid_tmul, one_smul]
    exact congrArg MvPolynomial.X (Subtype.ext rfl)
  · intro i hi hne
    have hpos : 0 < i := Nat.pos_of_ne_zero hne
    rw [xi_pos hpos, milnorCounit_xi_pos, Algebra.TensorProduct.rid_tmul, zero_smul]
  · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega

private noncomputable instance : Zero MilnorConv := ⟨⟨0⟩⟩
private noncomputable instance : One MilnorConv := ⟨⟨milnorCounit.toLinearMap⟩⟩
private noncomputable instance : Add MilnorConv := ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap⟩⟩
private noncomputable instance : Neg MilnorConv := ⟨fun f => ⟨-f.toLinearMap⟩⟩
private noncomputable instance : Sub MilnorConv := ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap⟩⟩
private noncomputable instance : SMul (ZMod 2) MilnorConv := ⟨fun r f => ⟨r • f.toLinearMap⟩⟩
private noncomputable instance : Mul MilnorConv :=
  ⟨fun f g => ⟨(evalConvPair f g).comp milnorComul.toLinearMap⟩⟩

private theorem conv_one_mul (f : MilnorConv) : (1 : MilnorConv) * f = f := by
  apply MilnorConv.ext; intro p
  have hc := AlgHom.congr_fun milnorComul_left_counit p
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hc
  change evalConvPair 1 f (milnorComul p) = f.toLinearMap p
  conv_rhs => rw [← hc]
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [evalConvPair_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, Algebra.TensorProduct.lid_tmul,
      LinearMap.map_smul, smul_eq_mul]
    rfl
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem conv_mul_one (f : MilnorConv) : f * (1 : MilnorConv) = f := by
  apply MilnorConv.ext; intro p
  have hc := AlgHom.congr_fun milnorComul_right_counit p
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hc
  change evalConvPair f 1 (milnorComul p) = f.toLinearMap p
  conv_rhs => rw [← hc]
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [evalConvPair_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, Algebra.TensorProduct.rid_tmul,
      LinearMap.map_smul, smul_eq_mul]
    exact mul_comm _ _
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem conv_mul_assoc (f g h : MilnorConv) : (f * g) * h = f * (g * h) := by
  apply MilnorConv.ext; intro p
  have hco := AlgHom.congr_fun milnorComul_coassoc p
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe] at hco
  let eval3 : TensorProduct (ZMod 2) MilnorDual (TensorProduct (ZMod 2) MilnorDual MilnorDual) →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift
      (LinearMap.mk₂ (ZMod 2) (fun a u => f.toLinearMap a * evalConvPair g h u)
        (fun _ _ _ => by simp [add_mul])
        (fun _ _ _ => by simp; ring)
        (fun _ _ _ => by simp [mul_add])
        (fun _ _ _ => by simp; ring))
  have hL : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      evalConvPair (f * g) h t =
        eval3 ((Algebra.TensorProduct.assoc (ZMod 2) MilnorDual MilnorDual MilnorDual)
          ((Algebra.TensorProduct.map milnorComul (AlgHom.id (ZMod 2) MilnorDual)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [evalConvPair_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change evalConvPair f g (milnorComul a) * h.toLinearMap c = _
      generalize milnorComul a = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        simp only [evalConvPair_tmul, Algebra.TensorProduct.assoc_tmul]
        change (f.toLinearMap a₁ * g.toLinearMap a₂) * h.toLinearMap c =
          f.toLinearMap a₁ * (g.toLinearMap a₂ * h.toLinearMap c)
        ring
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [map_add, add_mul, TensorProduct.add_tmul, ih₁, ih₂]
    | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hR : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      evalConvPair f (g * h) t =
        eval3 ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorComul) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [evalConvPair_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl
    | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  change evalConvPair (f * g) h (milnorComul p) = evalConvPair f (g * h) (milnorComul p)
  rw [hL, hR, ← hco]

private theorem conv_left_distrib (f g h : MilnorConv) : f * (g + h) = f * g + f * h := by
  apply MilnorConv.ext; intro p
  change evalConvPair f (g + h) (milnorComul p) =
    evalConvPair f g (milnorComul p) + evalConvPair f h (milnorComul p)
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [evalConvPair_tmul]
    change f.toLinearMap a * (g.toLinearMap b + h.toLinearMap b) = _
    ring
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring

private theorem conv_right_distrib (f g h : MilnorConv) : (f + g) * h = f * h + g * h := by
  apply MilnorConv.ext; intro p
  change evalConvPair (f + g) h (milnorComul p) =
    evalConvPair f h (milnorComul p) + evalConvPair g h (milnorComul p)
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [evalConvPair_tmul]
    change (f.toLinearMap a + g.toLinearMap a) * h.toLinearMap b = _
    ring
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring

private theorem conv_zero_mul (f : MilnorConv) : (0 : MilnorConv) * f = 0 := by
  apply MilnorConv.ext; intro p
  change evalConvPair 0 f (milnorComul p) = 0
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [evalConvPair_tmul]; change 0 * _ = 0; simp
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]

private theorem conv_mul_zero (f : MilnorConv) : f * (0 : MilnorConv) = 0 := by
  apply MilnorConv.ext; intro p
  change evalConvPair f 0 (milnorComul p) = 0
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [evalConvPair_tmul]; change _ * 0 = 0; simp
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]

private noncomputable instance : Ring MilnorConv where
  add_assoc _ _ _ := MilnorConv.ext fun _ => add_assoc _ _ _
  zero_add _ := MilnorConv.ext fun _ => zero_add _
  add_zero _ := MilnorConv.ext fun _ => add_zero _
  add_comm _ _ := MilnorConv.ext fun _ => add_comm _ _
  neg_add_cancel _ := MilnorConv.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := MilnorConv.ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := conv_mul_assoc
  one_mul := conv_one_mul
  mul_one := conv_mul_one
  left_distrib := conv_left_distrib
  right_distrib := conv_right_distrib
  zero_mul := conv_zero_mul
  mul_zero := conv_mul_zero

private noncomputable def convAlgebraMap : ZMod 2 →+* MilnorConv where
  toFun r := r • (1 : MilnorConv)
  map_one' := MilnorConv.ext fun p => by
    change (1 : ZMod 2) * milnorCounit p = milnorCounit p
    exact one_mul _
  map_mul' r s := by
    apply MilnorConv.ext; intro p
    change ((r * s) • (1 : MilnorConv)).toLinearMap p =
      ((r • (1 : MilnorConv)) * (s • (1 : MilnorConv))).toLinearMap p
    symm
    change evalConvPair (r • 1) (s • 1) (milnorComul p) = (r * s) * milnorCounit p
    have h1 : evalConvPair (r • 1) (s • 1) (milnorComul p) =
        (r * s) * evalConvPair 1 1 (milnorComul p) := by
      generalize milnorComul p = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [evalConvPair_tmul]
        change (r * milnorCounit a) * (s * milnorCounit b) =
          (r * s) * (milnorCounit a * milnorCounit b)
        ring
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
    rw [h1]
    have h11 : evalConvPair 1 1 (milnorComul p) = milnorCounit p :=
      congrArg (fun x => x.toLinearMap p) (conv_one_mul (1 : MilnorConv))
    rw [h11]
  map_zero' := MilnorConv.ext fun p => by
    change (0 : ZMod 2) * milnorCounit p = 0
    simp
  map_add' r s := MilnorConv.ext fun _ => add_smul r s _

private noncomputable instance : Algebra (ZMod 2) MilnorConv where
  algebraMap := convAlgebraMap
  commutes' r f := by
    apply MilnorConv.ext; intro p
    have hL : (convAlgebraMap r * f).toLinearMap p = r * f.toLinearMap p := by
      have h1 : evalConvPair (r • 1) f (milnorComul p) = r * evalConvPair 1 f (milnorComul p) := by
        generalize milnorComul p = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [evalConvPair_tmul]
          change (r * milnorCounit a) * f.toLinearMap b = r * (milnorCounit a * f.toLinearMap b)
          ring
        | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
      dsimp only [convAlgebraMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change evalConvPair (r • 1) f (milnorComul p) = _
      rw [h1]
      exact congrArg (r * ·) (congrArg (fun x => x.toLinearMap p) (conv_one_mul f))
    have hR : (f * convAlgebraMap r).toLinearMap p = r * f.toLinearMap p := by
      have h1 : evalConvPair f (r • 1) (milnorComul p) = r * evalConvPair f 1 (milnorComul p) := by
        generalize milnorComul p = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [evalConvPair_tmul]
          change f.toLinearMap a * (r * milnorCounit b) = r * (f.toLinearMap a * milnorCounit b)
          ring
        | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
      dsimp only [convAlgebraMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change evalConvPair f (r • 1) (milnorComul p) = _
      rw [h1]
      exact congrArg (r * ·) (congrArg (fun x => x.toLinearMap p) (conv_mul_one f))
    rw [hL, hR]
  smul_def' r f := by
    apply MilnorConv.ext; intro p
    dsimp only [convAlgebraMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    change r * f.toLinearMap p = evalConvPair (r • 1) f (milnorComul p)
    have h1 : evalConvPair (r • 1) f (milnorComul p) = r * evalConvPair 1 f (milnorComul p) := by
      generalize milnorComul p = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [evalConvPair_tmul]
        change (r * milnorCounit a) * f.toLinearMap b = r * (milnorCounit a * f.toLinearMap b)
        ring
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
    rw [h1]
    exact (congrArg (r * ·) (congrArg (fun x => x.toLinearMap p) (conv_one_mul f))).symm

private theorem x_pow_eq_monomial {σ R : Type*} [CommSemiring R] (i : σ) (n : ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R) ^ n = MvPolynomial.monomial (Finsupp.single i n) 1 := by
  induction n with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ n ih =>
    rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]

/-! ### Part 3: Generator Functionals `sqConv k` and the Two-Variable Map `Φ` -/

private noncomputable def sqConv (k : ℕ) : MilnorConv :=
  ⟨MvPolynomial.lcoeff (ZMod 2) (Finsupp.single (1 : ℕ+) k)⟩

private theorem sqConv_zero : sqConv 0 = 1 := by
  apply MilnorConv.ext; intro p
  change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 0) p = milnorCounit p
  rw [Finsupp.single_zero]
  induction p using MvPolynomial.induction_on' with
  | h1 m r =>
    simp only [MvPolynomial.coeff_monomial, milnorCounit, MvPolynomial.aeval_monomial]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
      have hprod : (m.prod fun a b => (0 : ZMod 2) ^ b) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (zero_pow hk)
      rw [hprod, mul_zero]
  | h2 p q ihp ihq => simp only [MvPolynomial.coeff_add, map_add, ihp, ihq]

private abbrev Poly2 : Type := MvPolynomial (Fin 2) (ZMod 2)

private noncomputable def evalVar (idx : Fin 2) : MilnorDual →ₐ[ZMod 2] Poly2 :=
  MvPolynomial.aeval (fun k : ℕ+ => if k = 1 then MvPolynomial.X idx else 0)

private theorem evalVar_monomial (idx : Fin 2) (m : ℕ+ →₀ ℕ) :
    evalVar idx (MvPolynomial.monomial m 1) =
      if m = Finsupp.single (1 : ℕ+) (m 1) then (MvPolynomial.X idx) ^ (m 1) else 0 := by
  simp only [evalVar, MvPolynomial.aeval_monomial, map_one, one_mul]
  by_cases hm : m = Finsupp.single (1 : ℕ+) (m 1)
  · rw [if_pos hm]
    conv_lhs => rw [hm]
    rw [Finsupp.prod_single_index (by simp)]
    simp
  · rw [if_neg hm]
    have hex : ∃ k : ℕ+, k ≠ 1 ∧ m k ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hm
      ext k
      by_cases hk : k = 1
      · subst hk; simp
      · rw [hall k hk, Finsupp.single_eq_of_ne (Ne.symm hk)]
    rcases hex with ⟨k, hk1, hmk⟩
    rw [Finsupp.prod]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmk) (by simp [hk1, zero_pow hmk])

private theorem coeff_evalVar_mul (p₁ p₂ : MilnorDual) (a b : ℕ) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      (evalVar 0 p₁ * evalVar 1 p₂) =
    (sqConv a).toLinearMap p₁ * (sqConv b).toLinearMap p₂ := by
  induction p₁ using MvPolynomial.induction_on' with
  | h1 m₁ r₁ =>
    induction p₂ using MvPolynomial.induction_on' with
    | h1 m₂ r₂ =>
      have h1 : MvPolynomial.monomial m₁ r₁ = r₁ • MvPolynomial.monomial m₁ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have h2 : MvPolynomial.monomial m₂ r₂ = r₂ • MvPolynomial.monomial m₂ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, h2, map_smul, map_smul, LinearMap.map_smul, LinearMap.map_smul,
        evalVar_monomial, evalVar_monomial]
      change MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
          ((r₁ • if m₁ = Finsupp.single 1 (m₁ 1) then MvPolynomial.X 0 ^ m₁ 1 else 0) *
            (r₂ • if m₂ = Finsupp.single 1 (m₂ 1) then MvPolynomial.X 1 ^ m₂ 1 else 0)) =
        (r₁ * MvPolynomial.coeff (Finsupp.single (1 : ℕ+) a) (MvPolynomial.monomial m₁ 1)) *
        (r₂ * MvPolynomial.coeff (Finsupp.single (1 : ℕ+) b) (MvPolynomial.monomial m₂ 1))
      simp only [MvPolynomial.coeff_monomial]
      by_cases hm1 : m₁ = Finsupp.single (1 : ℕ+) (m₁ 1) <;>
      by_cases hm2 : m₂ = Finsupp.single (1 : ℕ+) (m₂ 1)
      · rw [if_pos hm1, if_pos hm2]
        have hmon :
            (r₁ • (MvPolynomial.X (0 : Fin 2) : Poly2) ^ m₁ 1) *
              (r₂ • (MvPolynomial.X (1 : Fin 2) : Poly2) ^ m₂ 1) =
            MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (m₁ 1) + Finsupp.single (1 : Fin 2) (m₂ 1))
              (r₁ * r₂) := by
          rw [smul_mul_smul_comm, x_pow_eq_monomial, x_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
        have heq1 : (m₁ = Finsupp.single (1 : ℕ+) a) ↔ (m₁ 1 = a) := by
          constructor
          · intro h; rw [h, Finsupp.single_eq_same]
          · intro h; rw [hm1, h]
        have heq2 : (m₂ = Finsupp.single (1 : ℕ+) b) ↔ (m₂ 1 = b) := by
          constructor
          · intro h; rw [h, Finsupp.single_eq_same]
          · intro h; rw [hm2, h]
        have heq12 :
            (Finsupp.single (0 : Fin 2) (m₁ 1) + Finsupp.single (1 : Fin 2) (m₂ 1) =
              Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) ↔
            (m₁ 1 = a ∧ m₂ 1 = b) := by
          constructor
          · intro h
            have h0 := Finsupp.ext_iff.mp h 0
            have h1 := Finsupp.ext_iff.mp h 1
            simp at h0 h1
            exact ⟨h0, h1⟩
          · rintro ⟨h0, h1⟩; rw [h0, h1]
        by_cases ha : m₁ 1 = a <;> by_cases hb : m₂ 1 = b
        · rw [if_pos (heq12.mpr ⟨ha, hb⟩), if_pos (heq1.mpr ha), if_pos (heq2.mpr hb)]
          ring
        · rw [if_neg (by rw [heq12]; tauto), if_pos (heq1.mpr ha), if_neg (by rw [heq2]; exact hb)]
          ring
        · rw [if_neg (by rw [heq12]; tauto), if_neg (by rw [heq1]; exact ha)]
          ring
        · rw [if_neg (by rw [heq12]; tauto), if_neg (by rw [heq1]; exact ha)]
          ring
      · rw [if_neg hm2, smul_zero, mul_zero, MvPolynomial.coeff_zero]
        have hne : m₂ ≠ Finsupp.single (1 : ℕ+) b := by
          intro h; apply hm2; rw [h, Finsupp.single_eq_same]
        rw [if_neg hne]; ring
      · rw [if_neg hm1, smul_zero, zero_mul, MvPolynomial.coeff_zero]
        have hne : m₁ ≠ Finsupp.single (1 : ℕ+) a := by
          intro h; apply hm1; rw [h, Finsupp.single_eq_same]
        rw [if_neg hne]; ring
      · rw [if_neg hm1, smul_zero, zero_mul, MvPolynomial.coeff_zero]
        have hne : m₁ ≠ Finsupp.single (1 : ℕ+) a := by
          intro h; apply hm1; rw [h, Finsupp.single_eq_same]
        rw [if_neg hne]; ring
    | h2 p q ihp ihq =>
      simp only [map_add, mul_add, MvPolynomial.coeff_add, ihp, ihq]
  | h2 p q ihp ihq =>
    simp only [map_add, add_mul, MvPolynomial.coeff_add, ihp, ihq]

private noncomputable def phi : MilnorDual →ₐ[ZMod 2] Poly2 :=
  (Algebra.TensorProduct.lift (evalVar 0) (evalVar 1) (fun _ _ => Commute.all _ _)).comp milnorComul

private theorem sqConv_mul_eq_coeff_phi (a b : ℕ) (p : MilnorDual) :
    (sqConv a * sqConv b).toLinearMap p =
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) (phi p) := by
  change evalConvPair (sqConv a) (sqConv b) (milnorComul p) =
    MvPolynomial.coeff _
      ((Algebra.TensorProduct.lift (evalVar 0) (evalVar 1) (fun _ _ => Commute.all _ _))
        (milnorComul p))
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ p₂ =>
    simp only [evalConvPair_tmul, Algebra.TensorProduct.lift_tmul]
    exact (coeff_evalVar_mul p₁ p₂ a b).symm
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, MvPolynomial.coeff_add, ih₁, ih₂]

private theorem phi_X (k : ℕ+) :
    phi (MvPolynomial.X k) =
      if (k : ℕ) = 1 then MvPolynomial.X 0 + MvPolynomial.X 1
      else if (k : ℕ) = 2 then MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
      else 0 := by
  simp only [phi, AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.lift_tmul]
  have heval_xi : ∀ (idx : Fin 2) (r : ℕ),
      evalVar idx (xi r) = if r = 0 then 1 else if r = 1 then MvPolynomial.X idx else 0 := by
    intro idx r
    cases r with
    | zero => simp [xi_zero]
    | succ r =>
      rw [xi_pos (Nat.succ_pos r)]
      simp only [evalVar, MvPolynomial.aeval_X]
      cases r with
      | zero => simp
      | succ r =>
        have hne : (⟨r + 2, by omega⟩ : ℕ+) ≠ 1 := by
          intro h; have := congrArg PNat.val h; simp at this
        simp [hne]
  rcases k with ⟨kv, hkv⟩
  change (∑ i ∈ Finset.range (kv + 1),
      evalVar 0 (xi (kv - i) ^ 2 ^ i) * evalVar 1 (xi i)) = _
  match kv with
  | 1 =>
    simp [Finset.sum_range_succ, heval_xi]
  | 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [PNat.mk_coe, Nat.reduceSub, Nat.sub_self, zero_add, map_pow, heval_xi, pow_zero,
      pow_one, one_pow, Nat.reduceEqDiff, ite_true, ite_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, one_ne_zero, zero_pow (by decide : (2 : ℕ) ^ 0 ≠ 0),
      mul_zero, zero_mul, add_zero]
  | kv + 3 =>
    trans (0 : Poly2)
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_pow, heval_xi, heval_xi]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp
        · simp [hi0, hi1]
    · simp

private theorem coeff_phi_monomial_active (m n a b : ℕ) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : Poly2) ^ m *
        (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) : Poly2) ^ n) =
    if a + b = m + 3 * n ∧ 2 * n ≤ a ∧ n ≤ b then (Nat.choose m (a - 2 * n) : ZMod 2) else 0 := by
  rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
        (MvPolynomial.X (0 : Fin 2) ^ r * MvPolynomial.X (1 : Fin 2) ^ (m - r) *
          (Nat.choose m r : Poly2) *
          (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2)) ^ n) =
      if 2 * n + r = a ∧ n + (m - r) = b then (Nat.choose m r : ZMod 2) else 0 := by
    intro r _
    have hpoly :
        (MvPolynomial.X (0 : Fin 2) : Poly2) ^ r * MvPolynomial.X (1 : Fin 2) ^ (m - r) *
          (Nat.choose m r : Poly2) *
          (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2)) ^ n =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (2 * n + r) + Finsupp.single (1 : Fin 2) (n + (m - r)))
          (Nat.choose m r : ZMod 2) := by
      rw [mul_pow, ← pow_mul]
      have h1 :
          (MvPolynomial.X (0 : Fin 2) : Poly2) ^ r * MvPolynomial.X (1 : Fin 2) ^ (m - r) *
            (Nat.choose m r : Poly2) *
            (MvPolynomial.X (0 : Fin 2) ^ (2 * n) * MvPolynomial.X (1 : Fin 2) ^ n) =
          (Nat.choose m r : ZMod 2) •
            ((MvPolynomial.X (0 : Fin 2) : Poly2) ^ (2 * n + r) *
              MvPolynomial.X (1 : Fin 2) ^ (n + (m - r))) := by
        rw [Algebra.smul_def, map_natCast, pow_add, pow_add]
        ring
      rw [h1, x_pow_eq_monomial, x_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hpoly, MvPolynomial.coeff_monomial]
    have heq :
        (Finsupp.single (0 : Fin 2) (2 * n + r) + Finsupp.single (1 : Fin 2) (n + (m - r)) =
          Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) ↔
        (2 * n + r = a ∧ n + (m - r) = b) := by
      constructor
      · intro h
        have h0 := Finsupp.ext_iff.mp h 0
        have h1 := Finsupp.ext_iff.mp h 1
        simp at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩; rw [h0, h1]
    by_cases h : 2 * n + r = a ∧ n + (m - r) = b
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (by rw [heq]; exact h), if_neg h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : a + b = m + 3 * n ∧ 2 * n ≤ a ∧ n ≤ b
  · rw [if_pos hcond]
    rw [Finset.sum_eq_single (a - 2 * n)]
    · rw [if_pos (by omega)]
    · intro r hr hne
      rw [if_neg (by omega)]
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_range]; omega
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    rw [if_neg]
    intro h
    apply hcond
    omega

private theorem sqConv_adem {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
    sqConv a * sqConv b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (sqConv (a + b - c) * sqConv c)) := by
  apply MilnorConv.ext; intro p
  have hsum_eval : ∀ (s : Finset ℕ) (g : ℕ → MilnorConv) (q : MilnorDual),
      (∑ c ∈ s, g c).toLinearMap q = ∑ c ∈ s, (g c).toLinearMap q := by
    intro s g q
    classical
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      change (g x).toLinearMap q + (∑ c ∈ s, g c).toLinearMap q = _
      rw [ih]
  rw [hsum_eval]
  induction p using MvPolynomial.induction_on' with
  | h1 mu r =>
    have hsmul : ∀ (f : MilnorConv), f.toLinearMap (MvPolynomial.monomial mu r) =
        r * f.toLinearMap (MvPolynomial.monomial mu 1) := by
      intro f
      have h1 : MvPolynomial.monomial mu r = r • MvPolynomial.monomial mu 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, LinearMap.map_smul, smul_eq_mul]
    rw [hsmul]
    have hR : (∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
          (sqConv (a + b - c) * sqConv c)).toLinearMap (MvPolynomial.monomial mu r)) =
      r * ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
          (sqConv (a + b - c) * sqConv c).toLinearMap (MvPolynomial.monomial mu 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      change (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
          (sqConv (a + b - c) * sqConv c).toLinearMap (MvPolynomial.monomial mu r) = _
      rw [hsmul]
      ring
    rw [hR]
    congr 1
    simp only [sqConv_mul_eq_coeff_phi]
    by_cases hhigh : ∃ k : ℕ+, 3 ≤ (k : ℕ) ∧ mu k ≠ 0
    · rcases hhigh with ⟨k, hk3, hmuk⟩
      have hphi0 : phi (MvPolynomial.monomial mu 1) = 0 := by
        rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul, Finsupp.prod, map_prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmuk) ?_
        rw [map_pow, phi_X]
        have hk1 : (k : ℕ) ≠ 1 := by omega
        have hk2 : (k : ℕ) ≠ 2 := by omega
        simp [hk1, hk2, zero_pow hmuk]
      simp [hphi0]
    · push_neg at hhigh
      let two : ℕ+ := ⟨2, by omega⟩
      let m : ℕ := mu (1 : ℕ+)
      let n : ℕ := mu two
      have hphi_eq : phi (MvPolynomial.monomial mu 1) =
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : Poly2) ^ m *
            (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) : Poly2) ^ n := by
        have h12 : (1 : ℕ+) ≠ two := fun h => by
          have := congrArg PNat.val h
          simp [two] at this
        have hmu_eq : mu = Finsupp.single (1 : ℕ+) m + Finsupp.single two n := by
          ext k
          simp only [Finsupp.coe_add, Pi.add_apply]
          by_cases hk1 : k = 1
          · subst hk1
            rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12.symm, add_zero]
          · by_cases hk2 : k = two
            · subst hk2
              rw [Finsupp.single_eq_of_ne h12, Finsupp.single_eq_same, zero_add]
            · have hk3 : 3 ≤ (k : ℕ) := by
                have hne1 : (k : ℕ) ≠ 1 := fun h => hk1 (Subtype.ext h)
                have hne2 : (k : ℕ) ≠ 2 := fun h => hk2 (Subtype.ext h)
                have hpos := k.pos
                omega
              rw [Finsupp.single_eq_of_ne (Ne.symm hk1), Finsupp.single_eq_of_ne (Ne.symm hk2),
                hhigh k hk3, add_zero]
        have hmon_prod : MvPolynomial.monomial mu (1 : ZMod 2) =
            MvPolynomial.X (1 : ℕ+) ^ m * MvPolynomial.X two ^ n := by
          rw [hmu_eq, x_pow_eq_monomial, x_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        rw [hmon_prod, map_mul, map_pow, map_pow, phi_X, phi_X]
        simp [two]
      rw [hphi_eq, coeff_phi_monomial_active]
      have hR_coeff :
          (∑ c ∈ Finset.range (a / 2 + 1),
            (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
              MvPolynomial.coeff
                (Finsupp.single (0 : Fin 2) (a + b - c) + Finsupp.single (1 : Fin 2) c)
                ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : Poly2) ^ m *
                  (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) : Poly2) ^ n)) =
          ∑ c ∈ Finset.range (a / 2 + 1),
            (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
              (if a + b - c + c = m + 3 * n ∧ 2 * n ≤ a + b - c ∧ n ≤ c then
                (Nat.choose m (a + b - c - 2 * n) : ZMod 2)
              else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [coeff_phi_monomial_active]
      rw [hR_coeff]
      by_cases hdeg : a + b = m + 3 * n
      · by_cases hna : 2 * n ≤ a
        · have hnb : n < b := by omega
          rw [if_pos ⟨hdeg, hna, Nat.le_of_lt hnb⟩]
          let A : ℕ := a - 2 * n
          let B : ℕ := b - n
          have hAB_sum : A + B = m := by omega
          have hB1 : 1 ≤ B := by omega
          have hAB_lt : A < 2 * B := by omega
          have hbi := adem_binom_zmod2 (A + B) A B rfl hB1 hAB_lt
          rw [hAB_sum] at hbi
          rw [hbi]
          refine Finset.sum_bij_ne_zero (fun j _ _ => n + j) ?_ ?_ ?_ ?_
          · intro j hj _
            dsimp only; rw [Finset.mem_range] at hj ⊢; omega
          · intro j1 _ _ j2 _ _ h
            dsimp only at h; omega
          · intro c hc hne
            rw [Finset.mem_range] at hc
            by_cases hcn : n ≤ c
            · refine ⟨c - n, ?_, ?_, by dsimp only; omega⟩
              · rw [Finset.mem_range]; omega
              · intro hzero
                apply hne
                rw [if_pos (by omega)]
                have h1 : b - c - 1 = B - 1 - (c - n) := by omega
                have h2 : a - 2 * c = A - 2 * (c - n) := by omega
                have h3 : a + b - c - 2 * n = m - (c - n) := by omega
                rw [h1, h2, h3, Nat.choose_symm (by omega)]
                exact hzero
            · exfalso; apply hne
              rw [if_neg (by omega), mul_zero]
          · intro j hj _
            dsimp only
            rw [Finset.mem_range] at hj
            rw [if_pos (by omega)]
            have h1 : b - (n + j) - 1 = B - 1 - j := by omega
            have h2 : a - 2 * (n + j) = A - 2 * j := by omega
            have h3 : a + b - (n + j) - 2 * n = m - j := by omega
            rw [h1, h2, h3, Nat.choose_symm (by omega)]
        · rw [if_neg (by tauto)]
          symm
          apply Finset.sum_eq_zero
          intro c hc
          rw [Finset.mem_range] at hc
          rw [if_neg (by omega), mul_zero]
      · rw [if_neg (by tauto)]
        symm
        apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.mem_range] at hc
        rw [if_neg (by omega), mul_zero]
  | h2 p q ihp ihq =>
    simp only [map_add, Finset.sum_add_distrib, ihp, ihq]

/-! ### Part 4: Lifting to `SteenrodAlgebra →ₐ[ZMod 2] MilnorConv` and Verifying `MilnorPairingProps` -/

private noncomputable def steenrodToConv : SteenrodAlgebra →ₐ[ZMod 2] MilnorConv :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) sqConv, by
      intro x y hrel
      cases hrel with
      | sq_zero =>
        simp only [FreeAlgebra.lift_ι_apply, map_one]
        exact sqConv_zero
      | adem a b ha hab =>
        simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
        exact sqConv_adem ha hab⟩

@[simp]
private theorem steenrodToConv_sq (k : ℕ) : steenrodToConv (sq k) = sqConv k := by
  dsimp only [steenrodToConv, HopfInvariantOne.Specs.SteenrodAlgebra.sq]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

private noncomputable def milnorPairing :
    MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2 where
  toFun p :=
    { toFun := fun a => (steenrodToConv a).toLinearMap p
      map_add' := fun a b => by
        dsimp only
        rw [map_add]; rfl
      map_smul' := fun r a => by
        dsimp only
        rw [map_smul]; rfl }
  map_add' p q := by
    apply LinearMap.ext; intro a
    exact LinearMap.map_add (steenrodToConv a).toLinearMap p q
  map_smul' r p := by
    apply LinearMap.ext; intro a
    exact LinearMap.map_smul (steenrodToConv a).toLinearMap r p

private theorem milnorPairing_coprod (p : MilnorDual) (a b : SteenrodAlgebra) :
    milnorPairing p (a * b) = evalTensorPairing milnorPairing a b (milnorComul p) := by
  change (steenrodToConv (a * b)).toLinearMap p = _
  rw [map_mul]
  change evalConvPair (steenrodToConv a) (steenrodToConv b) (milnorComul p) =
    evalTensorPairing milnorPairing a b (milnorComul p)
  generalize milnorComul p = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ p₂ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem milnorPairing_sq (p : MilnorDual) (k : ℕ) :
    milnorPairing p (sq k) = MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) p := by
  simp only [milnorPairing, LinearMap.coe_mk, AddHom.coe_mk, steenrodToConv_sq, sqConv,
    MvPolynomial.lcoeff_apply]

private theorem milnorPairing_sq_prod (p q : MilnorDual) (k : ℕ) :
    milnorPairing (p * q) (sq k) =
      ∑ i ∈ Finset.range (k + 1), milnorPairing p (sq i) * milnorPairing q (sq (k - i)) := by
  simp only [milnorPairing_sq]
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun i _ => (Finsupp.single (1 : ℕ+) i, Finsupp.single (1 : ℕ+) (k - i)))
    ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add, Nat.add_sub_of_le (by omega)]
  · intro i₁ _ i₂ _ h
    have h1 := congrArg (fun x => x.1 (1 : ℕ+)) h
    simpa using h1
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h1 : x.1 (1 : ℕ+) + x.2 (1 : ℕ+) = k := by
      have := Finsupp.ext_iff.mp hx (1 : ℕ+)
      simpa using this
    have hx1 : x.1 = Finsupp.single (1 : ℕ+) (x.1 (1 : ℕ+)) := by
      ext r
      by_cases hr : r = 1
      · subst hr; simp
      · have hsum : x.1 r + x.2 r = 0 := by
          have := Finsupp.ext_iff.mp hx r
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hr)] at this
          exact this
        rw [Finsupp.single_eq_of_ne (Ne.symm hr)]
        omega
    have hx2 : x.2 = Finsupp.single (1 : ℕ+) (k - x.1 (1 : ℕ+)) := by
      ext r
      by_cases hr : r = 1
      · subst hr; simp; omega
      · have hsum : x.1 r + x.2 r = 0 := by
          have := Finsupp.ext_iff.mp hx r
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hr)] at this
          exact this
        rw [Finsupp.single_eq_of_ne (Ne.symm hr)]
        omega
    refine ⟨x.1 (1 : ℕ+), ?_, Prod.ext hx1.symm hx2.symm⟩
    rw [Finset.mem_range]; omega
  · intro i _; rfl

private theorem milnorPairing_monomial_sq (m : ℕ+ →₀ ℕ) (k : ℕ) :
    milnorPairing (MvPolynomial.monomial m 1) (sq k) =
      if m = Finsupp.single (1 : ℕ+) k then 1 else 0 := by
  rw [milnorPairing_sq, MvPolynomial.coeff_monomial]

/-! ### Part 5: Degree Orthogonality (`graded`) -/

private theorem milnorComul_weighted_homog_aux :
    ∀ (m : ℕ) (p : MilnorDual), p ∈ milnorDegreePiece m →
      milnorComul p ∈ Submodule.span (ZMod 2)
        { t : TensorProduct (ZMod 2) MilnorDual MilnorDual |
          ∃ m₁ m₂ : ℕ, m₁ + m₂ = m ∧
            ∃ p₁ ∈ milnorDegreePiece m₁, ∃ p₂ ∈ milnorDegreePiece m₂,
              t = p₁ ⊗ₜ[ZMod 2] p₂ } := by
  have hxi : ∀ (r : ℕ), xi r ∈ milnorDegreePiece (2 ^ r - 1) := by
    intro r
    cases r with
    | zero =>
      simp only [xi_zero, pow_zero, Nat.sub_self]
      exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
    | succ r =>
      rw [xi_pos (Nat.succ_pos r)]
      exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg ⟨r + 1, Nat.succ_pos r⟩
  have hmon_mul : ∀ {m₁ m₂ : ℕ} {t₁ t₂ : TensorProduct (ZMod 2) MilnorDual MilnorDual},
      t₁ ∈ Submodule.span (ZMod 2)
        { t | ∃ a b : ℕ, a + b = m₁ ∧ ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
            t = p₁ ⊗ₜ[ZMod 2] p₂ } →
      t₂ ∈ Submodule.span (ZMod 2)
        { t | ∃ a b : ℕ, a + b = m₂ ∧ ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
            t = p₁ ⊗ₜ[ZMod 2] p₂ } →
      t₁ * t₂ ∈ Submodule.span (ZMod 2)
        { t | ∃ a b : ℕ, a + b = m₁ + m₂ ∧ ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
            t = p₁ ⊗ₜ[ZMod 2] p₂ } := by
    intro m₁ m₂ t₁ t₂ ht₁ ht₂
    induction ht₁ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a₁, b₁, hab₁, p₁, hp₁, q₁, hq₁, rfl⟩
      induction ht₂ using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a₂, b₂, hab₂, p₂, hp₂, q₂, hq₂, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, by omega,
          p₁ * p₂, MvPolynomial.IsWeightedHomogeneous.mul hp₁ hp₂,
          q₁ * q₂, MvPolynomial.IsWeightedHomogeneous.mul hq₁ hq₂, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  have hX : ∀ k : ℕ+,
      milnorComul (MvPolynomial.X k) ∈ Submodule.span (ZMod 2)
        { t | ∃ a b : ℕ, a + b = milnorVarDeg k ∧
            ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
              t = p₁ ⊗ₜ[ZMod 2] p₂ } := by
    intro k
    simp only [milnorComul, MvPolynomial.aeval_X]
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mem_range] at hi
    refine Submodule.subset_span
      ⟨2 ^ i • (2 ^ ((k : ℕ) - i) - 1), 2 ^ i - 1, ?_,
        xi ((k : ℕ) - i) ^ (2 ^ i), MvPolynomial.IsWeightedHomogeneous.pow (hxi _) _,
        xi i, hxi i, rfl⟩
    have hpow : 2 ^ i * 2 ^ ((k : ℕ) - i) = 2 ^ (k : ℕ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h3 : 2 ^ i ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [milnorVarDeg, smul_eq_mul]
    rw [Nat.mul_sub_left_distrib, mul_one, hpow]
    omega
  have hmon : ∀ (d : ℕ+ →₀ ℕ),
      milnorComul (MvPolynomial.monomial d 1) ∈ Submodule.span (ZMod 2)
        { t | ∃ a b : ℕ, a + b = Finsupp.weight milnorVarDeg d ∧
            ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
              t = p₁ ⊗ₜ[ZMod 2] p₂ } := by
    intro d
    induction d using Finsupp.induction with
    | h0 =>
      simp only [MvPolynomial.monomial_zero', map_one]
      rw [Algebra.TensorProduct.one_def]
      exact Submodule.subset_span ⟨0, 0, by simp,
        1, MvPolynomial.isWeightedHomogeneous_one _ _,
        1, MvPolynomial.isWeightedHomogeneous_one _ _, rfl⟩
    | ha k c d hkd hc ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single k c + d) (1 : ZMod 2) =
          MvPolynomial.X k ^ c * MvPolynomial.monomial d 1 := by
        rw [x_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hsplit, map_mul, map_pow, map_add, Finsupp.weight_single]
      have hpow_mem : ∀ n : ℕ,
          (milnorComul (MvPolynomial.X k)) ^ n ∈ Submodule.span (ZMod 2)
            { t | ∃ a b : ℕ, a + b = n * milnorVarDeg k ∧
                ∃ p₁ ∈ milnorDegreePiece a, ∃ p₂ ∈ milnorDegreePiece b,
                  t = p₁ ⊗ₜ[ZMod 2] p₂ } := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero, zero_mul]
          rw [Algebra.TensorProduct.one_def]
          exact Submodule.subset_span ⟨0, 0, rfl,
            1, MvPolynomial.isWeightedHomogeneous_one _ _,
            1, MvPolynomial.isWeightedHomogeneous_one _ _, rfl⟩
        | succ n ihn =>
          rw [pow_succ, show (n + 1) * milnorVarDeg k = n * milnorVarDeg k + milnorVarDeg k by ring]
          exact hmon_mul ihn (hX k)
      simpa [smul_eq_mul] using hmon_mul (hpow_mem c) ih
  intro m p hp
  rw [MvPolynomial.as_sum p, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hcoeff : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hdeg : Finsupp.weight milnorVarDeg d = m := hp hcoeff
  have hsmul : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.coeff d p • MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  apply Submodule.smul_mem
  rw [← hdeg]
  exact hmon d

private theorem milnorPairing_sqMonomial_eq_zero :
    ∀ (I : List ℕ) (m : ℕ) (p : MilnorDual),
      p ∈ milnorDegreePiece m → m ≠ I.sum → milnorPairing p (sqMonomial I) = 0 := by
  intro I
  induction I with
  | nil =>
    intro m p hp hne
    simp only [sqMonomial, List.map_nil, List.prod_nil, List.sum_nil] at hne ⊢
    have h1 : milnorPairing p 1 = milnorCounit p := by
      simp only [milnorPairing, LinearMap.coe_mk, AddHom.coe_mk, map_one]
      rfl
    rw [h1, MvPolynomial.as_sum p, map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hcoeff : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdeg : Finsupp.weight milnorVarDeg d = m := hp hcoeff
    have hd0 : d ≠ 0 := by
      intro h0; subst h0; simp at hdeg; exact hne hdeg.symm
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hd0
    simp only [milnorCounit, MvPolynomial.aeval_monomial]
    rw [Finsupp.prod]
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (zero_pow hk), mul_zero]
  | cons k rest ih =>
    intro m p hp hne
    simp only [sqMonomial, List.map_cons, List.prod_cons, List.sum_cons] at hne ⊢
    rw [milnorPairing_coprod]
    have hcomul := milnorComul_weighted_homog_aux m p hp
    generalize milnorComul p = t at hcomul
    induction hcomul using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨m₁, m₂, hm, p₁, hp₁, p₂, hp₂, rfl⟩
      change milnorPairing p₁ (sq k) * milnorPairing p₂ (sqMonomial rest) = 0
      by_cases hm1 : m₁ = k
      · have hm2 : m₂ ≠ rest.sum := by omega
        rw [ih m₂ p₂ hp₂ hm2, mul_zero]
      · have hp1_zero : milnorPairing p₁ (sq k) = 0 := by
          rw [milnorPairing_sq]
          by_contra hnz
          have hdeg : Finsupp.weight milnorVarDeg (Finsupp.single (1 : ℕ+) k) = m₁ := hp₁ hnz
          simp [Finsupp.weight_single, milnorVarDeg] at hdeg
          exact hm1 hdeg.symm
        rw [hp1_zero, zero_mul]
    | zero => simp
    | add t₁ t₂ _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
    | smul r t _ iht => simp only [map_smul, iht, smul_zero]

private theorem milnorPairing_graded :
    ∀ m n : ℕ, m ≠ n → ∀ p ∈ milnorDegreePiece m, ∀ a ∈ steenrodDegreePiece n,
      milnorPairing p a = 0 := by
  intro m n hmn p hp a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨I, hI, rfl⟩
    exact milnorPairing_sqMonomial_eq_zero I m p hp (by omega)
  | zero => simp
  | add x y _ _ ihx ihy => simp only [map_add, ihx, ihy, add_zero]
  | smul r x _ ihx => simp only [map_smul, ihx, smul_zero]

/-- Adams (1960), Theorem 2.4.1(ii)–(iii): existence of the Milnor Hopf pairing `P : A* × A → ℤ₂`. -/
theorem exists_milnor_pairing (_hG : SteenrodGrading) :
    ∃ P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2, MilnorPairingProps P :=
  ⟨milnorPairing, {
    graded := milnorPairing_graded
    coprod := milnorPairing_coprod
    sq_prod := milnorPairing_sq_prod
    monomial_sq := milnorPairing_monomial_sq
  }⟩

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing

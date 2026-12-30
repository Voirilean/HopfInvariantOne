import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
import HopfInvariantOne.Impl.MinimalResolution.Basic

/-!
# Auxiliary Algebraic Lemmas for Bar-to-`C_0''` Linear Section `s₁` (`k ≥ 3`)

Provides image membership of the differential `d : (C_0'')_N → A_N` for `q = 0, 1, 2`
up to internal degree `2^{k+2} + 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.MinimalResolution.Basic

local notation "Sq" k:max => Specs.SteenrodAlgebra.sq k

/-- Homogeneous elements of `C_0''` of internal degree `N`. -/
def homC0Submodule (k N : ℕ) :
    Submodule (ZMod 2) (Fin (2 * (k + 1)) → SteenrodAlgebra) where
  carrier := { v | ∀ i : Fin (2 * (k + 1)),
    (N < degC0'' k i → v i = 0) ∧ v i ∈ steenrodDegreePiece (N - degC0'' k i) }
  add_mem' := by
    intro u v hu hv i
    exact ⟨fun hlt => by simp [Pi.add_apply, (hu i).1 hlt, (hv i).1 hlt],
      Submodule.add_mem _ (hu i).2 (hv i).2⟩
  zero_mem' := fun i => ⟨fun _ => rfl, Submodule.zero_mem _⟩
  smul_mem' := by
    intro c u hu i
    exact ⟨fun hlt => by simp [Pi.smul_apply, (hu i).1 hlt],
      Submodule.smul_mem _ c (hu i).2⟩

/-- Differential `d : C_0'' → A` sending `v ↦ ∑_i v_i · Sq^{degC0'' k i}`. -/
def diffC0 (k : ℕ) :
    (Fin (2 * (k + 1)) → SteenrodAlgebra) →ₗ[ZMod 2] SteenrodAlgebra where
  toFun v := ∑ i : Fin (2 * (k + 1)), v i * Sq (degC0'' k i)
  map_add' u v := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply]

/-- Image of `diffC0 k` restricted to `homC0Submodule k N`. -/
def imC0 (k N : ℕ) : Submodule (ZMod 2) SteenrodAlgebra :=
  Submodule.map (diffC0 k) (homC0Submodule k N)

lemma mul_sq_degC0''_mem_imC0 {k N : ℕ} (i : Fin (2 * (k + 1)))
    (hle : degC0'' k i ≤ N) {a : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece (N - degC0'' k i)) :
    a * Sq (degC0'' k i) ∈ imC0 k N := by
  refine ⟨fun j => if j = i then a else 0, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji; exact ⟨fun hlt => absurd hlt (not_lt.mpr hle), by simpa using ha⟩
    · simp [hji]
  · simp [diffC0]

lemma degC0''_lt (k : ℕ) (i : Fin (2 * (k + 1))) (hi : i.1 < k + 1) :
    degC0'' k i = 2 ^ i.1 := by
  simp [degC0'', hi]

lemma degC0''_ge (k : ℕ) (i : Fin (2 * (k + 1))) (hi : k + 1 ≤ i.1) :
    degC0'' k i = 2 ^ (k + 1) + 2 ^ (i.1 - (k + 1)) := by
  simp [degC0'', not_lt.mpr hi]

lemma degC0''_pos (k : ℕ) (i : Fin (2 * (k + 1))) : 0 < degC0'' k i := by
  unfold degC0''
  split_ifs <;> positivity

lemma degC0''_ne_pow_succ (k : ℕ) (i : Fin (2 * (k + 1))) :
    degC0'' k i ≠ 2 ^ (k + 1) := by
  unfold degC0''
  split_ifs with hi
  · have : 2 ^ i.1 < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) hi
    omega
  · have : 0 < 2 ^ (i.1 - (k + 1)) := by positivity
    omega

lemma degC0''_ne_pow_succ2 (k : ℕ) (i : Fin (2 * (k + 1))) :
    degC0'' k i ≠ 2 ^ (k + 2) := by
  unfold degC0''
  split_ifs with hi
  · have : 2 ^ i.1 < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · have hlt : i.1 - (k + 1) < k + 1 := by omega
    have h1 : 2 ^ (i.1 - (k + 1)) < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) hlt
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

lemma degC0''_injective (k : ℕ) : Function.Injective (degC0'' k) := by
  intro i j hij
  ext
  by_cases hi : i.1 < k + 1 <;> by_cases hj : j.1 < k + 1
  · rw [degC0''_lt k i hi, degC0''_lt k j hj] at hij
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hij
  · rw [degC0''_lt k i hi, degC0''_ge k j (by omega)] at hij
    have h1 : 2 ^ i.1 < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) hi
    have h2 : 0 < 2 ^ (j.1 - (k + 1)) := by positivity
    omega
  · rw [degC0''_ge k i (by omega), degC0''_lt k j hj] at hij
    have h1 : 2 ^ j.1 < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) hj
    have h2 : 0 < 2 ^ (i.1 - (k + 1)) := by positivity
    omega
  · rw [degC0''_ge k i (by omega), degC0''_ge k j (by omega)] at hij
    have hsub : i.1 - (k + 1) = j.1 - (k + 1) :=
      Nat.pow_right_injective (by omega : 2 ≤ 2) (Nat.add_left_cancel hij)
    omega

lemma expandMod_le_imC0 {k N B : ℕ} (hBk : B ≤ 2 ^ k) (hBN : B ≤ N) :
    expandMod N B ≤ imC0 k N := by
  rintro x ⟨b, hb, rfl⟩
  rw [d1Free, Finsupp.lsum_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hbr : b r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hrB : 2 ^ r ≤ B := not_lt.mp fun hlt => hbr (hb.vanishing r hlt)
  have hrk : r < k + 1 := by
    by_contra hge
    have : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have : 0 < 2 ^ k := by positivity
    omega
  let idx : Fin (2 * (k + 1)) := ⟨r, by omega⟩
  have hdeg : degC0'' k idx = 2 ^ r := degC0''_lt k idx hrk
  have hmem := mul_sq_degC0''_mem_imC0 (k := k) (N := N) idx (by omega)
    (by rw [hdeg]; exact hb.mem_piece r hrB)
  simpa [hdeg] using hmem

private lemma sqMonomial_mem_expandMod :
    ∀ (I : List ℕ), 1 ≤ I.sum → sqMonomial I ∈ expandMod I.sum I.sum := by
  intro I
  induction I using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton I m ih =>
    intro hsum
    simp only [List.sum_append, List.sum_singleton] at hsum ⊢
    have hmul : sqMonomial (I ++ [m]) = sqMonomial I * Sq m := by
      simp [sqMonomial, List.map_append, List.prod_append]
    rw [hmul]
    by_cases hm : m = 0
    · subst hm
      simp only [sq_zero, mul_one, add_zero] at hsum ⊢
      exact ih hsum
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      exact mul_sq_mem_expandMod m I.sum (I.sum + m) hm1
        (fun r hr => le_trans hr (by omega)) (sqMonomial I) (sqMonomial_mem_degreePiece I)

lemma steenrodDegreePiece_le_expandMod {d : ℕ} (hd : 1 ≤ d) :
    steenrodDegreePiece d ≤ expandMod d d := by
  rw [steenrodDegreePiece, Submodule.span_le]
  rintro x ⟨I, rfl, rfl⟩
  exact sqMonomial_mem_expandMod I hd

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

lemma eq_aug_smul_one_of_mem_degreePiece_zero {a : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece 0) :
    a = steenrodAugmentation a • (1 : SteenrodAlgebra) := by
  have hle : steenrodDegreePiece 0 ≤
      LinearMap.ker (LinearMap.id - (LinearMap.toSpanSingleton (ZMod 2) SteenrodAlgebra 1).comp
        steenrodAugmentation.toLinearMap) := by
    rw [steenrodDegreePiece, Submodule.span_le]
    rintro x ⟨I, hI, rfl⟩
    rw [sqMonomial_eq_one_of_sum_zero hI]
    simp [LinearMap.mem_ker]
  have hker := hle ha
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.toSpanSingleton_apply, sub_eq_zero] at hker
  exact hker

lemma mul_sq_pow_succ_mem_imC0 {k d : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (hd : 1 ≤ d) (hdle : d ≤ 2 ^ (k + 1) + 1) {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece d) :
    x * Sq (2 ^ (k + 1)) ∈ imC0 k (d + 2 ^ (k + 1)) := by
  obtain ⟨b, hb, rfl⟩ := steenrodDegreePiece_le_expandMod hd hx
  rw [d1Free, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun r hr => ?_
  change b r * Sq (2 ^ r) * Sq (2 ^ (k + 1)) ∈ imC0 k (d + 2 ^ (k + 1))
  have hbr : b r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hrd : 2 ^ r ≤ d := not_lt.mp fun hlt => hbr (hb.vanishing r hlt)
  have hrlt : r < k + 2 := by
    by_contra hge
    have h1 : 2 ^ (k + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have h3 : 2 ≤ 2 ^ (k + 1) := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let r' : Fin (k + 2) := ⟨r, hrlt⟩
  rw [mul_assoc, M.hadem r', Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← mul_assoc]
  by_cases hlt : 2 ^ r + 2 ^ (k + 1) < degC0'' k i
  · rw [(M.hdeg r' i).1 hlt, mul_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle_r : degC0'' k i ≤ 2 ^ r + 2 ^ (k + 1) := not_lt.mp hlt
    have hmul := steenrodDegreePiece_mul_mem (d - 2 ^ r) (2 ^ r + 2 ^ (k + 1) - degC0'' k i)
      (hb.mem_piece r hrd) (M.hdeg r' i).2
    have hdeg_eq : (d - 2 ^ r) + (2 ^ r + 2 ^ (k + 1) - degC0'' k i) =
        d + 2 ^ (k + 1) - degC0'' k i := by omega
    rw [hdeg_eq] at hmul
    exact mul_sq_degC0''_mem_imC0 i (by omega) hmul

private lemma sq_one_mul_sq_pow_succ2 (k : ℕ) :
    Sq 1 * Sq (2 ^ (k + 2)) = Sq (2 ^ (k + 2) + 1) := by
  have hpow : 0 < 2 ^ (k + 2) := by positivity
  have h := sq_adem (a := 1) (b := 2 ^ (k + 2)) (by omega) (by omega)
  simp only [show 1 / 2 + 1 = 1 by decide, Finset.sum_range_one, Nat.sub_zero, Nat.mul_zero,
    Nat.choose_one_right, sq_zero, mul_one] at h
  have hodd : ((2 ^ (k + 2) - 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    rw [show 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 by omega]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [h, hodd, one_smul, add_comm]

private lemma sq_pow_succ2_add_one_mem_imC0 (k : ℕ) :
    Sq (2 ^ (k + 2) + 1) ∈ imC0 k (2 ^ (k + 2) + 1) := by
  have hp1 : 0 < 2 ^ (k + 1) := by positivity
  have hp0 : 0 < 2 ^ k := by positivity
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hpow3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hadem := sq_adem (a := 2 ^ (k + 1)) (b := 2 ^ (k + 1) + 1) hp1 (by omega)
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [hpow2]; omega
  rw [hdiv, Finset.sum_range_succ'] at hadem
  simp only [Nat.sub_zero, Nat.mul_zero, add_tsub_cancel_right, Nat.choose_self, Nat.cast_one,
    one_smul, sq_zero, mul_one, show 2 ^ (k + 1) + (2 ^ (k + 1) + 1) = 2 ^ (k + 2) + 1 by omega]
    at hadem
  have hlhs : Sq (2 ^ (k + 1)) * Sq (2 ^ (k + 1) + 1) ∈ imC0 k (2 ^ (k + 2) + 1) := by
    let idx : Fin (2 * (k + 1)) := ⟨k + 1, by omega⟩
    have hdeg : degC0'' k idx = 2 ^ (k + 1) + 1 := by simp [idx, degC0'']
    have hmem := mul_sq_degC0''_mem_imC0 (k := k) (N := 2 ^ (k + 2) + 1) idx (by omega)
      (by rw [hdeg, show 2 ^ (k + 2) + 1 - (2 ^ (k + 1) + 1) = 2 ^ (k + 1) by omega]
          exact sq_mem_degreePiece _)
    simpa [hdeg] using hmem
  have hrest :
      (∑ c ∈ Finset.range (2 ^ k),
        ((Nat.choose (2 ^ (k + 1) + 1 - (c + 1) - 1) (2 ^ (k + 1) - 2 * (c + 1)) : ZMod 2) •
          (Sq (2 ^ (k + 2) + 1 - (c + 1)) * Sq (c + 1)))) ∈
        imC0 k (2 ^ (k + 2) + 1) := by
    refine Submodule.sum_mem _ fun c hc => ?_
    rw [Finset.mem_range] at hc
    refine Submodule.smul_mem _ _ ?_
    have hexp := mul_sq_mem_expandMod (c + 1) (2 ^ (k + 2) + 1 - (c + 1)) (2 ^ k)
      (by omega) (fun r hr => le_trans hr (by omega))
      (Sq (2 ^ (k + 2) + 1 - (c + 1))) (sq_mem_degreePiece _)
    rw [show 2 ^ (k + 2) + 1 - (c + 1) + (c + 1) = 2 ^ (k + 2) + 1 by omega] at hexp
    exact expandMod_le_imC0 le_rfl (by omega) hexp
  have heq : Sq (2 ^ (k + 2) + 1) =
      Sq (2 ^ (k + 1)) * Sq (2 ^ (k + 1) + 1) -
        ∑ c ∈ Finset.range (2 ^ k),
          ((Nat.choose (2 ^ (k + 1) + 1 - (c + 1) - 1) (2 ^ (k + 1) - 2 * (c + 1)) : ZMod 2) •
            (Sq (2 ^ (k + 2) + 1 - (c + 1)) * Sq (c + 1))) := by
    rw [hadem, add_sub_cancel_left]
  rw [heq]
  exact Submodule.sub_mem _ hlhs hrest

lemma mul_sq_pow_succ2_mem_imC0 {k : ℕ} {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece 1) :
    x * Sq (2 ^ (k + 2)) ∈ imC0 k (1 + 2 ^ (k + 2)) := by
  obtain ⟨b, hb, rfl⟩ := steenrodDegreePiece_le_expandMod (d := 1) le_rfl hx
  rw [d1Free, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun r hr => ?_
  change b r * Sq (2 ^ r) * Sq (2 ^ (k + 2)) ∈ imC0 k (1 + 2 ^ (k + 2))
  have hbr : b r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hr1 : 2 ^ r ≤ 1 := not_lt.mp fun hlt => hbr (hb.vanishing r hlt)
  have hr0 : r = 0 := by
    by_contra hne
    have : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
    omega
  subst hr0
  have hb0 : b 0 = steenrodAugmentation (b 0) • (1 : SteenrodAlgebra) :=
    eq_aug_smul_one_of_mem_degreePiece_zero (by simpa using hb.mem_piece 0 le_rfl)
  rw [hb0, show (2 ^ 0 : ℕ) = 1 by norm_num, smul_mul_assoc, one_mul, smul_mul_assoc,
    sq_one_mul_sq_pow_succ2, add_comm 1 (2 ^ (k + 2))]
  exact Submodule.smul_mem _ _ (sq_pow_succ2_add_one_mem_imC0 k)

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (a b : R) : ∀ m : ℕ, (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 a b m, pow_mul, pow_mul]
    have h2 : (2 : R) = 0 := by
      have : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
      rw [this, h2, zero_mul, add_zero]
    exact hsq _ _

private lemma milnorComul_xiOnePowTwo (m : ℕ) :
    milnorComul (xiOnePowTwo m).1 =
      (xiOnePowTwo m).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo m).1 := by
  change milnorComul (xi 1 ^ (2 ^ m)) = _
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

private lemma pairing_xiOnePowTwo_sq_pow
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (m : ℕ) :
    P (xiOnePowTwo m).1 (Sq (2 ^ m)) = 1 := by
  have hval : (xiOnePowTwo m).1 =
      MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ m)) (1 : ZMod 2) := by
    change xi 1 ^ (2 ^ m) = _
    rw [xi_pos (by omega)]
    exact MvPolynomial.X_pow_eq_monomial
  rw [hval, hP.monomial_sq]
  simp

private lemma pairing_xiOnePowTwo_eq_zero_of_mem_imC0
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {k m : ℕ} (hm : m = k + 1 ∨ m = k + 2)
    {w : SteenrodAlgebra} (hw : w ∈ imC0 k (2 ^ m)) :
    P (xiOnePowTwo m).1 w = 0 := by
  obtain ⟨v, hv, rfl⟩ := hw
  change P (xiOnePowTwo m).1 (∑ i : Fin (2 * (k + 1)), v i * Sq (degC0'' k i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hlt : 2 ^ m < degC0'' k i
  · rw [(hv i).1 hlt, zero_mul, map_zero]
  · have hne : degC0'' k i ≠ 2 ^ m := by
      rcases hm with rfl | rfl
      · exact degC0''_ne_pow_succ k i
      · exact degC0''_ne_pow_succ2 k i
    have hpos1 : 0 < 2 ^ m - degC0'' k i := by omega
    have hpos2 : 0 < degC0'' k i := degC0''_pos k i
    have hone : (1 : MilnorDual) ∈ milnorDegreePiece 0 := by
      simpa [milnorDegreePiece] using
        MvPolynomial.isWeightedHomogeneous_one (R := ZMod 2) milnorVarDeg
    rw [hP.coprod, milnorComul_xiOnePowTwo, map_add]
    simp only [evalTensorPairing, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [hP.graded 0 (degC0'' k i) (by omega) 1 hone (Sq (degC0'' k i)) (sq_mem_degreePiece _),
      hP.graded 0 (2 ^ m - degC0'' k i) (by omega) 1 hone (v i) (hv i).2]
    simp

/-- Target linear map for `q = 0`. -/
noncomputable def target0 (k : ℕ)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (d : ℕ) :
    steenrodDegreePiece d →ₗ[ZMod 2] SteenrodAlgebra where
  toFun x :=
    x.1 -
      (if d = 2 ^ (k + 1) then P (xiOnePowTwo (k + 1)).1 x.1 • Sq (2 ^ (k + 1)) else 0) -
      (if d = 2 ^ (k + 2) then P (xiOnePowTwo (k + 2)).1 x.1 • Sq (2 ^ (k + 2)) else 0)
  map_add' x y := by
    simp only [Submodule.coe_add, map_add, add_smul]
    split_ifs <;> abel
  map_smul' c x := by
    simp only [SetLike.val_smul, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]
    split_ifs <;> simp

lemma target0_mem_imC0 {k d : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (hd : 1 ≤ d) (hdle : d ≤ 2 ^ (k + 2) + 1)
    (x : steenrodDegreePiece d) :
    target0 k P d x ∈ imC0 k d := by
  obtain ⟨b, hb, hbx⟩ := steenrodDegreePiece_le_expandMod hd x.2
  have hdecomp : ∃ w ∈ imC0 k d, ∃ c₁ c₂ : ZMod 2,
      x.1 = w + (if d = 2 ^ (k + 1) then c₁ • Sq (2 ^ (k + 1)) else 0) +
        (if d = 2 ^ (k + 2) then c₂ • Sq (2 ^ (k + 2)) else 0) := by
    have hterm : ∀ r ∈ b.support, ∃ w ∈ imC0 k d, ∃ c₁ c₂ : ZMod 2,
        b r * Sq (2 ^ r) = w + (if d = 2 ^ (k + 1) then c₁ • Sq (2 ^ (k + 1)) else 0) +
          (if d = 2 ^ (k + 2) then c₂ • Sq (2 ^ (k + 2)) else 0) := by
      intro r hr
      have hbr : b r ≠ 0 := Finsupp.mem_support_iff.mp hr
      have hrd : 2 ^ r ≤ d := not_lt.mp fun hlt => hbr (hb.vanishing r hlt)
      have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
      have hrle : r ≤ k + 2 := by
        by_contra hgt
        have h1 : 2 ^ (k + 3) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ≤ 2 ^ (k + 2) := calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_cases hrk : r ≤ k
      · refine ⟨b r * Sq (2 ^ r), ?_, 0, 0, by simp⟩
        let idx : Fin (2 * (k + 1)) := ⟨r, by omega⟩
        have hdeg : degC0'' k idx = 2 ^ r := degC0''_lt k idx (by dsimp [idx]; omega)
        simpa [hdeg] using mul_sq_degC0''_mem_imC0 (k := k) (N := d) idx (by omega)
          (by rw [hdeg]; exact hb.mem_piece r hrd)
      · by_cases hr1 : r = k + 1
        · subst hr1
          by_cases hd1 : d = 2 ^ (k + 1)
          · have hb0 := eq_aug_smul_one_of_mem_degreePiece_zero
              (by simpa [hd1] using hb.mem_piece (k + 1) hrd)
            refine ⟨0, Submodule.zero_mem _, steenrodAugmentation (b (k + 1)), 0, ?_⟩
            have hd2 : d ≠ 2 ^ (k + 2) := by
              have : 0 < 2 ^ (k + 1) := by positivity
              omega
            rw [if_pos hd1, if_neg hd2, zero_add, add_zero]
            conv_lhs => rw [hb0]
            rw [smul_mul_assoc, one_mul]
          · have hmem := mul_sq_pow_succ_mem_imC0 hk M (d := d - 2 ^ (k + 1))
              (by omega) (by omega) (hb.mem_piece (k + 1) hrd)
            rw [show d - 2 ^ (k + 1) + 2 ^ (k + 1) = d by omega] at hmem
            exact ⟨b (k + 1) * Sq (2 ^ (k + 1)), hmem, 0, 0, by simp⟩
        · have hr2 : r = k + 2 := by omega
          subst hr2
          by_cases hd2 : d = 2 ^ (k + 2)
          · have hb0 := eq_aug_smul_one_of_mem_degreePiece_zero
              (by simpa [hd2] using hb.mem_piece (k + 2) hrd)
            refine ⟨0, Submodule.zero_mem _, 0, steenrodAugmentation (b (k + 2)), ?_⟩
            have hd1 : d ≠ 2 ^ (k + 1) := by
              have : 0 < 2 ^ (k + 1) := by positivity
              omega
            rw [if_neg hd1, if_pos hd2, zero_add, zero_add]
            conv_lhs => rw [hb0]
            rw [smul_mul_assoc, one_mul]
          · have hd3 : d = 1 + 2 ^ (k + 2) := by omega
            have hb1 : b (k + 2) ∈ steenrodDegreePiece 1 := by
              simpa [show d - 2 ^ (k + 2) = 1 by omega] using hb.mem_piece (k + 2) hrd
            have hmem := mul_sq_pow_succ2_mem_imC0 (k := k) hb1
            rw [← hd3] at hmem
            exact ⟨b (k + 2) * Sq (2 ^ (k + 2)), hmem, 0, 0, by simp⟩
    choose wf hwf c1f c2f hfeq using hterm
    refine ⟨∑ r ∈ b.support.attach, wf r.1 r.2,
      Submodule.sum_mem _ fun r _ => hwf r.1 r.2,
      ∑ r ∈ b.support.attach, c1f r.1 r.2,
      ∑ r ∈ b.support.attach, c2f r.1 r.2, ?_⟩
    rw [← hbx, d1Free, Finsupp.lsum_apply, Finsupp.sum, ← Finset.sum_attach]
    have hsum_eq :
        ∑ r ∈ b.support.attach, b r.1 * Sq (2 ^ r.1) =
          ∑ r ∈ b.support.attach,
            (wf r.1 r.2 + (if d = 2 ^ (k + 1) then c1f r.1 r.2 • Sq (2 ^ (k + 1)) else 0) +
              (if d = 2 ^ (k + 2) then c2f r.1 r.2 • Sq (2 ^ (k + 2)) else 0)) :=
      Finset.sum_congr rfl fun r _ => hfeq r.1 r.2
    change ∑ r ∈ b.support.attach, b r.1 * Sq (2 ^ r.1) = _
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    by_cases hd1 : d = 2 ^ (k + 1) <;> by_cases hd2 : d = 2 ^ (k + 2) <;>
      simp [hd1, hd2, Finset.sum_smul]
  obtain ⟨w, hw, c₁, c₂, hxeq⟩ := hdecomp
  have hpow_ne : 2 ^ (k + 1) ≠ 2 ^ (k + 2) := by
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    omega
  by_cases hd1 : d = 2 ^ (k + 1)
  · subst hd1
    simp only [target0, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hpow_ne, sub_zero] at hxeq ⊢
    have hp : P (xiOnePowTwo (k + 1)).1 x.1 = c₁ := by
      rw [hxeq, add_zero, map_add, map_smul,
        pairing_xiOnePowTwo_eq_zero_of_mem_imC0 P hP (Or.inl rfl) hw,
        pairing_xiOnePowTwo_sq_pow P hP (k + 1)]
      simp
    rw [hp, hxeq, add_zero, add_sub_cancel_right]
    exact hw
  · by_cases hd2 : d = 2 ^ (k + 2)
    · subst hd2
      simp only [target0, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hd1, sub_zero] at hxeq ⊢
      have hp : P (xiOnePowTwo (k + 2)).1 x.1 = c₂ := by
        rw [hxeq, add_zero, map_add, map_smul,
          pairing_xiOnePowTwo_eq_zero_of_mem_imC0 P hP (Or.inr rfl) hw,
          pairing_xiOnePowTwo_sq_pow P hP (k + 2)]
        simp
      rw [hp, hxeq, add_zero, add_sub_cancel_right]
      exact hw
    · simp only [target0, LinearMap.coe_mk, AddHom.coe_mk, hd1, hd2, ↓reduceIte, sub_zero] at hxeq ⊢
      simpa [hxeq] using hw

lemma sq_ne_zero_of_pairing
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (n : ℕ) :
    Sq n ≠ 0 := by
  intro h
  have h1 := hP.monomial_sq (Finsupp.single (1 : ℕ+) n) n
  rw [h, map_zero] at h1
  simp at h1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux

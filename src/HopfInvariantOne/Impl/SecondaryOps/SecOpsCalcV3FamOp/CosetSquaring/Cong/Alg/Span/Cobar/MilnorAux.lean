import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

/-!
# Milnor pairing and cobar differential compatibility for `M(k + 1)* ⊗ F(A*)`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate

/-! ### Basic Milnor pairing and augmentation lemmas -/

lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

lemma one_mem_steenrodDegreePiece_zero : (1 : SteenrodAlgebra) ∈ steenrodDegreePiece 0 := by
  have h := sq_mem_degreePiece 0
  rwa [sq_zero] at h

lemma milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on with
  | h_C a =>
    change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.C a) = _
    simp [MvPolynomial.coeff_C]
  | h_add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, ihp, ihq]
  | h_X p i _ =>
    rw [map_mul, milnorCounit_xi_pos, mul_zero]
    symm
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, mul_zero]

lemma weight_pos_of_ne_zero {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) :
    0 < Finsupp.weight milnorVarDeg m := by
  have hex : ∃ i : ℕ+, m i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hm (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  have hpos : 0 < milnorVarDeg i := by
    simp only [milnorVarDeg]
    have : 2 ≤ 2 ^ (i : ℕ) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) i.2
    omega
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 0 < milnorVarDeg i := hpos
    _ ≤ m i * milnorVarDeg i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi)
    _ = m i • milnorVarDeg i := by simp [smul_eq_mul]
    _ ≤ ∑ j ∈ m.support, m j • milnorVarDeg j :=
        Finset.single_le_sum (f := fun j => m j • milnorVarDeg j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hi)

lemma mem_milnorAugIdeal_of_mem_degreePiece {n : ℕ} (hn : 1 ≤ n) {p : MilnorDual}
    (hp : p ∈ milnorDegreePiece n) : p ∈ milnorAugIdeal := by
  change milnorCounit p = 0
  rw [milnorCounit_eq_coeff_zero]
  by_contra hne
  have hdeg : Finsupp.weight milnorVarDeg (0 : ℕ+ →₀ ℕ) = n := hp hne
  simp at hdeg
  omega

lemma one_mem_milnorDegreePiece_zero : (1 : MilnorDual) ∈ milnorDegreePiece 0 :=
  MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg

lemma xiOnePowTwo_mem_milnorDegreePiece (r : ℕ) :
    (xiOnePowTwo r).1 ∈ milnorDegreePiece (2 ^ r) := by
  change MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1 ^ (2 ^ r)) (2 ^ r)
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
    have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨1, by omega⟩ : ℕ+)
    have hdeg : milnorVarDeg ⟨1, by omega⟩ = 1 := by simp [milnorVarDeg]
    rw [hdeg] at h
    rwa [← xi_pos (by omega)] at h
  simpa using MvPolynomial.IsWeightedHomogeneous.pow h1 (2 ^ r)

lemma P_aug_deg_zero (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (α : milnorAugIdeal) {a : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece 0) : P α.1 a = 0 := by
  rw [α.1.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m = 0
  · subst hm
    have hc : MvPolynomial.coeff 0 α.1 = 0 := by
      rw [← milnorCounit_eq_coeff_zero]; exact α.2
    simp [hc]
  · exact hP.graded (Finsupp.weight milnorVarDeg m) 0
      (Nat.ne_of_gt (weight_pos_of_ne_zero hm))
      (MvPolynomial.monomial m (MvPolynomial.coeff m α.1))
      (MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg m _ rfl) a ha

lemma P_one_of_pos_deg (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {n : ℕ} (hn : 1 ≤ n) {a : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece n) : P 1 a = 0 :=
  hP.graded 0 n (by omega) 1 one_mem_milnorDegreePiece_zero a ha

lemma P_xiOnePowTwo_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r m : ℕ) :
    P (xiOnePowTwo r).1 (Specs.SteenrodAlgebra.sq m) = if 2 ^ r = m then 1 else 0 := by
  have hxi : (xiOnePowTwo r).1 = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ r)) 1 := by
    change xi 1 ^ (2 ^ r) = _
    rw [xi_pos (by omega)]
    exact MvPolynomial.X_pow_eq_monomial
  rw [hxi, hP.monomial_sq]
  by_cases h : 2 ^ r = m
  · subst h; simp
  · have hne : Finsupp.single (1 : ℕ+) (2 ^ r) ≠ Finsupp.single (1 : ℕ+) m := by
      intro heq
      have := Finsupp.ext_iff.1 heq (1 : ℕ+)
      simp at this
      exact h this
    simp [h, hne]

lemma P_xiOnePowTwo_mul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b) :
    P (xiOnePowTwo r).1 (x * y) = 0 := by
  rw [hP.coprod]
  have hcomul : milnorComul (xiOnePowTwo r).1 =
      (xiOnePowTwo r).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo r).1 := by
    change milnorComul (xi 1 ^ (2 ^ r)) = _
    rw [map_pow, milnorComul_xi_one]
    have hpow : ∀ (u v : TensorProduct (ZMod 2) MilnorDual MilnorDual) (m : ℕ),
        (u + v) ^ (2 ^ m) = u ^ (2 ^ m) + v ^ (2 ^ m) := by
      intro u v m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_mul, ih]
        have h2 : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) = 0 := by
          have h2z : (2 : ZMod 2) = 0 := by decide
          calc (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) =
                algebraMap (ZMod 2) _ 2 := by rw [map_ofNat]
            _ = algebraMap (ZMod 2) _ 0 := by rw [h2z]
            _ = 0 := map_zero _
        calc (u ^ 2 ^ m + v ^ 2 ^ m) ^ 2 =
              (u ^ 2 ^ m) ^ 2 + 2 * (u ^ 2 ^ m * v ^ 2 ^ m) + (v ^ 2 ^ m) ^ 2 := by ring
          _ = u ^ (2 ^ m * 2) + v ^ (2 ^ m * 2) := by
              rw [h2, zero_mul, add_zero, ← pow_mul, ← pow_mul]
    rw [hpow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  rw [hcomul, map_add]
  change P (xiOnePowTwo r).1 x * P 1 y + P 1 x * P (xiOnePowTwo r).1 y = 0
  rw [P_one_of_pos_deg P hP hb hy, P_one_of_pos_deg P hP ha hx, mul_zero, zero_mul, add_zero]

private noncomputable def evalBar2 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x y : SteenrodAlgebra) :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (u v : milnorAugIdeal) => P u.1 x * P v.1 y)
    (fun _ _ _ => by dsimp only; rw [Submodule.coe_add, map_add, LinearMap.add_apply, add_mul])
    (fun _ _ _ => by dsimp only; rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by dsimp only; rw [Submodule.coe_add, map_add, LinearMap.add_apply, mul_add])
    (fun _ _ _ => by dsimp only; rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]))

lemma P_eval_milnorBarComul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (α : milnorAugIdeal) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b) :
    evalBar2 P x y (milnorBarComul α) = P α.1 (x * y) := by
  rw [hP.coprod]
  change evalBar2 P x y ((TensorProduct.map augProj augProj) (milnorComul α.1)) = _
  generalize milnorComul α.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul u v =>
    rw [TensorProduct.map_tmul]
    change P (augProj u).1 x * P (augProj v).1 y = P u x * P v y
    have hu : P (augProj u).1 x = P u x := by
      change P (u - algebraMap (ZMod 2) MilnorDual (milnorCounit u)) x = P u x
      rw [map_sub, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, map_smul,
        LinearMap.smul_apply, P_one_of_pos_deg P hP ha hx, smul_zero, sub_zero]
    have hv : P (augProj v).1 y = P v y := by
      change P (v - algebraMap (ZMod 2) MilnorDual (milnorCounit v)) y = P v y
      rw [map_sub, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, map_smul,
        LinearMap.smul_apply, P_one_of_pos_deg P hP hb hy, smul_zero, sub_zero]
    rw [hu, hv]

lemma P_aug_injective (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) :
    Function.Injective (fun α : milnorAugIdeal => P α.1) := by
  classical
  intro α β hαβ
  apply Subtype.ext
  have hdiff : P (α - β).1 = 0 := by
    change P (α.1 - β.1) = 0
    rw [map_sub, show P α.1 = P β.1 from hαβ, sub_self]
  suffices h0 : (α - β).1 = 0 from sub_eq_zero.1 h0
  let s := (α - β).1.support
  let comp : ℕ → MilnorDual := fun n =>
    ∑ m ∈ s.filter (fun m => Finsupp.weight milnorVarDeg m = n),
      MvPolynomial.monomial m (MvPolynomial.coeff m (α - β).1)
  have hcomp_mem : ∀ n, comp n ∈ milnorDegreePiece n := fun n =>
    Submodule.sum_mem _ fun m hm =>
      MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg m _ (Finset.mem_filter.1 hm).2
  have hsum_eq : (α - β).1 = ∑ n ∈ s.image (Finsupp.weight milnorVarDeg), comp n := by
    conv_lhs => rw [(α - β).1.as_sum]
    exact (Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _).symm
  rw [hsum_eq]
  refine Finset.sum_eq_zero fun n hn => ?_
  by_cases hn0 : n = 0
  · subst hn0
    refine Finset.sum_eq_zero fun m hm => ?_
    have hwt : Finsupp.weight milnorVarDeg m = 0 := (Finset.mem_filter.1 hm).2
    have hm0 : m = 0 := by
      by_contra hne
      have := weight_pos_of_ne_zero hne
      omega
    subst hm0
    have hc : MvPolynomial.coeff 0 (α - β).1 = 0 := by
      rw [← milnorCounit_eq_coeff_zero]; exact (α - β).2
    rw [hc, map_zero]
  · let p : milnorDegreePiece n := ⟨comp n, hcomp_mem n⟩
    have hp0 : (P p.1).comp (steenrodDegreePiece n).subtype = 0 := by
      ext ⟨a, ha⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply]
      have htot : P (α - β).1 a = 0 := by rw [hdiff]; rfl
      rw [hsum_eq, map_sum, LinearMap.sum_apply, Finset.sum_eq_single n] at htot
      · exact htot
      · intro m _ hmn
        exact hP.graded m n hmn (comp m) (hcomp_mem m) a ha
      · intro hnot; exact absurd hn hnot
    have hinj := (milnor_pairing_bijective P hP n).1
    have hp_eq : p = 0 := hinj (by simpa using hp0)
    exact congrArg Subtype.val hp_eq

/-! ### Pairings `pair1`, `pair2`, `pair3` on `MCochain k s` -/

noncomputable def cobarPair1 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x : SteenrodAlgebra) : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (c : ZMod 2) (α : milnorAugIdeal) => c * P α.1 x)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

noncomputable def cobarPair2 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x y : SteenrodAlgebra) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (u : CobarTerm 1) (β : milnorAugIdeal) => cobarPair1 P x u * P β.1 y)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

noncomputable def cobarPair3 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x y z : SteenrodAlgebra) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (u : CobarTerm 2) (γ : milnorAugIdeal) => cobarPair2 P x y u * P γ.1 z)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

noncomputable def pair1 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x : SteenrodAlgebra) : MCochain k 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (f : MStar k) (w : CobarTerm 1) => f q * cobarPair1 P x w)
    (fun _ _ _ => by simp [Pi.add_apply, add_mul])
    (fun _ _ _ => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

noncomputable def pair2 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y : SteenrodAlgebra) : MCochain k 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (f : MStar k) (w : CobarTerm 2) => f q * cobarPair2 P x y w)
    (fun _ _ _ => by simp [Pi.add_apply, add_mul])
    (fun _ _ _ => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

noncomputable def pair3 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y z : SteenrodAlgebra) : MCochain k 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun (f : MStar k) (w : CobarTerm 3) => f q * cobarPair3 P x y z w)
    (fun _ _ _ => by simp [Pi.add_apply, add_mul])
    (fun _ _ _ => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm, mul_assoc]))

@[simp]
lemma cobarPair1_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x : SteenrodAlgebra) (c : ZMod 2) (α : milnorAugIdeal) :
    cobarPair1 P x (c ⊗ₜ[ZMod 2] α) = c * P α.1 x := rfl

@[simp]
lemma cobarPair2_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x y : SteenrodAlgebra) (u : CobarTerm 1) (β : milnorAugIdeal) :
    cobarPair2 P x y (u ⊗ₜ[ZMod 2] β) = cobarPair1 P x u * P β.1 y := rfl

@[simp]
lemma cobarPair3_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (x y z : SteenrodAlgebra) (u : CobarTerm 2) (γ : milnorAugIdeal) :
    cobarPair3 P x y z (u ⊗ₜ[ZMod 2] γ) = cobarPair2 P x y u * P γ.1 z := rfl

@[simp]
lemma pair1_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x : SteenrodAlgebra) (f : MStar k) (w : CobarTerm 1) :
    pair1 P k q x (f ⊗ₜ[ZMod 2] w) = f q * cobarPair1 P x w := rfl

@[simp]
lemma pair2_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y : SteenrodAlgebra) (f : MStar k) (w : CobarTerm 2) :
    pair2 P k q x y (f ⊗ₜ[ZMod 2] w) = f q * cobarPair2 P x y w := rfl

@[simp]
lemma pair3_tmul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y z : SteenrodAlgebra) (f : MStar k) (w : CobarTerm 3) :
    pair3 P k q x y z (f ⊗ₜ[ZMod 2] w) = f q * cobarPair3 P x y z w := rfl

lemma pair1_add_x (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x₁ x₂ : SteenrodAlgebra) (u : MCochain k 1) :
    pair1 P k q (x₁ + x₂) u = pair1 P k q x₁ u + pair1 P k q x₂ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ => simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]; ring
    | tmul c α =>
      change f q * (c * P α.1 (x₁ + x₂)) = f q * (c * P α.1 x₁) + f q * (c * P α.1 x₂)
      rw [map_add]; ring

lemma pair1_zero_x (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (u : MCochain k 1) :
    pair1 P k q 0 u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ => simp [TensorProduct.tmul_add, map_add, ih₁, ih₂]
    | tmul c α =>
      change f q * (c * P α.1 0) = 0
      simp

lemma pair1_sum_x {ι : Type*} (s : Finset ι)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x : ι → SteenrodAlgebra) (u : MCochain k 1) :
    pair1 P k q (∑ i ∈ s, x i) u = ∑ i ∈ s, pair1 P k q (x i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pair1_zero_x P k q u
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair1_add_x, ih]

/-! ### Differential compatibility for `pair2` and `pair3` -/

set_option maxHeartbeats 800000 in
lemma pair2_mCobarDiff1 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (q : Fin 3) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (u : MCochain k 1) :
    pair2 P k q x y (mCobarDiff k 1 u) =
      pair1 P k q (x * y) u +
        if q = 0 then
          P (xiOnePowTwo k).1 y * pair1 P k 1 x u +
            P (xiOnePowTwo (k + 1)).1 y * pair1 P k 2 x u
        else 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
    split_ifs <;> ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      split_ifs <;> ring
    | tmul c α =>
      let eAssoc := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      have hdiff : mCobarDiff k 1 (f ⊗ₜ[ZMod 2] (c ⊗ₜ[ZMod 2] α)) =
          f 1 • (mStarOne k ⊗ₜ[ZMod 2] ((c ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
          f 2 • (mStarOne k ⊗ₜ[ZMod 2] ((c ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) +
          f ⊗ₜ[ZMod 2] (eAssoc (c ⊗ₜ[ZMod 2] milnorBarComul α)) := by
        change mCoactionTerm k 1 (f ⊗ₜ[ZMod 2] (c ⊗ₜ[ZMod 2] α)) +
          (f ⊗ₜ[ZMod 2] cobarDiff 1 (c ⊗ₜ[ZMod 2] α)) = _
        have hc1 : cobarDiff 1 (c ⊗ₜ[ZMod 2] α) = eAssoc (c ⊗ₜ[ZMod 2] milnorBarComul α) := by
          change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] α : CobarTerm 2) + _ = _
          rw [TensorProduct.zero_tmul, zero_add]
          rfl
        rw [hc1]; rfl
      rw [hdiff, map_add, map_add, map_smul, map_smul]
      have hbar : cobarPair2 P x y (eAssoc (c ⊗ₜ[ZMod 2] milnorBarComul α)) =
          c * P α.1 (x * y) := by
        rw [← P_eval_milnorBarComul P hP α ha hb hx hy]
        let lhs : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
          (cobarPair2 P x y).comp (eAssoc.toLinearMap.comp (TensorProduct.mk (ZMod 2) (ZMod 2) _ c))
        let rhs : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
          c • evalBar2 P x y
        have heq : lhs = rhs := TensorProduct.ext' fun u v => by
          change cobarPair2 P x y ((c ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v) = c * (P u.1 x * P v.1 y)
          rw [cobarPair2_tmul, cobarPair1_tmul]; ring
        exact LinearMap.congr_fun heq (milnorBarComul α)
      rw [pair2_tmul, pair2_tmul, pair2_tmul, hbar, cobarPair2_tmul, cobarPair2_tmul,
        cobarPair1_tmul, pair1_tmul, pair1_tmul, pair1_tmul, cobarPair1_tmul, cobarPair1_tmul]
      have h0 : mStarOne k q = if q = 0 then 1 else 0 := by fin_cases q <;> rfl
      rw [h0, smul_eq_mul, smul_eq_mul]
      generalize P (xiOnePowTwo k).1 y = pk
      generalize P (xiOnePowTwo (k + 1)).1 y = pk1
      generalize P α.1 x = px
      generalize P α.1 (x * y) = pxy
      split_ifs <;> ring

set_option maxHeartbeats 800000 in
lemma pair3_mCobarDiff2 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (q : Fin 3) {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {x y z : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (hz : z ∈ steenrodDegreePiece c) (u : MCochain k 2) :
    pair3 P k q x y z (mCobarDiff k 2 u) =
      pair2 P k q (x * y) z u + pair2 P k q x (y * z) u +
        if q = 0 then
          P (xiOnePowTwo k).1 z * pair2 P k 1 x y u +
            P (xiOnePowTwo (k + 1)).1 z * pair2 P k 2 x y u
        else 0 := by
  let lhsMap : MCochain k 2 →ₗ[ZMod 2] ZMod 2 := (pair3 P k q x y z).comp (mCobarDiff k 2)
  let rhsMap : MCochain k 2 →ₗ[ZMod 2] ZMod 2 :=
    pair2 P k q (x * y) z + pair2 P k q x (y * z) +
      if q = 0 then
        P (xiOnePowTwo k).1 z • pair2 P k 1 x y +
          P (xiOnePowTwo (k + 1)).1 z • pair2 P k 2 x y
      else 0
  suffices hmap : lhsMap = rhsMap by
    have h := LinearMap.congr_fun hmap u
    simp only [lhsMap, rhsMap] at h
    split_ifs at h ⊢ <;>
      simpa only [LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] using h
  refine TensorProduct.ext' fun f w => ?_
  have hw : ∀ w : CobarTerm 2, lhsMap (f ⊗ₜ[ZMod 2] w) = rhsMap (f ⊗ₜ[ZMod 2] w) := by
    let l1 : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 := lhsMap.comp (TensorProduct.mk (ZMod 2) (MStar k) _ f)
    let r1 : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 := rhsMap.comp (TensorProduct.mk (ZMod 2) (MStar k) _ f)
    suffices h1 : l1 = r1 from fun w => LinearMap.congr_fun h1 w
    refine TensorProduct.ext' fun v β => ?_
    let l2 : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
      l1.comp ((TensorProduct.mk (ZMod 2) (CobarTerm 1) milnorAugIdeal).flip β)
    let r2 : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
      r1.comp ((TensorProduct.mk (ZMod 2) (CobarTerm 1) milnorAugIdeal).flip β)
    suffices h2 : l2 = r2 from LinearMap.congr_fun h2 v
    refine TensorProduct.ext' fun r α => ?_
    change pair3 P k q x y z (mCobarDiff k 2 (f ⊗ₜ[ZMod 2] ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β))) =
      rhsMap (f ⊗ₜ[ZMod 2] ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β))
    let e1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
    let e2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
    have hdiff : mCobarDiff k 2 (f ⊗ₜ[ZMod 2] ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β)) =
        f 1 • (mStarOne k ⊗ₜ[ZMod 2]
          (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
        f 2 • (mStarOne k ⊗ₜ[ZMod 2]
          (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) +
        f ⊗ₜ[ZMod 2] ((e1 (r ⊗ₜ[ZMod 2] milnorBarComul α)) ⊗ₜ[ZMod 2] β) +
        f ⊗ₜ[ZMod 2] (e2 ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] milnorBarComul β)) := by
      change mCoactionTerm k 2 _ +
        (f ⊗ₜ[ZMod 2] cobarDiff 2 ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β)) = _
      have hc2 : cobarDiff 2 ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) =
          (e1 (r ⊗ₜ[ZMod 2] milnorBarComul α)) ⊗ₜ[ZMod 2] β +
          e2 ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] milnorBarComul β) := by
        change ((cobarDiff 1 (r ⊗ₜ[ZMod 2] α)) ⊗ₜ[ZMod 2] β) + _ = _
        have hc1 : cobarDiff 1 (r ⊗ₜ[ZMod 2] α) = e1 (r ⊗ₜ[ZMod 2] milnorBarComul α) := by
          change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] α : CobarTerm 2) + _ = _
          rw [TensorProduct.zero_tmul, zero_add]; rfl
        rw [hc1]; rfl
      rw [hc2, TensorProduct.tmul_add]
      have hcoact : mCoactionTerm k 2 (f ⊗ₜ[ZMod 2] ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β)) =
          f 1 • (mStarOne k ⊗ₜ[ZMod 2]
            (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
          f 2 • (mStarOne k ⊗ₜ[ZMod 2]
            (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) := rfl
      rw [hcoact]
      abel
    rw [hdiff, map_add, map_add, map_add, map_smul, map_smul]
    have hbarA : cobarPair2 P x y (e1 (r ⊗ₜ[ZMod 2] milnorBarComul α)) =
        r * P α.1 (x * y) := by
      rw [← P_eval_milnorBarComul P hP α ha hb hx hy]
      let lhsA : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
        (cobarPair2 P x y).comp (e1.toLinearMap.comp (TensorProduct.mk (ZMod 2) (ZMod 2) _ r))
      let rhsA : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
        r • evalBar2 P x y
      have heqA : lhsA = rhsA := TensorProduct.ext' fun u v => by
        change cobarPair2 P x y ((r ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v) = r * (P u.1 x * P v.1 y)
        rw [cobarPair2_tmul, cobarPair1_tmul]; ring
      exact LinearMap.congr_fun heqA (milnorBarComul α)
    have hbarB : cobarPair3 P x y z (e2 ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] milnorBarComul β)) =
        r * P α.1 x * P β.1 (y * z) := by
      rw [← P_eval_milnorBarComul P hP β hb hc hy hz]
      let lhsB : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
        (cobarPair3 P x y z).comp
          (e2.toLinearMap.comp (TensorProduct.mk (ZMod 2) (CobarTerm 1) _ (r ⊗ₜ[ZMod 2] α)))
      let rhsB : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
        (r * P α.1 x) • evalBar2 P y z
      have heqB : lhsB = rhsB := TensorProduct.ext' fun u v => by
        change cobarPair3 P x y z (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v) =
          (r * P α.1 x) * (P u.1 y * P v.1 z)
        rw [cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul]; ring
      exact LinearMap.congr_fun heqB (milnorBarComul β)
    simp only [rhsMap]
    rw [pair3_tmul, pair3_tmul, pair3_tmul, pair3_tmul, hbarB]
    have hcp1 : cobarPair3 P x y z (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo k) =
        r * P α.1 x * P β.1 y * P (xiOnePowTwo k).1 z := by
      rw [cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul]
    have hcp2 : cobarPair3 P x y z
          (((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) =
        r * P α.1 x * P β.1 y * P (xiOnePowTwo (k + 1)).1 z := by
      rw [cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul]
    have hcp3 : cobarPair3 P x y z ((e1 (r ⊗ₜ[ZMod 2] milnorBarComul α)) ⊗ₜ[ZMod 2] β) =
        r * P α.1 (x * y) * P β.1 z := by
      rw [cobarPair3_tmul, hbarA]
    rw [hcp1, hcp2, hcp3]
    have h0 : mStarOne k q = if q = 0 then 1 else 0 := by fin_cases q <;> rfl
    rw [h0, smul_eq_mul, smul_eq_mul]
    have hp2 : ∀ (q' : Fin 3) (a' b' : SteenrodAlgebra),
        pair2 P k q' a' b' (f ⊗ₜ[ZMod 2] ((r ⊗ₜ[ZMod 2] α) ⊗ₜ[ZMod 2] β)) =
          f q' * (r * P α.1 a' * P β.1 b') := fun q' a' b' => by
      rw [pair2_tmul, cobarPair2_tmul, cobarPair1_tmul]
    split_ifs <;>
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        hp2, smul_eq_mul]
    · generalize P (xiOnePowTwo k).1 z = pk
      generalize P (xiOnePowTwo (k + 1)).1 z = pk1
      generalize P α.1 x = pax
      generalize P α.1 (x * y) = paxy
      generalize P β.1 y = pby
      generalize P β.1 z = pbz
      generalize P β.1 (y * z) = pbyz
      ring
    · generalize P (xiOnePowTwo k).1 z = pk
      generalize P (xiOnePowTwo (k + 1)).1 z = pk1
      generalize P α.1 x = pax
      generalize P α.1 (x * y) = paxy
      generalize P β.1 y = pby
      generalize P β.1 z = pbz
      generalize P β.1 (y * z) = pbyz
      ring
  exact hw w

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

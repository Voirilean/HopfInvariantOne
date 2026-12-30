import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-!
# General cohomology, cross-product, and Steenrod-action helpers for `Step23PsiSquareVanish`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main

lemma cohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap (f.comp g) n x = cohomologyMap g n (cohomologyMap f n x) := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun c => rfl

lemma cohomologyMap_id {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    cohomologyMap (ContinuousMap.id X) n x = x := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun c => rfl

lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {m n k : ℕ}
    (h1 : m = n) (h2 : n = k) (x : SingCohomology X m) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ} (x : SingCohomology X n) :
    cohomologyCast rfl x = x := rfl

lemma cohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

lemma subsingleton_punit_succ (m : ℕ) : Subsingleton (SingCohomology PUnit.{1} (m + 1)) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ x : SingCohomology PUnit.{1} (m + 1), x = 0 := fun x => by
    refine Submodule.Quotient.induction_on _ x fun c => ?_
    change Submodule.Quotient.mk c = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let σk : ∀ k : ℕ, SingSimplex PUnit.{1} k := fun k => ContinuousMap.const (StdSimplex k) PUnit.unit
    have huniq : ∀ {k : ℕ} (σ : SingSimplex PUnit.{1} k), σ = σk k := fun σ => by ext t
    by_cases heven : Even m
    · refine ⟨0, ?_⟩
      apply Subtype.ext; ext σ
      rw [huniq σ]
      have hker := congrFun c.2 (σk (m + 2))
      change ∑ i : Fin (m + 3), c.1 ((σk (m + 2)).comp (faceMap i)) = 0 at hker
      have hsum : (∑ i : Fin (m + 3), c.1 ((σk (m + 2)).comp (faceMap i))) =
          ((m + 3 : ℕ) : ZMod 2) * c.1 (σk (m + 1)) := by
        have h1 : ∀ i : Fin (m + 3), c.1 ((σk (m + 2)).comp (faceMap i)) = c.1 (σk (m + 1)) :=
          fun i => congrArg c.1 (huniq _)
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum] at hker
      rcases heven with ⟨t, rfl⟩
      have hodd : ((t + t + 3 : ℕ) : ZMod 2) = 1 := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        have : t + t + 3 = 2 * (t + 1) + 1 := by omega
        rw [this]; push_cast; rw [h2, zero_mul, zero_add]
      rw [hodd, one_mul] at hker
      rw [map_zero]
      exact hker.symm
    · refine ⟨fun _ => c.1 (σk (m + 1)), ?_⟩
      apply Subtype.ext; ext σ
      rw [huniq σ]
      change ∑ i : Fin (m + 2), c.1 (σk (m + 1)) = c.1 (σk (m + 1))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hodd_m : Odd m := Nat.not_even_iff_odd.mp heven
      rcases hodd_m with ⟨t, rfl⟩
      have hodd : ((2 * t + 1 + 2 : ℕ) : ZMod 2) = 1 := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        have : 2 * t + 1 + 2 = 2 * (t + 1) + 1 := by omega
        rw [this]; push_cast; rw [h2, zero_mul, zero_add]
      rw [hodd, one_mul]
  rw [hzero a, hzero b]

lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n) :
    cohomologyMap (ContinuousMap.const X y₀) n x = 0 := by
  have hfac : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext _; rfl
  rw [hfac, cohomologyMap_comp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  haveI : Subsingleton (SingCohomology PUnit.{1} (m + 1)) := subsingleton_punit_succ m
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) (m + 1) x) 0, map_zero]

lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ} (h : p = p')
    (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h a) b =
      cohomologyCast (by omega : p + q = p' + q) (cupProduct p q a b) := by
  subst h; rfl

lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ} (h : q = q')
    (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p q' a (cohomologyCast h b) =
      cohomologyCast (by omega : p + q = p + q') (cupProduct p q a b) := by
  subst h; rfl

lemma cupPowEven_congr {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {m n : ℕ} (h : m = n) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y m) = cupPowEven y n := by
  subst h; rfl

lemma cupPowEven_add {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) (a b : ℕ) :
    cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
      cohomologyCast (by omega : 2 * (a + b) = 2 * a + 2 * b) (cupPowEven y (a + b)) := by
  induction a with
  | zero =>
    simp only [cupPowEven]
    rw [cupProduct_cast_left (by omega : 0 = 2 * 0), (cupProduct_one X (2 * b) (cupPowEven y b)).1,
      cohomologyCast_trans, ← cupPowEven_congr y (Nat.zero_add b), cohomologyCast_trans]
  | succ a ih =>
    simp only [cupPowEven]
    rw [cupProduct_cast_left (by omega : 2 + 2 * a = 2 * (a + 1)),
      cupProduct_assoc X 2 (2 * a) (2 * b), ih,
      cupProduct_cast_right (by omega : 2 * (a + b) = 2 * a + 2 * b),
      cohomologyCast_trans, cohomologyCast_trans,
      ← cupPowEven_congr y (by omega : (a + b) + 1 = a + 1 + b), cohomologyCast_trans]
    simp only [cupPowEven, cohomologyCast_trans]

lemma crossProd_natural {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (f : C(X₁, X₂)) (g : C(Y₁, Y₂))
    (p q : ℕ) (a : SingCohomology X₂ p) (b : SingCohomology Y₂ q) :
    cohomologyMap (ContinuousMap.prodMap f g) (p + q) (crossProd p q a b) =
      crossProd p q (cohomologyMap f p a) (cohomologyMap g q b) := by
  simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have h1 : ContinuousMap.fst.comp (ContinuousMap.prodMap f g) = f.comp ContinuousMap.fst := by
    ext x; rfl
  have h2 : ContinuousMap.snd.comp (ContinuousMap.prodMap f g) = g.comp ContinuousMap.snd := by
    ext x; rfl
  rw [h1, h2, cohomologyMap_comp, cohomologyMap_comp]

def swapMap (X : Type) [TopologicalSpace X] : C(X × X, X × X) where
  toFun p := (p.2, p.1)
  continuous_toFun := continuous_snd.prod_mk continuous_fst

lemma crossProd_swap {X : Type} [TopologicalSpace X] (p q : ℕ)
    (a : SingCohomology X p) (b : SingCohomology X q) :
    cohomologyMap (swapMap X) (p + q) (crossProd p q a b) =
      cohomologyCast (Nat.add_comm q p) (crossProd q p b a) := by
  simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have h1 : ContinuousMap.fst.comp (swapMap X) = ContinuousMap.snd := by ext x; rfl
  have h2 : ContinuousMap.snd.comp (swapMap X) = ContinuousMap.fst := by ext x; rfl
  rw [h1, h2, cupProduct_comm]

def diagMap (X : Type) [TopologicalSpace X] : C(X, X × X) where
  toFun x := (x, x)
  continuous_toFun := continuous_id.prod_mk continuous_id

lemma crossProd_diag {X : Type} [TopologicalSpace X] (p q : ℕ)
    (a : SingCohomology X p) (b : SingCohomology X q) :
    cohomologyMap (diagMap X) (p + q) (crossProd p q a b) = cupProduct p q a b := by
  simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have h1 : ContinuousMap.fst.comp (diagMap X) = ContinuousMap.id X := by ext x; rfl
  have h2 : ContinuousMap.snd.comp (diagMap X) = ContinuousMap.id X := by ext x; rfl
  rw [h1, h2, cohomologyMap_id, cohomologyMap_id]

lemma counit_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (cohomologyMap (geomRealCounit X) q) := by
  have hbi := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
    (singSimpSet X) q
  constructor
  · intro a b hab
    have h1 := geomRealUnitCohom_counit X q a
    have h2 := geomRealUnitCohom_counit X q b
    rw [hab] at h1
    exact h1.symm.trans h2
  · intro z
    refine ⟨geomRealUnitCohom (singSimpSet X) q z, ?_⟩
    apply hbi.1
    exact geomRealUnitCohom_counit X q _

lemma act_cast_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d₁ d₂ n : ℕ} (h : d₁ = d₂)
    (a₁ : ↥(steenrodDegreePiece d₁)) (a₂ : ↥(steenrodDegreePiece d₂))
    (ha : a₁.1 = a₂.1) (x : SingCohomology X n) :
    cohomologyCast (by omega : n + d₁ = n + d₂) (α.act d₁ a₁ n x) = α.act d₂ a₂ n x := by
  subst h
  have : a₁ = a₂ := Subtype.ext ha
  subst this
  rfl

lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (d n : ℕ)
    (x : SingCohomology X n) : α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact (add_left_eq_self (a := α.act d 0 n x)).mp h.symm

lemma act_deg_eq_zero_of_sq_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {d n : ℕ} (hd : 1 ≤ d) (x : SingCohomology X n)
    (hsq : ∀ k : ℕ, 1 ≤ k → k ≤ d → S.sq k n x = 0)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d) :
    α.act d ⟨a, ha⟩ n x = 0 := by
  have hmon : ∀ L : List ℕ, 0 < L.sum → L.sum ≤ d →
      α.act L.sum ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩ n x = 0 := by
    intro L
    refine List.reverseRecOn L ?_ ?_
    · intro hpos; simp at hpos
    · intro L b ih hpos hle
      have hsum : (L ++ [b]).sum = L.sum + b := by simp
      have hmeq : sqMonomial (L ++ [b]) = sqMonomial L * Specs.SteenrodAlgebra.sq b := by
        simp [sqMonomial]
      by_cases hb : b = 0
      · have hsum0 : L.sum = (L ++ [b]).sum := by rw [hsum, hb]; omega
        have hmeq0 : sqMonomial L = sqMonomial (L ++ [b]) := by
          rw [hmeq, hb, Specs.SteenrodAlgebra.sq_zero, mul_one]
        have hcast := act_cast_eq α hsum0
          ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
          ⟨sqMonomial (L ++ [b]), sqMonomial_mem_degreePiece (L ++ [b])⟩ hmeq0 x
        rw [← hcast, ih (by omega) (by omega), map_zero]
      · have hsqb : S.sq b n x = 0 := hsq b (by omega) (by omega)
        have hmem_mul : sqMonomial L * Specs.SteenrodAlgebra.sq b ∈ steenrodDegreePiece (L.sum + b) := by
          rw [← hmeq, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [b])
        have hmul := hα.act_mul L.sum b
          ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
          ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩ n x hmem_mul
        rw [hα.act_sq, hsqb, map_zero] at hmul
        have hz : α.act (L.sum + b) ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b, hmem_mul⟩ n x = 0 :=
          (cohomologyCast _).injective (by rw [hmul, map_zero])
        have hcast := act_cast_eq α hsum.symm
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b, hmem_mul⟩
          ⟨sqMonomial (L ++ [b]), sqMonomial_mem_degreePiece (L ++ [b])⟩ hmeq.symm x
        rw [← hcast, hz, map_zero]
  refine Submodule.span_induction (p := fun a ha => α.act d ⟨a, ha⟩ n x = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨L, hLsum, rfl⟩
    have hcast := act_cast_eq α hLsum
      ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
      ⟨sqMonomial L, Submodule.subset_span ⟨L, hLsum, rfl⟩⟩ rfl x
    rw [← hcast, hmon L (by omega) (by omega), map_zero]
  · exact act_zero_left hα d n x
  · intro u v hu hv hpu hpv
    have hadd := hα.act_add d ⟨u, hu⟩ ⟨v, hv⟩ n x
    change α.act d ⟨u + v, _⟩ n x = _ at hadd
    rw [hadd, hpu, hpv, add_zero]
  · intro c u hu hpu
    fin_cases c
    · have h0 : (⟨(0 : ZMod 2) • u, Submodule.smul_mem _ _ hu⟩ : ↥(steenrodDegreePiece d)) = 0 :=
        Subtype.ext (zero_smul _ _)
      change α.act d ⟨(0 : ZMod 2) • u, Submodule.smul_mem _ _ hu⟩ n x = 0
      rw [h0, act_zero_left hα d n x]
    · have h1 : (⟨(1 : ZMod 2) • u, Submodule.smul_mem _ _ hu⟩ : ↥(steenrodDegreePiece d)) = ⟨u, hu⟩ :=
        Subtype.ext (one_smul _ _)
      change α.act d ⟨(1 : ZMod 2) • u, Submodule.smul_mem _ _ hu⟩ n x = 0
      rw [h1, hpu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

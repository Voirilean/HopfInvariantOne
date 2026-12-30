import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
import HopfInvariantOne.Impl.SecondaryOps.ActionV2.GradOp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic

/-!
# Reduction of `UniversalProductCartanModIndet` (Adams Theorem 3.9.4)

Reduces `UniversalProductCartanModIndet` to two flat child proof obligations:
1. `CartanProdFiberLift`: existence of `c₁` congruent to `u.op.val (m₁ + m₂) (u₁ ⌣ u₂)`
   modulo indeterminacy and agreeing with `φ₁ ⌣ u₂ + u₁ ⌣ φ₂` on `F₁ × E₂`.
2. `CartanProdKunnethKill`: if `(i₁ × id)^* D₁ = 0`, `(id × i₂)^* D₂ = 0`, and
   `D₁ - D₂ ∈ indet`, then `D₁ ∈ indet`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
open HopfInvariantOne.Impl.SecondaryOps.ActionV2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

private lemma sub_mem_trans {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {Q : Submodule (ZMod 2) M} {x y z : M} (h1 : x - y ∈ Q) (h2 : y - z ∈ Q) :
    x - z ∈ Q := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact add_mem h1 h2

private lemma sub_diff_mem {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {Q : Submodule (ZMod 2) M} {v c₁ c₂ R : M} (h1 : v - c₁ ∈ Q) (h2 : v - c₂ ∈ Q) :
    (c₁ - R) - (c₂ - R) ∈ Q := by
  have h : (c₁ - R) - (c₂ - R) = (v - c₂) - (v - c₁) := by abel
  rw [h]
  exact sub_mem h2 h1

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (x : SingCohomology Z n) :
    cohomologyMap (g.comp f) n x = cohomologyMap f n (cohomologyMap g n x) := by
  rw [cohomologyMap_comp]
  rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h
  simp [cohomologyCast_rfl_apply]

private lemma op_val_cohomologyCast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {J : ℕ} (op : CosetSecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    op.val b (cohomologyCast h x) =
      cohomologyCast (by omega : a + (N - 1) = b + (N - 1)) (op.val a x) := by
  subst h
  simp [cohomologyCast_rfl_apply]

private lemma mem_indet_cohomologyCast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    {y : SingCohomology X (a + (N - 1))} (hy : y ∈ indeterminacy S α z N hN a) :
    cohomologyCast (by omega : a + (N - 1) = b + (N - 1)) y ∈ indeterminacy S α z N hN b := by
  subst h
  simpa [cohomologyCast_rfl_apply] using hy

private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n) :
    cohomologyMap (ContinuousMap.const X y₀) n x = 0 := by
  let f1 : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let f2 : C(PUnit.{1}, Y) := ContinuousMap.const PUnit.{1} y₀
  have hcomp : ContinuousMap.const X y₀ = f2.comp f1 := by
    ext _; rfl
  rw [hcomp, cohomologyMap_comp_apply]
  haveI : Subsingleton (SingCohomology PUnit.{1} n) := punit_H_subsingleton n hn
  have h0 : cohomologyMap f2 n x = 0 := Subsingleton.elim _ _
  simp [h0]

private def homotopyFiber_kMap_comp_proj_nullhomotopic {B K : Type}
    [TopologicalSpace B] [TopologicalSpace K] (k : C(B, K)) (b₀ : K) :
    ContinuousMap.Homotopy (ContinuousMap.const (HomotopyFiber k b₀) b₀)
      (k.comp (homotopyFiberProj k b₀)) where
  toFun p := p.2.1.2 p.1
  continuous_toFun :=
    ContinuousEval.continuous_eval.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_snd).prod_mk continuous_fst)
  map_zero_left p := p.2.1
  map_one_left p := p.2.2

private lemma inDomain_homotopyFiber_fund {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) {k : ℕ} (d : StdCycle S α k) (m : ℕ) (hm : 1 ≤ m)
    (td : TwoStageUniversalData S α σ ι d m hm) :
    InDomain S d.J m
      (cohomologyMap (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) m (ι.ι m)) := by
  intro r hr
  have hr' : r < d.J + 1 := Nat.lt_succ_of_le hr
  let rFin : Fin (d.J + 1) := ⟨r, hr'⟩
  rw [hS.natural (2 ^ r) (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) m (ι.ι m)]
  rw [← td.hkMap rFin]
  rw [← cohomologyMap_comp_apply]
  have hcomp :
      ((emProdProj m d.J rFin).comp td.kMap).comp
        (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) =
      (emProdProj m d.J rFin).comp
        (td.kMap.comp (homotopyFiberProj td.kMap (td.kMap (emBasepoint m)))) := by
    ext _; rfl
  rw [hcomp, cohomologyMap_comp_apply]
  have hhtpy := homotopyFiber_kMap_comp_proj_nullhomotopic td.kMap (td.kMap (emBasepoint m))
  rw [← homotopy_invariance hhtpy (m + 2 ^ r)]
  have hpos : 1 ≤ m + 2 ^ r := Nat.le_add_right_of_le hm
  rw [cohomologyMap_const_eq_zero _ (m + 2 ^ r) hpos]

private lemma inDomain_pullback {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {J m : ℕ} {u : SingCohomology Y m} (hu : InDomain S J m u) :
    InDomain S J m (cohomologyMap f m u) := by
  intro r hr
  rw [hS.natural (2 ^ r) f m u, hu r hr, map_zero]

private lemma act_zero_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) :
    α.act d 0 m u = 0 := by
  have h := hα.act_add d 0 0 m u
  simp only [add_zero] at h
  exact (add_left_eq_self.mp h.symm)

private lemma sq_eq_zero_of_lt_two_pow {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {J m : ℕ} {u : SingCohomology X m} (hu : InDomain S J m u) :
    ∀ {r : ℕ}, r ≤ J → ∀ {i : ℕ}, 1 ≤ i → i < 2 ^ r → S.sq i m u = 0 := by
  intro r hr i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi1 hir
    by_cases hpow : ∃ s : ℕ, i = 2 ^ s
    · rcases hpow with ⟨s, rfl⟩
      have hsr : s < r := by
        by_contra hge
        have hle : r ≤ s := Nat.le_of_not_lt hge
        exact Nat.not_le_of_gt hir (Nat.pow_le_pow_right (by omega) hle)
      exact hu s (by omega)
    · push_neg at hpow
      have hdec : Specs.SteenrodAlgebra.sq i ∈ steenrodDecomposable i :=
        sq_mem_decomposable_of_not_pow_two i hi1 hpow
      have hact : ∀ x : SteenrodAlgebra, x ∈ steenrodDecomposable i →
          ∀ hx : x ∈ steenrodDegreePiece i, α.act i ⟨x, hx⟩ m u = 0 := by
        intro x hxdec
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxdec
        · rintro x ⟨a, b, ha, hb, hab, y, hy, rfl⟩ hxdeg
          have hmul := hα.act_mul a b ⟨y, hy⟩ ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩ m u
            (by simpa [hab] using hxdeg)
          have hbi : b < i := by omega
          have hsqb : S.sq b m u = 0 := ih b hbi (by omega) (by omega)
          rw [hα.act_sq b m u, hsqb, map_zero] at hmul
          have hcast0 : α.act (a + b) ⟨y * Specs.SteenrodAlgebra.sq b, by simpa [hab] using hxdeg⟩ m u = 0 := by
            have := congrArg (cohomologyCast (by omega : m + (a + b) = (m + b) + a)).symm hmul
            simpa using this
          subst hab
          exact hcast0
        · intro hx0
          exact act_zero_eq_zero hα i m u
        · intro x y hxdec' hydec' ihx ihy hxydeg
          have hxdeg : x ∈ steenrodDegreePiece i := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hxdec'
            · rintro z ⟨a, b, _, _, hab, w, hw, rfl⟩
              subst hab
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨I, rfl, rfl⟩
                have hmul_mon : sqMonomial I * Specs.SteenrodAlgebra.sq b = sqMonomial (I ++ [b]) := by
                  simp [sqMonomial]
                rw [hmul_mon]
                exact Submodule.subset_span ⟨I ++ [b], by simp, rfl⟩
              · simp
              · intro p q _ _ hp hq; rw [add_mul]; exact add_mem hp hq
              · intro c p _ hp; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
            · exact zero_mem _
            · intro p q _ _ hp hq; exact add_mem hp hq
            · intro c p _ hp; exact Submodule.smul_mem _ c hp
          have hydeg : y ∈ steenrodDegreePiece i := by
            have : y = (x + y) - x := by abel
            rw [this]
            exact sub_mem hxydeg hxdeg
          have hsum := hα.act_add i ⟨x, hxdeg⟩ ⟨y, hydeg⟩ m u
          have heq : (⟨x, hxdeg⟩ + ⟨y, hydeg⟩ : ↥(steenrodDegreePiece i)) = ⟨x + y, hxydeg⟩ := rfl
          rw [heq] at hsum
          rw [hsum, ihx hxdeg, ihy hydeg, add_zero]
        · intro c x _ ihx hcxdeg
          fin_cases c
          · change α.act i ⟨0 • x, hcxdeg⟩ m u = 0
            have : (⟨0 • x, hcxdeg⟩ : ↥(steenrodDegreePiece i)) = 0 := by
              ext; simp
            rw [this]
            exact act_zero_eq_zero hα i m u
          · change α.act i ⟨(1 : ZMod 2) • x, hcxdeg⟩ m u = 0
            have hxdeg : x ∈ steenrodDegreePiece i := by simpa using hcxdeg
            have : (⟨(1 : ZMod 2) • x, hcxdeg⟩ : ↥(steenrodDegreePiece i)) = ⟨x, hxdeg⟩ := by
              ext; simp
            rw [this]
            exact ihx hxdeg
      rw [← hα.act_sq i m u]
      exact hact (Specs.SteenrodAlgebra.sq i) hdec (sq_mem_degreePiece i)

private lemma inDomain_cupProduct {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] {J m₁ m₂ : ℕ}
    {u₁ : SingCohomology X m₁} {u₂ : SingCohomology X m₂}
    (hu₁ : InDomain S J m₁ u₁) (hu₂ : InDomain S J m₂ u₂) :
    InDomain S J (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) := by
  intro r hr
  rw [hS.sq_cartan (2 ^ r) m₁ m₂ u₁ u₂]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ 2 ^ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [dif_pos hi_le]
  by_cases hi0 : i = 0
  · subst hi0
    simp [hu₂ r hr]
  · by_cases hitop : i = 2 ^ r
    · subst hitop
      simp [hu₁ r hr]
    · have h1 : S.sq i m₁ u₁ = 0 :=
        sq_eq_zero_of_lt_two_pow hα hu₁ hr (by omega) (by omega)
      simp [h1]

private def prodSwap (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    C(A × B, B × A) where
  toFun p := (p.2, p.1)
  continuous_toFun := continuous_snd.prod_mk continuous_fst

private lemma swap_pullback_cartanRHS {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {m₁ m₂ dN : ℕ}
    (u₁ : SingCohomology A m₁) (u₂ : SingCohomology B m₂)
    (φ₁ : SingCohomology A (m₁ + dN)) (φ₂ : SingCohomology B (m₂ + dN)) :
    cohomologyCast (by omega : (m₂ + m₁) + dN = (m₁ + m₂) + dN)
      (cohomologyMap (prodSwap A B) ((m₂ + m₁) + dN)
        (cohomologyCast (by omega : (m₂ + dN) + m₁ = (m₂ + m₁) + dN)
            (cupProduct (m₂ + dN) m₁
              (cohomologyMap ContinuousMap.fst (m₂ + dN) φ₂)
              (cohomologyMap ContinuousMap.snd m₁ u₁)) +
          cohomologyCast (by omega : m₂ + (m₁ + dN) = (m₂ + m₁) + dN)
            (cupProduct m₂ (m₁ + dN)
              (cohomologyMap ContinuousMap.fst m₂ u₂)
              (cohomologyMap ContinuousMap.snd (m₁ + dN) φ₁)))) =
    cohomologyCast (by omega : (m₁ + dN) + m₂ = (m₁ + m₂) + dN)
        (cupProduct (m₁ + dN) m₂
          (cohomologyMap ContinuousMap.fst (m₁ + dN) φ₁)
          (cohomologyMap ContinuousMap.snd m₂ u₂)) +
      cohomologyCast (by omega : m₁ + (m₂ + dN) = (m₁ + m₂) + dN)
        (cupProduct m₁ (m₂ + dN)
          (cohomologyMap ContinuousMap.fst m₁ u₁)
          (cohomologyMap ContinuousMap.snd (m₂ + dN) φ₂)) := by
  have hfst : ContinuousMap.fst.comp (prodSwap A B) = (ContinuousMap.snd : C(A × B, B)) := rfl
  have hsnd : ContinuousMap.snd.comp (prodSwap A B) = (ContinuousMap.fst : C(A × B, A)) := rfl
  rw [map_add, map_add,
      cohomologyMap_cohomologyCast, cohomologyMap_cohomologyCast,
      cohomologyCast_trans, cohomologyCast_trans,
      cupProduct_natural, cupProduct_natural,
      ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply,
      ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply,
      hfst, hsnd]
  have hc1 := cupProduct_comm (A × B) m₁ (m₂ + dN)
    (cohomologyMap ContinuousMap.fst m₁ u₁) (cohomologyMap ContinuousMap.snd (m₂ + dN) φ₂)
  have hc2 := cupProduct_comm (A × B) (m₁ + dN) m₂
    (cohomologyMap ContinuousMap.fst (m₁ + dN) φ₁) (cohomologyMap ContinuousMap.snd m₂ u₂)
  refine Eq.trans (add_comm _ _) ?_
  congr 1
  · rw [hc2, cohomologyCast_trans]
  · rw [hc1, cohomologyCast_trans]

private lemma swap_prodMap_fiber {A B F : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace F]
    (i₂ : C(F, B)) :
    (prodSwap A B).comp (ContinuousMap.prodMap (ContinuousMap.id A) i₂) =
      (ContinuousMap.prodMap i₂ (ContinuousMap.id A)).comp (prodSwap A F) := by
  ext p <;> rfl

theorem universalProductCartanModIndet : UniversalProductCartanModIndet := by
  intro S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  have hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
  have hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
  let td₁ := u.univ m₁ hm₁_pos
  let td₂ := u.univ m₂ hm₂_pos
  let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
  let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
  let u₁ : SingCohomology (E₁ × E₂) m₁ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₁ (ι.ι m₁)
  let u₂ : SingCohomology (E₁ × E₂) m₂ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₂ (ι.ι m₂)
  let φ₁ : SingCohomology (E₁ × E₂) (m₁ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.fst (m₁ + (d.N - 1)) td₁.φ
  let φ₂ : SingCohomology (E₁ × E₂) (m₂ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.snd (m₂ + (d.N - 1)) td₂.φ
  have hu₁_dom : InDomain S d.J m₁ u₁ := by
    have hcomp : u₁ = cohomologyMap ContinuousMap.fst m₁
        (cohomologyMap (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁)) :=
      cohomologyMap_comp_apply ContinuousMap.fst
        (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁)
    rw [hcomp]
    exact inDomain_pullback hS _ (inDomain_homotopyFiber_fund hS ι d m₁ hm₁_pos td₁)
  have hu₂_dom : InDomain S d.J m₂ u₂ := by
    have hcomp : u₂ = cohomologyMap ContinuousMap.snd m₂
        (cohomologyMap (homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))) m₂ (ι.ι m₂)) :=
      cohomologyMap_comp_apply ContinuousMap.snd
        (homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))) m₂ (ι.ι m₂)
    rw [hcomp]
    exact inDomain_pullback hS _ (inDomain_homotopyFiber_fund hS ι d m₂ hm₂_pos td₂)
  have hprod_dom : InDomain S d.J (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) :=
    inDomain_cupProduct hS hα hu₁_dom hu₂_dom
  refine ⟨hprod_dom, ?_⟩
  let R : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (d.N - 1)) :=
    cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
        (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂) +
      cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
        (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂)
  obtain ⟨c₁, hc₁_indet, hc₁_fib⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic.cartanProdFiberLift
      S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  obtain ⟨c₂', hc₂'_indet, hc₂'_fib⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic.cartanProdFiberLift
      S α σ hS hα hσ ι k hk d u m₂ m₁ hm₂ hm₁
  let sw : C(E₁ × E₂, E₂ × E₁) := prodSwap E₁ E₂
  have hcomm : (m₂ + m₁) + (d.N - 1) = (m₁ + m₂) + (d.N - 1) := by omega
  let c₂ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (d.N - 1)) :=
    cohomologyCast hcomm (cohomologyMap sw ((m₂ + m₁) + (d.N - 1)) c₂')
  have hswR : cohomologyCast hcomm
      (cohomologyMap sw ((m₂ + m₁) + (d.N - 1))
        (cohomologyCast (by omega : (m₂ + (d.N - 1)) + m₁ = (m₂ + m₁) + (d.N - 1))
            (cupProduct (m₂ + (d.N - 1)) m₁
              (cohomologyMap ContinuousMap.fst (m₂ + (d.N - 1)) td₂.φ)
              (cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₁ (ι.ι m₁))) +
          cohomologyCast (by omega : m₂ + (m₁ + (d.N - 1)) = (m₂ + m₁) + (d.N - 1))
            (cupProduct m₂ (m₁ + (d.N - 1))
              (cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₂ (ι.ι m₂))
              (cohomologyMap ContinuousMap.snd (m₁ + (d.N - 1)) td₁.φ)))) = R := by
    have h1 := swap_pullback_cartanRHS
      (cohomologyMap (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁))
      (cohomologyMap (homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))) m₂ (ι.ι m₂))
      td₁.φ td₂.φ
    simpa [sw, R, u₁, u₂, φ₁, φ₂, cohomologyMap_comp_apply] using h1
  let i₁ := homotopyFiberIncl td₁.kMap (emBasepoint m₁)
  let i₂ := homotopyFiberIncl td₂.kMap (emBasepoint m₂)
  have hD₁_zero :
      cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂))
        ((m₁ + m₂) + (d.N - 1)) (c₁ - R) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hc₁_fib
  have hD₂_zero :
      cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂)
        ((m₁ + m₂) + (d.N - 1)) (c₂ - R) = 0 := by
    rw [map_sub, sub_eq_zero]
    dsimp only [c₂]
    rw [← hswR, cohomologyMap_cohomologyCast, cohomologyMap_cohomologyCast]
    congr 1
    rw [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, swap_prodMap_fiber i₂,
        cohomologyMap_comp_apply, cohomologyMap_comp_apply]
    exact congrArg (cohomologyMap (prodSwap E₁ _) ((m₂ + m₁) + (d.N - 1))) hc₂'_fib
  let u₂' : SingCohomology (E₂ × E₁) m₂ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₂ (ι.ι m₂)
  let u₁' : SingCohomology (E₂ × E₁) m₁ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₁ (ι.ι m₁)
  have hprod'_dom : InDomain S d.J (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁') := by
    have hu₂'_dom : InDomain S d.J m₂ u₂' := by
      have hcomp : u₂' = cohomologyMap ContinuousMap.fst m₂
          (cohomologyMap (homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))) m₂ (ι.ι m₂)) :=
        cohomologyMap_comp_apply ContinuousMap.fst
          (homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))) m₂ (ι.ι m₂)
      rw [hcomp]
      exact inDomain_pullback hS _ (inDomain_homotopyFiber_fund hS ι d m₂ hm₂_pos td₂)
    have hu₁'_dom : InDomain S d.J m₁ u₁' := by
      have hcomp : u₁' = cohomologyMap ContinuousMap.snd m₁
          (cohomologyMap (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁)) :=
        cohomologyMap_comp_apply ContinuousMap.snd
          (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁)
      rw [hcomp]
      exact inDomain_pullback hS _ (inDomain_homotopyFiber_fund hS ι d m₁ hm₁_pos td₁)
    exact inDomain_cupProduct hS hα hu₂'_dom hu₁'_dom
  have hsw_u : cohomologyMap sw (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁') =
      cupProduct m₂ m₁ u₂ u₁ := by
    rw [cupProduct_natural]
    have h1 : cohomologyMap sw m₂ u₂' = u₂ := by
      dsimp only [u₂', u₂, sw]
      rw [← cohomologyMap_comp_apply]
      rfl
    have h2 : cohomologyMap sw m₁ u₁' = u₁ := by
      dsimp only [u₁', u₁, sw]
      rw [← cohomologyMap_comp_apply]
      rfl
    rw [h1, h2]
  have hnat := u.op.natural sw (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁') hprod'_dom
  rw [hsw_u] at hnat
  have hpb_indet :
      cohomologyMap sw ((m₂ + m₁) + (d.N - 1))
        (u.op.val (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁')) -
        cohomologyMap sw ((m₂ + m₁) + (d.N - 1)) c₂' ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₂ + m₁) := by
    rw [← map_sub]
    exact cohomologyMap_mem_indet hα sw hc₂'_indet
  have hsum_indet :
      u.op.val (m₂ + m₁) (cupProduct m₂ m₁ u₂ u₁) -
        cohomologyMap sw ((m₂ + m₁) + (d.N - 1)) c₂' ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₂ + m₁) :=
    sub_mem_trans hnat hpb_indet
  have hc₂_indet :
      u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₂ ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) := by
    have hcast := mem_indet_cohomologyCast (Nat.add_comm m₂ m₁) hsum_indet
    rw [map_sub] at hcast
    have hval_eq :
        cohomologyCast hcomm (u.op.val (m₂ + m₁) (cupProduct m₂ m₁ u₂ u₁)) =
          u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) := by
      rw [cupProduct_comm (E₁ × E₂) m₁ m₂ u₁ u₂]
      rw [op_val_cohomologyCast u.op (Nat.add_comm m₂ m₁) (cupProduct m₂ m₁ u₂ u₁)]
    simpa [c₂, hval_eq] using hcast
  have hD_diff : (c₁ - R) - (c₂ - R) ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) :=
    sub_diff_mem hc₁_indet hc₂_indet
  have hD₁_indet : c₁ - R ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic.cartanProdKunnethKill
      S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂ (c₁ - R) (c₂ - R) hD₁_zero hD₂_zero hD_diff
  exact sub_mem_trans hc₁_indet hD₁_indet

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Basic

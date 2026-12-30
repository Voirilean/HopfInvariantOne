import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct

/-!
# Cohomology, Cross-Product, and Indeterminacy Helpers for `CartanProdKunnethKill`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct

noncomputable section

lemma add_self_eq_zero_coho {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

lemma neg_eq_self_coho {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : -x = x := by
  have h := add_self_eq_zero_coho x
  exact neg_eq_of_add_eq_zero_left h

lemma sub_eq_add_coho {X : Type} [TopologicalSpace X] {n : ℕ}
    (x y : SingCohomology X n) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_coho]

lemma eq_of_add_eq_zero_coho {X : Type} [TopologicalSpace X] {n : ℕ}
    {x y : SingCohomology X n} (h : x + y = 0) : x = y := by
  have := neg_eq_of_add_eq_zero_left h
  rw [neg_eq_self_coho] at this
  exact this.symm

lemma crossProd_zero_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (b : SingCohomology Y q) : crossProd p q (0 : SingCohomology X p) b = 0 := by
  simp [crossProd]

lemma crossProd_zero_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology X p) : crossProd p q a (0 : SingCohomology Y q) = 0 := by
  simp [crossProd]

lemma crossProd_add_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a₁ a₂ : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q (a₁ + a₂) b = crossProd p q a₁ b + crossProd p q a₂ b := by
  simp [crossProd, map_add]

lemma crossProd_add_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology X p) (b₁ b₂ : SingCohomology Y q) :
    crossProd p q a (b₁ + b₂) = crossProd p q a b₁ + crossProd p q a b₂ := by
  simp [crossProd, map_add]

lemma crossProd_smul_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (c : ZMod 2) (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q (c • a) b = c • crossProd p q a b := by
  simp [crossProd, map_smul]

lemma crossProd_smul_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (c : ZMod 2) (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q a (c • b) = c • crossProd p q a b := by
  simp [crossProd, map_smul]

def swapProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, Y × X) where
  toFun p := (p.2, p.1)
  continuous_toFun := continuous_snd.prod_mk continuous_fst

lemma crossProd_swapProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology Y p) (b : SingCohomology X q) :
    cohomologyMap (swapProd X Y) (p + q) (crossProd p q a b) =
      cohomologyCast (Nat.add_comm q p) (crossProd q p b a) := by
  simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have h1 : (ContinuousMap.fst : C(Y × X, Y)).comp (swapProd X Y) = ContinuousMap.snd := by
    ext x; rfl
  have h2 : (ContinuousMap.snd : C(Y × X, X)).comp (swapProd X Y) = ContinuousMap.fst := by
    ext x; rfl
  rw [h1, h2, cupProduct_comm]

lemma ker_zero_of_span_one {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (x₁ : X₁) (f : C(X₁, X₂)) (a : SingCohomology X₂ 0)
    (hspan : a ∈ Submodule.span (ZMod 2) {cohomologyOne X₂})
    (hker : cohomologyMap f 0 a = 0) : a = 0 := by
  rw [Submodule.mem_span_singleton] at hspan
  rcases hspan with ⟨c, rfl⟩
  fin_cases c
  · simp
  · exfalso
    have h1 : cohomologyMap f 0 (cohomologyOne X₂) = 0 := by
      simpa using hker
    rw [cohomologyMap_one] at h1
    have hval := congrFun (congrArg Subtype.val h1) (ContinuousMap.const (StdSimplex 0) x₁)
    change (1 : ZMod 2) = 0 at hval
    exact one_ne_zero hval

lemma indet_natural {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℕ)
    {x : SingCohomology Y (m + (N - 1))}
    (hx : x ∈ indeterminacy S α z N hN m) :
    cohomologyMap f (m + (N - 1)) x ∈ indeterminacy S α z N hN m := by
  refine Submodule.span_induction
    (p := fun y _ => cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN m)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hr, w, rfl⟩
    rw [coefActLow, cohomologyMap_cast, ← hα.act_natural]
    exact Submodule.subset_span ⟨r, hr, cohomologyMap f (m + 2 ^ r - 1) w, rfl⟩
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; dsimp only at hu hv ⊢; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; dsimp only at hu ⊢; rw [map_smul]; exact Submodule.smul_mem _ c hu

lemma act_cupProduct_left_const {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] {d p q : ℕ}
    {x : SingCohomology X p} {y : SingCohomology X q}
    (hx : ∀ j : ℕ, 0 < j → j ≤ d → S.sq j p x = 0)
    (a : ↥(steenrodDegreePiece d)) :
    α.act d a (p + q) (cupProduct p q x y) =
      cohomologyCast (by omega : p + (q + d) = (p + q) + d)
        (cupProduct p (q + d) x (α.act d a q y)) := by
  rw [cupProduct_comm X p q x y,
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.act_cohomologyCast,
    act_cupProduct_of_sq_zero hS hα hx a, cohomologyCast_trans,
    cupProduct_comm X (q + d) p (α.act d a q y) x, cohomologyCast_trans]

lemma sq_crossProd_left_const_aux {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {d p : ℕ} {a : SingCohomology X p}
    (ha : ∀ j : ℕ, 0 < j → j ≤ d → S.sq j p a = 0) :
    ∀ j : ℕ, 0 < j → j ≤ d → S.sq j p (cohomologyMap (ContinuousMap.fst : C(X × Y, X)) p a) = 0 := by
  intro j hj hjd
  rw [hS.natural, ha j hj hjd, map_zero]

lemma coefActLow_crossProd_left_const {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p m r : ℕ) (hr : 2 ^ r ≤ N) (a : SingCohomology X p)
    (ha : ∀ j : ℕ, 0 < j → j ≤ N - 2 ^ r → S.sq j p a = 0)
    (b : SingCohomology Y (m + 2 ^ r - 1)) :
    coefActLow S α z N hN (X := X × Y) (p + m) r hr
      (cohomologyCast (by have := Nat.two_pow_pos r; omega :
          p + (m + 2 ^ r - 1) = (p + m) + 2 ^ r - 1) (crossProd p (m + 2 ^ r - 1) a b)) =
      cohomologyCast (by omega : p + (m + (N - 1)) = (p + m) + (N - 1))
        (crossProd p (m + (N - 1)) a (coefActLow S α z N hN (X := Y) m r hr b)) := by
  unfold coefActLow crossProd
  rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.act_cohomologyCast,
    cohomologyCast_trans,
    act_cupProduct_left_const hS hα (sq_crossProd_left_const_aux (Y := Y) hS ha),
    cohomologyCast_trans, hα.act_natural, cohomologyMap_cast, cupProduct_cast_right,
    cohomologyCast_trans]

lemma coefActLow_crossProd_one_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (m r : ℕ) (hr : 2 ^ r ≤ N)
    (b : SingCohomology Y (m + 2 ^ r - 1)) :
    coefActLow S α z N hN (X := X × Y) m r hr
      (cohomologyCast (Nat.zero_add _) (crossProd 0 (m + 2 ^ r - 1) (cohomologyOne X) b)) =
      cohomologyCast (Nat.zero_add _)
        (crossProd 0 (m + (N - 1)) (cohomologyOne X) (coefActLow S α z N hN (X := Y) m r hr b)) := by
  have ha : ∀ j : ℕ, 0 < j → j ≤ N - 2 ^ r → S.sq j 0 (cohomologyOne X) = 0 := fun j hj _ =>
    hS.sq_instability j (cohomologyOne X) hj
  unfold coefActLow crossProd
  rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.act_cohomologyCast,
    cohomologyCast_trans,
    act_cupProduct_left_const hS hα (sq_crossProd_left_const_aux (Y := Y) hS ha),
    cohomologyCast_trans, hα.act_natural, cohomologyMap_cast, cupProduct_cast_right,
    cohomologyCast_trans]

lemma crossProd_mem_indet_of_sq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p m : ℕ) (a : SingCohomology X p)
    (ha : ∀ j : ℕ, 0 < j → j ≤ N - 1 → S.sq j p a = 0)
    {b : SingCohomology Y (m + (N - 1))}
    (hb : b ∈ indeterminacy S α z N hN m) :
    cohomologyCast (by omega : p + (m + (N - 1)) = (p + m) + (N - 1))
      (crossProd p (m + (N - 1)) a b) ∈ indeterminacy S α z N hN (X := X × Y) (p + m) := by
  refine Submodule.span_induction
    (p := fun y _ =>
      cohomologyCast (by omega : p + (m + (N - 1)) = (p + m) + (N - 1))
        (crossProd p (m + (N - 1)) a y) ∈ indeterminacy S α z N hN (X := X × Y) (p + m))
    ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨r, hr, w, rfl⟩
    have ha' : ∀ j : ℕ, 0 < j → j ≤ N - 2 ^ r → S.sq j p a = 0 := fun j hj hle =>
      ha j hj (by have := Nat.two_pow_pos r; omega)
    have hEq := coefActLow_crossProd_left_const hS hα hN p m r hr a ha' w
    rw [← hEq]
    exact Submodule.subset_span ⟨r, hr, _, rfl⟩
  · dsimp only; rw [crossProd_zero_right, map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    dsimp only at hu hv ⊢
    rw [crossProd_add_right, map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    dsimp only at hu ⊢
    rw [crossProd_smul_right, map_smul]
    exact Submodule.smul_mem _ c hu

lemma indet_sphere_prod_decomp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {Y : Type} [TopologicalSpace Y] (m m₂ : ℕ) (hm : 1 ≤ m)
    (g : SingCohomology (Sphere m) m)
    (hdecomp : ∀ (n : ℕ) (_hmle : m ≤ n) (w : SingCohomology (Sphere m × Y) n),
      ∃ (y₀ : SingCohomology Y n) (y₁ : SingCohomology Y (n - m)),
        w = cohomologyCast (Nat.zero_add n) (crossProd 0 n (cohomologyOne (Sphere m)) y₀) +
            cohomologyCast (by omega : m + (n - m) = n) (crossProd m (n - m) g y₁))
    {w : SingCohomology (Sphere m × Y) ((m + m₂) + (N - 1))}
    (hw : w ∈ indeterminacy S α z N hN (m + m₂)) :
    ∃ (y₀ : SingCohomology Y ((m + m₂) + (N - 1)))
      (y₁ : SingCohomology Y (m₂ + (N - 1))),
      y₁ ∈ indeterminacy S α z N hN m₂ ∧
      w = cohomologyCast (Nat.zero_add _) (crossProd 0 _ (cohomologyOne (Sphere m)) y₀) +
          cohomologyCast (by omega : m + (m₂ + (N - 1)) = (m + m₂) + (N - 1))
            (crossProd m (m₂ + (N - 1)) g y₁) := by
  have hsqg : ∀ j : ℕ, 0 < j → S.sq j m g = 0 := fun j hj => by
    haveI : Subsingleton (SingCohomology (Sphere m) (m + j)) :=
      (sphere_cohomology m hm (m + j)).2 (by omega) (by omega)
    exact Subsingleton.elim _ 0
  refine Submodule.span_induction
    (p := fun w _ =>
      ∃ (y₀ : SingCohomology Y ((m + m₂) + (N - 1)))
        (y₁ : SingCohomology Y (m₂ + (N - 1))),
        y₁ ∈ indeterminacy S α z N hN m₂ ∧
        w = cohomologyCast (Nat.zero_add _) (crossProd 0 _ (cohomologyOne (Sphere m)) y₀) +
            cohomologyCast (by omega : m + (m₂ + (N - 1)) = (m + m₂) + (N - 1))
              (crossProd m (m₂ + (N - 1)) g y₁))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨r, hr, v, rfl⟩
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    obtain ⟨u₀, u₁, hv⟩ := hdecomp ((m + m₂) + 2 ^ r - 1) (by omega) v
    have hu₁_deg : (m + m₂) + 2 ^ r - 1 - m = m₂ + 2 ^ r - 1 := by omega
    let u₁' : SingCohomology Y (m₂ + 2 ^ r - 1) := cohomologyCast hu₁_deg u₁
    have hv' : v =
        cohomologyCast (Nat.zero_add _)
          (crossProd 0 ((m + m₂) + 2 ^ r - 1) (cohomologyOne (Sphere m)) u₀) +
        cohomologyCast (by omega : m + (m₂ + 2 ^ r - 1) = (m + m₂) + 2 ^ r - 1)
          (crossProd m (m₂ + 2 ^ r - 1) g u₁') := by
      rw [hv]
      congr 1
      unfold u₁'
      simp only [crossProd, cohomologyMap_cast, cupProduct_cast_right, cohomologyCast_trans]
    have hterm0 := coefActLow_crossProd_one_left hS hα hN (X := Sphere m) (Y := Y) (m + m₂) r hr u₀
    have hterm1 := coefActLow_crossProd_left_const hS hα hN (X := Sphere m) (Y := Y) m m₂ r hr g
      (fun j hj _ => hsqg j hj) u₁'
    refine ⟨coefActLow S α z N hN (m + m₂) r hr u₀, coefActLow S α z N hN m₂ r hr u₁',
      Submodule.subset_span ⟨r, hr, u₁', rfl⟩, ?_⟩
    have hadd : coefActLow S α z N hN (X := Sphere m × Y) (m + m₂) r hr v =
        coefActLow S α z N hN (X := Sphere m × Y) (m + m₂) r hr
          (cohomologyCast (Nat.zero_add _)
            (crossProd 0 ((m + m₂) + 2 ^ r - 1) (cohomologyOne (Sphere m)) u₀)) +
        coefActLow S α z N hN (X := Sphere m × Y) (m + m₂) r hr
          (cohomologyCast (by omega : m + (m₂ + 2 ^ r - 1) = (m + m₂) + 2 ^ r - 1)
            (crossProd m (m₂ + 2 ^ r - 1) g u₁')) := by
      unfold coefActLow
      rw [hv', map_add, map_add]
    rw [hadd, hterm0, hterm1]
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    simp [crossProd_zero_right]
  · rintro u v _ _ ⟨y₀, y₁, hy₁, rfl⟩ ⟨y₀', y₁', hy₁', rfl⟩
    refine ⟨y₀ + y₀', y₁ + y₁', Submodule.add_mem _ hy₁ hy₁', ?_⟩
    simp only [crossProd_add_right, map_add]
    abel
  · rintro c u _ ⟨y₀, y₁, hy₁, rfl⟩
    refine ⟨c • y₀, c • y₁, Submodule.smul_mem _ c hy₁, ?_⟩
    simp only [crossProd_smul_right, map_smul, smul_add]

lemma univ_sq_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
    (u : UniversalCosetOp S α σ ι k hk d) (m : ℕ) (hm : 1 ≤ m) :
    let kMap := (u.univ m hm).kMap
    let p := homotopyFiberProj kMap (kMap (emBasepoint m))
    ∀ j : ℕ, 0 < j → j ≤ 2 ^ k → S.sq j m (cohomologyMap p m (ι.ι m)) = 0 := by
  intro kMap p
  have hpow : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m (cohomologyMap p m (ι.ι m)) = 0 := by
    intro r hr
    let r' : Fin (d.J + 1) := ⟨r, by have := d.hJk; omega⟩
    rw [hS.natural, ← (u.univ m hm).hkMap r', ← cohomologyMap_comp]
    let H : ContinuousMap.Homotopy (kMap.comp p)
        (ContinuousMap.const (HomotopyFiber kMap (kMap (emBasepoint m))) (kMap (emBasepoint m))) := {
      toFun := fun q => q.2.1.2 (unitInterval.symm q.1)
      continuous_toFun :=
        ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
            (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun e => by
        change e.1.2 (unitInterval.symm 0) = kMap e.1.1
        rw [unitInterval.symm_zero]
        exact e.2.2
      map_one_left := fun e => by
        change e.1.2 (unitInterval.symm 1) = kMap (emBasepoint m)
        rw [unitInterval.symm_one]
        exact e.2.1
    }
    have hcomp : ((emProdProj m d.J r').comp kMap).comp p =
        (emProdProj m d.J r').comp (kMap.comp p) := by
      ext e; rfl
    rw [hcomp, cohomologyMap_comp, homotopy_invariance H (m + 2 ^ r), ← cohomologyMap_comp]
    have hconst : (emProdProj m d.J r').comp
        (ContinuousMap.const (HomotopyFiber kMap (kMap (emBasepoint m))) (kMap (emBasepoint m))) =
        ContinuousMap.const (HomotopyFiber kMap (kMap (emBasepoint m)))
          (kMap (emBasepoint m) r') := by
      ext e; rfl
    rw [hconst]
    exact cohomologyMap_const_eq_zero _ (m + 2 ^ r) (by have := hm; have := Nat.two_pow_pos r; omega) _
  exact sq_eq_zero_of_pow_two_zero hα hpow

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers

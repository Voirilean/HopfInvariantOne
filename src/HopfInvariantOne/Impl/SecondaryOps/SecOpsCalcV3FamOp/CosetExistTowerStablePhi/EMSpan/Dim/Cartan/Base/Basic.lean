import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.NonDeg

/-!
# Base Case `n = 1` of the Cartan–Serre Polynomial Cohomology Theorem

Proves `EMSpace1CartanPoly` (`IsCartanPolyRing 1`):
`H^*(emSpace 1; ℤ₂)` is a polynomial algebra on a single degree-1 generator `ι₁`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.NonDeg

/-! ### Part 1: At most one nonzero class in `SingCohomology (emSpace 1) k` -/

private lemma normSimpCochain_em1_unique_ne_zero (k : ℕ)
    {a b : NormSimpCochain (emSimpSet 1) k} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  have hex_a : ∃ c₀, a.1 c₀ ≠ 0 := by
    by_contra h; push_neg at h
    exact ha (Subtype.ext (funext h))
  have hex_b : ∃ c₁, b.1 c₁ ≠ 0 := by
    by_contra h; push_neg at h
    exact hb (Subtype.ext (funext h))
  obtain ⟨c₀, hc₀⟩ := hex_a
  obtain ⟨c₁, hc₁⟩ := hex_b
  have hnd₀ : ¬ IsDegenerate (emSimpSet 1) c₀ := fun hd => hc₀ (a.2 c₀ hd)
  have hnd₁ : ¬ IsDegenerate (emSimpSet 1) c₁ := fun hd => hc₁ (b.2 c₁ hd)
  have hceq : c₀ = c₁ := nondeg_emSimpSet1_unique c₀ c₁ hnd₀ hnd₁
  subst hceq
  apply Subtype.ext; funext x
  by_cases hx : IsDegenerate (emSimpSet 1) x
  · rw [a.2 x hx, b.2 x hx]
  · have hxeq : x = c₀ := nondeg_emSimpSet1_unique x c₀ hx hnd₀
    subst hxeq
    rw [zmod2_eq_one_of_ne_zero hc₀, zmod2_eq_one_of_ne_zero hc₁]

private lemma normSimpCohom_em1_unique_ne_zero (k : ℕ)
    {u v : NormSimpCohomology (emSimpSet 1) k} (hu : u ≠ 0) (hv : v ≠ 0) : u = v := by
  cases k with
  | zero =>
    apply Subtype.ext
    refine normSimpCochain_em1_unique_ne_zero 0 ?_ ?_
    · intro h; exact hu (Subtype.ext h)
    · intro h; exact hv (Subtype.ext h)
  | succ m =>
    refine Submodule.Quotient.induction_on _ u (fun c hc =>
      Submodule.Quotient.induction_on _ v (fun d hd => ?_) hv) hu
    have hc0 : c.1 ≠ 0 := by
      intro h0
      have hcz : c = 0 := Subtype.ext h0
      rw [hcz] at hc
      exact hc (Submodule.Quotient.mk_zero _)
    have hd0 : d.1 ≠ 0 := by
      intro h0
      have hdz : d = 0 := Subtype.ext h0
      rw [hdz] at hd
      exact hd (Submodule.Quotient.mk_zero _)
    have hcd : c = d := Subtype.ext (normSimpCochain_em1_unique_ne_zero (m + 1) hc0 hd0)
    rw [hcd]

private lemma singCohom_em1_unique_ne_zero (k : ℕ)
    {u v : SingCohomology (emSpace 1) k} (hu : u ≠ 0) (hv : v ≠ 0) : u = v := by
  let e1 : NormSimpCohomology (emSimpSet 1) k ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 1) k :=
    LinearEquiv.ofBijective (normToSimpCohom (emSimpSet 1) k)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic.normSimpCohomIso
        (emSimpSet 1) k)
  let e2 : SingCohomology (emSpace 1) k ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 1) k :=
    LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet 1) k)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet 1) k)
  let e : SingCohomology (emSpace 1) k ≃ₗ[ZMod 2] NormSimpCohomology (emSimpSet 1) k :=
    e2.trans e1.symm
  have heu : e u ≠ 0 := fun h => hu (e.injective (by rw [h, map_zero]))
  have hev : e v ≠ 0 := fun h => hv (e.injective (by rw [h, map_zero]))
  exact e.injective (normSimpCohom_em1_unique_ne_zero k heu hev)

/-! ### Part 2: Non-vanishing of cup powers via `RP^∞` -/

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

private lemma cohomologyMap_cohomologyOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_cupPow {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {d : ℕ} (x : SingCohomology Y d) :
    ∀ e : ℕ, cohomologyMap f (e * d) (cupPow x e) = cupPow (cohomologyMap f d x) e
  | 0 => by
    simp only [cupPow]
    rw [cohomologyMap_cohomologyCast, cohomologyMap_cohomologyOne]
  | e + 1 => by
    simp only [cupPow]
    rw [cohomologyMap_cohomologyCast]
    congr 1
    rw [HopfInvariantOne.Impl.Cohomology.Main.cupProduct_natural f (e * d) d (cupPow x e) x,
        cohomologyMap_cupPow f x e]

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (hq : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast hq y) =
      cohomologyCast (congrArg (p + ·) hq) (cupProduct p q x y) := by
  subst hq; rfl

private lemma cupPow_eq_cupPowOdd {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) :
    ∀ k : ℕ, cohomologyCast (Nat.mul_one k) (cupPow x k) = cupPowOdd x k
  | 0 => by
    simp only [cupPow, cupPowOdd]
    rw [cohomologyCast_trans]
  | k + 1 => by
    simp only [cupPow, cupPowOdd]
    rw [cohomologyCast_trans]
    rw [HopfInvariantOne.Impl.Cohomology.Main.cupProduct_comm X (k * 1) 1 (cupPow x k) x]
    rw [cohomologyCast_trans]
    have ih := cupPow_eq_cupPowOdd x k
    rw [← ih, cupProduct_cohomologyCast_right (Nat.mul_one k) x (cupPow x k), cohomologyCast_trans]

private lemma exists_em1_gen_pow_ne_zero :
    ∃ ι₁ : SingCohomology (emSpace 1) 1, ∀ k : ℕ, cupPow ι₁ k ≠ 0 := by
  obtain ⟨RP, hRP⟩ := HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main.rpInfRing
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      1 (le_refl 1) RP.x
  let e_em : SingCohomology (emSpace 1) 1 ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 1) 1 :=
    LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet 1) 1)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet 1) 1)
  let ι₁ : SingCohomology (emSpace 1) 1 := e_em.symm (emFundSimpClass 1)
  have hι₁ : geomRealUnitCohom (emSimpSet 1) 1 ι₁ = emFundSimpClass 1 := e_em.apply_symm_apply _
  have hmap1 : cohomologyMap (geomRealMap φ) 1 ι₁ = cohomologyMap (geomRealCounit RP.space) 1 RP.x := by
    have hinj :=
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (singSimpSet RP.space) 1).1
    apply hinj
    rw [geomRealUnitCohom_natural φ 1 ι₁, hι₁, hφ, geomRealUnitCohom_counit RP.space 1 RP.x]
  refine ⟨ι₁, fun k hzero => ?_⟩
  have hpow : cohomologyMap (geomRealMap φ) (k * 1) (cupPow ι₁ k) =
      cohomologyMap (geomRealCounit RP.space) (k * 1) (cupPow RP.x k) := by
    rw [cohomologyMap_cupPow, cohomologyMap_cupPow, hmap1]
  rw [hzero, map_zero] at hpow
  have hcast : cohomologyMap (geomRealCounit RP.space) k (cupPowOdd RP.x k) = 0 := by
    rw [← cupPow_eq_cupPowOdd RP.x k, cohomologyMap_cohomologyCast, ← hpow, map_zero]
  have hres := congrArg (geomRealUnitCohom (singSimpSet RP.space) k) hcast
  rw [geomRealUnitCohom_counit, map_zero] at hres
  exact hRP.pow_ne_zero k hres

/-! ### Part 3: Assembly of `EMSpace1CartanPoly` -/

private def cartanGen1 : CartanGen 1 :=
  ⟨1, ⟨0, by simp [cartanGenCount]⟩⟩

private lemma cartanGen1_eq (x : CartanGen 1) : x = cartanGen1 := by
  rcases x with ⟨d, i⟩
  by_cases hd : d = 1
  · subst hd
    have hi : i = ⟨0, by simp [cartanGenCount]⟩ := by
      apply Fin.ext
      have hlt : i.1 < cartanGenCount 1 1 := i.2
      simp only [cartanGenCount, ite_true] at hlt
      simp only [Fin.val_zero]
      omega
    subst hi; rfl
  · exfalso
    have hlt : i.1 < cartanGenCount 1 d := i.2
    simp [cartanGenCount, hd] at hlt

private noncomputable def cartanMonomial1 (k : ℕ) : CartanMonomial 1 k :=
  ⟨Finsupp.single cartanGen1 k, by
    rw [Finsupp.sum_single_index (by simp)]
    simp [cartanGen1]⟩

private lemma cartanMonomial1_eq {k : ℕ} (m : CartanMonomial 1 k) : m = cartanMonomial1 k := by
  apply Subtype.ext
  ext x
  rw [cartanGen1_eq x]
  simp only [cartanMonomial1, Finsupp.single_eq_same]
  have hsum := m.2
  have hsub : m.1.support ⊆ {cartanGen1} := fun y _ => Finset.mem_singleton.mpr (cartanGen1_eq y)
  have h1 : m.1.sum (fun y e => e * y.1) = ∑ y ∈ ({cartanGen1} : Finset (CartanGen 1)), m.1 y * y.1 :=
    Finsupp.sum_of_support_subset m.1 hsub _ (fun _ _ => by simp)
  rw [h1, Finset.sum_singleton] at hsum
  simpa [cartanGen1] using hsum

private lemma cohomologyCast_cupProdList_of_nil {X : Type} [TopologicalSpace X]
    {α : Type*} (f : α → Σ d : ℕ, SingCohomology X d) {l : List α} (hl : l = [])
    (hdeg : ((l.map f).map Sigma.fst).sum = 0) :
    cohomologyCast hdeg (cupProdList (l.map f)) = cohomologyOne X := by
  subst hl
  rfl

private lemma cohomologyCast_cupProdList_of_singleton {X : Type} [TopologicalSpace X]
    {α : Type*} (f : α → Σ d : ℕ, SingCohomology X d) {l : List α} {x : α} (hl : l = [x])
    {k : ℕ} (hdeg : ((l.map f).map Sigma.fst).sum = k) (hdeg' : (f x).1 = k) :
    cohomologyCast hdeg (cupProdList (l.map f)) = cohomologyCast hdeg' (f x).2 := by
  subst hl
  subst hdeg'
  simpa [cupProdList] using
    (HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X (f x).1 (f x).2).2

private lemma evalCartanMonomial_empty {n : ℕ}
    (g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d)
    (m : CartanMonomial n 0) (hsupp : m.1.support = ∅) :
    evalCartanMonomial g m = cohomologyOne (emSpace n) := by
  unfold evalCartanMonomial
  exact cohomologyCast_cupProdList_of_nil
    (fun x => (⟨m.1 x * x.1, cupPow (g x.1 x.2) (m.1 x)⟩ : Σ d : ℕ, SingCohomology (emSpace n) d))
    (by rw [hsupp, Finset.sort_empty]) _

private lemma evalCartanMonomial_singleton {n k : ℕ}
    (g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d)
    (m : CartanMonomial n k) (x : CartanGen n)
    (hsort : m.1.support.sort (cartanGenLE (n := n)) = [x])
    (hdeg : m.1 x * x.1 = k) :
    evalCartanMonomial g m = cohomologyCast hdeg (cupPow (g x.1 x.2) (m.1 x)) := by
  unfold evalCartanMonomial
  exact cohomologyCast_cupProdList_of_singleton
    (fun y => (⟨m.1 y * y.1, cupPow (g y.1 y.2) (m.1 y)⟩ : Σ d : ℕ, SingCohomology (emSpace n) d))
    hsort _ hdeg

theorem emSpace1CartanPoly : EMSpace1CartanPoly := by
  obtain ⟨ι₁, hι₁⟩ := exists_em1_gen_pow_ne_zero
  let g : ∀ d : ℕ, Fin (cartanGenCount 1 d) → SingCohomology (emSpace 1) d := fun d i =>
    if hd : d = 1 then hd ▸ ι₁ else absurd i.2 (by simp [cartanGenCount, hd])
  refine ⟨g, fun k => ?_⟩
  have hne : evalCartanMonomial g (cartanMonomial1 k) ≠ 0 := by
    by_cases hk : k = 0
    · subst hk
      have hsupp : (cartanMonomial1 0).1.support = ∅ := by simp [cartanMonomial1]
      rw [evalCartanMonomial_empty g (cartanMonomial1 0) hsupp]
      intro h0
      exact hι₁ 0 (by simp [cupPow, h0])
    · have hsupp : (cartanMonomial1 k).1.support = {cartanGen1} :=
        Finsupp.support_single_ne_zero cartanGen1 hk
      have hsort : (cartanMonomial1 k).1.support.sort (cartanGenLE (n := 1)) = [cartanGen1] := by
        rw [hsupp, Finset.sort_singleton]
      have hval : (cartanMonomial1 k).1 cartanGen1 = k := Finsupp.single_eq_same
      have hdeg : (cartanMonomial1 k).1 cartanGen1 * cartanGen1.1 = k := by
        rw [hval]; exact Nat.mul_one k
      rw [evalCartanMonomial_singleton g (cartanMonomial1 k) cartanGen1 hsort hdeg]
      have hg1 : g cartanGen1.1 cartanGen1.2 = ι₁ := by simp [g, cartanGen1]
      rw [hg1]
      intro h0
      have hpow0 : cupPow ι₁ ((cartanMonomial1 k).1 cartanGen1) = 0 :=
        (cohomologyCast hdeg).injective (by simpa using h0)
      rw [hval] at hpow0
      exact hι₁ k hpow0
  have heval_c : ∀ c : CartanMonomial 1 k →₀ ZMod 2,
      evalCartanPoly g k c = c (cartanMonomial1 k) • evalCartanMonomial g (cartanMonomial1 k) := by
    intro c
    change c.sum (fun m a => a • evalCartanMonomial g m) = _
    have hsub : c.support ⊆ {cartanMonomial1 k} :=
      fun m _ => Finset.mem_singleton.mpr (cartanMonomial1_eq m)
    exact (Finsupp.sum_of_support_subset c hsub (fun m a => a • evalCartanMonomial g m)
      (fun _ _ => zero_smul _ _)).trans (Finset.sum_singleton _ _)
  constructor
  · intro c₁ c₂ hEq
    rw [heval_c, heval_c] at hEq
    ext m
    rw [cartanMonomial1_eq m]
    have hsub : (c₁ (cartanMonomial1 k) - c₂ (cartanMonomial1 k)) •
        evalCartanMonomial g (cartanMonomial1 k) = 0 := by
      rw [sub_smul, hEq, sub_self]
    by_contra hne_c
    have hdiff : c₁ (cartanMonomial1 k) - c₂ (cartanMonomial1 k) = 1 :=
      zmod2_eq_one_of_ne_zero (sub_ne_zero.mpr hne_c)
    rw [hdiff, one_smul] at hsub
    exact hne hsub
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [map_zero, hy]⟩
    · refine ⟨Finsupp.single (cartanMonomial1 k) 1, ?_⟩
      rw [heval_c, Finsupp.single_eq_same, one_smul]
      exact singCohom_em1_unique_ne_zero k hne hy

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic

import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.CrossIndep

/-!
# Mod-2 Cohomology Computations on `ℂP^∞ × ℂP^∞` in Degrees 8, 9, and 10
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj

def diagMap (X : Type) [TopologicalSpace X] : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
def swapMap (X : Type) [TopologicalSpace X] : C(X × X, X × X) := ContinuousMap.snd.prodMk ContinuousMap.fst
noncomputable def e10 (CP : ComplexProjectiveSpaceData) (i : Fin 6) : SingCohomology (CP.space × CP.space) 10 :=
  cohomologyCast (by omega : 2 * (5 - i.1) + 2 * i.1 = 10)
    (crossProd (2 * (5 - i.1)) (2 * i.1) (cupPowEven CP.y (5 - i.1)) (cupPowEven CP.y i.1))

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by subst h₁; subst h₂; rfl
private lemma cohomologyCast_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by subst h; rfl
private lemma sq_cohomologyCast {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by subst h; rfl
private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (h : p = p') (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h a) b = cohomologyCast (by omega : p + q = p' + q) (cupProduct p q a b) := by subst h; rfl
private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (h : q = q') (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p q' a (cohomologyCast h b) = cohomologyCast (by omega : p + q = p + q') (cupProduct p q a b) := by subst h; rfl
private lemma crossProd_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p p' q q' : ℕ} (hp : p = p') (hq : q = q') (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p' q' (cohomologyCast hp a) (cohomologyCast hq b) = cohomologyCast (by omega : p + q = p' + q') (crossProd p q a b) := by subst hp; subst hq; rfl
private lemma cupPowEven_congr {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {a b : ℕ} (h : a = b) :
    cohomologyCast (by omega : 2 * a = 2 * b) (cupPowEven y a) = cupPowEven y b := by subst h; rfl

lemma cp_even_span {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (x : SingCohomology CP.space (2 * k)) :
    ∃ c : ZMod 2, x = c • cupPowEven CP.y k := by
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * k)) :=
    Module.finite_of_finrank_pos (by rw [hCP.even_finrank k]; omega)
  have htop : Submodule.span (ZMod 2) {cupPowEven CP.y k} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (hCP.pow_ne_zero k), hCP.even_finrank k])
  have hx : x ∈ Submodule.span (ZMod 2) {cupPowEven CP.y k} := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨c, hc.symm⟩

lemma cp_finite_cohom {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (p : ℕ) : Finite (SingCohomology CP.space p) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact Finite.of_surjective (fun c : ZMod 2 => c • cupPowEven CP.y k)
      (fun x => by obtain ⟨c, hc⟩ := cp_even_span hCP k x; exact ⟨c, hc.symm⟩)
  · haveI : Subsingleton (SingCohomology CP.space (2 * k + 1)) := hCP.odd_subsingleton k
    exact Finite.of_subsingleton

lemma cp_cupPowEven_add {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    ∀ (k l : ℕ),
      cupProduct (2 * k) (2 * l) (cupPowEven y k) (cupPowEven y l) =
        cohomologyCast (by omega : 2 * (k + l) = 2 * k + 2 * l) (cupPowEven y (k + l))
  | 0, l => by
    change cupProduct 0 (2 * l) (cohomologyCast rfl (cohomologyOne X)) (cupPowEven y l) = _
    rw [cupProduct_cast_left, (cupProduct_one X (2 * l) (cupPowEven y l)).1, cohomologyCast_trans,
      ← cupPowEven_congr y (Nat.zero_add l), cohomologyCast_trans]
  | k + 1, l => by
    change cupProduct (2 * (k + 1)) (2 * l)
      (cohomologyCast (by omega : 2 + 2 * k = 2 * (k + 1)) (cupProduct 2 (2 * k) y (cupPowEven y k)))
      (cupPowEven y l) = _
    rw [cupProduct_cast_left, cupProduct_assoc, cp_cupPowEven_add y k l, cupProduct_cast_right,
      cohomologyCast_trans, cohomologyCast_trans,
      ← cupPowEven_congr y (by omega : k + l + 1 = k + 1 + l), cohomologyCast_trans]
    change cohomologyCast _ (cupProduct 2 (2 * (k + l)) y (cupPowEven y (k + l))) =
      cohomologyCast _ (cohomologyCast _ (cupProduct 2 (2 * (k + l)) y (cupPowEven y (k + l))))
    rw [cohomologyCast_trans]

lemma cp_deg8_sq2_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (u : SingCohomology CP.space 8) :
    S.sq 2 8 u = 0 := by
  obtain ⟨c, rfl⟩ := cp_even_span hCP 4 u; rw [map_smul]
  have h := hCP.sq_even 4 1
  rw [show ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul, map_zero] at h
  rw [h, smul_zero]

lemma cp_y2_cross_sq_two_pow_eq_zero {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (r : ℕ) (hr : r ≤ 1) :
    S.sq (2 ^ r) 8 (crossProd 4 4 (cupPowEven CP.y 2) (cupPowEven CP.y 2)) = 0 := by
  unfold crossProd; rw [hS.sq_cartan (2 ^ r) 4 4]
  have hsq1 : S.sq 1 4 (cupPowEven CP.y 2) = 0 := hCP.sq_odd 2 0
  have hsq2 : S.sq 2 4 (cupPowEven CP.y 2) = 0 := by
    have h := hCP.sq_even 2 1
    rw [show ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul, map_zero] at h; exact h
  interval_cases r
  · rw [show (2 ^ 0 : ℕ) = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self, hS.natural,
      hsq1, map_zero, cupProduct_zero_left, LinearMap.zero_apply, add_zero]
  · rw [show (2 ^ 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
      show (2 - 1 : ℕ) = 1 by rfl, hS.natural, hsq1, hsq2, map_zero,
      cupProduct_zero_left, LinearMap.zero_apply, add_zero]

lemma cp_prod_deg9_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (z : SingCohomology (CP.space × CP.space) 9) :
    z = 0 := by
  have hmem : z ∈ crossProdSpan CP.space CP.space 9 := by
    rw [kunnethSpanOfFiniteCohom 9 (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy => by rw [hx, hy, add_zero])
    (fun c x _ hx => by rw [hx, smul_zero]) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (4 - s) + 1 := by omega
    subst hq; haveI := hCP.odd_subsingleton (4 - s)
    rw [Subsingleton.elim b 0, crossProd, map_zero, map_zero, map_zero]
  · haveI := hCP.odd_subsingleton s
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero]

private lemma cp_prod_deg10_repr {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (z : SingCohomology (CP.space × CP.space) 10) :
    ∃ c : Fin 6 → ZMod 2, z = ∑ i : Fin 6, c i • e10 CP i := by
  have hmem : z ∈ crossProdSpan CP.space CP.space 10 := by
    rw [kunnethSpanOfFiniteCohom 10 (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by simp [hx, hy, add_smul, Finset.sum_add_distrib]⟩)
    (fun r x _ ⟨cx, hx⟩ => ⟨r • cx, by simp [hx, Finset.smul_sum, mul_smul]⟩) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (5 - s) := by omega
    have hs : s ≤ 5 := by omega
    have hp : s + s = 2 * s := by omega
    obtain ⟨ca, ha⟩ := cp_even_span hCP s (cohomologyCast hp a)
    obtain ⟨cb, hb⟩ := cp_even_span hCP (5 - s) (cohomologyCast hq b)
    let j : Fin 6 := ⟨5 - s, by omega⟩
    refine ⟨fun i => if i = j then ca * cb else 0, ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hij => by dsimp only; rw [if_neg hij, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h)]
    dsimp only; rw [if_pos rfl]
    have ha' : a = ca • cohomologyCast hp.symm (cupPowEven CP.y s) := by
      have := congrArg (cohomologyCast hp.symm) ha; rw [cohomologyCast_trans] at this; simpa using this
    have hb' : b = cb • cohomologyCast hq.symm (cupPowEven CP.y (5 - s)) := by
      have := congrArg (cohomologyCast hq.symm) hb; rw [cohomologyCast_trans] at this; simpa using this
    rw [ha', hb']; simp only [crossProd, map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm cb ca]; congr 1
    have hcr := crossProd_cast hp.symm hq.symm (cupPowEven CP.y s) (cupPowEven CP.y (5 - s))
    unfold crossProd at hcr; rw [hcr, cohomologyCast_trans]
    unfold e10 crossProd; interval_cases s <;> rfl
  · haveI := hCP.odd_subsingleton s; refine ⟨0, ?_⟩
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero]; simp

private lemma sq2_cross_even {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (s : ℕ) (hs : s ≤ 4) :
    S.sq 2 8 (cohomologyCast (by omega : 2 * s + 2 * (4 - s) = 8)
      (crossProd (2 * s) (2 * (4 - s)) (cupPowEven CP.y s) (cupPowEven CP.y (4 - s)))) =
      ((Nat.choose s 1 : ℕ) : ZMod 2) • e10 CP ⟨4 - s, by omega⟩ +
      ((Nat.choose (4 - s) 1 : ℕ) : ZMod 2) • e10 CP ⟨5 - s, by omega⟩ := by
  have hodd : ∀ m, S.sq 1 (2 * m) (cupPowEven CP.y m) = 0 := fun m => hCP.sq_odd m 0
  have heven : ∀ m, S.sq 2 (2 * m) (cupPowEven CP.y m) =
      ((Nat.choose m 1 : ℕ) : ZMod 2) • cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2)
        (cupPowEven CP.y (m + 1)) := fun m => hCP.sq_even m 1
  rw [sq_cohomologyCast, crossProd, hS.sq_cartan 2 (2 * s) (2 * (4 - s)),
    show (2 + 1 : ℕ) = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl,
    hS.natural, hS.sq_zero, hodd, heven, map_zero, cupProduct_zero_left, LinearMap.zero_apply,
    add_zero, zero_add]
  rw [map_add]; refine (add_comm _ _).trans ?_; congr 1
  · simp only [map_smul, LinearMap.smul_apply, cohomologyCast_natural, cupProduct_cast_left,
      cupProduct_cast_right, cohomologyCast_trans]
    congr 1; unfold e10 crossProd; interval_cases s <;> rfl
  · simp only [map_smul, LinearMap.smul_apply, cohomologyCast_natural, cupProduct_cast_left,
      cupProduct_cast_right, cohomologyCast_trans]
    congr 1; unfold e10 crossProd; interval_cases s <;> rfl

private lemma cp_prod_sq2_deg8 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (v : SingCohomology (CP.space × CP.space) 8) :
    ∃ a b : ZMod 2, S.sq 2 8 v = a • (e10 CP 1 + e10 CP 2) + b • (e10 CP 3 + e10 CP 4) := by
  have hmem : v ∈ crossProdSpan CP.space CP.space 8 := by
    rw [kunnethSpanOfFiniteCohom 8 (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩
    (fun x y _ _ ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩ => ⟨ax + ay, bx + by_, by rw [map_add, hx, hy]; module⟩)
    (fun c x _ ⟨ax, bx, hx⟩ => ⟨c * ax, c * bx, by rw [map_smul, hx]; module⟩) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (4 - s) := by omega
    have hp : s + s = 2 * s := by omega
    obtain ⟨ca, ha⟩ := cp_even_span hCP s (cohomologyCast hp a)
    obtain ⟨cb, hb⟩ := cp_even_span hCP (4 - s) (cohomologyCast hq b)
    have ha' : a = ca • cohomologyCast hp.symm (cupPowEven CP.y s) := by
      have := congrArg (cohomologyCast hp.symm) ha; rw [cohomologyCast_trans] at this; simpa using this
    have hb' : b = cb • cohomologyCast hq.symm (cupPowEven CP.y (4 - s)) := by
      have := congrArg (cohomologyCast hq.symm) hb; rw [cohomologyCast_trans] at this; simpa using this
    have hred : S.sq 2 8 (cohomologyCast hpq (crossProd (s + s) q a b)) =
        (ca * cb) • S.sq 2 8 (cohomologyCast (by omega : 2 * s + 2 * (4 - s) = 8)
          (crossProd (2 * s) (2 * (4 - s)) (cupPowEven CP.y s) (cupPowEven CP.y (4 - s)))) := by
      rw [ha', hb']; simp only [crossProd, map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_comm cb ca]; congr 1; congr 1
      have hcr := crossProd_cast hp.symm hq.symm (cupPowEven CP.y s) (cupPowEven CP.y (4 - s))
      unfold crossProd at hcr; rw [hcr, cohomologyCast_trans]
    have hs4 : s ≤ 4 := by omega
    rw [hred, sq2_cross_even hS hCP s hs4]
    have h0 : ((Nat.choose 0 1 : ℕ) : ZMod 2) = 0 := (by decide); have h1 : ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 := (by decide)
    have h2 : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := (by decide); have h3 : ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 := (by decide)
    have h4 : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := (by decide)
    interval_cases s
    · refine ⟨0, 0, ?_⟩; change (ca * cb) • (_ + _) = _; rw [h0, h4]; simp
    · refine ⟨0, ca * cb, ?_⟩; change (ca * cb) • (_ + _) = _; rw [h1, h3]; simp
    · refine ⟨0, 0, ?_⟩; change (ca * cb) • (_ + _) = _; rw [h2]; simp
    · refine ⟨ca * cb, 0, ?_⟩; change (ca * cb) • (_ + _) = _; rw [h3, h1]; simp
    · refine ⟨0, 0, ?_⟩; change (ca * cb) • (_ + _) = _; rw [h4, h0]; simp
  · haveI := hCP.odd_subsingleton s; refine ⟨0, 0, ?_⟩
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero, map_zero]; simp

private lemma cp_prod_swap_e10 (CP : ComplexProjectiveSpaceData) (i : Fin 6) :
    cohomologyMap (swapMap CP.space) 10 (e10 CP i) = e10 CP ⟨5 - i.1, by omega⟩ := by
  unfold e10 crossProd; rw [cohomologyCast_natural, cupProduct_natural]
  have hc1 : cohomologyMap (swapMap CP.space) (2 * (5 - i.1)) (cohomologyMap ContinuousMap.fst (2 * (5 - i.1)) (cupPowEven CP.y (5 - i.1))) =
      cohomologyMap ContinuousMap.snd (2 * (5 - i.1)) (cupPowEven CP.y (5 - i.1)) := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have hc2 : cohomologyMap (swapMap CP.space) (2 * i.1) (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
      cohomologyMap ContinuousMap.fst (2 * i.1) (cupPowEven CP.y i.1) := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  rw [hc1, hc2, cupProduct_comm, cohomologyCast_trans]; fin_cases i <;> rfl
private lemma cp_prod_diag_e10 (CP : ComplexProjectiveSpaceData) (i : Fin 6) :
    cohomologyMap (diagMap CP.space) 10 (e10 CP i) = cupPowEven CP.y 5 := by
  unfold e10 crossProd; rw [cohomologyCast_natural, cupProduct_natural]
  have hc1 : cohomologyMap (diagMap CP.space) (2 * (5 - i.1)) (cohomologyMap ContinuousMap.fst (2 * (5 - i.1)) (cupPowEven CP.y (5 - i.1))) =
      cupPowEven CP.y (5 - i.1) := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
  have hc2 : cohomologyMap (diagMap CP.space) (2 * i.1) (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
      cupPowEven CP.y i.1 := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
  rw [hc1, hc2, cp_cupPowEven_add, cohomologyCast_trans, cupPowEven_congr CP.y (by omega : 5 - i.1 + i.1 = 5)]

/-- If `T^*(z) = z + Sq^2(v)` in `H^{10}(ℂP^∞ × ℂP^∞; ℤ₂)`, then `Δ^*(z) = 0`. -/
theorem cp_prod_deg10_diag_zero {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (z : SingCohomology (CP.space × CP.space) 10)
    (v : SingCohomology (CP.space × CP.space) 8)
    (hswap : cohomologyMap (swapMap CP.space) 10 z = z + S.sq 2 8 v) :
    cohomologyMap (diagMap CP.space) 10 z = 0 := by
  obtain ⟨c, rfl⟩ := cp_prod_deg10_repr hCP z
  obtain ⟨a, b, hv⟩ := cp_prod_sq2_deg8 hS hCP v
  have hne : Nonempty CP.space := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : cupPowEven CP.y 0 = 0 := Subtype.ext (funext fun σ =>
      hemp.elim (σ ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩))
    exact hCP.pow_ne_zero 0 h0
  let x₀ : CP.space := Classical.choice hne
  let inl : C(CP.space, CP.space × CP.space) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ x₀)
  have hinl : ∀ i : Fin 6, cohomologyMap inl 10 (e10 CP i) =
      if i = 0 then cupPowEven CP.y 5 else 0 := by
    intro i; unfold e10 crossProd; rw [cohomologyCast_natural, cupProduct_natural]
    have hc1 : cohomologyMap inl (2 * (5 - i.1))
        (cohomologyMap ContinuousMap.fst (2 * (5 - i.1)) (cupPowEven CP.y (5 - i.1))) =
        cupPowEven CP.y (5 - i.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
    have hc2 : cohomologyMap inl (2 * i.1)
        (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
        cohomologyMap (ContinuousMap.const CP.space x₀) (2 * i.1) (cupPowEven CP.y i.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [hc1, hc2]; by_cases hi : i = 0
    · subst hi; rw [if_pos rfl]
      change cohomologyCast _ (cupProduct 10 0 (cupPowEven CP.y 5)
        (cohomologyMap (ContinuousMap.const CP.space x₀) 0 (cohomologyOne CP.space))) = _
      rw [HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_zero_cohomologyOne,
        (cupProduct_one CP.space 10 (cupPowEven CP.y 5)).2]; rfl
    · rw [if_neg hi, cohomologyMap_const_eq_zero x₀ (2 * i.1) (by omega), map_zero, map_zero]
  have hdiff : (c 0 + c 5) • (e10 CP 0 + e10 CP 5) +
      (c 1 + c 4 + a) • e10 CP 1 + (c 2 + c 3 + a) • e10 CP 2 +
      (c 2 + c 3 + b) • e10 CP 3 + (c 1 + c 4 + b) • e10 CP 4 = 0 := by
    have hT : cohomologyMap (swapMap CP.space) 10 (∑ i : Fin 6, c i • e10 CP i) =
        ∑ i : Fin 6, c i • e10 CP ⟨5 - i.1, by omega⟩ := by simp [map_sum, map_smul, cp_prod_swap_e10]
    rw [hT, hv, Fin.sum_univ_six, Fin.sum_univ_six] at hswap
    change c 0 • e10 CP 5 + c 1 • e10 CP 4 + c 2 • e10 CP 3 + c 3 • e10 CP 2 +
      c 4 • e10 CP 1 + c 5 • e10 CP 0 = _ at hswap
    have h2 : ∀ x : SingCohomology (CP.space × CP.space) 10, x + x = 0 := fun x => by
      rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    have heq : (c 0 • e10 CP 5 + c 1 • e10 CP 4 + c 2 • e10 CP 3 + c 3 • e10 CP 2 +
        c 4 • e10 CP 1 + c 5 • e10 CP 0) +
        (c 0 • e10 CP 0 + c 1 • e10 CP 1 + c 2 • e10 CP 2 + c 3 • e10 CP 3 +
        c 4 • e10 CP 4 + c 5 • e10 CP 5 +
        (a • (e10 CP 1 + e10 CP 2) + b • (e10 CP 3 + e10 CP 4))) = 0 := by rw [hswap]; exact h2 _
    rw [← heq]; module
  have hc05 : c 0 + c 5 = 0 := by
    have h0 := congrArg (cohomologyMap inl 10) hdiff
    simp only [map_add, map_smul, map_zero, hinl] at h0
    simp only [↓reduceIte, Fin.isValue, show (5 : Fin 6) ≠ 0 by decide,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide, smul_zero, add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_right (hCP.pow_ne_zero 5)
  rw [hc05, zero_smul, zero_add] at hdiff
  let u : ∀ q : ℕ, SingCohomology CP.space (10 - q) := fun q =>
    if hq2 : q = 2 then (c 1 + c 4 + a) • cohomologyCast (by omega : 8 = 10 - q) (cupPowEven CP.y 4)
    else if hq4 : q = 4 then (c 2 + c 3 + a) • cohomologyCast (by omega : 6 = 10 - q) (cupPowEven CP.y 3)
    else if hq6 : q = 6 then (c 2 + c 3 + b) • cohomologyCast (by omega : 4 = 10 - q) (cupPowEven CP.y 2)
    else if hq8 : q = 8 then (c 1 + c 4 + b) • cohomologyCast (by omega : 2 = 10 - q) (cupPowEven CP.y 1)
    else 0
  let vq : ∀ q : ℕ, SingCohomology CP.space q := fun q =>
    if h : 2 * (q / 2) = q then cohomologyCast h (cupPowEven CP.y (q / 2)) else 0
  have hsum : ∑ q ∈ ({2, 4, 6, 8} : Finset ℕ), crossTerm 10 q (u q) (vq q) = 0 := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    convert hdiff using 1
    simp only [u, vq, ↓reduceDIte, Nat.reduceEqDiff, crossTerm, Nat.reduceLeDiff,
      e10, crossProd, map_smul, LinearMap.smul_apply, cohomologyCast_trans]; abel
  have hall := crossTerm_sum_eq_zero 10 {2, 4, 6, 8}
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega)
    u vq (by
      intro q hq h0; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hne0 := hCP.pow_ne_zero (q / 2)
      rcases hq with rfl | rfl | rfl | rfl <;> exact hne0 (by simpa [vq] using h0)) hsum
  have hq2 := hall 2 (by simp)
  have hq4 := hall 4 (by simp)
  have hc14a : c 1 + c 4 + a = 0 := by
    simp only [u, ↓reduceDIte] at hq2
    exact (smul_eq_zero.mp hq2).resolve_right (hCP.pow_ne_zero 4)
  have hc23a : c 2 + c 3 + a = 0 := by
    simp only [u, show (4 : ℕ) ≠ 2 by decide, ↓reduceDIte] at hq4
    exact (smul_eq_zero.mp hq4).resolve_right (hCP.pow_ne_zero 3)
  have htot : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc c 0 + c 1 + c 2 + c 3 + c 4 + c 5
        = (c 0 + c 5) + (c 1 + c 4 + a) + (c 2 + c 3 + a) - 2 * a := by ring
      _ = 0 := by rw [hc05, hc14a, hc23a, h2]; ring
  rw [map_sum]
  simp only [map_smul, cp_prod_diag_e10, ← Finset.sum_smul, Fin.sum_univ_six, htot, zero_smul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

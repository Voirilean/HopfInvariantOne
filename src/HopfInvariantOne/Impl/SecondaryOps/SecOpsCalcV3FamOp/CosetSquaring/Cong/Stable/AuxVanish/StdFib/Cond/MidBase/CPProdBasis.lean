import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

/-!
# Basis and Steenrod-Square Formulas on `ℂP^∞ × ℂP^∞` in Degrees `2N`, `2N + 1`, and `2N + 2`

Provides the `ℤ₂`-basis `eDeg CP N i` of `H^{2N + 2}(ℂP^∞ × ℂP^∞; ℤ₂)`, its linear independence,
its behavior under `swapMap` and `diagMap`, and the image of `Sq^2` on `H^{2N}(ℂP^∞ × ℂP^∞; ℤ₂)`
for even `N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

noncomputable def eDeg (CP : ComplexProjectiveSpaceData) (N : ℕ) (i : Fin (N + 2)) :
    SingCohomology (CP.space × CP.space) (2 * N + 2) :=
  cohomologyCast (by omega : 2 * (N + 1 - i.1) + 2 * i.1 = 2 * N + 2)
    (crossProd (2 * (N + 1 - i.1)) (2 * i.1)
      (cupPowEven CP.y (N + 1 - i.1)) (cupPowEven CP.y i.1))

lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma cohomologyCast_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma sq_cohomologyCast {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by
  subst h; rfl

private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (h : p = p') (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h a) b = cohomologyCast (by omega : p + q = p' + q) (cupProduct p q a b) := by
  subst h; rfl

private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (h : q = q') (a : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p q' a (cohomologyCast h b) = cohomologyCast (by omega : p + q = p + q') (cupProduct p q a b) := by
  subst h; rfl

private lemma crossProd_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p p' q q' : ℕ} (hp : p = p') (hq : q = q') (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p' q' (cohomologyCast hp a) (cohomologyCast hq b) =
      cohomologyCast (by omega : p + q = p' + q') (crossProd p q a b) := by
  subst hp; subst hq; rfl

lemma eDeg_eq_cast_gen (CP : ComplexProjectiveSpaceData) (N p q a b : ℕ) (i : Fin (N + 2))
    (ha : a = N + 1 - i.1) (hb : b = i.1) (hp : 2 * a = p) (hq : 2 * b = q)
    (hpq : p + q = 2 * N + 2) :
    cohomologyCast hpq (crossProd p q (cohomologyCast hp (cupPowEven CP.y a))
      (cohomologyCast hq (cupPowEven CP.y b))) = eDeg CP N i := by
  subst ha; subst hb; subst hp; subst hq; rfl

private lemma cupPowEven_congr_eq {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {a b : ℕ} (hab : a = b) (h : 2 * a = 2 * b) :
    cohomologyCast h (cupPowEven y a) = cupPowEven y b := by
  subst hab; rfl

private lemma choose_one_zmod2 (n : ℕ) :
    ((Nat.choose n 1 : ℕ) : ZMod 2) = if n % 2 = 0 then 0 else 1 := by
  rw [Nat.choose_one_right]
  have h : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [if_pos h0, h, h0, add_zero, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  · rw [if_neg (by omega), h, h1, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]

lemma cp_even_sq2_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (N : ℕ) (hN : Even N)
    (u : SingCohomology CP.space (2 * N)) :
    S.sq 2 (2 * N) u = 0 := by
  obtain ⟨c, rfl⟩ := cp_even_span hCP N u
  rw [map_smul]
  have h := hCP.sq_even N 1
  have hev : N % 2 = 0 := Nat.even_iff.mp hN
  rw [choose_one_zmod2, if_pos hev, zero_smul, map_zero] at h
  rw [h, smul_zero]

lemma cp_y_even_cross_sq_two_pow_eq_zero {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (M : ℕ) (hM : Even M) (r : ℕ) (hr : r ≤ 1) :
    S.sq (2 ^ r) (2 * M + 2 * M)
      (crossProd (2 * M) (2 * M) (cupPowEven CP.y M) (cupPowEven CP.y M)) = 0 := by
  unfold crossProd; rw [hS.sq_cartan (2 ^ r) (2 * M) (2 * M)]
  have hsq1 : S.sq 1 (2 * M) (cupPowEven CP.y M) = 0 := hCP.sq_odd M 0
  have hsq2 : S.sq 2 (2 * M) (cupPowEven CP.y M) = 0 :=
    cp_even_sq2_eq_zero hCP M hM (cupPowEven CP.y M)
  interval_cases r
  · rw [show (2 ^ 0 : ℕ) = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self, hS.natural,
      hsq1, map_zero, cupProduct_zero_left, LinearMap.zero_apply, add_zero]
  · rw [show (2 ^ 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
      show (2 - 1 : ℕ) = 1 by rfl, hS.natural, hsq1, hsq2, map_zero,
      cupProduct_zero_left, LinearMap.zero_apply, add_zero]

lemma cp_prod_odd_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (N : ℕ)
    (z : SingCohomology (CP.space × CP.space) (2 * N + 1)) :
    z = 0 := by
  have hmem : z ∈ crossProdSpan CP.space CP.space (2 * N + 1) := by
    rw [kunnethSpanOfFiniteCohom (2 * N + 1) (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy => by rw [hx, hy, add_zero])
    (fun c x _ hx => by rw [hx, smul_zero]) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (N - s) + 1 := by omega
    subst hq; haveI := hCP.odd_subsingleton (N - s)
    rw [Subsingleton.elim b 0, crossProd, map_zero, map_zero, map_zero]
  · haveI := hCP.odd_subsingleton s
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero]

lemma cp_prod_even_repr {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (N : ℕ)
    (z : SingCohomology (CP.space × CP.space) (2 * N + 2)) :
    ∃ c : Fin (N + 2) → ZMod 2, z = ∑ i : Fin (N + 2), c i • eDeg CP N i := by
  have hmem : z ∈ crossProdSpan CP.space CP.space (2 * N + 2) := by
    rw [kunnethSpanOfFiniteCohom (2 * N + 2) (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by simp [hx, hy, add_smul, Finset.sum_add_distrib]⟩)
    (fun r x _ ⟨cx, hx⟩ => ⟨r • cx, by simp [hx, Finset.smul_sum, mul_smul]⟩) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (N + 1 - s) := by omega
    have hs : s ≤ N + 1 := by omega
    have hp : s + s = 2 * s := by omega
    obtain ⟨ca, ha⟩ := cp_even_span hCP s (cohomologyCast hp a)
    obtain ⟨cb, hb⟩ := cp_even_span hCP (N + 1 - s) (cohomologyCast hq b)
    let j : Fin (N + 2) := ⟨N + 1 - s, by omega⟩
    refine ⟨fun i => if i = j then ca * cb else 0, ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hij => by dsimp only; rw [if_neg hij, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h)]
    dsimp only; rw [if_pos rfl]
    have ha' : a = ca • cohomologyCast hp.symm (cupPowEven CP.y s) := by
      have := congrArg (cohomologyCast hp.symm) ha; rw [cohomologyCast_trans] at this; simpa using this
    have hb' : b = cb • cohomologyCast hq.symm (cupPowEven CP.y (N + 1 - s)) := by
      have := congrArg (cohomologyCast hq.symm) hb; rw [cohomologyCast_trans] at this; simpa using this
    rw [ha', hb']; simp only [crossProd, map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm cb ca]; congr 1
    exact eDeg_eq_cast_gen CP N (s + s) q s (N + 1 - s) j (by dsimp [j]; omega) rfl hp.symm hq.symm hpq
  · haveI := hCP.odd_subsingleton s; refine ⟨0, ?_⟩
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero]; simp

private lemma sq2_cross_even_gen {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (N s : ℕ) (hs : s ≤ N) :
    S.sq 2 (2 * N) (cohomologyCast (by omega : 2 * s + 2 * (N - s) = 2 * N)
      (crossProd (2 * s) (2 * (N - s)) (cupPowEven CP.y s) (cupPowEven CP.y (N - s)))) =
      ((Nat.choose s 1 : ℕ) : ZMod 2) • eDeg CP N ⟨N - s, by omega⟩ +
      ((Nat.choose (N - s) 1 : ℕ) : ZMod 2) • eDeg CP N ⟨N + 1 - s, by omega⟩ := by
  have hodd : ∀ m, S.sq 1 (2 * m) (cupPowEven CP.y m) = 0 := fun m => hCP.sq_odd m 0
  have heven : ∀ m, S.sq 2 (2 * m) (cupPowEven CP.y m) =
      ((Nat.choose m 1 : ℕ) : ZMod 2) • cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2)
        (cupPowEven CP.y (m + 1)) := fun m => hCP.sq_even m 1
  rw [sq_cohomologyCast, crossProd, hS.sq_cartan 2 (2 * s) (2 * (N - s)),
    show (2 + 1 : ℕ) = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl,
    hS.natural, hS.sq_zero, hodd, heven, map_zero, cupProduct_zero_left, LinearMap.zero_apply,
    add_zero, zero_add]
  rw [map_add]; refine (add_comm _ _).trans ?_; congr 1
  · simp only [map_smul, LinearMap.smul_apply]
    congr 1; rw [cohomologyCast_trans]
    exact eDeg_eq_cast_gen CP N (2 * s + 2) (2 * (N - s) + (2 - 2)) (s + 1) (N - s)
      ⟨N - s, by omega⟩ (by dsimp only; omega) rfl (by omega) (by omega) (by omega)
  · simp only [map_smul, LinearMap.smul_apply]
    congr 1; rw [cohomologyCast_trans]
    exact eDeg_eq_cast_gen CP N (2 * s + 0) (2 * (N - s) + 2) s (N - s + 1)
      ⟨N + 1 - s, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega)

lemma cp_prod_sq2_even {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (N : ℕ) (hN : Even N) (v : SingCohomology (CP.space × CP.space) (2 * N)) :
    ∃ a : Fin (N / 2) → ZMod 2,
      S.sq 2 (2 * N) v =
        ∑ u : Fin (N / 2), a u • (eDeg CP N ⟨2 * u.1 + 1, by omega⟩ + eDeg CP N ⟨2 * u.1 + 2, by omega⟩) := by
  have hmem : v ∈ crossProdSpan CP.space CP.space (2 * N) := by
    rw [kunnethSpanOfFiniteCohom (2 * N) (fun p _ => cp_finite_cohom hCP p)]; trivial
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun x y _ _ ⟨ax, hx⟩ ⟨ay, hy⟩ => ⟨ax + ay, by
      simp only [map_add, hx, hy, Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩)
    (fun c x _ ⟨ax, hx⟩ => ⟨c • ax, by simp [map_smul, hx, Finset.smul_sum, mul_smul]⟩) hmem
  rintro _ ⟨p, q, hpq, a, b, rfl⟩
  rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hq : q = 2 * (N - s) := by omega
    have hs : s ≤ N := by omega
    have hp : s + s = 2 * s := by omega
    obtain ⟨ca, ha⟩ := cp_even_span hCP s (cohomologyCast hp a)
    obtain ⟨cb, hb⟩ := cp_even_span hCP (N - s) (cohomologyCast hq b)
    have ha' : a = ca • cohomologyCast hp.symm (cupPowEven CP.y s) := by
      have := congrArg (cohomologyCast hp.symm) ha; rw [cohomologyCast_trans] at this; simpa using this
    have hb' : b = cb • cohomologyCast hq.symm (cupPowEven CP.y (N - s)) := by
      have := congrArg (cohomologyCast hq.symm) hb; rw [cohomologyCast_trans] at this; simpa using this
    have hred : S.sq 2 (2 * N) (cohomologyCast hpq (crossProd (s + s) q a b)) =
        (ca * cb) • S.sq 2 (2 * N) (cohomologyCast (by omega : 2 * s + 2 * (N - s) = 2 * N)
          (crossProd (2 * s) (2 * (N - s)) (cupPowEven CP.y s) (cupPowEven CP.y (N - s)))) := by
      rw [ha', hb']; simp only [crossProd, map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_comm cb ca]; congr 1; congr 1
      have hcr := crossProd_cast hp.symm hq.symm (cupPowEven CP.y s) (cupPowEven CP.y (N - s))
      unfold crossProd at hcr; rw [hcr, cohomologyCast_trans]
    rw [hred, sq2_cross_even_gen hS hCP N s hs]
    have hNev : N % 2 = 0 := Nat.even_iff.mp hN
    rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
    · refine ⟨0, ?_⟩
      have hns0 : (N - s) % 2 = 0 := by omega
      rw [choose_one_zmod2 s, if_pos hs0, choose_one_zmod2 (N - s), if_pos hns0]; simp
    · have hns1 : (N - s) % 2 = 1 := by omega
      let u₀ : Fin (N / 2) := ⟨(N - s - 1) / 2, by omega⟩
      refine ⟨fun u => if u = u₀ then ca * cb else 0, ?_⟩
      rw [Finset.sum_eq_single u₀ (fun u _ hu => by dsimp only; rw [if_neg hu, zero_smul])
        (fun h => absurd (Finset.mem_univ u₀) h)]
      dsimp only; rw [if_pos rfl]
      rw [choose_one_zmod2 s, if_neg (by omega), choose_one_zmod2 (N - s), if_neg (by omega),
        one_smul, one_smul]
      congr 1; congr 1
      · congr 1; ext; dsimp [u₀]; omega
      · congr 1; ext; dsimp [u₀]; omega
  · haveI := hCP.odd_subsingleton s; refine ⟨0, ?_⟩
    rw [Subsingleton.elim a 0, crossProd, map_zero, cupProduct_zero_left, map_zero, map_zero]; simp

lemma cp_prod_swap_eDeg (CP : ComplexProjectiveSpaceData) (N : ℕ) (i : Fin (N + 2)) :
    cohomologyMap (swapMap CP.space) (2 * N + 2) (eDeg CP N i) =
      eDeg CP N ⟨N + 1 - i.1, by omega⟩ := by
  unfold eDeg crossProd; rw [cohomologyCast_natural, cupProduct_natural]
  have hc1 : cohomologyMap (swapMap CP.space) (2 * (N + 1 - i.1))
      (cohomologyMap ContinuousMap.fst (2 * (N + 1 - i.1)) (cupPowEven CP.y (N + 1 - i.1))) =
      cohomologyMap ContinuousMap.snd (2 * (N + 1 - i.1)) (cupPowEven CP.y (N + 1 - i.1)) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have hc2 : cohomologyMap (swapMap CP.space) (2 * i.1)
      (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
      cohomologyMap ContinuousMap.fst (2 * i.1) (cupPowEven CP.y i.1) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  rw [hc1, hc2, cupProduct_comm, cohomologyCast_trans]
  exact eDeg_eq_cast_gen CP N (2 * i.1) (2 * (N + 1 - i.1)) i.1 (N + 1 - i.1)
    ⟨N + 1 - i.1, by omega⟩ (by dsimp only; omega) rfl rfl rfl (by omega)

lemma cp_prod_diag_eDeg (CP : ComplexProjectiveSpaceData) (N : ℕ) (i : Fin (N + 2)) :
    cohomologyMap (diagMap CP.space) (2 * N + 2) (eDeg CP N i) = cupPowEven CP.y (N + 1) := by
  unfold eDeg crossProd; rw [cohomologyCast_natural, cupProduct_natural]
  have hc1 : cohomologyMap (diagMap CP.space) (2 * (N + 1 - i.1))
      (cohomologyMap ContinuousMap.fst (2 * (N + 1 - i.1)) (cupPowEven CP.y (N + 1 - i.1))) =
      cupPowEven CP.y (N + 1 - i.1) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
  have hc2 : cohomologyMap (diagMap CP.space) (2 * i.1)
      (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
      cupPowEven CP.y i.1 := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
  rw [hc1, hc2, cp_cupPowEven_add, cohomologyCast_trans]
  exact cupPowEven_congr_eq CP.y (by omega : N + 1 - i.1 + i.1 = N + 1) _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd

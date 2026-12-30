import Mathlib.LinearAlgebra.Basis.VectorSpace
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorAction

/-!
# Stable Injectivity of the Steenrod Algebra Action on `K(ℤ₂, m)`

Proves `StableEMActInjective`: for `1 ≤ q` and `q + 2 ≤ m`, the evaluation map
`a ↦ α.act q a m (ι.ι m)` from `A_q` to `H^{m+q}(K(ℤ₂, m); ℤ₂)` is injective.

## Proof Strategy
1. By representability of singular cohomology by `K(ℤ₂, m)` (`emSimpCohoAndNorm`), if
   `α.act q a m (ι.ι m) = 0`, then `α.act q a m u = 0` for every space `X` and every
   `u ∈ H^m(X; ℤ₂)`.
2. Specialize to `X = (ℝP^∞)^m` and `u = x × ⋯ × x` (`iterMonom RP.x m (fun _ => 2 ^ 0)`).
3. By `act_iterMonom_pow_two`, `α.act q a m u` expands in the cross-product monomial basis
   with Milnor pairing coefficients `P (milnorMonom m (fun _ => 0) r) a`.
4. By `iterMonom_coeff_eq_zero` (using `RPInf.Main.rpInfRing`), every such coefficient vanishes.
5. Since `q ≤ m`, every Milnor monomial of weighted degree `q` has total exponent sum `≤ q ≤ m`
   and therefore arises as `milnorMonom m (fun _ => 0) r` for some `r ∈ milnorExpSet m (fun _ => 0) q`.
6. Hence `P p a = 0` for all `p ∈ milnorDegreePiece q`, and by `SteenrodMilnor.Main.pairing_bijective`,
   every linear functional on `steenrodDegreePiece q` vanishes at `a`, yielding `a = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorSq
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorAction

/-! ### Step 1: Vanishing on `ι_m` implies vanishing on all `H^m(X; ℤ₂)` -/

private lemma act_eq_zero_of_act_fund
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (q m : ℕ) (hm : 1 ≤ m)
    (c : ↥(steenrodDegreePiece q)) (hc : α.act q c m (ι.ι m) = 0)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m) :
    α.act q c m u = 0 := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m (by omega) u
  have hpull : cohomologyMap (geomRealMap φ) m (ι.ι m) =
      cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, ι.hι m, hφ]
  have h0 : cohomologyMap (geomRealCounit X) (m + q) (α.act q c m u) = 0 := by
    rw [← hα.act_natural, ← hpull, hα.act_natural, hc, map_zero]
  have hinj : Function.Injective (cohomologyMap (geomRealCounit X) (m + q)) := by
    intro a b hab
    have ha := geomRealUnitCohom_counit X (m + q) a
    have hb := geomRealUnitCohom_counit X (m + q) b
    rw [← ha, ← hb, hab]
  exact hinj (by rw [h0, map_zero])

/-! ### Step 2: Every Milnor monomial of degree `q ≤ m` is a `milnorMonom m 0 r` -/

private lemma fin_prod_get {α : Type*} [CommMonoid α] (L : List ℕ) (f : ℕ → α)
    {m : ℕ} (hm : L.length = m) :
    (∏ t : Fin m, f (L.get (t.cast hm.symm))) = (L.map f).prod := by
  subst hm
  induction L with
  | nil => simp
  | cons a rest ih =>
    change (∏ t : Fin (rest.length + 1), f ((a :: rest).get t)) = _
    rw [Fin.prod_univ_succ]
    simp [ih]

private lemma fin_sum_get (L : List ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : L.length = m) :
    (∑ t : Fin m, f (L.get (t.cast hm.symm))) = (L.map f).sum := by
  subst hm
  induction L with
  | nil => simp
  | cons a rest ih =>
    change (∑ t : Fin (rest.length + 1), f ((a :: rest).get t)) = _
    rw [Fin.sum_univ_succ]
    simp [ih]

private lemma exists_list_of_finset (s : Finset ℕ+) (f : ℕ+ → ℕ) :
    ∃ L : List ℕ,
      L.length = ∑ k ∈ s, f k ∧
      (L.map (fun k => 2 ^ k - 1)).sum = ∑ k ∈ s, f k * (2 ^ (k : ℕ) - 1) ∧
      (L.map xi).prod = ∏ k ∈ s, (xi (k : ℕ)) ^ (f k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨L, hlen, hsum, hprod⟩
    refine ⟨List.replicate (f a) (a : ℕ) ++ L, ?_, ?_, ?_⟩
    · simp [hlen, Finset.sum_insert ha]
    · simp [hsum, Finset.sum_insert ha, smul_eq_mul]
    · simp [hprod, Finset.prod_insert ha]

private lemma exists_milnorMonom_of_weight {q m : ℕ} (hqm : q ≤ m)
    (e : ℕ+ →₀ ℕ) (he : Finsupp.weight milnorVarDeg e = q) :
    ∃ r ∈ milnorExpSet m (fun _ => 0) q,
      milnorMonom m (fun _ => 0) r = MvPolynomial.monomial e (1 : ZMod 2) := by
  have hdeg_ge : ∀ k : ℕ+, 1 ≤ milnorVarDeg k := by
    intro k
    have hk : 1 ≤ (k : ℕ) := k.2
    have h2 : 2 ≤ 2 ^ (k : ℕ) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by norm_num) hk
    dsimp [milnorVarDeg]
    omega
  have hsum_le : (∑ k ∈ e.support, e k) ≤ q := by
    calc ∑ k ∈ e.support, e k
        ≤ ∑ k ∈ e.support, e k * milnorVarDeg k := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact Nat.le_mul_of_pos_right (e k) (hdeg_ge k)
      _ = Finsupp.weight milnorVarDeg e := by
          simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      _ = q := he
  obtain ⟨L, hL_len, hL_sum, hL_prod⟩ := exists_list_of_finset e.support (fun k => e k)
  let L' : List ℕ := L ++ List.replicate (m - L.length) 0
  have hL'_len : L'.length = m := by
    simp only [L', List.length_append, List.length_replicate]
    omega
  let r : Fin m → ℕ := fun t => L'.get (t.cast hL'_len.symm)
  have hr_mem : r ∈ milnorExpSet m (fun _ => 0) q := by
    rw [mem_milnorExpSet]
    simp only [pow_zero, one_mul]
    rw [fin_sum_get L' (fun k => 2 ^ k - 1) hL'_len]
    simp only [L', List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      pow_zero, Nat.sub_self, smul_eq_mul, mul_zero, add_zero, hL_sum]
    have hwt : ∑ k ∈ e.support, e k * (2 ^ (k : ℕ) - 1) = Finsupp.weight milnorVarDeg e := by
      simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, milnorVarDeg]
    exact hwt.trans he
  refine ⟨r, hr_mem, ?_⟩
  simp only [milnorMonom, pow_zero, pow_one]
  rw [fin_prod_get L' xi hL'_len]
  simp only [L', List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    xi_zero, one_pow, mul_one, hL_prod]
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  exact xi_pos k.2

/-! ### Step 3: Pairing coefficients vanish on `milnorExpSet m 0 q` -/

private lemma act_cohomologyCast
    (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (q : ℕ) (a : ↥(steenrodDegreePiece q)) (u : SingCohomology X n₁) :
    α.act q a n₂ (cohomologyCast h u) =
      cohomologyCast (congrArg (· + q) h) (α.act q a n₁ u) := by
  subst h; rfl

private lemma eq_zero_of_cohomologyCast_eq_zero
    {X : Type} [TopologicalSpace X] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {u : SingCohomology X n₁} (hu : cohomologyCast h u = 0) : u = 0 := by
  subst h; exact hu

private lemma pairing_milnorMonom_eq_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (ι : EMFundClasses) (q m : ℕ) (hm : 1 ≤ m)
    (a : ↥(steenrodDegreePiece q)) (ha : α.act q a m (ι.ι m) = 0) :
    ∀ r ∈ milnorExpSet m (fun _ => 0) q, P (milnorMonom m (fun _ => 0) r) a.1 = 0 := by
  obtain ⟨RP, hRP⟩ := HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main.rpInfRing
  have hdeg : (∑ _ : Fin m, (2 : ℕ) ^ 0) = m := by simp
  have hact0 : α.act q a m (cohomologyCast hdeg (iterMonom RP.x m (fun _ => 2 ^ 0))) = 0 :=
    act_eq_zero_of_act_fund S α hα ι q m hm a ha _
  rw [act_cohomologyCast] at hact0
  have hact_raw : α.act q a (∑ _ : Fin m, (2 : ℕ) ^ 0) (iterMonom RP.x m (fun _ => 2 ^ 0)) = 0 :=
    eq_zero_of_cohomologyCast_eq_zero _ hact0
  rw [act_iterMonom_pow_two S hS α hα P hP RP.x m q a (fun _ => 0)] at hact_raw
  let Φ : (Fin m → ℕ) → (Fin m → ℕ) := fun r t => 2 ^ (r t)
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ hEq
    ext t
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (congrFun hEq t)
  let Sset : Finset (Fin m → ℕ) := (milnorExpSet m (fun _ => 0) q).image Φ
  have hSdeg : ∀ e ∈ Sset, (∑ t, e t) = (∑ _ : Fin m, (2 : ℕ) ^ 0) + q := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
    simpa [Φ] using milnorExpSet_sum_eq hr
  let coeff : (Fin m → ℕ) → ZMod 2 :=
    fun e => P (milnorMonom m (fun _ => 0) (fun t => Nat.log 2 (e t))) a.1
  have hsum_eq :
      ∑ e ∈ Sset.attach, coeff e.1 • cohomologyCast (hSdeg e.1 e.2) (iterMonom RP.x m e.1) = 0 := by
    rw [← hact_raw]
    symm
    refine Finset.sum_bij
      (fun r _ => ⟨Φ r.1, Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ _ r₂ _ hEq
      exact Subtype.ext (hΦ_inj (congrArg Subtype.val hEq))
    · intro e _
      rcases Finset.mem_image.mp e.2 with ⟨r, hr, hre⟩
      refine ⟨⟨r, hr⟩, Finset.mem_attach _ _, Subtype.ext hre⟩
    · intro r _
      have hlog : (fun t => Nat.log 2 (Φ r.1 t)) = r.1 := by
        ext t; exact Nat.log_pow (by norm_num : 1 < 2) (r.1 t)
      dsimp only [coeff]
      rw [hlog]
      congr 1
      have hfun : (fun t : Fin m => 2 ^ (0 + r.1 t)) = Φ r.1 := by
        ext t; simp [Φ]
      generalize_proofs h1 h2
      revert h1 h2
      rw [hfun]
      intro h1 h2; rfl
  intro r hr
  have h0 := iterMonom_coeff_eq_zero RP.x hRP.pow_ne_zero m ((∑ _ : Fin m, (2 : ℕ) ^ 0) + q)
    Sset hSdeg coeff hsum_eq (Φ r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  have hlog : (fun t => Nat.log 2 (Φ r t)) = r := by
    ext t; exact Nat.log_pow (by norm_num : 1 < 2) (r t)
  simpa [coeff, hlog] using h0

/-! ### Step 4: Main theorem `stableEMActInjective` -/

/-- For `1 ≤ q` and `q + 2 ≤ m`, the Steenrod algebra action `a ↦ α.act q a m (ι.ι m)`
is injective on `A_q`. -/
theorem stableEMActInjective : StableEMActInjective := by
  intro S α hS hα ι q m hq hqm
  have hm : 1 ≤ m := by omega
  have hker : ∀ a : ↥(steenrodDegreePiece q), α.act q a m (ι.ι m) = 0 → a = 0 := by
    intro a ha
    let P := Classical.choose HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
    have hP : MilnorPairingProps P :=
      Classical.choose_spec HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
    have hmon := pairing_milnorMonom_eq_zero S hS α hα P hP ι q m hm a ha
    have hPzero : ∀ p : ↥(milnorDegreePiece q), P p.1 a.1 = 0 := by
      intro p
      have hp_eq : p.1 = ∑ e ∈ p.1.support, p.1.coeff e • MvPolynomial.monomial e (1 : ZMod 2) := by
        conv_lhs => rw [p.1.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hp_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hwt : Finsupp.weight milnorVarDeg e = q := p.2 (MvPolynomial.mem_support_iff.mp he)
      obtain ⟨r, hr, hrmon⟩ := exists_milnorMonom_of_weight (by omega : q ≤ m) e hwt
      rw [← hrmon, hmon r hr, mul_zero]
    have hfunc : ∀ f : ↥(steenrodDegreePiece q) →ₗ[ZMod 2] ZMod 2, f a = 0 := by
      intro f
      obtain ⟨p, hp⟩ := (HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_bijective q).2 f
      have hf := congrArg (fun g => g a) hp
      exact hf.symm.trans (hPzero p)
    let B := Basis.ofVectorSpace (ZMod 2) ↥(steenrodDegreePiece q)
    apply B.repr.injective
    ext i
    simpa [Basis.coord_apply] using hfunc (B.coord i)
  intro a b hab
  dsimp only at hab
  have hsub : α.act q (a - b) m (ι.ι m) = 0 := by
    have hadd := hα.act_add q (a - b) b m (ι.ι m)
    have hcancel : a - b + b = a := sub_add_cancel a b
    rw [hcancel, hab] at hadd
    exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
  exact sub_eq_zero.mp (hker (a - b) hsub)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.Basic

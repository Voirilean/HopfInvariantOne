import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_SQUARING_CONG_U1SQ`

Proves `CosetSquaringU1SquareVanish` (`(u₁.op).val (2 * 2^(k+1)) (y^{2^{k+1}}) = 0` on `ℂP^∞`
for `k ≥ 3`) from `TwoStageLiftExists` and `UniversalProductCartanModIndet` by pulling back
the universal Cartan formula on `E_m × E_m` (`m = 2 * 2^k > 2^k + 1`) along the diagonal
`(g, g) : |Sing(ℂP^∞)| → E_m × E_m`, where the two Cartan terms cancel over `ℤ₂` by graded
commutativity of the cup product and the indeterminacy vanishes on `ℂP^∞`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Lift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Basic

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap f n (cohomologyMap g n x) = cohomologyMap (g.comp f) n x := by
  exact (LinearMap.congr_fun (cohomologyMap_comp g f n) x).symm

private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (by omega : p + q = p + q') (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (by omega : p + q = p' + q) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupPowEven_cast_eq {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {t₁ t₂ n : ℕ} (ht : t₁ = t₂) (h1 : 2 * t₁ = n) (h2 : 2 * t₂ = n) :
    cohomologyCast h1 (cupPowEven y t₁) = cohomologyCast h2 (cupPowEven y t₂) := by
  subst ht; rfl

private lemma cupPowEven_add {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    (a b : ℕ) :
    cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
      cohomologyCast (by ring : 2 * (a + b) = 2 * a + 2 * b) (cupPowEven y (a + b)) := by
  induction a with
  | zero =>
    simp only [Nat.mul_zero, cupPowEven]
    rw [cupProduct_cast_left, (cupProduct_one X (2 * b) (cupPowEven y b)).1, cohomologyCast_comp]
    exact cupPowEven_cast_eq y (Nat.zero_add b).symm _ _
  | succ a ih =>
    change cupProduct (2 * (a + 1)) (2 * b)
        (cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
          (cupProduct 2 (2 * a) y (cupPowEven y a)))
        (cupPowEven y b) = _
    rw [cupProduct_cast_left, cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b),
      ih, cupProduct_cast_right, cohomologyCast_comp, cohomologyCast_comp]
    have hstep :
        cohomologyCast (by omega : 2 + 2 * (a + b) = 2 * ((a + b) + 1))
          (cupProduct 2 (2 * (a + b)) y (cupPowEven y (a + b))) =
        cupPowEven y ((a + b) + 1) := rfl
    rw [← cupPowEven_cast_eq y (by omega : (a + b) + 1 = a + 1 + b)
      (by omega : 2 * ((a + b) + 1) = 2 * (a + 1) + 2 * b)
      (by ring : 2 * (a + 1 + b) = 2 * (a + 1) + 2 * b),
      ← hstep, cohomologyCast_comp]

private lemma inDomain_cast {S : SteenrodSquareOperations} {J : ℕ}
    {X : Type} [TopologicalSpace X] {n₁ n₂ : ℕ} (h : n₁ = n₂) {x : SingCohomology X n₁}
    (hx : InDomain S J n₁ x) :
    InDomain S J n₂ (cohomologyCast h x) := by
  subst h; exact hx

private lemma op_cast_val {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {z : ℕ →₀ SteenrodAlgebra} {N J : ℕ} {hN : FreeHomogDeg z N}
    (op : CosetSecondaryOp S α σ z N hN J) {X : Type} [TopologicalSpace X]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : SingCohomology X n₁) :
    op.val n₂ (cohomologyCast h x) =
      cohomologyCast (by omega : n₁ + (N - 1) = n₂ + (N - 1)) (op.val n₁ x) := by
  subst h; rfl

private lemma mem_indet_of_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {y : SingCohomology X (n₁ + (N - 1))}
    (hy : cohomologyCast (by omega : n₁ + (N - 1) = n₂ + (N - 1)) y ∈
      indeterminacy S α z N hN n₂) :
    y ∈ indeterminacy S α z N hN n₁ := by
  subst h; exact hy

private lemma zmod2_add_self_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  rw [two_smul] at h1
  exact h1

theorem cosetSquaringU1SquareVanish : CosetSquaringU1SquareVanish := by
  intro S α σ hS hα hσ ι k hk d₁ u₁ CP hCP
  set m : ℕ := 2 * 2 ^ k
  have h2k_ge : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hm_gt : 2 ^ k + 1 < m := by dsimp only [m]; omega
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have h2m : 2 * 2 ^ (k + 1) = m + m := by
    dsimp only [m]; rw [Nat.pow_succ]; ring
  have hdom1 : InDomain S d₁.J m (cupPowEven CP.y (2 ^ k)) := by
    have h := (cpDomainAndIndetBot S α hS hα k hk d₁ CP hCP 1 (by omega)).1
    rw [mul_one] at h
    exact h
  have hdom2_base : InDomain S d₁.J (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))) := by
    have h := (cpDomainAndIndetBot S α hS hα k hk d₁ CP hCP 2 (by omega)).1
    have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
    rw [hpow] at h
    exact h
  have hindet2 : indeterminacy S α d₁.z d₁.N d₁.hN (X := CP.space) (2 * 2 ^ (k + 1)) = ⊥ := by
    have h := (cpDomainAndIndetBot S α hS hα k hk d₁ CP hCP 2 (by omega)).2
    have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
    rw [hpow] at h
    exact h
  obtain ⟨g, hg⟩ := twoStageLiftExists S α σ hS hα hσ ι k hk d₁ m hm_pos
    (u₁.univ m hm_pos) (cupPowEven CP.y (2 ^ k)) hdom1
  obtain ⟨hdom_prod, hcart_mem⟩ := universalProductCartanModIndet S α σ hS hα hσ ι k hk d₁ u₁
    m m hm_gt hm_gt
  let E := HomotopyFiber (u₁.univ m hm_pos).kMap ((u₁.univ m hm_pos).kMap (emBasepoint m))
  let pE := homotopyFiberProj (u₁.univ m hm_pos).kMap ((u₁.univ m hm_pos).kMap (emBasepoint m))
  let u_fst : SingCohomology (E × E) m := cohomologyMap (pE.comp ContinuousMap.fst) m (ι.ι m)
  let u_snd : SingCohomology (E × E) m := cohomologyMap (pE.comp ContinuousMap.snd) m (ι.ι m)
  let φ_fst : SingCohomology (E × E) (m + (d₁.N - 1)) :=
    cohomologyMap ContinuousMap.fst (m + (d₁.N - 1)) (u₁.univ m hm_pos).φ
  let φ_snd : SingCohomology (E × E) (m + (d₁.N - 1)) :=
    cohomologyMap ContinuousMap.snd (m + (d₁.N - 1)) (u₁.univ m hm_pos).φ
  let u_prod : SingCohomology (E × E) (m + m) := cupProduct m m u_fst u_snd
  let rhs_prod : SingCohomology (E × E) ((m + m) + (d₁.N - 1)) :=
    cohomologyCast (by omega : (m + (d₁.N - 1)) + m = (m + m) + (d₁.N - 1))
      (cupProduct (m + (d₁.N - 1)) m φ_fst u_snd) +
    cohomologyCast (by omega : m + (m + (d₁.N - 1)) = (m + m) + (d₁.N - 1))
      (cupProduct m (m + (d₁.N - 1)) u_fst φ_snd)
  let diag : C(GeomReal (singSimpSet CP.space), E × E) := g.prodMk g
  have hfst_diag : ContinuousMap.fst.comp diag = g := by ext x; rfl
  have hsnd_diag : ContinuousMap.snd.comp diag = g := by ext x; rfl
  have hpfst_diag : (pE.comp ContinuousMap.fst).comp diag = pE.comp g := by ext x; rfl
  have hpsnd_diag : (pE.comp ContinuousMap.snd).comp diag = pE.comp g := by ext x; rfl
  have hpull_cart :
      cohomologyMap diag (m + m + (d₁.N - 1)) (u₁.op.val (m + m) u_prod - rhs_prod) ∈
      indeterminacy S α d₁.z d₁.N d₁.hN (m + m) :=
    cohomologyMap_mem_indet hα diag hcart_mem
  have hnat_diag :
      u₁.op.val (m + m) (cohomologyMap diag (m + m) u_prod) -
        cohomologyMap diag (m + m + (d₁.N - 1)) (u₁.op.val (m + m) u_prod) ∈
      indeterminacy S α d₁.z d₁.N d₁.hN (m + m) :=
    u₁.op.natural diag (m + m) u_prod hdom_prod
  have hcomb :
      u₁.op.val (m + m) (cohomologyMap diag (m + m) u_prod) -
        cohomologyMap diag (m + m + (d₁.N - 1)) rhs_prod ∈
      indeterminacy S α d₁.z d₁.N d₁.hN (m + m) := by
    have hadd := Submodule.add_mem _ hnat_diag hpull_cart
    have hcancel :
        (u₁.op.val (m + m) (cohomologyMap diag (m + m) u_prod) -
          cohomologyMap diag (m + m + (d₁.N - 1)) (u₁.op.val (m + m) u_prod)) +
        cohomologyMap diag (m + m + (d₁.N - 1)) (u₁.op.val (m + m) u_prod - rhs_prod) =
        u₁.op.val (m + m) (cohomologyMap diag (m + m) u_prod) -
          cohomologyMap diag (m + m + (d₁.N - 1)) rhs_prod := by
      rw [map_sub]; abel
    rwa [hcancel] at hadd
  have hrhs_zero : cohomologyMap diag (m + m + (d₁.N - 1)) rhs_prod = 0 := by
    dsimp only [rhs_prod, φ_fst, φ_snd, u_fst, u_snd]
    rw [map_add, cohomologyMap_cast, cohomologyMap_cast, cupProduct_natural, cupProduct_natural,
      cohomologyMap_comp_apply, cohomologyMap_comp_apply,
      cohomologyMap_comp_apply, cohomologyMap_comp_apply,
      hfst_diag, hsnd_diag, hpfst_diag, hpsnd_diag]
    rw [cupProduct_comm (GeomReal (singSimpSet CP.space)) m (m + (d₁.N - 1)),
      cohomologyCast_comp]
    exact zmod2_add_self_zero _
  rw [hrhs_zero, sub_zero] at hcomb
  have hlhs_eq :
      cohomologyMap diag (m + m) u_prod =
      cohomologyMap (geomRealCounit CP.space) (m + m)
        (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1)))) := by
    dsimp only [u_prod, u_fst, u_snd]
    rw [cupProduct_natural, cohomologyMap_comp_apply, cohomologyMap_comp_apply,
      hpfst_diag, hpsnd_diag, hg, ← cupProduct_natural]
    congr 1
    have hadd := cupPowEven_add CP.y (2 ^ k) (2 ^ k)
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    change cupProduct (2 * 2 ^ k) (2 * 2 ^ k)
      (cupPowEven CP.y (2 ^ k)) (cupPowEven CP.y (2 ^ k)) = _
    rw [hadd]
    exact cupPowEven_cast_eq CP.y hpow _ _
  rw [hlhs_eq] at hcomb
  have hdom2_m : InDomain S d₁.J (m + m) (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1)))) :=
    inDomain_cast h2m hdom2_base
  have hnat_counit := u₁.op.natural (geomRealCounit CP.space) (m + m)
    (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1)))) hdom2_m
  have hmem_counit :
      cohomologyMap (geomRealCounit CP.space) ((m + m) + (d₁.N - 1))
        (u₁.op.val (m + m) (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1))))) ∈
      indeterminacy S α d₁.z d₁.N d₁.hN (m + m) := by
    have hsub := Submodule.sub_mem _ hcomb hnat_counit
    have hsimp :
        u₁.op.val (m + m)
          (cohomologyMap (geomRealCounit CP.space) (m + m)
            (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1))))) -
        (u₁.op.val (m + m)
          (cohomologyMap (geomRealCounit CP.space) (m + m)
            (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1))))) -
          cohomologyMap (geomRealCounit CP.space) ((m + m) + (d₁.N - 1))
            (u₁.op.val (m + m) (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1)))))) =
        cohomologyMap (geomRealCounit CP.space) ((m + m) + (d₁.N - 1))
          (u₁.op.val (m + m) (cohomologyCast h2m (cupPowEven CP.y (2 ^ (k + 1))))) := by abel
    rwa [hsimp] at hsub
  have hmem_cp_m := mem_indet_of_counit hα hmem_counit
  rw [op_cast_val u₁.op h2m] at hmem_cp_m
  have hmem_cp := mem_indet_of_cast h2m hmem_cp_m
  rw [hindet2] at hmem_cp
  simpa using hmem_cp

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Basic

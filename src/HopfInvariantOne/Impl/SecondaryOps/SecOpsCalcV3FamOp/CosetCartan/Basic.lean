import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_CARTAN` (Adams §3.9, Theorem 3.9.4 on `ℂP^∞`)

Assembles `UniversalCosetCartanPow` from two independent flat obligations:
1. `TwoStageLiftExists` (`M10M_SQFAM_COSET_CARTAN_LIFT`),
2. `UniversalProductCartanModIndet` (`M10M_SQFAM_COSET_CARTAN_UNIV`),
combined with `cpDomainAndIndetBot` and `geomRealCohomIso`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Basic

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_cupProduct_left {X : Type} [TopologicalSpace X]
    {p₁ p₂ q : ℕ} (hp : p₁ = p₂) (x : SingCohomology X p₁) (y : SingCohomology X q) :
    cupProduct p₂ q (cohomologyCast hp x) y =
      cohomologyCast (by omega : p₁ + q = p₂ + q) (cupProduct p₁ q x y) := by
  subst hp; rfl

private lemma cohomologyCast_cupProduct_right {X : Type} [TopologicalSpace X]
    {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : SingCohomology X p) (y : SingCohomology X q₁) :
    cupProduct p q₂ x (cohomologyCast hq y) =
      cohomologyCast (by omega : p + q₁ = p + q₂) (cupProduct p q₁ x y) := by
  subst hq; rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

private lemma opVal_cohomologyCast
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (op : CosetSecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (hab : a = b) (x : SingCohomology X a) :
    op.val b (cohomologyCast hab x) =
      cohomologyCast (by omega : a + (N - 1) = b + (N - 1)) (op.val a x) := by
  subst hab; rfl

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cupPowEven y b = cohomologyCast (by omega : 2 * a = 2 * b) (cupPowEven y a) := by
  subst h; rfl

private lemma cupPowEven_add {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a b : ℕ) :
    cupPowEven y (a + b) =
      cohomologyCast (by omega : 2 * a + 2 * b = 2 * (a + b))
        (cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b)) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, cupPowEven]
    rw [cohomologyCast_cupProduct_left (by omega : 0 = 2 * 0) (cohomologyOne X) (cupPowEven y b)]
    rw [(cupProduct_one X (2 * b) (cupPowEven y b)).1]
    rw [cohomologyCast_trans, cohomologyCast_trans]
    exact cupPowEven_cast y (Nat.zero_add b).symm
  | succ a ih =>
    have hstep :
        cupPowEven y (a + 1 + b) =
          cohomologyCast (by omega : 2 + 2 * (a + b) = 2 * (a + 1 + b))
            (cupProduct 2 (2 * (a + b)) y (cupPowEven y (a + b))) := by
      rw [cupPowEven_cast y (by omega : (a + b) + 1 = a + 1 + b)]
      simp only [cupPowEven]
      rw [cohomologyCast_trans]
    rw [hstep, ih]
    rw [cohomologyCast_cupProduct_right (by omega : 2 * a + 2 * b = 2 * (a + b)) y
      (cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b))]
    rw [cohomologyCast_trans]
    have hassoc := cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b)
    have hrhs :
        cupProduct (2 * (a + 1)) (2 * b) (cupPowEven y (a + 1)) (cupPowEven y b) =
          cohomologyCast (by omega : (2 + 2 * a) + 2 * b = 2 * (a + 1) + 2 * b)
            (cupProduct (2 + 2 * a) (2 * b) (cupProduct 2 (2 * a) y (cupPowEven y a))
              (cupPowEven y b)) := by
      simp only [cupPowEven]
      exact cohomologyCast_cupProduct_left (by omega : 2 + 2 * a = 2 * (a + 1)) _ _
    rw [hrhs, hassoc, cohomologyCast_trans, cohomologyCast_trans]

private lemma cohomologyMap_geomRealCounit_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (cohomologyMap (geomRealCounit X) q) := by
  have hunit := geomRealCohomIso (singSimpSet X) q
  constructor
  · intro x₁ x₂ h
    have h1 := geomRealUnitCohom_counit X q x₁
    have h2 := geomRealUnitCohom_counit X q x₂
    rw [h] at h1
    exact h1.symm.trans h2
  · intro y
    refine ⟨geomRealUnitCohom (singSimpSet X) q y, ?_⟩
    apply hunit.1
    exact geomRealUnitCohom_counit X q (geomRealUnitCohom (singSimpSet X) q y)

private lemma indeterminacy_map_le
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) {y : SingCohomology Y (m + (N - 1))}
    (hy : y ∈ indeterminacy S α z N hN (X := Y) m) :
    cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN (X := X) m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, hr, w, rfl⟩
    unfold coefActLow
    rw [cohomologyMap_cohomologyCast, ← hα.act_natural]
    exact Submodule.subset_span ⟨r, hr, cohomologyMap f (m + 2 ^ r - 1) w, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ iha ihb; rw [map_add]; exact Submodule.add_mem _ iha ihb
  · intro c a _ iha; rw [map_smul]; exact Submodule.smul_mem _ c iha

private lemma indeterminacy_bot_of_surj
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hsurj : ∀ q, Function.Surjective (cohomologyMap f q))
    (m : ℕ) (hbot : indeterminacy S α z N hN (X := Y) m = ⊥) :
    indeterminacy S α z N hN (X := X) m = ⊥ := by
  rw [indeterminacy, Submodule.span_eq_bot]
  rintro _ ⟨r, hr, w, rfl⟩
  rcases hsurj (m + 2 ^ r - 1) w with ⟨w₀, rfl⟩
  unfold coefActLow
  rw [hα.act_natural, ← cohomologyMap_cohomologyCast]
  have hmem : coefActLow S α z N hN m r hr w₀ ∈ indeterminacy S α z N hN (X := Y) m :=
    Submodule.subset_span ⟨r, hr, w₀, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  unfold coefActLow at hmem
  rw [hmem, map_zero]

theorem universalCosetCartanPow : UniversalCosetCartanPow := by
  intro S α σ hS hα hσ ι k hk d u CP hCP t ht
  let m₁ : ℕ := 2 * (2 ^ k * t)
  let m₂ : ℕ := 2 * 2 ^ k
  have hpow8 : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hm₁_gt : 2 ^ k + 1 < m₁ := by
    have hmul : 2 ^ k ≤ 2 ^ k * t := Nat.le_mul_of_pos_right (2 ^ k) (by omega)
    dsimp only [m₁]; omega
  have hm₂_gt : 2 ^ k + 1 < m₂ := by dsimp only [m₂]; omega
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₂_pos : 1 ≤ m₂ := by omega
  have hdeg_m : m₁ + m₂ = 2 * (2 ^ k * (t + 1)) := by dsimp only [m₁, m₂]; ring
  obtain ⟨hdom₁, hbot₁⟩ := cpDomainAndIndetBot S α hS hα k hk d CP hCP t ht
  obtain ⟨hdom₂', hbot₂'⟩ := cpDomainAndIndetBot S α hS hα k hk d CP hCP 1 (le_refl 1)
  rw [Nat.mul_one] at hdom₂' hbot₂'
  have hdom₂ : InDomain S d.J m₂ (cupPowEven CP.y (2 ^ k)) := hdom₂'
  have hbot₂ : indeterminacy S α d.z d.N d.hN (X := CP.space) m₂ = ⊥ := hbot₂'
  obtain ⟨hdom_sum', hbot_sum'⟩ := cpDomainAndIndetBot S α hS hα k hk d CP hCP (t + 1) (by omega)
  have hbot_sum : indeterminacy S α d.z d.N d.hN (X := CP.space) (m₁ + m₂) = ⊥ := by
    rw [hdeg_m]; exact hbot_sum'
  let X' : Type := GeomReal (singSimpSet CP.space)
  let ε : C(X', CP.space) := geomRealCounit CP.space
  have hε_bij : ∀ q, Function.Bijective (cohomologyMap ε q) :=
    cohomologyMap_geomRealCounit_bijective CP.space
  have hbot₁_X' : indeterminacy S α d.z d.N d.hN (X := X') m₁ = ⊥ :=
    indeterminacy_bot_of_surj hα ε (fun q => (hε_bij q).2) m₁ hbot₁
  have hbot₂_X' : indeterminacy S α d.z d.N d.hN (X := X') m₂ = ⊥ :=
    indeterminacy_bot_of_surj hα ε (fun q => (hε_bij q).2) m₂ hbot₂
  have hbot_sum_X' : indeterminacy S α d.z d.N d.hN (X := X') (m₁ + m₂) = ⊥ :=
    indeterminacy_bot_of_surj hα ε (fun q => (hε_bij q).2) (m₁ + m₂) hbot_sum
  have hbot_sum'_X' : indeterminacy S α d.z d.N d.hN (X := X') (2 * (2 ^ k * (t + 1))) = ⊥ :=
    indeterminacy_bot_of_surj hα ε (fun q => (hε_bij q).2) (2 * (2 ^ k * (t + 1))) hbot_sum'
  obtain ⟨g₁, hg₁⟩ := twoStageLiftExists S α σ hS hα hσ ι k hk d m₁ hm₁_pos
    (u.univ m₁ hm₁_pos) (cupPowEven CP.y (2 ^ k * t)) hdom₁
  obtain ⟨g₂, hg₂⟩ := twoStageLiftExists S α σ hS hα hσ ι k hk d m₂ hm₂_pos
    (u.univ m₂ hm₂_pos) (cupPowEven CP.y (2 ^ k)) hdom₂
  let E₁ := HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁))
  let E₂ := HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))
  let g : C(X', E₁ × E₂) := g₁.prodMk g₂
  have hfst_g : ContinuousMap.fst.comp g = g₁ := ContinuousMap.ext fun _ => rfl
  have hsnd_g : ContinuousMap.snd.comp g = g₂ := ContinuousMap.ext fun _ => rfl
  have hφ₁ :
      cohomologyMap g₁ (m₁ + (d.N - 1)) (u.univ m₁ hm₁_pos).φ =
        cohomologyMap ε (m₁ + (d.N - 1)) (u.op.val m₁ (cupPowEven CP.y (2 ^ k * t))) := by
    have hc := u.compat m₁ hm₁_pos g₁
    rw [hg₁, hbot₁_X', Submodule.mem_bot, sub_eq_zero] at hc
    have hn := u.op.natural ε m₁ (cupPowEven CP.y (2 ^ k * t)) hdom₁
    rw [hbot₁_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hc.symm.trans hn
  have hφ₂ :
      cohomologyMap g₂ (m₂ + (d.N - 1)) (u.univ m₂ hm₂_pos).φ =
        cohomologyMap ε (m₂ + (d.N - 1)) (u.op.val m₂ (cupPowEven CP.y (2 ^ k))) := by
    have hc := u.compat m₂ hm₂_pos g₂
    rw [hg₂, hbot₂_X', Submodule.mem_bot, sub_eq_zero] at hc
    have hn := u.op.natural ε m₂ (cupPowEven CP.y (2 ^ k)) hdom₂
    rw [hbot₂_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hc.symm.trans hn
  obtain ⟨hprod_dom, hprod_cartan⟩ :=
    universalProductCartanModIndet S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁_gt hm₂_gt
  let u₁ : SingCohomology (E₁ × E₂) m₁ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₁ (ι.ι m₁)
  let u₂ : SingCohomology (E₁ × E₂) m₂ :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₂ (ι.ι m₂)
  let φ₁ : SingCohomology (E₁ × E₂) (m₁ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.fst (m₁ + (d.N - 1)) (u.univ m₁ hm₁_pos).φ
  let φ₂ : SingCohomology (E₁ × E₂) (m₂ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.snd (m₂ + (d.N - 1)) (u.univ m₂ hm₂_pos).φ
  have hgu₁ : cohomologyMap g m₁ u₁ = cohomologyMap ε m₁ (cupPowEven CP.y (2 ^ k * t)) := by
    dsimp only [u₁]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ContinuousMap.comp_assoc, hfst_g]
    exact hg₁
  have hgu₂ : cohomologyMap g m₂ u₂ = cohomologyMap ε m₂ (cupPowEven CP.y (2 ^ k)) := by
    dsimp only [u₂]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ContinuousMap.comp_assoc, hsnd_g]
    exact hg₂
  have hgφ₁ :
      cohomologyMap g (m₁ + (d.N - 1)) φ₁ =
        cohomologyMap ε (m₁ + (d.N - 1)) (u.op.val m₁ (cupPowEven CP.y (2 ^ k * t))) := by
    dsimp only [φ₁]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hfst_g]
    exact hφ₁
  have hgφ₂ :
      cohomologyMap g (m₂ + (d.N - 1)) φ₂ =
        cohomologyMap ε (m₂ + (d.N - 1)) (u.op.val m₂ (cupPowEven CP.y (2 ^ k))) := by
    dsimp only [φ₂]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hsnd_g]
    exact hφ₂
  have hpull :
      cohomologyMap g (m₁ + m₂ + (d.N - 1)) (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) =
        cohomologyMap g (m₁ + m₂ + (d.N - 1))
          (cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
              (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂) +
            cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂)) := by
    have hmem := indeterminacy_map_le hα g (m₁ + m₂) hprod_cartan
    rw [hbot_sum_X', Submodule.mem_bot, map_sub, sub_eq_zero] at hmem
    exact hmem
  have hnat_g :
      u.op.val (m₁ + m₂) (cohomologyMap g (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) =
        cohomologyMap g (m₁ + m₂ + (d.N - 1)) (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) := by
    have hn := u.op.natural g (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) hprod_dom
    rw [hbot_sum_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hn
  have hgcup :
      cohomologyMap g (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) =
        cohomologyMap ε (m₁ + m₂)
          (cupProduct m₁ m₂ (cupPowEven CP.y (2 ^ k * t)) (cupPowEven CP.y (2 ^ k))) := by
    rw [cupProduct_natural, hgu₁, hgu₂, ← cupProduct_natural]
  have hcup_pow :
      cupPowEven CP.y (2 ^ k * (t + 1)) =
        cohomologyCast hdeg_m
          (cupProduct m₁ m₂ (cupPowEven CP.y (2 ^ k * t)) (cupPowEven CP.y (2 ^ k))) := by
    rw [cupPowEven_cast CP.y (by ring : 2 ^ k * t + 2 ^ k = 2 ^ k * (t + 1)),
      cupPowEven_add CP.y (2 ^ k * t) (2 ^ k), cohomologyCast_trans]
  apply (hε_bij (2 * (2 ^ k * (t + 1)) + (d.N - 1))).1
  have hnat_ε :
      cohomologyMap ε (2 * (2 ^ k * (t + 1)) + (d.N - 1))
          (u.op.val (2 * (2 ^ k * (t + 1))) (cupPowEven CP.y (2 ^ k * (t + 1)))) =
        u.op.val (2 * (2 ^ k * (t + 1)))
          (cohomologyMap ε (2 * (2 ^ k * (t + 1))) (cupPowEven CP.y (2 ^ k * (t + 1)))) := by
    have hn := u.op.natural ε (2 * (2 ^ k * (t + 1))) (cupPowEven CP.y (2 ^ k * (t + 1))) hdom_sum'
    rw [hbot_sum'_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hn.symm
  rw [hnat_ε, hcup_pow, cohomologyMap_cohomologyCast, opVal_cohomologyCast u.op hdeg_m,
    ← hgcup, hnat_g, hpull]
  rw [map_add, cohomologyMap_cohomologyCast, cohomologyMap_cohomologyCast,
    cupProduct_natural, cupProduct_natural, hgφ₁, hgu₂, hgu₁, hgφ₂,
    ← cupProduct_natural, ← cupProduct_natural]
  rw [map_add, cohomologyCast_trans, cohomologyCast_trans]
  rw [map_add, cohomologyMap_cohomologyCast, cohomologyMap_cohomologyCast]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic

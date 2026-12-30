import HopfInvariantOne.Specs.SecOpsCosetCartanUnivSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Steenrod Action on Cup Products with a Right Factor in `InDomain`

Proves that if `x₂ ∈ InDomain S J m₂`, then:
1. `Sq^i x₂ = 0` for all `1 ≤ i ≤ 2^J` (via Adem relations),
2. for every homogeneous Steenrod algebra element `a ∈ steenrodDegreePiece q` with `q ≤ 2^J`,
   `α.act q a (p + m₂) (y ⌣ x₂) = cohomologyCast _ ((α.act q a p y) ⌣ x₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p₁ p₂ q : ℕ} (h : p₁ = p₂) (y : SingCohomology X p₁) (x : SingCohomology X q) :
    cupProduct p₂ q (cohomologyCast h y) x =
      cohomologyCast (congrArg (· + q) h) (cupProduct p₁ q y x) := by
  subst h; rfl

lemma choose_two_pow_sub_one_zmod2 (s : ℕ) :
    ∀ a : ℕ, a < 2 ^ s → ((Nat.choose (2 ^ s - 1) a : ℕ) : ZMod 2) = 1
  | 0, _ => by simp
  | a + 1, ha => by
    have ih := choose_two_pow_sub_one_zmod2 s a (by omega)
    have hpow : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hpas : Nat.choose (2 ^ s) (a + 1) =
        Nat.choose (2 ^ s - 1) a + Nat.choose (2 ^ s - 1) (a + 1) := by
      have h1 : 2 ^ s = (2 ^ s - 1) + 1 := by omega
      conv_lhs => rw [h1]
      exact Nat.choose_succ_succ (2 ^ s - 1) a
    have hdvd : 2 ∣ Nat.choose (2 ^ s) (a + 1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hzero : ((Nat.choose (2 ^ s) (a + 1) : ℕ) : ZMod 2) = 0 := by
      rw [hq, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [hpas, Nat.cast_add, ih] at hzero
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hgoal : ((Nat.choose (2 ^ s - 1) (a + 1) : ℕ) : ZMod 2) =
        (1 : ZMod 2) + ((Nat.choose (2 ^ s - 1) (a + 1) : ℕ) : ZMod 2) + 1 := by
      rw [add_right_comm, h11, zero_add]
    rw [hgoal, hzero, zero_add]

lemma sq_eq_zero_of_inDomain {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {J m : ℕ} {X : Type} [TopologicalSpace X] {x : SingCohomology X m}
    (hdom : InDomain S J m x) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ J → S.sq i m x = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hiJ
    set s := Nat.log 2 i
    have hle : 2 ^ s ≤ i := Nat.pow_log_le_self 2 (by omega)
    have hlt : i < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega) i
    by_cases hpow : i = 2 ^ s
    · have hsJ : s ≤ J := by
        have h1 : 2 ^ s ≤ 2 ^ J := hpow ▸ hiJ
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
      rw [hpow]
      exact hdom s hsJ
    · set b := 2 ^ s
      set a := i - b
      have hb_pos : 1 ≤ b := Nat.two_pow_pos s
      have hab : a + b = i := by omega
      have ha_pos : 0 < a := by omega
      have ha_lt_b : a < b := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; ring
        omega
      have hadem := hS.sq_adem (a := a) (b := b) ha_pos (by omega) m x
      have hsq_b : S.sq b m x = 0 := ih b (by omega) hb_pos (by omega)
      rw [hsq_b, map_zero] at hadem
      rw [Finset.sum_range_succ'] at hadem
      have htail : ∑ c ∈ Finset.range (a / 2),
          (if hc : c + 1 ≤ a / 2 then
            ((Nat.choose (b - (c + 1) - 1) (a - 2 * (c + 1)) : ℕ) : ZMod 2) •
              cohomologyCast (by omega : (m + (c + 1)) + (a + b - (c + 1)) = (m + b) + a)
                (S.sq (a + b - (c + 1)) (m + (c + 1)) (S.sq (c + 1) m x))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hc_lt : c < a / 2 := Finset.mem_range.mp hc
        have hsq_c : S.sq (c + 1) m x = 0 := ih (c + 1) (by omega) (by omega) (by omega)
        simp [show c + 1 ≤ a / 2 by omega, hsq_c]
      rw [htail, zero_add] at hadem
      simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero, mul_zero] at hadem
      have hch : ((Nat.choose (b - 1) a : ℕ) : ZMod 2) = 1 :=
        choose_two_pow_sub_one_zmod2 s a ha_lt_b
      have hsq0 : S.sq 0 m x = x := by rw [hS.sq_zero]; rfl
      rw [hch, one_smul, hsq0] at hadem
      have hcast0 : cohomologyCast (by omega : (m + b) + a = m + (a + b))
          (cohomologyCast (by omega : (m + 0) + (a + b) = (m + b) + a)
            (S.sq (a + b) (m + 0) x)) = 0 := by
        rw [← hadem, map_zero]
      rw [cohomologyCast_comp] at hcast0
      have hsq_ab : S.sq (a + b) m x = 0 := by simpa [cohomologyCast] using hcast0
      rwa [hab] at hsq_ab

lemma inDomain_cupProduct {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {J m₁ m₂ : ℕ} {X : Type} [TopologicalSpace X]
    {x₁ : SingCohomology X m₁} {x₂ : SingCohomology X m₂}
    (h₁ : InDomain S J m₁ x₁) (h₂ : InDomain S J m₂ x₂) :
    InDomain S J (m₁ + m₂) (cupProduct m₁ m₂ x₁ x₂) := by
  intro r hr
  rw [hS.sq_cartan (2 ^ r) m₁ m₂ x₁ x₂]
  apply Finset.sum_eq_zero
  intro j hj
  have hj_le : j ≤ 2 ^ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [dif_pos hj_le]
  by_cases hj0 : j = 0
  · subst hj0
    have h2 : S.sq (2 ^ r - 0) m₂ x₂ = 0 := by simpa using h₂ r hr
    rw [h2, map_zero, map_zero]
  · have hpow_le : 2 ^ r ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hr
    have h1 : S.sq j m₁ x₁ = 0 := sq_eq_zero_of_inDomain hS h₁ j (by omega) (by omega)
    rw [h1, map_zero, LinearMap.zero_apply, map_zero]

lemma inDomain_proj {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m : ℕ} {hm : 1 ≤ m} (td : TwoStageUniversalData S α σ ι d m hm) :
    InDomain S d.J m
      (cohomologyMap (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) m (ι.ι m)) := by
  intro r hr
  rw [hS.natural]
  have hr_fin : r < d.J + 1 := Nat.lt_succ_of_le hr
  rw [← td.hkMap ⟨r, hr_fin⟩, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hcomp :
      ((emProdProj m d.J ⟨r, hr_fin⟩).comp td.kMap).comp
        (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) =
      (emProdProj m d.J ⟨r, hr_fin⟩).comp
        (td.kMap.comp (homotopyFiberProj td.kMap (td.kMap (emBasepoint m)))) :=
    ContinuousMap.ext fun _ => rfl
  rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply]
  exact cohomologyMap_eq_zero_of_nullhomotopic (by have := Nat.two_pow_pos r; omega) _
    ⟨td.kMap (emBasepoint m), kMap_comp_proj_nullhomotopic td.kMap (td.kMap (emBasepoint m))⟩

lemma sq_cupProduct_of_inDomain {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {J p m₂ : ℕ} {X : Type} [TopologicalSpace X]
    (y : SingCohomology X p) {x₂ : SingCohomology X m₂} (hx₂ : InDomain S J m₂ x₂)
    (i : ℕ) (hi : i ≤ 2 ^ J) :
    S.sq i (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast (by omega : (p + i) + m₂ = (p + m₂) + i)
        (cupProduct (p + i) m₂ (S.sq i p y) x₂) := by
  rw [hS.sq_cartan i p m₂ y x₂, Finset.sum_range_succ]
  have hinit : ∑ j ∈ Finset.range i,
      (if hj : j ≤ i then
        cohomologyCast (by omega : (p + j) + (m₂ + (i - j)) = (p + m₂) + i)
          (cupProduct (p + j) (m₂ + (i - j)) (S.sq j p y) (S.sq (i - j) m₂ x₂))
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj_lt : j < i := Finset.mem_range.mp hj
    have hsq : S.sq (i - j) m₂ x₂ = 0 := sq_eq_zero_of_inDomain hS hx₂ (i - j) (by omega) (by omega)
    simp [show j ≤ i by omega, hsq]
  rw [hinit, zero_add, dif_pos (le_refl i)]
  have hterm : ∀ (k : ℕ) (_hk : k = 0) (h : (p + i) + (m₂ + k) = (p + m₂) + i),
      cohomologyCast h (cupProduct (p + i) (m₂ + k) (S.sq i p y) (S.sq k m₂ x₂)) =
        cohomologyCast (by omega : (p + i) + m₂ = (p + m₂) + i)
          (cupProduct (p + i) m₂ (S.sq i p y) x₂) := by
    rintro _ rfl h
    have hsq0' : S.sq 0 m₂ x₂ = x₂ := by rw [hS.sq_zero]; rfl
    rw [hsq0']
    rfl
  exact hterm (i - i) (Nat.sub_self i) _

lemma act_sqMonomial_cupProduct_of_inDomain {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {J m₂ : ℕ} {X : Type} [TopologicalSpace X] {x₂ : SingCohomology X m₂}
    (hx₂ : InDomain S J m₂ x₂) :
    ∀ (I : List ℕ) (_hI : I.sum ≤ 2 ^ J) (p : ℕ) (y : SingCohomology X p),
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (p + m₂) (cupProduct p m₂ y x₂) =
        cohomologyCast (by omega : (p + I.sum) + m₂ = (p + m₂) + I.sum)
          (cupProduct (p + I.sum) m₂
            (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ p y) x₂)
  | [], _, p, y => by
    have h0 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
      ext; simp [sqMonomial, sq_zero]
    change α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast (by omega : (p + 0) + m₂ = (p + m₂) + 0)
        (cupProduct (p + 0) m₂ (α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ p y) x₂)
    rw [h0, hα.act_sq, hα.act_sq]
    exact sq_cupProduct_of_inDomain hS y hx₂ 0 (Nat.zero_le _)
  | k :: rest, hI, p, y => by
    have hsum : (k :: rest).sum = k + rest.sum := List.sum_cons
    have hk_le : k ≤ 2 ^ J := by rw [hsum] at hI; omega
    have hrest_le : rest.sum ≤ 2 ^ J := by rw [hsum] at hI; omega
    have hmon : sqMonomial (k :: rest) = Specs.SteenrodAlgebra.sq k * sqMonomial rest := by
      simp [sqMonomial]
    have hmem : Specs.SteenrodAlgebra.sq k * sqMonomial rest ∈ steenrodDegreePiece (k + rest.sum) := by
      rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (k :: rest)
    have hcast_eq :
        (⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ :
          ↥(steenrodDegreePiece (k + rest.sum))) =
        ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ := by
      ext; exact hmon
    have hmul_lhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (p + m₂) (cupProduct p m₂ y x₂) hmem
    have hmul_rhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ p y hmem
    have ih := act_sqMonomial_cupProduct_of_inDomain hS hα hx₂ rest hrest_le p y
    change α.act (k + rest.sum)
        ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩
        (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast (by omega : (p + (k + rest.sum)) + m₂ = (p + m₂) + (k + rest.sum))
        (cupProduct (p + (k + rest.sum)) m₂
          (α.act (k + rest.sum)
            ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ p y) x₂)
    rw [hcast_eq]
    have h1 := congrArg (cohomologyCast (by omega : ((p + m₂) + rest.sum) + k = (p + m₂) + (k + rest.sum))) hmul_lhs
    rw [cohomologyCast_comp] at h1
    have h1' : α.act (k + rest.sum) ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩
        (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast (by omega : ((p + m₂) + rest.sum) + k = (p + m₂) + (k + rest.sum))
        (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((p + m₂) + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (p + m₂)
            (cupProduct p m₂ y x₂))) := by
      simpa [cohomologyCast] using h1
    rw [h1', ih, act_cohomologyCast, cohomologyCast_comp, hα.act_sq,
      sq_cupProduct_of_inDomain hS _ hx₂ k hk_le, cohomologyCast_comp]
    have h2 := congrArg (cohomologyCast (by omega : (p + rest.sum) + k = p + (k + rest.sum))) hmul_rhs
    rw [cohomologyCast_comp] at h2
    have h2' : α.act (k + rest.sum) ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ p y =
      cohomologyCast (by omega : (p + rest.sum) + k = p + (k + rest.sum))
        (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ (p + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ p y)) := by
      simpa [cohomologyCast] using h2
    rw [h2', cupProduct_cohomologyCast_left, cohomologyCast_comp, hα.act_sq]

lemma act_cupProduct_of_inDomain {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {J p m₂ : ℕ} {X : Type} [TopologicalSpace X]
    (q : ℕ) (hq : q ≤ 2 ^ J) (a : ↥(steenrodDegreePiece q))
    (y : SingCohomology X p) {x₂ : SingCohomology X m₂} (hx₂ : InDomain S J m₂ x₂) :
    α.act q a (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast (by omega : (p + q) + m₂ = (p + m₂) + q)
        (cupProduct (p + q) m₂ (α.act q a p y) x₂) := by
  rcases a with ⟨a, ha⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, rfl, rfl⟩
    exact act_sqMonomial_cupProduct_of_inDomain hS hα hx₂ I hq p y
  · change α.act q 0 (p + m₂) (cupProduct p m₂ y x₂) =
      cohomologyCast _ (cupProduct (p + q) m₂ (α.act q 0 p y) x₂)
    rw [act_zero_elem hα, act_zero_elem hα, map_zero, LinearMap.zero_apply, map_zero]
  · intro u v hu hv ihu ihv
    have hadd : (⟨u + v, (steenrodDegreePiece q).add_mem hu hv⟩ : ↥(steenrodDegreePiece q)) =
        ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, hα.act_add, hα.act_add, map_add, LinearMap.add_apply, map_add, ihu, ihv]
  · intro c u hu ihu
    fin_cases c
    · change α.act q (0 • ⟨u, hu⟩) (p + m₂) (cupProduct p m₂ y x₂) =
        cohomologyCast _ (cupProduct (p + q) m₂ (α.act q (0 • ⟨u, hu⟩) p y) x₂)
      rw [zero_smul, act_zero_elem hα, act_zero_elem hα, map_zero, LinearMap.zero_apply, map_zero]
    · change α.act q (1 • ⟨u, hu⟩) (p + m₂) (cupProduct p m₂ y x₂) =
        cohomologyCast _ (cupProduct (p + q) m₂ (α.act q (1 • ⟨u, hu⟩) p y) x₂)
      rw [one_smul]; exact ihu

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup

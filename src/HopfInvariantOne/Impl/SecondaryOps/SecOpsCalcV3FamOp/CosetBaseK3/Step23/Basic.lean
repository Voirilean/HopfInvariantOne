import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Stable.Basic

/-!
# Reduction of `UniversalCosetStep23` to `Step23AlgDecomp`, `Step23PsiSquareVanish`, `Step23StableRelation`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Stable.Basic

/-! ### Transport and cup-power helpers -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := by
  rw [show h = rfl from Subsingleton.elim h (rfl : a = a)]
  rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ h₂ : a = b) (x : SingCohomology X a) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

private lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupPowEven_zero {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    cupPowEven y 0 = cohomologyOne X := by
  unfold cupPowEven
  exact cohomologyCast_self _ _

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  subst h; rfl

private lemma cupPowEven_succ_eq {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupPowEven y (a + 1) =
      cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)) := rfl

private lemma cupProduct_two_cupPowEven {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupProduct 2 (2 * a) y (cupPowEven y a) =
      cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a) (cupPowEven y (a + 1)) := by
  change cupProduct 2 (2 * a) y (cupPowEven y a) =
    cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a)
      (cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)))
  rw [cohomologyCast_trans, cohomologyCast_rfl]

private lemma cupPowEven_add {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) :
    ∀ a b : ℕ,
      cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
        cohomologyCast (by omega : 2 * (a + b) = 2 * a + 2 * b)
          (cupPowEven y (a + b)) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [cupPowEven_zero y, (cupProduct_one X (2 * b) (cupPowEven y b)).1,
        ← cupPowEven_cast y (Nat.zero_add b)]
      rw [cohomologyCast_trans]
  | succ a ih =>
      intro b
      have hpow : 2 + 2 * a = 2 * (a + 1) := by omega
      rw [cupPowEven_succ_eq y a]
      rw [cupProduct_cohomologyCast_left (h := hpow)]
      rw [cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b)]
      rw [cohomologyCast_trans]
      rw [ih b]
      rw [cupProduct_cohomologyCast_right]
      rw [cupProduct_two_cupPowEven y (a + b)]
      rw [cohomologyCast_trans, cohomologyCast_trans]
      rw [← cupPowEven_cast y (by omega : (a + b) + 1 = (a + 1) + b)]
      rw [cohomologyCast_trans]

/-! ### Action helpers and vanishing on `ℂP^∞` -/

private lemma zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; rfl
  · right; rfl

private lemma act_zero_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (d n : ℕ)
    (x : SingCohomology X n) :
    α.act d ⟨0, Submodule.zero_mem _⟩ n x = 0 := by
  have h0 : (⟨(0 : SteenrodAlgebra), Submodule.zero_mem _⟩ : ↥(steenrodDegreePiece d)) +
      ⟨0, Submodule.zero_mem _⟩ = ⟨0, Submodule.zero_mem _⟩ := by ext; simp
  have hadd := hα.act_add d ⟨0, Submodule.zero_mem _⟩ ⟨0, Submodule.zero_mem _⟩ n x
  rw [h0] at hadd
  exact self_eq_add_right.mp hadd

private lemma act_eq_zero_of_deg_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    {a : SteenrodAlgebra} (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    (x : SingCohomology X n₁) (h : α.act d₂ ⟨a, ha₂⟩ n₂ (cohomologyCast hn x) = 0) :
    α.act d₁ ⟨a, ha₁⟩ n₁ x = 0 := by
  subst hd; subst hn; exact h

private lemma cp_even_eq_smul {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ) (v : SingCohomology CP.space (2 * t)) :
    ∃ r : ZMod 2, r • cupPowEven CP.y t = v := by
  have hspan : Submodule.span (ZMod 2) {cupPowEven CP.y t} = ⊤ := by
    have hne : cupPowEven CP.y t ≠ 0 := hCP.pow_ne_zero t
    have hfin1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {cupPowEven CP.y t}) = 1 :=
      finrank_span_singleton hne
    have hfin2 : Module.finrank (ZMod 2) (SingCohomology CP.space (2 * t)) = 1 :=
      hCP.even_finrank t
    haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * t)) :=
      Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_top_of_finrank_eq (hfin1.trans hfin2.symm)
  have hv : v ∈ Submodule.span (ZMod 2) {cupPowEven CP.y t} := by
    rw [hspan]; trivial
  exact Submodule.mem_span_singleton.mp hv

private lemma sq_on_y8_vanish {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    S.sq k (2 * 8) (cupPowEven CP.y 8) = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hm4 : m ≤ 4 := by omega
    have h2m : m + m = 2 * m := by omega
    rw [h2m, hCP.sq_even 8 m]
    have hch : ((Nat.choose 8 m : ℕ) : ZMod 2) = 0 := by
      interval_cases m <;> decide
    rw [hch, zero_smul, map_zero]
  · exact hCP.sq_odd 8 m

private lemma sq_on_y4_vanish {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 1 ≤ k) (hne : k ≠ 8) :
    S.sq k (2 * 4) (cupPowEven CP.y 4) = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, hCP.sq_even 4 m]
    have hch : ((Nat.choose 4 m : ℕ) : ZMod 2) = 0 := by
      by_cases hm : m ≤ 3
      · have hm1 : 1 ≤ m := by omega
        interval_cases m <;> decide
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hch, zero_smul, map_zero]
  · exact hCP.sq_odd 4 m

private lemma act_sq_on_cast_even_vanish {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {t n k : ℕ} (hn : n = 2 * t)
    (hsq : S.sq k (2 * t) (cupPowEven CP.y t) = 0)
    (x : SingCohomology CP.space n) :
    α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ n x = 0 := by
  refine act_eq_zero_of_deg_eq rfl hn _ (sq_mem_degreePiece k) x ?_
  rcases cp_even_eq_smul hCP t (cohomologyCast hn x) with ⟨r, hr⟩
  rw [← hr, map_smul, hα.act_sq, hsq, smul_zero]

private lemma act_sqMonomial_y8_vanish {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    ∀ (I : List ℕ) (h1 : 1 ≤ I.sum) (h8 : I.sum ≤ 8),
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (2 * 8) (cupPowEven CP.y 8) = 0 := by
  intro I
  induction I with
  | nil => intro h1 _; simp at h1
  | cons a rest ih =>
      intro h1 h8
      simp only [List.sum_cons] at h1 h8
      have hmem_a := sq_mem_degreePiece a
      have hmem_r := sqMonomial_mem_degreePiece rest
      have hprod : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := by
        simp [sqMonomial]
      have hmul := hα.act_mul a rest.sum ⟨Specs.SteenrodAlgebra.sq a, hmem_a⟩
        ⟨sqMonomial rest, hmem_r⟩ (2 * 8) (cupPowEven CP.y 8)
        (by rw [← hprod]; exact sqMonomial_mem_degreePiece (a :: rest))
      have hact0 : α.act a ⟨Specs.SteenrodAlgebra.sq a, hmem_a⟩ (2 * 8 + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, hmem_r⟩ (2 * 8) (cupPowEven CP.y 8)) = 0 := by
        by_cases hr : rest.sum = 0
        · exact act_sq_on_cast_even_vanish hα hCP (by omega : 2 * 8 + rest.sum = 2 * 8)
            (sq_on_y8_vanish hCP (by omega) (by omega)) _
        · rw [ih (by omega) (by omega), map_zero]
      rw [hact0] at hmul
      have hmul' := congrArg (cohomologyCast (by omega : (2 * 8 + rest.sum) + a = 2 * 8 + (a + rest.sum))) hmul
      rw [cohomologyCast_trans, cohomologyCast_self, map_zero] at hmul'
      convert hmul' using 1

private lemma act_A8_kill_y8 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece 8) :
    α.act 8 ⟨b, hb⟩ 16 (cupPowEven CP.y 8) = 0 := by
  refine Submodule.span_induction
    (p := fun x hx => α.act 8 ⟨x, hx⟩ 16 (cupPowEven CP.y 8) = 0)
    ?_ ?_ ?_ ?_ hb
  · rintro x ⟨I, hI, rfl⟩
    exact act_eq_zero_of_deg_eq hI.symm rfl _ (sqMonomial_mem_degreePiece I) _
      (act_sqMonomial_y8_vanish hα hCP I (by omega) (by omega))
  · exact act_zero_eq_zero hα 8 16 (cupPowEven CP.y 8)
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add 8 ⟨x, hx⟩ ⟨y, hy⟩ 16 (cupPowEven CP.y 8)
    change α.act 8 ⟨x + y, Submodule.add_mem _ hx hy⟩ 16 (cupPowEven CP.y 8) = _ at hadd
    rw [hadd, ihx, ihy, add_zero]
  · intro r x hx ihx
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul]; exact act_zero_eq_zero hα 8 16 (cupPowEven CP.y 8)
    · simp only [one_smul]; exact ihx

private lemma act_sqMonomial_y4_vanish_le16 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    ∀ (I : List ℕ) (h1 : 1 ≤ I.sum) (h16 : I.sum ≤ 16) (hne8 : I.sum ≠ 8),
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (2 * 4) (cupPowEven CP.y 4) = 0 := by
  intro I
  induction I with
  | nil => intro h1; simp at h1
  | cons a rest ih =>
      intro h1 h16 hne8
      simp only [List.sum_cons] at h1 h16 hne8
      have hmem_a := sq_mem_degreePiece a
      have hmem_r := sqMonomial_mem_degreePiece rest
      have hprod : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := by
        simp [sqMonomial]
      have hmul := hα.act_mul a rest.sum ⟨Specs.SteenrodAlgebra.sq a, hmem_a⟩
        ⟨sqMonomial rest, hmem_r⟩ (2 * 4) (cupPowEven CP.y 4)
        (by rw [← hprod]; exact sqMonomial_mem_degreePiece (a :: rest))
      have hact0 : α.act a ⟨Specs.SteenrodAlgebra.sq a, hmem_a⟩ (2 * 4 + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, hmem_r⟩ (2 * 4) (cupPowEven CP.y 4)) = 0 := by
        by_cases hr0 : rest.sum = 0
        · exact act_sq_on_cast_even_vanish hα hCP (by omega : 2 * 4 + rest.sum = 2 * 4)
            (sq_on_y4_vanish hCP (by omega) (by omega)) _
        · by_cases hr8 : rest.sum = 8
          · exact act_sq_on_cast_even_vanish hα hCP (by omega : 2 * 4 + rest.sum = 2 * 8)
              (sq_on_y8_vanish hCP (by omega) (by omega)) _
          · rw [ih (by omega) (by omega) hr8, map_zero]
      rw [hact0] at hmul
      have hmul' := congrArg (cohomologyCast (by omega : (2 * 4 + rest.sum) + a = 2 * 4 + (a + rest.sum))) hmul
      rw [cohomologyCast_trans, cohomologyCast_self, map_zero] at hmul'
      convert hmul' using 1

private lemma act_A16_kill_y4 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16) :
    α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4) = 0 := by
  refine Submodule.span_induction
    (p := fun x hx => α.act 16 ⟨x, hx⟩ 8 (cupPowEven CP.y 4) = 0)
    ?_ ?_ ?_ ?_ hc
  · rintro x ⟨I, hI, rfl⟩
    exact act_eq_zero_of_deg_eq hI.symm rfl _ (sqMonomial_mem_degreePiece I) _
      (act_sqMonomial_y4_vanish_le16 hα hCP I (by omega) (by omega) (by omega))
  · exact act_zero_eq_zero hα 16 8 (cupPowEven CP.y 4)
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add 16 ⟨x, hx⟩ ⟨y, hy⟩ 8 (cupPowEven CP.y 4)
    change α.act 16 ⟨x + y, Submodule.add_mem _ hx hy⟩ 8 (cupPowEven CP.y 4) = _ at hadd
    rw [hadd, ihx, ihy, add_zero]
  · intro r x hx ihx
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul]; exact act_zero_eq_zero hα 16 8 (cupPowEven CP.y 4)
    · simp only [one_smul]; exact ihx

/-! ### Main reduction theorem -/

theorem universalCosetStep23 : UniversalCosetStep23 := by
  intro S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP
  obtain ⟨alg⟩ := step23AlgDecomp S α hS hα d₂ d₃
  have hpsi8 : u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3)) = 0 :=
    step23PsiSquareVanish S α σ hS hα hσ ι d₂ u₂ CP hCP
  obtain ⟨c, hc, ψ, hrel⟩ := step23StableRelation S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP alg
  have h2 : d₂.N - 1 = 4 := by rw [d₂.hNk]; simp
  have h3 : d₃.N - 1 = 8 := by rw [d₃.hNk]; simp
  have hterm2 :
      cohomologyCast (by omega : 20 + 4 = 24)
        (α.act 4 ⟨alg.a02', alg.ha02'⟩ 20
          (cohomologyCast (by omega : 2 * 2 ^ 3 + (d₂.N - 1) = 20)
            (u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))) = 0 := by
    rw [hpsi8, map_zero, map_zero, map_zero]
  have hterm3 :
      (∑ j : Fin alg.M,
        cohomologyCast (by have := alg.hN_range j; omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24)
          (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases alg.hN_range j with ⟨⟨k, hk⟩, hge, hle⟩ | hN9
    · have hodd : 8 + (alg.N j - 1) = 2 * (3 + k) + 1 := by omega
      have hψ0 : ψ j = 0 := by
        have hsub : Subsingleton (SingCohomology CP.space (8 + (alg.N j - 1))) := by
          rw [hodd]; exact hCP.odd_subsingleton (3 + k)
        exact Subsingleton.elim _ _
      rw [hψ0, map_zero, map_zero]
    · have hdeg1 : 8 + (alg.N j - 1) = 2 * 8 := by omega
      have hdeg2 : 17 - alg.N j = 8 := by omega
      have hact0 : α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j) = 0 := by
        have hb' : alg.b j ∈ steenrodDegreePiece 8 := hdeg2 ▸ alg.hb j
        refine act_eq_zero_of_deg_eq hdeg2 hdeg1 (alg.hb j) hb' (ψ j) ?_
        rcases cp_even_eq_smul hCP 8 (cohomologyCast hdeg1 (ψ j)) with ⟨r, hr⟩
        rw [← hr, map_smul, act_A8_kill_y8 hα hCP (alg.b j) hb', smul_zero]
      rw [hact0, map_zero]
  have hterm4 :
      cohomologyCast (by omega : 8 + 16 = 24)
        (α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4)) = 0 := by
    rw [act_A16_kill_y4 hα hCP c hc, map_zero]
  rw [hterm2, hterm3, hterm4, add_zero, add_zero, add_zero] at hrel
  set v : SingCohomology CP.space 12 :=
    cohomologyCast (by omega : 2 * 2 ^ 2 + (d₂.N - 1) = 12)
      (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2)))
  have hv_eq : u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2)) =
      cohomologyCast (by omega : 12 = 2 * 2 ^ 2 + (d₂.N - 1)) v := by
    simp only [v, cohomologyCast_trans, cohomologyCast_self]
  rcases cp_even_eq_smul hCP 6 v with ⟨r, hr⟩
  have h3cast : 2 * 2 ^ 3 + (d₃.N - 1) = 24 := by omega
  have hu3 : u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3)) =
      cohomologyCast h3cast.symm
        (cohomologyCast (by omega : 12 + 12 = 24) (α.act 12 ⟨alg.a02, alg.ha02⟩ 12 v)) := by
    have := congrArg (cohomologyCast h3cast.symm) hrel
    rw [cohomologyCast_trans, cohomologyCast_self] at this
    exact this
  rw [hu3, hv_eq]
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · rw [zero_smul] at hr
    rw [← hr, map_zero, map_zero, map_zero, map_zero]
    rw [cupProduct_zero_left, map_zero]
  · rw [one_smul] at hr
    rw [← hr, alg.ha02_cp CP hCP]
    rw [cupProduct_cohomologyCast_left, cupProduct_cohomologyCast_right]
    rw [cupPowEven_add CP.y 6 6]
    rw [cohomologyCast_trans, cohomologyCast_trans, cohomologyCast_trans, cohomologyCast_trans]
    exact cohomologyCast_congr _ _ (cupPowEven CP.y 12)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Basic

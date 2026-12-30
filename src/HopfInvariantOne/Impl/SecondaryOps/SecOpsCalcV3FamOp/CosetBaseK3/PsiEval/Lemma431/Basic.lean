import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_LEMMA431`

Combines the Steenrod algebra decomposition (`Lemma431AlgDecomp`) with the stable secondary
operation relation (`Lemma431StableRelation`) and proves that on every model of `ℂP^∞`:
1. `y ∈ InDomainPsi S 2`,
2. `Sq^4 (Sq^2 y) = y^4`,
3. both `indeterminacy S α d₂.z d₂.N d₂.hN 8` and `indeterminacyPsi S 2` vanish.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : n = n) (x : SingCohomology X n) : cohomologyCast h x = x := rfl

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma act_cast_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {d₁ d₂ n : ℕ} (hd : d₁ = d₂)
    (a₁ : ↥(steenrodDegreePiece d₁)) (a₂ : ↥(steenrodDegreePiece d₂)) (ha : a₁.1 = a₂.1)
    (w : SingCohomology X n) (h0 : α.act d₂ a₂ n w = 0) :
    α.act d₁ a₁ n w = 0 := by
  subst hd
  have heq : a₁ = a₂ := Subtype.ext ha
  rwa [heq]

private lemma cupPowEven_one {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    cupPowEven y 1 = y := by
  change cohomologyCast (by omega : 2 + 2 * 0 = 2 * 1)
    (cupProduct 2 0 y (cohomologyCast (by omega : 0 = 2 * 0) (cohomologyOne X))) = y
  rw [cohomologyCast_self, cohomologyCast_self]
  exact (HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X 2 y).2

private lemma even_eq_smul_cupPowEven {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (w : SingCohomology CP.space (2 * k)) :
    ∃ a : ZMod 2, w = a • cupPowEven CP.y k := by
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * k)) :=
    Module.finite_of_finrank_pos (by rw [hCP.even_finrank k]; norm_num)
  have htop : Submodule.span (ZMod 2) ({cupPowEven CP.y k} : Set _) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (hCP.pow_ne_zero k), hCP.even_finrank k]
  have hw : w ∈ Submodule.span (ZMod 2) ({cupPowEven CP.y k} : Set _) := by
    rw [htop]; trivial
  rcases Submodule.mem_span_singleton.mp hw with ⟨a, ha⟩
  exact ⟨a, ha.symm⟩

private lemma y_inDomainPsi {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    InDomainPsi S 2 CP.y := by
  intro i
  fin_cases i
  · change S.sq 1 2 CP.y = 0
    have h1 : CP.y = cupPowEven CP.y 1 := (cupPowEven_one CP.y).symm
    rw [h1]
    exact hCP.sq_odd 1 0
  · change S.sq 3 2 CP.y = 0
    exact hS.sq_instability 3 CP.y (by omega)
  · change S.sq 4 2 CP.y = 0
    exact hS.sq_instability 4 CP.y (by omega)

private lemma sq4_sq2_y_eq_y4 {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    S.sq 4 4 (S.sq 2 2 CP.y) = cupPowEven CP.y (2 ^ 2) := by
  have hsq2 : S.sq 2 2 CP.y = cupPowEven CP.y 2 := by
    have h1 := hCP.sq_even 1 1
    rw [cupPowEven_one] at h1
    have hch : ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 := by decide
    rw [hch, one_smul, cohomologyCast_self] at h1
    exact h1
  rw [hsq2]
  have h2 := hCP.sq_even 2 2
  have hch : ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 := by decide
  rw [hch, one_smul, cohomologyCast_self] at h2
  exact h2

private lemma indeterminacyPsi_two_eq_bot {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    indeterminacyPsi S 2 = (⊥ : Submodule (ZMod 2) (SingCohomology CP.space (2 + 4))) := by
  rw [eq_bot_iff]
  unfold indeterminacyPsi
  rw [iSup_le_iff]
  intro i
  fin_cases i
  · intro x hx
    rcases hx with ⟨w, rfl⟩
    rw [Submodule.mem_bot]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, psiDeg, psiCoefDeg] at w ⊢
    rw [hS.sq_instability 4 w (by omega)]
    exact (cohomologyCast _).map_zero
  · intro x hx
    rcases hx with ⟨w, rfl⟩
    rw [Submodule.mem_bot]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, psiDeg, psiCoefDeg] at w ⊢
    rcases even_eq_smul_cupPowEven hCP 2 w with ⟨a, rfl⟩
    rw [LinearMap.map_smul]
    have h2 := hCP.sq_even 2 1
    have hch : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, cohomologyCast_self] at h2
    rw [h2, smul_zero]
    exact (cohomologyCast _).map_zero
  · intro x hx
    rcases hx with ⟨w, rfl⟩
    rw [Submodule.mem_bot]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, psiDeg, psiCoefDeg] at w ⊢
    haveI : Subsingleton (SingCohomology CP.space 5) := hCP.odd_subsingleton 2
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, LinearMap.map_zero]
    exact (cohomologyCast _).map_zero

private lemma indeterminacy_d2_eight_eq_bot {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    (d₂ : StdCycle S α 2)
    (c₀ : ZMod 2) (hz0 : d₂.z 0 = Specs.SteenrodAlgebra.sq 4 + c₀ • (Specs.SteenrodAlgebra.sq 3 * Specs.SteenrodAlgebra.sq 1))
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ 2) =
      (⊥ : Submodule (ZMod 2) (SingCohomology CP.space (2 * 2 ^ 2 + (d₂.N - 1)))) := by
  rw [eq_bot_iff]
  unfold indeterminacy
  rw [Submodule.span_le]
  intro y hy
  rcases hy with ⟨r, hr, w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have hr_lt : r < 3 := by
    by_contra hge
    push_neg at hge
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hge
    omega
  interval_cases r
  · unfold coefActLow
    have hdeg : d₂.N - 2 ^ 0 = 4 := by omega
    suffices hact : α.act (d₂.N - 2 ^ 0) ⟨d₂.z 0, (d₂.hN 0).2⟩ (2 * 2 ^ 2 + 2 ^ 0 - 1) w = 0 by
      rw [hact]
      exact (cohomologyCast _).map_zero
    have hmem4 : d₂.z 0 ∈ steenrodDegreePiece 4 := by
      have h := (d₂.hN 0).2
      rwa [hdeg] at h
    have h4zero : α.act 4 ⟨d₂.z 0, hmem4⟩ 8 w = 0 := by
      have hsq4_zero : S.sq 4 8 w = 0 := by
        rcases even_eq_smul_cupPowEven hCP 4 w with ⟨a, rfl⟩
        rw [LinearMap.map_smul]
        have h4 := hCP.sq_even 4 2
        have hch : ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
        rw [hch, zero_smul, cohomologyCast_self] at h4
        rw [h4, smul_zero]
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) c₀ with rfl | rfl
      · have hz0' : (⟨d₂.z 0, hmem4⟩ : ↥(steenrodDegreePiece 4)) =
            ⟨Specs.SteenrodAlgebra.sq 4, sq_mem_degreePiece 4⟩ := by
          ext; simpa using hz0
        rw [hz0', hα.act_sq 4 8 w, hsq4_zero]
      · have h31mem : Specs.SteenrodAlgebra.sq 3 * Specs.SteenrodAlgebra.sq 1 ∈ steenrodDegreePiece 4 := by
          have h := sqMonomial_mem_degreePiece [3, 1]
          simpa [sqMonomial] using h
        have hz0' : (⟨d₂.z 0, hmem4⟩ : ↥(steenrodDegreePiece 4)) =
            ⟨Specs.SteenrodAlgebra.sq 4, sq_mem_degreePiece 4⟩ +
              ⟨Specs.SteenrodAlgebra.sq 3 * Specs.SteenrodAlgebra.sq 1, h31mem⟩ := by
          ext; simpa using hz0
        rw [hz0', hα.act_add, hα.act_sq 4 8 w, hsq4_zero, zero_add]
        have hmul := hα.act_mul 3 1 ⟨Specs.SteenrodAlgebra.sq 3, sq_mem_degreePiece 3⟩
          ⟨Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩ 8 w h31mem
        have hmul' : α.act 4 ⟨Specs.SteenrodAlgebra.sq 3 * Specs.SteenrodAlgebra.sq 1, h31mem⟩ 8 w =
            cohomologyCast (by omega : (8 + 1) + 3 = 8 + (3 + 1))
              (α.act 3 ⟨Specs.SteenrodAlgebra.sq 3, sq_mem_degreePiece 3⟩ (8 + 1)
                (α.act 1 ⟨Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩ 8 w)) := by
          have hsym := congrArg (cohomologyCast (by omega : (8 + 1) + 3 = 8 + (3 + 1))) hmul
          simpa [cohomologyCast_trans', cohomologyCast_self] using hsym
        rw [hmul', hα.act_sq 1 8 w]
        haveI : Subsingleton (SingCohomology CP.space 9) := hCP.odd_subsingleton 4
        rw [Subsingleton.elim (S.sq 1 8 w) 0, LinearMap.map_zero]
        exact (cohomologyCast _).map_zero
    exact act_cast_zero hdeg ⟨d₂.z 0, (d₂.hN 0).2⟩ ⟨d₂.z 0, hmem4⟩ rfl w h4zero
  · unfold coefActLow
    haveI : Subsingleton (SingCohomology CP.space 9) := hCP.odd_subsingleton 4
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, LinearMap.map_zero]
    exact (cohomologyCast _).map_zero
  · unfold coefActLow
    haveI : Subsingleton (SingCohomology CP.space 11) := hCP.odd_subsingleton 5
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, LinearMap.map_zero]
    exact (cohomologyCast _).map_zero

/-- Main reduction theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_LEMMA431`. -/
theorem universalPsiLemma431CP : UniversalPsiLemma431CP := by
  intro S α σ hS hα hσ ι d₂ u₂ ψ CP hCP
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have hJ2 : d₂.J = 2 := d₂.hJk
  have hN_hom : FreeHomogDeg d₂.z 5 := by simpa [hN5] using d₂.hN
  have hcut2 : ∀ r : ℕ, 2 < r → d₂.z r = 0 := by simpa [hJ2] using d₂.hcut
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Alg.Basic.lemma431AlgDecomp
      d₂.z hN_hom hcut2 d₂.hz d₂.hstd with
    ⟨c₀, hz0, b₀, b₁, b₂, hb₀, hb₁, hb₂, hdecomp⟩
  have hrel :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Basic.lemma431StableRelation
      S α σ hS hα hσ ι d₂ u₂ ψ b₀ b₁ b₂ hb₀ hb₁ hb₂ hdecomp
      CP.space hCP.odd_subsingleton CP.y (y_inDomainPsi hS hCP)
  have hind1 : indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ 2) = ⊥ :=
    indeterminacy_d2_eight_eq_bot hα d₂ c₀ hz0 hCP
  have hind2 : indeterminacyPsi S 2 = ⊥ :=
    indeterminacyPsi_two_eq_bot hS hCP
  rw [hind1, hind2, Submodule.map_bot, bot_sup_eq, Submodule.mem_bot, sub_eq_zero] at hrel
  have hsq : S.sq 4 4 (S.sq 2 2 CP.y) = cupPowEven CP.y (2 ^ 2) := sq4_sq2_y_eq_y4 hCP
  simpa [hsq, cohomologyCast_self] using hrel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Basic

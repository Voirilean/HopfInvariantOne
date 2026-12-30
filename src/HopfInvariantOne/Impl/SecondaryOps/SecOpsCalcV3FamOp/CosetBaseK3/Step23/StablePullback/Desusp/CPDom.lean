import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Complex projective space domain and vanishing indeterminacy helpers
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

private lemma two_dvd_choose_two_pow_mul :
    ∀ (k t b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k * t) b
  | 0, _, _, hb0, hblt => by omega
  | k + 1, t, b, hb0, hblt => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (k + 1) * t) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    have hmod : (2 ^ (k + 1) * t) % 2 = 0 := by rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1) * t) / 2 = 2 ^ k * t := by
      rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have ih := two_dvd_choose_two_pow_mul k t (b / 2) (by omega)
        (by rw [Nat.pow_succ] at hblt; omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

private lemma sq_cupPowEven_eq_zero {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t a : ℕ) (ha0 : 0 < a) (halt : a < 2 * 2 ^ k) :
    S.sq a (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    rcases two_dvd_choose_two_pow_mul k t b (by omega) (by omega) with ⟨q, hq⟩
    have hcast : ((Nat.choose (2 ^ k * t) b : ℕ) : ZMod 2) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsq := hCP.sq_even (2 ^ k * t) b
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k * t) b

private lemma act_eq_zero_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (h : α.act d₁ ⟨a, ha₁⟩ n x = 0) :
    α.act d₂ ⟨a, ha₂⟩ n x = 0 := by
  subst hd; exact h

private lemma act_sqMonomial_cupPowEven_eq_zero {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil => intro hpos _; simp at hpos
  | append_singleton L a ih =>
    intro hpos hlt
    have hsum : (L ++ [a]).sum = L.sum + a := by simp
    have hmon : sqMonomial (L ++ [a]) = sqMonomial L * Specs.SteenrodAlgebra.sq a := by
      simp [sqMonomial]
    by_cases ha : a = 0
    · subst ha
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have h1 := act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L)
        (hsum0 ▸ sqMonomial_mem_degreePiece L) _ _ (ih (by omega) (by omega))
      simpa [hmon0] using h1
    · have hmul := hα.act_mul L.sum a
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
        (by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [a]))
      rw [hα.act_sq a, sq_cupPowEven_eq_zero hCP k t a (by omega) (by omega), map_zero] at hmul
      have hzero : α.act (L.sum + a)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq a,
            by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [a])⟩
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      simpa [hmon] using act_eq_zero_of_eq hsum.symm
        (sqMonomial L * Specs.SteenrodAlgebra.sq a) _ _ _ _ hzero

lemma cp_inDomain_and_indet_bot {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (d : StdCycle S α k) (t : ℕ) :
    InDomain S d.J (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) ∧
    indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * (2 ^ k * t)) = ⊥ := by
  constructor
  · intro r hr
    rw [d.hJk] at hr
    have hle : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hr
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    exact sq_cupPowEven_eq_zero hCP k t (2 ^ r) (Nat.two_pow_pos r) (by omega)
  · rw [indeterminacy, Submodule.span_eq_bot]
    rintro y ⟨r, hr, w, rfl⟩
    unfold coefActLow
    suffices hzero :
        α.act (d.N - 2 ^ r) ⟨d.z r, (d.hN r).2⟩ (2 * (2 ^ k * t) + 2 ^ r - 1) w = 0 by
      rw [hzero, map_zero]
    by_cases hr0 : r = 0
    · subst hr0
      have hdeg_m : 2 * (2 ^ k * t) + 2 ^ 0 - 1 = 2 * (2 ^ k * t) := by omega
      have hdeg_N : d.N - 2 ^ 0 = 2 ^ k := by rw [d.hNk]; simp
      have hact0 : ∀ {n : ℕ} (hn : n = 2 * (2 ^ k * t)) (u : SingCohomology CP.space n)
          (dN : ℕ) (hdN : dN = 2 ^ k) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece dN),
          α.act dN ⟨a, ha⟩ n u = 0 := by
        intro n hn u dN hdN a ha
        subst hn; subst hdN
        obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y (2 ^ k * t))
          (hCP.pow_ne_zero _)).mp (hCP.even_finrank _) u
        rw [map_smul]
        suffices h0 : α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 by
          rw [h0, smul_zero]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro x ⟨I, hIsum, rfl⟩
          have hpos : 0 < I.sum := by rw [hIsum]; exact Nat.two_pow_pos k
          have hlt : I.sum < 2 * 2 ^ k := by rw [hIsum]; have := Nat.two_pow_pos k; omega
          exact act_eq_zero_of_eq hIsum (sqMonomial I) (sqMonomial_mem_degreePiece I) _ _ _
            (act_sqMonomial_cupPowEven_eq_zero hα hCP k t I hpos hlt)
        · exact act_zero_elem hα (2 ^ k) _ _
        · intro x y hx hy ihx ihy
          simpa [ihx, ihy] using hα.act_add (2 ^ k) ⟨x, hx⟩ ⟨y, hy⟩
            (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
        · intro c₀ x hx ihx
          fin_cases c₀
          · change α.act (2 ^ k) ⟨(0 : ZMod 2) • x, _⟩ _ _ = 0
            simpa using act_zero_elem hα (2 ^ k) (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
          · change α.act (2 ^ k) ⟨(1 : ZMod 2) • x, _⟩ _ _ = 0
            simpa using ihx
      exact hact0 hdeg_m w (d.N - 2 ^ 0) hdeg_N (d.z 0) (d.hN 0).2
    · have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
      have hodd : 2 * (2 ^ k * t) + 2 ^ r - 1 = 2 * (2 ^ k * t + 2 ^ (r - 1) - 1) + 1 := by omega
      have hsub : Subsingleton (SingCohomology CP.space (2 * (2 ^ k * t) + 2 ^ r - 1)) := by
        rw [hodd]; exact hCP.odd_subsingleton _
      rw [Subsingleton.elim w 0, map_zero]

lemma sq8_y4 {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    S.sq 8 8 (cupPowEven CP.y 4) = cupPowEven CP.y 8 := by
  have h := hCP.sq_even 4 4
  rw [Nat.choose_self, Nat.cast_one, one_smul] at h
  exact h

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

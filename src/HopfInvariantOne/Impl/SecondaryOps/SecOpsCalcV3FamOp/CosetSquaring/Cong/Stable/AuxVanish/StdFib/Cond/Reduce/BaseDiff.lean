import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Base-difference vanishing on `ℂP^∞` for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`

For `k ≥ 3`, any degree `1 ≤ d ≤ 2^{k+2} - 1` with `d ≠ 2^{k+1}`, and any class
`D ∈ H^{3·2^{k+1} + d}(E''; ℤ₂)` vanishing on the fiber `F''`, proves `g^* D = 0` on
`|Sing(Σ^{2^{k+2}} ℂP^∞)|` using:
1. stable-range Serre exactness (`ker(incl^*) ⊆ im((p'')^*)`);
2. `AuxStableEMSpan` (`H^{3·2^{k+1} + d}(K(ℤ₂, 3·2^{k+1}); ℤ₂) = A_d · ι_{3·2^{k+1}}`);
3. `pullback_act_term` together with `A_d · y^{2^k} = 0` on `ℂP^∞` for `1 ≤ d < 2^{k+2}`,
   `d ≠ 2^{k+1}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.BaseDiff

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback

noncomputable section

private lemma two_dvd_choose_two_pow_mul :
    ∀ (k t b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k * t) b
  | 0, _, _, hb0, hblt => by omega
  | k + 1, t, b, hb0, hblt => by
    have hL :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 2 ^ (k + 1) * t) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    have hmod : (2 ^ (k + 1) * t) % 2 = 0 := by
      rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1) * t) / 2 = 2 ^ k * t := by
      rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have hbdiv0 : 0 < b / 2 := by omega
      have hbdivlt : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hblt; omega
      have ih := two_dvd_choose_two_pow_mul k t (b / 2) hbdiv0 hbdivlt
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

private lemma sq_cupPowEven_two_pow_eq_zero
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k b : ℕ) (hb0 : 0 < b) (hblt : b < 2 * 2 ^ k) :
    S.sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
    have hdvd : 2 ∣ Nat.choose (2 ^ k) q := by
      simpa using two_dvd_choose_two_pow_mul k 1 q (by omega) (by omega)
    rcases hdvd with ⟨r, hr⟩
    have hcast : ((Nat.choose (2 ^ k) q : ℕ) : ZMod 2) = 0 := by
      rw [hr, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsq := hCP.sq_even (2 ^ k) q
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k) q

private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  simp only [add_zero] at h
  exact add_left_eq_self.mp h.symm

private lemma act_eq_zero_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (h : α.act d₁ ⟨a, ha₁⟩ n x = 0) :
    α.act d₂ ⟨a, ha₂⟩ n x = 0 := by
  subst hd; exact h

private lemma act_cast_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (x : SingCohomology X n₁)
    (hx : α.act d a n₁ x = 0) :
    α.act d a n₂ (cohomologyCast hn x) = 0 := by
  subst hn; exact hx

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma sq_two_pow_succ_eq_cast
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) :
    S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      cohomologyCast (by rw [Nat.pow_succ]; ring : 2 * 2 ^ (k + 1) = 2 * 2 ^ k + 2 ^ (k + 1))
        (cupPowEven CP.y (2 ^ (k + 1))) := by
  have hsq : S.sq (2 * 2 ^ k) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      cohomologyCast (by omega : 2 * (2 ^ k + 2 ^ k) = 2 * 2 ^ k + 2 * 2 ^ k)
        (cupPowEven CP.y (2 ^ k + 2 ^ k)) := by
    have h := hCP.sq_even (2 ^ k) (2 ^ k)
    rw [Nat.choose_self, Nat.cast_one, one_smul] at h
    exact h
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hadd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hgen : ∀ (d : ℕ) (hd : d = 2 * 2 ^ k) (h1 : 2 * 2 ^ (k + 1) = 2 * 2 ^ k + d),
      S.sq d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        cohomologyCast h1 (cupPowEven CP.y (2 ^ (k + 1))) := by
    intro d hd h1
    subst hd
    rw [hsq]
    revert h1
    rw [← hadd]
    intro _; rfl
  exact hgen (2 ^ (k + 1)) hpow _

private lemma act_sqMonomial_lt_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil => intro hpos _; simp at hpos
  | append_singleton L b ih =>
    intro hpos hlt
    have hsum : (L ++ [b]).sum = L.sum + b := by simp
    have hmon : sqMonomial (L ++ [b]) = sqMonomial L * Specs.SteenrodAlgebra.sq b := by
      simp [sqMonomial]
    by_cases hb : b = 0
    · subst hb
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have h1 := act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L)
        (hsum0 ▸ sqMonomial_mem_degreePiece L) _ _ (ih (by omega) (by omega))
      simpa [hmon0] using h1
    · have hmul := hα.act_mul L.sum b
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
        (by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [b]))
      rw [hα.act_sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)),
        sq_cupPowEven_two_pow_eq_zero hCP k b (Nat.pos_of_ne_zero hb) (by omega), map_zero] at hmul
      have hzero : α.act (L.sum + b)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' : α.act (L ++ [b]).sum
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum.symm (sqMonomial L * Specs.SteenrodAlgebra.sq b) _ _ _ _ hzero
      simpa [hmon] using hzero'

private lemma act_sqMonomial_ne_two_pow_succ_eq_zero
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 ^ (k + 2) → I.sum ≠ 2 ^ (k + 1) →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil => intro hpos _ _; simp at hpos
  | append_singleton L b ih =>
    intro hpos hlt hne
    have hsum' : (L ++ [b]).sum = L.sum + b := by simp
    have hmon : sqMonomial (L ++ [b]) = sqMonomial L * Specs.SteenrodAlgebra.sq b := by
      simp [sqMonomial]
    by_cases hb0 : b = 0
    · subst hb0
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have h1 := act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L)
        (hsum0 ▸ sqMonomial_mem_degreePiece L) _ _ (ih (by omega) (by omega) (by omega))
      simpa [hmon0] using h1
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      have hmul := hα.act_mul L.sum b
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
        (by rw [← hmon, ← hsum']; exact sqMonomial_mem_degreePiece (L ++ [b]))
      rw [hα.act_sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))] at hmul
      have hstep : α.act L.sum ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
          (2 * 2 ^ k + b) (S.sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) = 0 := by
        rcases lt_trichotomy b (2 ^ (k + 1)) with hblt | hbeq | hbgt
        · have hblt' : b < 2 * 2 ^ k := by rw [Nat.pow_succ] at hblt; omega
          rw [sq_cupPowEven_two_pow_eq_zero hCP k b hb_pos hblt', map_zero]
        · subst hbeq
          have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
          have hLpos : 0 < L.sum := by omega
          have hLlt : L.sum < 2 * 2 ^ (k + 1) := by omega
          have hvan := act_sqMonomial_lt_eq_zero hα hCP (k + 1) L hLpos hLlt
          rw [sq_two_pow_succ_eq_cast hCP k]
          exact act_cast_eq_zero L.sum ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩ _ _ hvan
        · have hgt' : 2 * 2 ^ k < b := by rw [Nat.pow_succ] at hbgt; omega
          rw [hS.sq_instability b (cupPowEven CP.y (2 ^ k)) hgt', map_zero]
      rw [hstep] at hmul
      have hzero : α.act (L.sum + b)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon, ← hsum']; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' : α.act (L ++ [b]).sum
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum'.symm (sqMonomial L * Specs.SteenrodAlgebra.sq b) _ _ _ _ hzero
      simpa [hmon] using hzero'

lemma act_degreePiece_cp_eq_zero
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k d : ℕ) (hd_lo : 1 ≤ d) (hd_hi : d < 2 ^ (k + 2)) (hd_ne : d ≠ 2 ^ (k + 1))
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d) :
    α.act d ⟨a, ha⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, hIsum, rfl⟩
    exact act_eq_zero_of_eq hIsum (sqMonomial I) (sqMonomial_mem_degreePiece I) _ _ _
      (act_sqMonomial_ne_two_pow_succ_eq_zero hS hα hCP k I
        (by omega) (by omega) (by omega))
  · exact act_zero_elem hα d _ _
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add d ⟨x, hx⟩ ⟨y, hy⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    simpa [ihx, ihy] using hadd
  · intro r x hx ihx
    fin_cases r
    · change α.act d ⟨(0 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using act_zero_elem hα d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    · change α.act d ⟨(1 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using ihx

private lemma serre_ker_range
    {S : SteenrodSquareOperations} {ι : EMFundClasses}
    {k : ℕ} (hk : 3 ≤ k)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (d : ℕ) (hd_lo : 1 ≤ d) (hd_hi : d ≤ 2 ^ (k + 2) - 1)
    (D : SingCohomology
      (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
      (3 * 2 ^ (k + 1) + d))
    (hD : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (3 * 2 ^ (k + 1) + d) D = 0) :
    ∃ b : SingCohomology (emSpace (3 * 2 ^ (k + 1))) (3 * 2 ^ (k + 1) + d),
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + d) b = D := by
  let m := 3 * 2 ^ (k + 1)
  let q := m + d
  let f := k''.kMap
  let x₀ := emBasepoint m
  let b₀ := f x₀
  let E := HomotopyFiber f b₀
  let p := homotopyFiberProj f b₀
  let F : Set E := p ⁻¹' {x₀}
  have hpow : 16 ≤ 2 ^ (k + 1) := by
    calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m (by omega)
  have hK : IsNConnected (m - 1) (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) := by
    refine isNConnected_pi (fun j => ?_)
    have hpos : 1 ≤ degC0'' k j := degC0''_pos k j
    exact isNConnected_mono (by omega : m - 1 ≤ (m + degC0'' k j) - 1)
      (isNConnected_emSpace (m + degC0'' k j) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg f e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl f x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hD_F : cohomologyMap (subtypeIncl F) q D = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hD, map_zero]
  have hD_mem : D ∈ LinearMap.range (relToAbsMap E F q) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F q,
      LinearMap.mem_ker]
    exact hD_F
  obtain ⟨u, hu⟩ := hD_mem
  have hq_succ : (q - 1) + 1 = q := by dsimp only [q, m]; omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q) := by
    rw [← hq_succ]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) (by dsimp only [m]; omega) hB hK f x₀
      (r := q - 1) (by dsimp only [m, q]; omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} q v, ?_⟩
  have hnat : ∀ (t : ℕ) (w : RelSingCohomology (emSpace m) {x₀} t),
      cohomologyMap p t (relToAbsMap (emSpace m) {x₀} t w) =
      relToAbsMap E F t (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) t w) := by
    intro t w
    cases t with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  symm
  rw [hnat q v, hv, hu]

lemma base_diff_pullback_eq_zero
    (hEMSpan : AuxStableEMSpan)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
      HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))))
    (hg : cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))) =
      cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
        (cohomologyCast
          (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
            2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
          (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
            (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))))
    (d : ℕ) (hd_lo : 1 ≤ d) (hd_hi : d ≤ 2 ^ (k + 2) - 1) (hd_ne : d ≠ 2 ^ (k + 1))
    (D : SingCohomology
      (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
      (3 * 2 ^ (k + 1) + d))
    (hD : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (3 * 2 ^ (k + 1) + d) D = 0) :
    cohomologyMap g (3 * 2 ^ (k + 1) + d) D = 0 := by
  obtain ⟨b, hb⟩ := serre_ker_range hk k'' d hd_lo hd_hi D hD
  obtain ⟨a, ha, rfl⟩ := hEMSpan S α σ hS hα hσ ι k hk d hd_lo hd_hi b
  rw [← hb, ← LinearMap.comp_apply, ← cohomologyMap_comp, ← hα.act_natural]
  have hact_zero : α.act d ⟨a, ha⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
    act_degreePiece_cp_eq_zero hS hα hCP k d hd_lo
      (by have := Nat.two_pow_pos (k + 2); omega) hd_ne a ha
  have hpb := pullback_act_term (X := CP.space) (s := 2 ^ (k + 2)) (d := d)
    (n₁ := 3 * 2 ^ (k + 1)) (n₂ := 3 * 2 ^ (k + 1) + d)
    (m₁ := 2 * 2 ^ k) (m₂ := 2 * 2 ^ k + d)
    hα hσ.props (by have := Nat.two_pow_pos k; omega) (by have := Nat.two_pow_pos k; omega)
    (by rw [Nat.pow_succ, Nat.pow_succ]; ring) rfl
    (by rw [Nat.pow_succ, Nat.pow_succ]; ring) rfl
    ⟨a, ha⟩ (cupPowEven CP.y (2 ^ k))
    (cohomologyMap ((homotopyFiberProj k''.kMap _).comp g) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))
    hg
  rw [hact_zero, map_zero, map_zero, map_zero, map_zero] at hpb
  simpa [cohomologyCast] using hpb

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.BaseDiff

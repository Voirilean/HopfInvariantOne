import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4_BASE_DIM`

Reduces `EMSpaceDeg4BaseDimBound` (`dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`) to the Cartan–Serre
simplicial cohomology dimension bound for `emSimpSet 4` in degree `8`
(`M10M_EMDEG4_BASE_DIM_CARTAN_SPEC`, which specializes
`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN`) together with:
1. the completed simplicial-to-singular comparison isomorphism `geomRealCohomIso`, and
2. the elementary combinatorial classification showing that `CartanMonomial 4 8` consists
   of exactly two monomials (`g_4^2` and `g_8`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split

private lemma cartanGenCount_4_0 : cartanGenCount 4 0 = 0 := by decide
private lemma cartanGenCount_4_1 : cartanGenCount 4 1 = 0 := by decide
private lemma cartanGenCount_4_2 : cartanGenCount 4 2 = 0 := by decide
private lemma cartanGenCount_4_3 : cartanGenCount 4 3 = 0 := by decide
private lemma cartanGenCount_4_4 : cartanGenCount 4 4 = 1 := by decide
private lemma cartanGenCount_4_8 : cartanGenCount 4 8 = 1 := by decide

private def gen4 : Σ d : ℕ, Fin (cartanGenCount 4 d) :=
  ⟨4, ⟨0, by decide⟩⟩

private def gen8 : Σ d : ℕ, Fin (cartanGenCount 4 d) :=
  ⟨8, ⟨0, by decide⟩⟩

private noncomputable def mon4sq : CartanMonomial 4 8 :=
  ⟨Finsupp.single gen4 2, by
    rw [Finsupp.sum_single_index (Nat.zero_mul gen4.1)]
    rfl⟩

private noncomputable def mon8 : CartanMonomial 4 8 :=
  ⟨Finsupp.single gen8 1, by
    rw [Finsupp.sum_single_index (Nat.zero_mul gen8.1)]
    rfl⟩

private lemma gen_deg_ge_four (x : Σ d : ℕ, Fin (cartanGenCount 4 d)) : 4 ≤ x.1 := by
  rcases x with ⟨d, ⟨i, hi⟩⟩
  match d with
  | 0 => rw [cartanGenCount_4_0] at hi; exact absurd hi (Nat.not_lt_zero _)
  | 1 => rw [cartanGenCount_4_1] at hi; exact absurd hi (Nat.not_lt_zero _)
  | 2 => rw [cartanGenCount_4_2] at hi; exact absurd hi (Nat.not_lt_zero _)
  | 3 => rw [cartanGenCount_4_3] at hi; exact absurd hi (Nat.not_lt_zero _)
  | _ + 4 => dsimp; omega

private lemma eq_gen4 {x : Σ d : ℕ, Fin (cartanGenCount 4 d)} (hd : x.1 = 4) : x = gen4 := by
  rcases x with ⟨d, ⟨i, hi⟩⟩
  dsimp at hd
  subst hd
  have hi0 : i = 0 := by
    rw [cartanGenCount_4_4] at hi
    omega
  subst hi0
  rfl

private lemma eq_gen8 {x : Σ d : ℕ, Fin (cartanGenCount 4 d)} (hd : x.1 = 8) : x = gen8 := by
  rcases x with ⟨d, ⟨i, hi⟩⟩
  dsimp at hd
  subst hd
  have hi0 : i = 0 := by
    rw [cartanGenCount_4_8] at hi
    omega
  subst hi0
  rfl

private lemma cartanMonomial_4_8_cases (m : CartanMonomial 4 8) : m = mon4sq ∨ m = mon8 := by
  have hsum : ∑ x ∈ m.1.support, m.1 x * x.1 = 8 := m.2
  have hne : m.1.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    omega
  rcases hne with ⟨x, hx⟩
  have huniq : ∀ y ∈ m.1.support, y = x := by
    intro y hy
    by_contra hyx
    have hy_erase : y ∈ m.1.support.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hsplit : m.1 x * x.1 + ∑ z ∈ m.1.support.erase x, m.1 z * z.1 = 8 := by
      rw [Finset.add_sum_erase m.1.support (fun z => m.1 z * z.1) hx]
      exact hsum
    have hy_le : m.1 y * y.1 ≤ ∑ z ∈ m.1.support.erase x, m.1 z * z.1 :=
      Finset.single_le_sum (f := fun z => m.1 z * z.1) (fun _ _ => Nat.zero_le _) hy_erase
    have hmx : 1 ≤ m.1 x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hmy : 1 ≤ m.1 y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
    have hdx : 4 ≤ x.1 := gen_deg_ge_four x
    have hdy : 4 ≤ y.1 := gen_deg_ge_four y
    have hpx : 4 ≤ m.1 x * x.1 := by
      calc 4 = 1 * 4 := by norm_num
        _ ≤ m.1 x * x.1 := Nat.mul_le_mul hmx hdx
    have hpy : 4 ≤ m.1 y * y.1 := by
      calc 4 = 1 * 4 := by norm_num
        _ ≤ m.1 y * y.1 := Nat.mul_le_mul hmy hdy
    have hpx_eq : m.1 x * x.1 = 4 := by omega
    have hpy_eq : m.1 y * y.1 = 4 := by omega
    have hdx_eq : x.1 = 4 := by
      have : x.1 ≤ m.1 x * x.1 := Nat.le_mul_of_pos_left x.1 hmx
      omega
    have hdy_eq : y.1 = 4 := by
      have : y.1 ≤ m.1 y * y.1 := Nat.le_mul_of_pos_left y.1 hmy
      omega
    exact hyx ((eq_gen4 hdy_eq).trans (eq_gen4 hdx_eq).symm)
  have hm_single : m.1 = Finsupp.single x (m.1 x) := by
    ext y
    by_cases hy : y = x
    · subst hy; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hy)]
      by_contra hne0
      exact hy (huniq y (Finsupp.mem_support_iff.mpr hne0))
  have hmul : m.1 x * x.1 = 8 := by
    have h2 := m.2
    rw [hm_single, Finsupp.sum_single_index (Nat.zero_mul x.1)] at h2
    exact h2
  have hdx : 4 ≤ x.1 := gen_deg_ge_four x
  match hc : m.1 x with
  | 0 =>
    rw [hc] at hmul; omega
  | 1 =>
    rw [hc, one_mul] at hmul
    have hx8 : x = gen8 := eq_gen8 hmul
    right
    apply Subtype.ext
    rw [hm_single, hc, hx8]
    rfl
  | 2 =>
    rw [hc] at hmul
    have hx4 : x = gen4 := eq_gen4 (by omega)
    left
    apply Subtype.ext
    rw [hm_single, hc, hx4]
    rfl
  | k + 3 =>
    rw [hc] at hmul
    have hge : 12 ≤ (k + 3) * x.1 := by
      calc 12 = 3 * 4 := by norm_num
        _ ≤ (k + 3) * x.1 := Nat.mul_le_mul (by omega) hdx
    rw [hmul] at hge
    omega

private noncomputable def evalTwo : (CartanMonomial 4 8 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun φ i := if i = 0 then φ mon4sq else φ mon8
  map_add' _ _ := by ext i; dsimp; split_ifs <;> rfl
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> rfl

private lemma evalTwo_injective : Function.Injective evalTwo := by
  intro φ ψ h
  have h0 : φ mon4sq = ψ mon4sq := by
    have := congr_fun h 0
    simpa [evalTwo] using this
  have h1 : φ mon8 = ψ mon8 := by
    have := congr_fun h 1
    simpa [evalTwo] using this
  funext m
  rcases cartanMonomial_4_8_cases m with rfl | rfl
  · exact h0
  · exact h1

/-- Serre (1953) base-degree bound `dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`. -/
theorem emSpaceDeg4BaseDimBound : EMSpaceDeg4BaseDimBound := by
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic.emSimpCartanDimBound4_8 with ⟨f, hf⟩
  refine ⟨(evalTwo.comp f).comp (geomRealUnitCohom (emSimpSet 4) 8), ?_⟩
  exact evalTwo_injective.comp (hf.comp
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso (emSimpSet 4) 8).1)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic

import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit

/-!
# Split Contracts for `M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL`

Defines the explicit pointed simplicial Bockstein map
`emBocksteinSimp23 : SimpMap (emSimpSet 2) (emSimpSet 3)` and decomposes
`PsiLoopE2PrimeSimpModel` into two flat, mutually independent `PROOF` obligations:
1. `PsiLoopE2PrimeHofibComp` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_HOFIB`):
   compares `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` with the homotopy fiber sequence of
   `geomRealMap emBocksteinSimp23`.
2. `EMPathPullbackHofibComp` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_SIMPPB`):
   compares the homotopy fiber sequence of `geomRealMap φ` with the geometric realization
   `|emSimpSet 2| → |emPathPullbackSimp φ| → |emSimpSet 2|` for any pointed simplicial map
   `φ : SimpMap (emSimpSet 2) (emSimpSet 3)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit

/-! ## Section 1: Explicit Simplicial Bockstein Map `emSimpSet 2 → emSimpSet 3` -/

/-- Canonical lift `ℤ₂ → ℤ` sending `0 ↦ 0` and `1 ↦ 1`. -/
def z2ToInt (x : ZMod 2) : ℤ := if x = 0 then 0 else 1

private lemma z2ToInt_cast (x : ZMod 2) : ((z2ToInt x : ℤ) : ZMod 2) = x := by
  fin_cases x <;> decide

/-- Integer alternating coboundary numerator `∑_{i=0}^3 (-1)^i z2ToInt (c (δ_i ≫ α))`. -/
def bockIntNum {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m) : ℤ :=
  ∑ i : Fin 4, (-1 : ℤ) ^ (i.1 : ℕ) * z2ToInt (c.1 (SimplexCategory.δ i ≫ α))

/-- Integer Bockstein value `bockIntNum c α / 2`. -/
def bockInt {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m) : ℤ :=
  bockIntNum c α / 2

private lemma bockIntNum_even {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m) :
    2 ∣ bockIntNum c α := by
  change ((2 : ℕ) : ℤ) ∣ bockIntNum c α
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold bockIntNum
  push_cast
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have hsum : (∑ i : Fin 4, ((-1 : ZMod 2) ^ (i.1 : ℕ) * ((z2ToInt (c.1 (SimplexCategory.δ i ≫ α)) : ℤ) : ZMod 2))) =
      ∑ i : Fin 4, c.1 (SimplexCategory.δ i ≫ α) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hneg, one_pow, one_mul, z2ToInt_cast]
  simpa [hsum] using c.2.2 α

private lemma two_mul_bockInt {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m) :
    2 * bockInt c α = bockIntNum c α := by
  unfold bockInt
  exact Int.mul_ediv_cancel' (bockIntNum_even c α)

private lemma strictMono_of_step_lt {m : ℕ}
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m)
    (h01 : α.toOrderHom 0 < α.toOrderHom 1)
    (h12 : α.toOrderHom 1 < α.toOrderHom 2)
    (h23 : α.toOrderHom 2 < α.toOrderHom 3) :
    StrictMono α.toOrderHom := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a < 4 at ha
  change b < 4 at hb
  have hlt : a < b := hij
  interval_cases a <;> interval_cases b
  all_goals first
    | omega
    | exact h01
    | exact lt_trans h01 h12
    | exact lt_trans (lt_trans h01 h12) h23
    | exact h12
    | exact lt_trans h12 h23
    | exact h23

private lemma bockIntNum_eq_zero_of_not_injective {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m)
    (hα : ¬ Function.Injective α.toOrderHom) :
    bockIntNum c α = 0 := by
  have hcases : α.toOrderHom 0 = α.toOrderHom 1 ∨
      α.toOrderHom 1 = α.toOrderHom 2 ∨
      α.toOrderHom 2 = α.toOrderHom 3 := by
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨h01, h12, h23⟩
    have hlt01 : α.toOrderHom 0 < α.toOrderHom 1 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (0 : Fin 4) ≤ 1)) h01
    have hlt12 : α.toOrderHom 1 < α.toOrderHom 2 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (1 : Fin 4) ≤ 2)) h12
    have hlt23 : α.toOrderHom 2 < α.toOrderHom 3 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (2 : Fin 4) ≤ 3)) h23
    exact hα (strictMono_of_step_lt α hlt01 hlt12 hlt23).injective
  unfold bockIntNum
  rw [Fin.sum_univ_four]
  rcases hcases with h01 | h12 | h23
  · have h01' : SimplexCategory.δ (0 : Fin 4) ≫ α = SimplexCategory.δ (1 : Fin 4) ≫ α := by
      apply SimplexCategory.Hom.ext; ext j
      fin_cases j
      · exact congrArg Fin.val h01.symm
      · rfl
      · rfl
    have h2 : c.1 (SimplexCategory.δ (2 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (0 : Fin 3) = 1 := hinj (by exact h01)
      exact absurd hEq (by decide)
    have h3 : c.1 (SimplexCategory.δ (3 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (0 : Fin 3) = 1 := hinj (by exact h01)
      exact absurd hEq (by decide)
    rw [h01', h2, h3]
    simp [z2ToInt]
    split_ifs <;> decide
  · have h12' : SimplexCategory.δ (1 : Fin 4) ≫ α = SimplexCategory.δ (2 : Fin 4) ≫ α := by
      apply SimplexCategory.Hom.ext; ext j
      fin_cases j
      · rfl
      · exact congrArg Fin.val h12.symm
      · rfl
    have h0 : c.1 (SimplexCategory.δ (0 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (0 : Fin 3) = 1 := hinj (by exact h12)
      exact absurd hEq (by decide)
    have h3 : c.1 (SimplexCategory.δ (3 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (1 : Fin 3) = 2 := hinj (by exact h12)
      exact absurd hEq (by decide)
    rw [h12', h0, h3]
    simp [z2ToInt]
    split_ifs <;> decide
  · have h23' : SimplexCategory.δ (2 : Fin 4) ≫ α = SimplexCategory.δ (3 : Fin 4) ≫ α := by
      apply SimplexCategory.Hom.ext; ext j
      fin_cases j
      · rfl
      · rfl
      · exact congrArg Fin.val h23.symm
    have h0 : c.1 (SimplexCategory.δ (0 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (1 : Fin 3) = 2 := hinj (by exact h23)
      exact absurd hEq (by decide)
    have h1 : c.1 (SimplexCategory.δ (1 : Fin 4) ≫ α) = 0 := by
      apply c.2.1
      intro hinj
      have hEq : (1 : Fin 3) = 2 := hinj (by exact h23)
      exact absurd hEq (by decide)
    rw [h23', h0, h1]
    simp [z2ToInt]
    split_ifs <;> decide

private lemma bockInt_eq_zero_of_not_injective {m : ℕ} (c : EMCocycle 2 m)
    (α : SimplexCategory.mk 3 ⟶ SimplexCategory.mk m)
    (hα : ¬ Function.Injective α.toOrderHom) :
    bockInt c α = 0 := by
  unfold bockInt
  rw [bockIntNum_eq_zero_of_not_injective c α hα]
  rfl

private lemma delta_delta_eq {i : Fin 4} {j : Fin 5} (hij : i.1 < j.1)
    {j' : Fin 4} (hj' : j'.1 = j.1 - 1) {i' : Fin 5} (hi' : i'.1 = i.1) :
    SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ j' ≫ SimplexCategory.δ i' := by
  have hle : i ≤ j' := by show i.1 ≤ j'.1; omega
  have hsucc : j'.succ = j := Fin.ext (by simp [hj']; omega)
  have hcast : i.castSucc = i' := Fin.ext (by simp [hi'])
  have h := SimplexCategory.δ_comp_δ hle
  rw [hsucc, hcast] at h
  exact h

private lemma bockInt_cocycle {m : ℕ} (c : EMCocycle 2 m)
    (γ : SimplexCategory.mk 4 ⟶ SimplexCategory.mk m) :
    ∑ j : Fin 5, ((bockInt c (SimplexCategory.δ j ≫ γ) : ℤ) : ZMod 2) = 0 := by
  have halt : ∑ j : Fin 5, (-1 : ℤ) ^ (j.1 : ℕ) * bockIntNum c (SimplexCategory.δ j ≫ γ) = 0 := by
    unfold bockIntNum
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, ← Category.assoc]
    have h01 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) =
        SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h02 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) =
        SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h03 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) =
        SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h04 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) =
        SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h12 : SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) =
        SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h13 : SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) =
        SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h14 : SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) =
        SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h23 : SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) =
        SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h24 : SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) =
        SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    have h34 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) =
        SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) :=
      delta_delta_eq (by decide) rfl rfl
    rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    have hv34 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hv35 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hv45 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv34, hv35, hv45]
    ring
  have h2sum : 2 * ∑ j : Fin 5, (-1 : ℤ) ^ (j.1 : ℕ) * bockInt c (SimplexCategory.δ j ≫ γ) = 0 := by
    rw [Finset.mul_sum]
    have hrew : (∑ j : Fin 5, 2 * ((-1 : ℤ) ^ (j.1 : ℕ) * bockInt c (SimplexCategory.δ j ≫ γ))) =
        ∑ j : Fin 5, (-1 : ℤ) ^ (j.1 : ℕ) * bockIntNum c (SimplexCategory.δ j ≫ γ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_left_comm, two_mul_bockInt]
    rw [hrew, halt]
  have hsumZ : ∑ j : Fin 5, (-1 : ℤ) ^ (j.1 : ℕ) * bockInt c (SimplexCategory.δ j ≫ γ) = 0 := by
    omega
  have hcast := congrArg (Int.cast (R := ZMod 2)) hsumZ
  push_cast at hcast
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simpa [hneg] using hcast

/-- Explicit simplicial Bockstein map `φ : emSimpSet 2 → emSimpSet 3`. -/
def emBocksteinSimp23 : SimpMap (emSimpSet 2) (emSimpSet 3) where
  toFun m c :=
    ⟨fun α => (bockInt c α : ZMod 2),
     fun α hα => by
       dsimp only
       rw [bockInt_eq_zero_of_not_injective c α hα]
       rfl,
     fun γ => bockInt_cocycle c γ⟩
  naturality f c := by
    apply Subtype.ext; funext α
    change (bockInt ((emSimpSet 2).map f c) α : ZMod 2) = (bockInt c (α ≫ f) : ZMod 2)
    rfl

lemma emBocksteinSimp23_zero (m : ℕ) :
    emBocksteinSimp23.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m := by
  apply Subtype.ext; funext α
  change (bockInt (zeroEMSimplex 2 m) α : ZMod 2) = 0
  unfold bockInt bockIntNum zeroEMSimplex
  simp [z2ToInt]

/-! ## Section 2: Two Flat Sub-Card Obligations -/

/-- Child 1 (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_HOFIB`):
Homotopy-fiber comparison for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` along
`geomRealMap emBocksteinSimp23`. -/
def PsiLoopE2PrimeHofibComp : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      let k := geomRealMap emBocksteinSimp23
      let x₀ := emBasepoint 2
      ∃ (eB : ∀ m, SingCohomology psiLoopEM3 m ≃ₗ[ZMod 2] SingCohomology (emSpace 2) m)
        (eF₁ : ∀ n, SingCohomology (psiLoopF2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
          SingCohomology (LoopSpace (emSpace 3) (k x₀)) n)
        (eE₁ : ∀ n, SingCohomology (psiLoopE2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
          SingCohomology (HomotopyFiber k (k x₀)) n),
        (∀ m₁ m₂ b₁ b₂,
          eB (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) = cupProduct m₁ m₂ (eB m₁ b₁) (eB m₂ b₂)) ∧
        (∀ n₁ n₂ f₁ f₂,
          eF₁ (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = cupProduct n₁ n₂ (eF₁ n₁ f₁) (eF₁ n₂ f₂)) ∧
        (∀ n b,
          eE₁ n (cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) n b) =
            cohomologyMap (homotopyFiberProj k (k x₀)) n (eB n b)) ∧
        (∀ n c,
          eF₁ n (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) n c) =
            cohomologyMap (homotopyFiberIncl k x₀) n (eE₁ n c)) ∧
        eF₁ 2 (psiLoopF2PrimeClass2 S σ ι ψ) ≠ 0 ∧
        eF₁ 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) =
          S.sq 1 2 (eF₁ 2 (psiLoopF2PrimeClass2 S σ ι ψ)) ∧
        eB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) =
          cohomologyMap k 3 (ι.ι 3) ∧
        eB 5 (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) =
          cohomologyMap k 5 (S.sq 2 3 (ι.ι 3))

/-- Child 2 (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_SIMPPB`):
Simplicial path-pullback vs homotopy-fiber cohomology comparison for any pointed simplicial map
`φ : SimpMap (emSimpSet 2) (emSimpSet 3)`. -/
def EMPathPullbackHofibComp : Prop :=
  ∀ (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m),
    let k := geomRealMap φ
    let x₀ := emBasepoint 2
    ∃ (eF₂ : ∀ n, SingCohomology (LoopSpace (emSpace 3) (k x₀)) n ≃ₗ[ZMod 2]
        SingCohomology (emSpace 2) n)
      (eE₂ : ∀ n, SingCohomology (HomotopyFiber k (k x₀)) n ≃ₗ[ZMod 2]
        SingCohomology (GeomReal (emPathPullbackSimp φ)) n),
      (∀ n₁ n₂ f₁ f₂,
        eF₂ (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = cupProduct n₁ n₂ (eF₂ n₁ f₁) (eF₂ n₂ f₂)) ∧
      (∀ n b,
        eE₂ n (cohomologyMap (homotopyFiberProj k (k x₀)) n b) =
          cohomologyMap (geomRealMap (emPathPullbackProj φ)) n b) ∧
      (∀ n c,
        eF₂ n (cohomologyMap (homotopyFiberIncl k x₀) n c) =
          cohomologyMap (geomRealMap (emPathPullbackFiberIncl φ hφ0)) n (eE₂ n c)) ∧
      (∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
        ∀ x, eF₂ 3 (S.sq 1 2 x) = S.sq 1 2 (eF₂ 2 x))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit

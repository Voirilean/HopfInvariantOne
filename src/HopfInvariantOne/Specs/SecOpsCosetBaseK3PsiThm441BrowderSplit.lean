import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

/-- First-half rescaling `t ↦ min (2t) 1` on `unitInterval`. -/
noncomputable def unitHalfLeft : C(unitInterval, unitInterval) where
  toFun t := ⟨min (2 * (t : ℝ)) 1,
    le_min (by linarith [t.2.1]) zero_le_one,
    min_le_right _ _⟩
  continuous_toFun :=
    (Continuous.min (continuous_const.mul continuous_subtype_val) continuous_const).subtype_mk _

/-- Second-half rescaling `t ↦ max (2t - 1) 0` on `unitInterval`. -/
noncomputable def unitHalfRight : C(unitInterval, unitInterval) where
  toFun t := ⟨max (2 * (t : ℝ) - 1) 0,
    le_max_right _ _,
    max_le (by linarith [t.2.2]) zero_le_one⟩
  continuous_toFun :=
    (Continuous.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      continuous_const).subtype_mk _

/-- Canonical loop concatenation `μ : Ω(Y, y₀) × Ω(Y, y₀) → Ω(Y, y₀)`. -/
noncomputable def loopMul (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(LoopSpace Y y₀ × LoopSpace Y y₀, LoopSpace Y y₀) where
  toFun p :=
    ⟨⟨fun t => if (t : ℝ) ≤ 1 / 2 then p.1.1 (unitHalfLeft t) else p.2.1 (unitHalfRight t),
      by
        refine Continuous.if_le
          (p.1.1.continuous.comp unitHalfLeft.continuous)
          (p.2.1.continuous.comp unitHalfRight.continuous)
          continuous_subtype_val continuous_const ?_
        intro t ht
        have h1 : unitHalfLeft t = 1 := by
          ext; change min (2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num
        have h2 : unitHalfRight t = 0 := by
          ext; change max (2 * (t : ℝ) - 1) 0 = 0; rw [ht]; norm_num
        rw [h1, h2, p.1.2.2, p.2.2.1]⟩,
      by
        have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
        change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then p.1.1 (unitHalfLeft 0)
          else p.2.1 (unitHalfRight 0)) = y₀
        rw [if_pos hle]
        have h0 : unitHalfLeft 0 = 0 := by ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num
        rw [h0, p.1.2.1],
      by
        have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
        change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then p.1.1 (unitHalfLeft 1)
          else p.2.1 (unitHalfRight 1)) = y₀
        rw [if_neg hnot]
        have h1 : unitHalfRight 1 = 1 := by ext; change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num
        rw [h1, p.2.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
          (unitHalfLeft.continuous.comp continuous_snd)))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (unitHalfRight.continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd)
      continuous_const ?_
    intro q hq
    have h1 : unitHalfLeft q.2 = 1 := by
      ext; change min (2 * (q.2 : ℝ)) 1 = 1; rw [hq]; norm_num
    have h2 : unitHalfRight q.2 = 0 := by
      ext; change max (2 * (q.2 : ℝ) - 1) 0 = 0; rw [hq]; norm_num
    change q.1.1.1 (unitHalfLeft q.2) = q.1.2.1 (unitHalfRight q.2)
    rw [h1, h2, q.1.1.2.2, q.1.2.2.1]

/-- Functorial loop map `Ω f : Ω(X, x₀) → Ω(Y, f x₀)`. -/
def loopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) : C(LoopSpace X x₀, LoopSpace Y (f x₀)) where
  toFun γ := ⟨f.comp γ.1, by simp [γ.2.1], by simp [γ.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact f.continuous.comp (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

/-- The fiber `F_3 = Ω(K(ℤ₂, 4) × K(ℤ₂, 6) × K(ℤ₂, 7))` of `E_3 → K(ℤ₂, 3)`. -/
abbrev psiFiber3 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (∀ i : Fin 3, emSpace (3 + psiDeg i))
    ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))

/-- The constant-loop basepoint of `F_3`. -/
def psiFiber3Base (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiFiber3 S σ ι ψ :=
  ⟨ContinuousMap.const _ ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)), rfl, rfl⟩

/-- The looped fiber `Ω F_3` of `Ω E_3 → Ω K(ℤ₂, 3)`. -/
abbrev psiOmegaFiber3 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)

/-- The looped fiber inclusion `Ω i_3 : Ω F_3 → Ω E_3`. -/
def psiOmegaFiberIncl (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiOmegaFiber3 S σ ι ψ, psiLoopSpace S σ ι ψ) :=
  loopMap (homotopyFiberIncl (ψ.univ 3 (by decide)).kMap (emBasepoint 3))
    (psiFiber3Base S σ ι ψ)

/-- The `i`-th canonical looped fiber class `e_{3 + psiDeg i - 2} ∈ H^{3 + psiDeg i - 2}(Ω F_3; ℤ₂)`. -/
noncomputable def psiOmegaFiberClass (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) (i : Fin 3) :
    SingCohomology (psiOmegaFiber3 S σ ι ψ) (3 + psiDeg i - 2) :=
  (σ.susp (3 + psiDeg i - 2) (by fin_cases i <;> decide)).symm
    (cohomologyCast
      (by fin_cases i <;> decide : 3 + psiDeg i - 1 = (3 + psiDeg i - 2) + 1)
      (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ))
        (3 + psiDeg i - 1)
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) i)))

/-- Fiber-extension classes `x₄ ∈ H^4(Ω E_3)` and `x₅ ∈ H^5(Ω E_3)` with their fiber restrictions
and Hopf coproducts (Adams Addendum §4.4, pp. 101–103). -/
structure PsiLoopFiberExtData (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type where
  x₄ : SingCohomology (psiLoopSpace S σ ι ψ) 4
  x₅ : SingCohomology (psiLoopSpace S σ ι ψ) 5
  hx₄_fiber : cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ =
    psiOmegaFiberClass S σ ι ψ 1
  hx₅_fiber : cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 5 x₅ =
    psiOmegaFiberClass S σ ι ψ 2
  hx₄_coprod :
    cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 4 x₄ -
      (cohomologyMap ContinuousMap.fst 4 x₄ + cohomologyMap ContinuousMap.snd 4 x₄) =
      cupProduct 2 2
        (cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ))
        (cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ))
  hx₅_prim :
    cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 5 x₅ =
      cohomologyMap ContinuousMap.fst 5 x₅ + cohomologyMap ContinuousMap.snd 5 x₅

/-- Primitivity of cohomology suspension classes under loop concatenation. -/
def LoopSuspPrimitive : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ {Y : Type} [TopologicalSpace Y] (y₀ : Y) (n : ℕ) (hn : 1 ≤ n)
      (w : SingCohomology Y (n + 1)),
      let x := (σ.susp n hn).symm (cohomologyMap (evalLoop Y y₀) (n + 1) w)
      cohomologyMap (loopMul Y y₀) n x =
        cohomologyMap ContinuousMap.fst n x + cohomologyMap ContinuousMap.snd n x

/-- Existence of fiber-extension classes `x₄, x₅` on `Ω E_3` with prescribed coproducts. -/
def PsiLoopFiberExtExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      Nonempty (PsiLoopFiberExtData S σ ι ψ)

/-- Kernel of `(Ω i_3)^* : H^6(Ω E_3; ℤ₂) → H^6(Ω F_3; ℤ₂)` is spanned by `u₂^3` and `u₂ ∪ x₄`. -/
def PsiLoopFiberKerSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (ext : PsiLoopFiberExtData S σ ι ψ)
      (w : SingCohomology (psiLoopSpace S σ ι ψ) 6),
      cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 6 w = 0 →
      ∃ c₁ c₂ : ZMod 2,
        w = c₁ • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven (psiLoopU2 S σ ι ψ) 3) +
            c₂ • cupProduct 2 4 (psiLoopU2 S σ ι ψ) ext.x₄

/-- Linear independence of the two symmetric reduced-coproduct cross-terms in `H^6(Ω E_3 × Ω E_3; ℤ₂)`. -/
def PsiLoopCrossIndep : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (ext : PsiLoopFiberExtData S σ ι ψ) (a b : ZMod 2),
      a • (cupProduct 4 2
            (cohomologyMap ContinuousMap.fst 4
              (cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ)))
            (cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ)) +
           cupProduct 2 4
            (cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ))
            (cohomologyMap ContinuousMap.snd 4
              (cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ)))) +
      b • (cupProduct 2 4
            (cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ))
            (cohomologyMap ContinuousMap.snd 4 ext.x₄) +
           cupProduct 4 2
            (cohomologyMap ContinuousMap.fst 4 ext.x₄)
            (cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ))) = 0 →
      a = 0 ∧ b = 0

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

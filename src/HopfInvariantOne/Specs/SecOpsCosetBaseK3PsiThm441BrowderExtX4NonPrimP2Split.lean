import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.CupSquareFromSlicesAux

/-!
# Split contracts for `M10M_BROWDER_X4_NONPRIM_P2`

Constructs the projective plane `LoopP2 Y y₀ = C(ΩY * ΩY) ∪_{H_swap} Σ(ΩY)`, the explicit
continuous extension `loopP2Eval : LoopP2 Y y₀ → Y` of `evalLoop Y y₀`, and the open radial
collar neighborhoods `loopP2OpenLower Y y₀` and `loopP2OpenUpper Y y₀`, and splits
`LoopSqZeroExistsNonPrim` into two flat, independent obligations:
1. `LoopP2TriadInjective` (`M10M_BROWDER_X4_NONPRIM_P2_INJ`);
2. `LoopP2RelCupNonzero` (`M10M_BROWDER_X4_NONPRIM_P2_CUP`).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit

noncomputable section

/-- Swapped Hopf construction `H_swap : ΩY * ΩY → Σ(ΩY)`, `[γ₁, γ₂, s] ↦ [μ(γ₂, γ₁), s]`. -/
def loopHopfSwap (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Join (LoopSpace Y y₀) (LoopSpace Y y₀), Suspension (LoopSpace Y y₀)) where
  toFun := Quot.lift
    (fun p : LoopSpace Y y₀ × LoopSpace Y y₀ × unitInterval =>
      Quot.mk (SuspRel (X := LoopSpace Y y₀)) (loopMul Y y₀ (p.2.1, p.1), p.2.2))
    (by
      intro a b h
      cases h with
      | zero x x' y =>
          exact Quot.sound (SuspRel.zero (loopMul Y y₀ (y, x)) (loopMul Y y₀ (y, x')))
      | one x y y' =>
          exact Quot.sound (SuspRel.one (loopMul Y y₀ (y, x)) (loopMul Y y₀ (y', x))))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_quot_mk.comp ?_
    exact ((loopMul Y y₀).continuous.comp
      ((continuous_fst.comp continuous_snd).prod_mk continuous_fst)).prod_mk
      (continuous_snd.comp continuous_snd)

/-- Gluing relation for the projective plane `P₂(ΩY) = C(ΩY * ΩY) ∪_{H_swap} Σ(ΩY)`. -/
inductive LoopP2Rel (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval) ⊕ Suspension (LoopSpace Y y₀) →
    (Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval) ⊕ Suspension (LoopSpace Y y₀) → Prop
  | apex (j₁ j₂ : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :
      LoopP2Rel Y y₀ (Sum.inl (j₁, 0)) (Sum.inl (j₂, 0))
  | attach (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :
      LoopP2Rel Y y₀ (Sum.inl (j, 1)) (Sum.inr (loopHopfSwap Y y₀ j))

/-- The projective plane `P₂(ΩY)` of the based loop space `Ω(Y, y₀)`. -/
def LoopP2 (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Type :=
  Quot (LoopP2Rel Y y₀)

instance instTopologicalSpaceLoopP2 (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    TopologicalSpace (LoopP2 Y y₀) :=
  inferInstanceAs (TopologicalSpace (Quot (LoopP2Rel Y y₀)))

/-- Inclusion of `Σ(ΩY)` into `P₂(ΩY)`. -/
def loopP2Inr (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Suspension (LoopSpace Y y₀), LoopP2 Y y₀) where
  toFun z := Quot.mk (LoopP2Rel Y y₀) (Sum.inr z)
  continuous_toFun := continuous_quot_mk.comp continuous_inr

/-- Inclusion of `C(ΩY * ΩY)` (uncollapsed) into `P₂(ΩY)`. -/
def loopP2Inl (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval, LoopP2 Y y₀) where
  toFun p := Quot.mk (LoopP2Rel Y y₀) (Sum.inl p)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

/-- Left-half rescaling `(r, s) ↦ min (2s + 1 - r) 1` on `unitInterval × unitInterval`. -/
def p2SegLeft (r s : unitInterval) : unitInterval :=
  ⟨min (2 * (s : ℝ) + 1 - (r : ℝ)) 1,
    le_min (by linarith [s.2.1, r.2.2]) zero_le_one,
    min_le_right _ _⟩

/-- Right-half rescaling `(r, s) ↦ max (2s + r - 2) 0` on `unitInterval × unitInterval`. -/
def p2SegRight (r s : unitInterval) : unitInterval :=
  ⟨max (2 * (s : ℝ) + (r : ℝ) - 2) 0,
    le_max_right _ _,
    max_le (by linarith [s.2.2, r.2.2]) zero_le_one⟩

lemma continuous_p2SegLeft :
    Continuous (fun p : unitInterval × unitInterval => p2SegLeft p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.min
    (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add continuous_const).sub
      (continuous_subtype_val.comp continuous_fst))
    continuous_const

lemma continuous_p2SegRight :
    Continuous (fun p : unitInterval × unitInterval => p2SegRight p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.max
    (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
    continuous_const

lemma p2SegLeft_half (r s : unitInterval) (hs : (s : ℝ) = 1 / 2) : p2SegLeft r s = 1 := by
  apply Subtype.ext
  change min (2 * (s : ℝ) + 1 - (r : ℝ)) 1 = 1
  rw [hs]
  exact min_eq_right (by linarith [r.2.2])

lemma p2SegRight_half (r s : unitInterval) (hs : (s : ℝ) = 1 / 2) : p2SegRight r s = 0 := by
  apply Subtype.ext
  change max (2 * (s : ℝ) + (r : ℝ) - 2) 0 = 0
  rw [hs]
  exact max_eq_right (by linarith [r.2.2])

lemma p2SegLeft_zero_r (s : unitInterval) : p2SegLeft 0 s = 1 := by
  apply Subtype.ext
  change min (2 * (s : ℝ) + 1 - (0 : ℝ)) 1 = 1
  exact min_eq_right (by linarith [s.2.1])

lemma p2SegRight_zero_r (s : unitInterval) : p2SegRight 0 s = 0 := by
  apply Subtype.ext
  change max (2 * (s : ℝ) + (0 : ℝ) - 2) 0 = 0
  exact max_eq_right (by linarith [s.2.2])

lemma p2SegLeft_one_r (s : unitInterval) : p2SegLeft 1 s = unitHalfLeft s := by
  apply Subtype.ext
  change min (2 * (s : ℝ) + 1 - (1 : ℝ)) 1 = min (2 * (s : ℝ)) 1
  ring_nf

lemma p2SegRight_one_r (s : unitInterval) : p2SegRight 1 s = unitHalfRight s := by
  apply Subtype.ext
  change max (2 * (s : ℝ) + (1 : ℝ) - 2) 0 = max (2 * (s : ℝ) - 1) 0
  ring_nf

/-- Pre-quotient nullhomotopy `K : (ΩY × ΩY × I) × I → Y` of `ev ∘ H_swap`. -/
def loopP2ConePre {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (q : (LoopSpace Y y₀ × LoopSpace Y y₀ × unitInterval) × unitInterval) : Y :=
  if (q.1.2.2 : ℝ) ≤ 1 / 2 then
    q.1.2.1.1 (p2SegLeft q.2 q.1.2.2)
  else
    q.1.1.1 (p2SegRight q.2 q.1.2.2)

lemma continuous_loopP2ConePre {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    Continuous (loopP2ConePre y₀) := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))) continuous_const ?_
  · exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prod_mk
        (continuous_p2SegLeft.comp (continuous_snd.prod_mk (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
  · exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
        (continuous_p2SegRight.comp (continuous_snd.prod_mk (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
  · intro q hq
    rw [p2SegLeft_half q.2 q.1.2.2 hq, p2SegRight_half q.2 q.1.2.2 hq,
        q.1.2.1.2.2, q.1.1.2.1]

/-- Curried nullhomotopy `Join (ΩY) (ΩY) → C(I, Y)` descending `loopP2ConePre` to `Join`. -/
def loopP2ConeCurried {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    C(Join (LoopSpace Y y₀) (LoopSpace Y y₀), C(unitInterval, Y)) where
  toFun := Quot.lift
    (fun p : LoopSpace Y y₀ × LoopSpace Y y₀ × unitInterval =>
      ⟨fun r => loopP2ConePre y₀ (p, r),
        (continuous_loopP2ConePre y₀).comp (continuous_const.prod_mk continuous_id)⟩)
    (by
      intro a b h
      cases h with
      | zero x x' y =>
          ext r
          have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
          change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then y.1 (p2SegLeft r 0) else x.1 (p2SegRight r 0)) =
                 (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then y.1 (p2SegLeft r 0) else x'.1 (p2SegRight r 0))
          rw [if_pos hle, if_pos hle]
      | one x y y' =>
          ext r
          have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
          change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then y.1 (p2SegLeft r 1) else x.1 (p2SegRight r 1)) =
                 (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then y'.1 (p2SegLeft r 1) else x.1 (p2SegRight r 1))
          rw [if_neg hnot, if_neg hnot])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_loopP2ConePre y₀)

/-- Uncurried continuous cone map `Join (ΩY) (ΩY) × I → Y`. -/
def loopP2ConeMap {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    C(Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval, Y) where
  toFun p := loopP2ConeCurried y₀ p.1 p.2
  continuous_toFun :=
    ContinuousEval.continuous_eval.comp
      (((loopP2ConeCurried y₀).continuous.comp continuous_fst).prod_mk continuous_snd)

lemma loopP2ConeMap_zero {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :
    loopP2ConeMap y₀ (j, 0) = y₀ := by
  induction j using Quot.ind with
  | _ p =>
      dsimp only [loopP2ConeMap, loopP2ConeCurried, loopP2ConePre, ContinuousMap.coe_mk]
      by_cases h : (p.2.2 : ℝ) ≤ 1 / 2
      · rw [if_pos h, p2SegLeft_zero_r, p.2.1.2.2]
      · rw [if_neg h, p2SegRight_zero_r, p.1.2.1]

lemma loopP2ConeMap_one {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :
    loopP2ConeMap y₀ (j, 1) = evalLoop Y y₀ (loopHopfSwap Y y₀ j) := by
  induction j using Quot.ind with
  | _ p =>
      dsimp only [loopP2ConeMap, loopP2ConeCurried, loopP2ConePre,
        evalLoop, loopHopfSwap, loopMul, ContinuousMap.coe_mk]
      rw [p2SegLeft_one_r, p2SegRight_one_r]

/-- Canonical continuous extension `loopP2Eval : P₂(ΩY) → Y` of `evalLoop Y y₀ : Σ(ΩY) → Y`. -/
def loopP2Eval (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(LoopP2 Y y₀, Y) where
  toFun := Quot.lift
    (Sum.elim (loopP2ConeMap y₀) (evalLoop Y y₀))
    (by
      intro a b h
      cases h with
      | apex j₁ j₂ =>
          change loopP2ConeMap y₀ (j₁, 0) = loopP2ConeMap y₀ (j₂, 0)
          rw [loopP2ConeMap_zero, loopP2ConeMap_zero]
      | attach j =>
          change loopP2ConeMap y₀ (j, 1) = evalLoop Y y₀ (loopHopfSwap Y y₀ j)
          exact loopP2ConeMap_one y₀ j)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact Continuous.sum_elim (loopP2ConeMap y₀).continuous (evalLoop Y y₀).continuous

lemma loopP2Eval_comp_inr (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (loopP2Eval Y y₀).comp (loopP2Inr Y y₀) = evalLoop Y y₀ := by
  ext z; rfl

/-- Continuous height coordinate `Σ X → ℝ`, `[x, t] ↦ t`. -/
def loopP2SuspHeight {X : Type*} [TopologicalSpace X] : C(Suspension X, ℝ) where
  toFun := Quot.lift (fun p : X × unitInterval => (p.2 : ℝ)) (by
    intro a b h
    cases h with
    | zero _ _ => rfl
    | one _ _ => rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd)

/-- Open lower hemisphere `{[x, t] ∈ Σ X | t < 2/3}`. -/
def loopP2SuspOpenLower (X : Type*) [TopologicalSpace X] : Set (Suspension X) :=
  { z | loopP2SuspHeight z < 2 / 3 }

/-- Open upper hemisphere `{[x, t] ∈ Σ X | 1/3 < t}`. -/
def loopP2SuspOpenUpper (X : Type*) [TopologicalSpace X] : Set (Suspension X) :=
  { z | 1 / 3 < loopP2SuspHeight z }

/-- Open radial collar thickening of `V ⊆ Σ(ΩY)` inside `LoopP2 Y y₀` (`r > 1/2`). -/
def loopP2OpenThicken (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (V : Set (Suspension (LoopSpace Y y₀))) : Set (LoopP2 Y y₀) :=
  { x | (∃ j r, x = loopP2Inl Y y₀ (j, r) ∧ (1 / 2 : ℝ) < (r : ℝ) ∧ loopHopfSwap Y y₀ j ∈ V) ∨
        (∃ z, x = loopP2Inr Y y₀ z ∧ z ∈ V) }

/-- Open triad neighborhood `U₁` of the lower hemisphere of `Σ(ΩY)` inside `LoopP2 Y y₀`. -/
def loopP2OpenLower (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Set (LoopP2 Y y₀) :=
  loopP2OpenThicken Y y₀ (loopP2SuspOpenLower (LoopSpace Y y₀))

/-- Open triad neighborhood `U₂` of the upper hemisphere of `Σ(ΩY)` inside `LoopP2 Y y₀`. -/
def loopP2OpenUpper (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Set (LoopP2 Y y₀) :=
  loopP2OpenThicken Y y₀ (loopP2SuspOpenUpper (LoopSpace Y y₀))

/-- Child 1 (`M10M_BROWDER_X4_NONPRIM_P2_INJ`):
`loopP2OpenLower` and `loopP2OpenUpper` are open with trivial `H³`, and if every degree-4
class on `ΩY` is primitive then `H⁶(P₂(ΩY), U₁ ∪ U₂) → H⁶(P₂(ΩY))` is injective. -/
def LoopP2TriadInjective : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (y₀ : Y),
    IsOpen (loopP2OpenLower Y y₀) ∧
    IsOpen (loopP2OpenUpper Y y₀) ∧
    Subsingleton (SingCohomology (↥(loopP2OpenLower Y y₀)) 3) ∧
    Subsingleton (SingCohomology (↥(loopP2OpenUpper Y y₀)) 3) ∧
    ((∀ w : SingCohomology (LoopSpace Y y₀) 4,
        cohomologyMap (loopMul Y y₀) 4 w =
          cohomologyMap ContinuousMap.fst 4 w + cohomologyMap ContinuousMap.snd 4 w) →
      Function.Injective
        (relToAbsMap (LoopP2 Y y₀) (loopP2OpenLower Y y₀ ∪ loopP2OpenUpper Y y₀) 6))

/-- Child 2 (`M10M_BROWDER_X4_NONPRIM_P2_CUP`):
relative cup product `relCupToSumSucc 2 2 α₁ α₂` in `P₂(ΩY)` is nonzero whenever
`σ⁻¹(loopP2Inr^*(zP)) ≠ 0` in `H²(ΩY; ℤ₂)`. -/
def LoopP2RelCupNonzero : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (Y : Type) [TopologicalSpace Y] (y₀ : Y)
      (zP : SingCohomology (LoopP2 Y y₀) 3)
      (α₁ : RelSingCohomology (LoopP2 Y y₀) (loopP2OpenLower Y y₀) 3)
      (α₂ : RelSingCohomology (LoopP2 Y y₀) (loopP2OpenUpper Y y₀) 3),
      relToAbsMap (LoopP2 Y y₀) (loopP2OpenLower Y y₀) 3 α₁ = zP →
      relToAbsMap (LoopP2 Y y₀) (loopP2OpenUpper Y y₀) 3 α₂ = zP →
      (σ.susp 2 (by decide)).symm (cohomologyMap (loopP2Inr Y y₀) 3 zP) ≠ 0 →
      relCupToSumSucc 2 2 α₁ α₂ ≠ 0

end

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split

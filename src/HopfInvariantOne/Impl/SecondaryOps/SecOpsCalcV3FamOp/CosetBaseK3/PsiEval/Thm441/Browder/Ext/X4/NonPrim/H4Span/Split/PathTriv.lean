import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Path Concatenation and Forward/Backward Homotopy-Fiber Trivialization

Constructs `pathConcat`, `unitQuadRescale`, `hofibTrivFwd`, `hofibTrivBwd`, and the left inverse
homotopy `hofibTriv_bwd_fwd : bwd ∘ fwd ≃ id`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.PathTriv

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

noncomputable section

/-- Reversal `t ↦ 1 - t` on `unitInterval`. -/
def unitSymm : C(unitInterval, unitInterval) where
  toFun t := ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

lemma unitHalfLeft_zero : unitHalfLeft 0 = 0 := by
  ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num

lemma unitHalfRight_one : unitHalfRight 1 = 1 := by
  ext; change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num

lemma unitSymm_zero : unitSymm 0 = 1 := by
  ext; change 1 - (0 : ℝ) = 1; norm_num

lemma unitSymm_one : unitSymm 1 = 0 := by
  ext; change 1 - (1 : ℝ) = 0; norm_num

/-- Rescaling homotopy `(s, t) ↦ min ((1 + 3s) * t) 1` on `unitInterval`, fixing `0` and `1`. -/
def unitQuadRescale : C(unitInterval × unitInterval, unitInterval) where
  toFun p :=
    ⟨min ((1 + 3 * (p.1 : ℝ)) * (p.2 : ℝ)) 1,
      le_min (mul_nonneg (by linarith [p.1.2.1]) p.2.2.1) zero_le_one,
      min_le_right _ _⟩
  continuous_toFun :=
    (Continuous.min
      ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd))
      continuous_const).subtype_mk _

lemma unitQuadRescale_zero_left (t : unitInterval) : unitQuadRescale (0, t) = t := by
  ext
  change min ((1 + 3 * (0 : ℝ)) * (t : ℝ)) 1 = (t : ℝ)
  have ht : (t : ℝ) ≤ 1 := t.2.2
  simp [min_eq_left ht]

lemma unitQuadRescale_zero_right (s : unitInterval) : unitQuadRescale (s, 0) = 0 := by
  ext; change min ((1 + 3 * (s : ℝ)) * (0 : ℝ)) 1 = 0; norm_num

lemma unitQuadRescale_one_right (s : unitInterval) : unitQuadRescale (s, 1) = 1 := by
  ext
  change min ((1 + 3 * (s : ℝ)) * (1 : ℝ)) 1 = 1
  have hs : (0 : ℝ) ≤ s := s.2.1
  exact min_eq_right (by linarith)

/-- Path concatenation `(γ₁, γ₂) ↦ γ₁ * γ₂` for matching endpoints `γ₁ 1 = γ₂ 0`. -/
def pathConcat {B : Type} [TopologicalSpace B]
    (γ₁ γ₂ : C(unitInterval, B)) (h : γ₁ 1 = γ₂ 0) : C(unitInterval, B) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then γ₁ (unitHalfLeft t) else γ₂ (unitHalfRight t)
  continuous_toFun := by
    refine Continuous.if_le (γ₁.continuous.comp unitHalfLeft.continuous)
      (γ₂.continuous.comp unitHalfRight.continuous) continuous_subtype_val continuous_const ?_
    intro t ht
    have h1 : unitHalfLeft t = 1 := by ext; change min (2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num
    have h2 : unitHalfRight t = 0 := by ext; change max (2 * (t : ℝ) - 1) 0 = 0; rw [ht]; norm_num
    rw [h1, h2, h]

lemma pathConcat_zero {B : Type} [TopologicalSpace B]
    (γ₁ γ₂ : C(unitInterval, B)) (h : γ₁ 1 = γ₂ 0) :
    pathConcat γ₁ γ₂ h 0 = γ₁ 0 := by
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then γ₁ (unitHalfLeft 0)
    else γ₂ (unitHalfRight 0)) = γ₁ 0
  rw [if_pos (by norm_num), unitHalfLeft_zero]

lemma pathConcat_one {B : Type} [TopologicalSpace B]
    (γ₁ γ₂ : C(unitInterval, B)) (h : γ₁ 1 = γ₂ 0) :
    pathConcat γ₁ γ₂ h 1 = γ₂ 1 := by
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then γ₁ (unitHalfLeft 1)
    else γ₂ (unitHalfRight 1)) = γ₂ 1
  rw [if_neg (by norm_num), unitHalfRight_one]

/-- Continuity of `pathConcat` for continuously varying families of paths. -/
lemma continuous_pathConcat {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f₁ f₂ : A → C(unitInterval, B))
    (hf₁ : Continuous fun p : A × unitInterval => f₁ p.1 p.2)
    (hf₂ : Continuous fun p : A × unitInterval => f₂ p.1 p.2)
    (hmatch : ∀ a, f₁ a 1 = f₂ a 0) :
    Continuous (fun a : A => pathConcat (f₁ a) (f₂ a) (hmatch a)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.if_le
    (hf₁.comp (continuous_fst.prod_mk (unitHalfLeft.continuous.comp continuous_snd)))
    (hf₂.comp (continuous_fst.prod_mk (unitHalfRight.continuous.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  intro p hp
  have h1 : unitHalfLeft p.2 = 1 := by ext; change min (2 * (p.2 : ℝ)) 1 = 1; rw [hp]; norm_num
  have h2 : unitHalfRight p.2 = 0 := by ext; change max (2 * (p.2 : ℝ) - 1) 0 = 0; rw [hp]; norm_num
  change f₁ p.1 (unitHalfLeft p.2) = f₂ p.1 (unitHalfRight p.2)
  rw [h1, h2, hmatch p.1]

/-- Double concatenation with constant tail equals `γ ∘ unitQuadRescale (1, ·)`. -/
lemma pathConcat_const_const_eq {B : Type} [TopologicalSpace B]
    (γ : C(unitInterval, B)) (b : B) (hb : γ 1 = b) :
    pathConcat (pathConcat γ (ContinuousMap.const _ b) hb) (ContinuousMap.const _ b)
      (by rw [pathConcat_one]; rfl) =
    γ.comp (unitQuadRescale.curry 1) := by
  ext t
  change (if (t : ℝ) ≤ 1 / 2 then
      (if (unitHalfLeft t : ℝ) ≤ 1 / 2 then γ (unitHalfLeft (unitHalfLeft t)) else b)
    else b) = γ (unitQuadRescale (1, t))
  by_cases h1 : (t : ℝ) ≤ 1 / 2
  · rw [if_pos h1]
    have hl : (unitHalfLeft t : ℝ) = 2 * (t : ℝ) := by
      change min (2 * (t : ℝ)) 1 = 2 * (t : ℝ); exact min_eq_left (by linarith)
    by_cases h2 : (unitHalfLeft t : ℝ) ≤ 1 / 2
    · rw [if_pos h2]
      congr 1; ext
      change min (2 * (unitHalfLeft t : ℝ)) 1 = min ((1 + 3 * (1 : ℝ)) * (t : ℝ)) 1
      rw [hl]; ring_nf
    · rw [if_neg h2, ← hb]
      congr 1; ext
      change (1 : ℝ) = min ((1 + 3 * (1 : ℝ)) * (t : ℝ)) 1
      exact (min_eq_right (by linarith)).symm
  · rw [if_neg h1, ← hb]
    congr 1; ext
    change (1 : ℝ) = min ((1 + 3 * (1 : ℝ)) * (t : ℝ)) 1
    exact (min_eq_right (by linarith)).symm

/-- Slice path `t ↦ H (t, x)` of a homotopy `H`. -/
def htpyPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {f g : C(X, B)} (H : ContinuousMap.Homotopy f g) (x : X) : C(unitInterval, B) where
  toFun t := H (t, x)
  continuous_toFun := H.continuous.comp (continuous_id.prod_mk continuous_const)

/-- Forward trivialization `X × Ω(B, b₀) → HomotopyFiber g b₀` from `H : const b₀ ≃ g`. -/
def hofibTrivFwd {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {g : C(X, B)} {b₀ : B}
    (H : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    C(X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀, HomotopyFiber g b₀) where
  toFun p :=
    ⟨(p.1, pathConcat p.2.1 (htpyPath H p.1)
      (by rw [p.2.2.2]; exact (H.map_zero_left p.1).symm)),
      by rw [pathConcat_zero]; exact p.2.2.1,
      by rw [pathConcat_one]; exact H.map_one_left p.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prod_mk ?_) _
    refine continuous_pathConcat
      (fun p : X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀ => p.2.1)
      (fun p : X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀ => htpyPath H p.1)
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
      (H.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))) _

/-- Backward trivialization `HomotopyFiber g b₀ → X × Ω(B, b₀)` from `H : const b₀ ≃ g`. -/
def hofibTrivBwd {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {g : C(X, B)} {b₀ : B}
    (H : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    C(HomotopyFiber g b₀, X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀) where
  toFun p :=
    (p.1.1,
     ⟨pathConcat p.1.2 ((htpyPath H p.1.1).comp unitSymm)
        (by
          rw [p.2.2]
          change g p.1.1 = H (unitSymm 0, p.1.1)
          rw [unitSymm_zero]; exact (H.map_one_left p.1.1).symm),
      by rw [pathConcat_zero]; exact p.2.1,
      by
        rw [pathConcat_one]
        change H (unitSymm 1, p.1.1) = b₀
        rw [unitSymm_one]; exact H.map_zero_left p.1.1⟩)
  continuous_toFun := by
    refine (continuous_fst.comp continuous_subtype_val).prod_mk ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_pathConcat
      (fun p : HomotopyFiber g b₀ => p.1.2)
      (fun p : HomotopyFiber g b₀ => (htpyPath H p.1.1).comp unitSymm)
      (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
      (H.continuous.comp
        ((unitSymm.continuous.comp continuous_snd).prod_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))) _

lemma homotopyFiberProj_comp_hofibTrivFwd {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {g : C(X, B)} {b₀ : B}
    (H : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    (homotopyFiberProj g b₀).comp (hofibTrivFwd H) = ContinuousMap.fst := by
  ext p; rfl

/-- Left inverse homotopy `bwd ∘ fwd ≃ id` on `X × Ω(B, b₀)`. -/
lemma hofibTriv_bwd_fwd {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {g : C(X, B)} {b₀ : B}
    (H : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    ContinuousMap.Homotopic ((hofibTrivBwd H).comp (hofibTrivFwd H))
      (ContinuousMap.id (X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀)) := by
  let shrinkPath : unitInterval × X → C(unitInterval, B) := fun p =>
    { toFun := fun t => H (⟨(p.1 : ℝ) * (t : ℝ), mul_nonneg p.1.2.1 t.2.1,
        mul_le_one₀ p.1.2.2 t.2.1 t.2.2⟩, p.2)
      continuous_toFun := H.continuous.comp
        (((continuous_const.mul continuous_subtype_val).subtype_mk _).prod_mk continuous_const) }
  have hshrink_cont : Continuous fun q :
      (unitInterval × (X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀)) × unitInterval =>
      shrinkPath (q.1.1, q.1.2.1) q.2 := by
    refine H.continuous.comp ?_
    refine (Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)) _).prod_mk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))
  let mid : C(X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀,
      X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀) :=
    { toFun := fun p => (p.1, ⟨p.2.1.comp (unitQuadRescale.curry 1),
        by change p.2.1 (unitQuadRescale (1, 0)) = b₀; rw [unitQuadRescale_zero_right]; exact p.2.2.1,
        by change p.2.1 (unitQuadRescale (1, 1)) = b₀; rw [unitQuadRescale_one_right]; exact p.2.2.2⟩)
      continuous_toFun := by
        refine continuous_fst.prod_mk (Continuous.subtype_mk ?_ _)
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
            ((unitQuadRescale.curry 1).continuous.comp continuous_snd)) }
  have hshrink_zero : ∀ s x, shrinkPath (s, x) 0 = b₀ := by
    intro s x
    have h0 : (⟨(s : ℝ) * ((0 : unitInterval) : ℝ), mul_nonneg s.2.1 (le_refl 0),
        mul_le_one₀ s.2.2 (le_refl 0) zero_le_one⟩ : unitInterval) = 0 := by ext; simp
    change H (_, x) = b₀
    rw [h0]; exact H.map_zero_left x
  have hstep1 : ContinuousMap.Homotopic mid ((hofibTrivBwd H).comp (hofibTrivFwd H)) := by
    refine ⟨{
      toFun := fun q =>
        (q.2.1,
         ⟨pathConcat
            (pathConcat q.2.2.1 (shrinkPath (q.1, q.2.1))
              (by rw [q.2.2.2.2, hshrink_zero]))
            ((shrinkPath (q.1, q.2.1)).comp unitSymm)
            (by
              rw [pathConcat_one]
              change shrinkPath (q.1, q.2.1) 1 = shrinkPath (q.1, q.2.1) (unitSymm 0)
              rw [unitSymm_zero]),
          by rw [pathConcat_zero, pathConcat_zero]; exact q.2.2.2.1,
          by
            rw [pathConcat_one]
            change shrinkPath (q.1, q.2.1) (unitSymm 1) = b₀
            rw [unitSymm_one]; exact hshrink_zero q.1 q.2.1⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prod_mk (Continuous.subtype_mk ?_ _)
        have hinner : Continuous fun q : unitInterval × (X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀) =>
            pathConcat q.2.2.1 (shrinkPath (q.1, q.2.1))
              (by rw [q.2.2.2.2, hshrink_zero]) :=
          continuous_pathConcat _ _
            (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prod_mk
                continuous_snd))
            hshrink_cont _
        refine continuous_pathConcat _ _
          (ContinuousEval.continuous_eval.comp ((hinner.comp continuous_fst).prod_mk continuous_snd))
          (hshrink_cont.comp (continuous_fst.prod_mk (unitSymm.continuous.comp continuous_snd))) _
      map_zero_left := fun p => by
        dsimp only
        refine Prod.ext rfl (Subtype.ext ?_)
        have hcz : shrinkPath (0, p.1) = ContinuousMap.const _ b₀ := by
          ext t
          have h0 : (⟨((0 : unitInterval) : ℝ) * (t : ℝ), mul_nonneg (le_refl 0) t.2.1,
              mul_le_one₀ zero_le_one t.2.1 t.2.2⟩ : unitInterval) = 0 := by ext; simp
          change H (_, p.1) = b₀; rw [h0]; exact H.map_zero_left p.1
        have hcz' : (shrinkPath (0, p.1)).comp unitSymm = ContinuousMap.const _ b₀ := by
          rw [hcz]; ext _; rfl
        simpa [mid, hcz, hcz'] using pathConcat_const_const_eq p.2.1 b₀ p.2.2.2
      map_one_left := fun p => by
        dsimp only
        refine Prod.ext rfl (Subtype.ext ?_)
        have hc1 : shrinkPath (1, p.1) = htpyPath H p.1 := by
          ext t
          have h1 : (⟨((1 : unitInterval) : ℝ) * (t : ℝ), mul_nonneg zero_le_one t.2.1,
              mul_le_one₀ (le_refl 1) t.2.1 t.2.2⟩ : unitInterval) = t := by ext; simp
          change H (_, p.1) = H (t, p.1); rw [h1]
        simp [hofibTrivBwd, hofibTrivFwd, hc1] }⟩
  have hstep2 : ContinuousMap.Homotopic
      (ContinuousMap.id (X × Specs.SecOpsCosetModelSplit.LoopSpace B b₀)) mid := by
    refine ⟨{
      toFun := fun q => (q.2.1, ⟨q.2.2.1.comp (unitQuadRescale.curry q.1),
        by change q.2.2.1 (unitQuadRescale (q.1, 0)) = b₀
           rw [unitQuadRescale_zero_right]; exact q.2.2.2.1,
        by change q.2.2.1 (unitQuadRescale (q.1, 1)) = b₀
           rw [unitQuadRescale_one_right]; exact q.2.2.2.2⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prod_mk (Continuous.subtype_mk ?_ _)
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prod_mk
            (unitQuadRescale.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
      map_zero_left := fun p => by
        dsimp only
        refine Prod.ext rfl (Subtype.ext ?_)
        ext t
        change p.2.1 (unitQuadRescale (0, t)) = p.2.1 t; rw [unitQuadRescale_zero_left]
      map_one_left := fun _ => rfl }⟩
  exact hstep1.symm.trans hstep2.symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.PathTriv

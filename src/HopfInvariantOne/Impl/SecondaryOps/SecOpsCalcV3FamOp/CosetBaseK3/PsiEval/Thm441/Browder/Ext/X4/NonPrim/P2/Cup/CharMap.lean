import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd

/-!
# Characteristic Map `Cone(ΩY) × Cone(ΩY) → P₂(ΩY)`

Constructs the continuous characteristic map `loopP2CharMap : C(Cone (ΩY) × Cone (ΩY), LoopP2 Y y₀)`
mapping `coneBase × Cone` into `loopP2OpenLower`, `Cone × coneBase` into `loopP2OpenUpper`, and
evaluates its two basepoint slices `coneSliceL` and `coneSliceR` explicitly inside `loopP2Inr`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.CharMap

open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd

noncomputable section

/-- Radial rescaling `a(r) = max (3r - 1) 0 / 2 ∈ [0, 1]`. -/
def aCoord (r : unitInterval) : ℝ :=
  max (3 * (r : ℝ) - 1) 0 / 2

lemma continuous_aCoord : Continuous aCoord :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const
    |>.div_const 2

lemma aCoord_nonneg (r : unitInterval) : 0 ≤ aCoord r := by
  unfold aCoord; linarith [le_max_right (3 * (r : ℝ) - 1) 0]

lemma aCoord_le_one (r : unitInterval) : aCoord r ≤ 1 := by
  unfold aCoord
  have hr := r.2.2
  have h : max (3 * (r : ℝ) - 1) 0 ≤ 2 := max_le (by linarith) (by norm_num)
  linarith

lemma aCoord_zero : aCoord 0 = 0 := by
  unfold aCoord; norm_num

lemma aCoord_one : aCoord 1 = 1 := by
  unfold aCoord; norm_num

lemma aCoord_eq_zero_of_le {r : unitInterval} (hr : (r : ℝ) ≤ 1 / 3) : aCoord r = 0 := by
  unfold aCoord
  have h : max (3 * (r : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
  rw [h]; norm_num

lemma aCoord_lt_half_of_lt {r : unitInterval} (hr : (r : ℝ) < 2 / 3) : aCoord r < 1 / 2 := by
  unfold aCoord
  have h : max (3 * (r : ℝ) - 1) 0 < 1 := max_lt (by linarith) (by norm_num)
  linarith

/-- Cone radius coordinate `ρ(r₁, r₂) = max (2 * max (a r₁) (a r₂) - 1) 0 ∈ [0, 1]`. -/
def rhoCoord (r₁ r₂ : unitInterval) : unitInterval :=
  ⟨max (2 * max (aCoord r₁) (aCoord r₂) - 1) 0,
    le_max_right _ _,
    max_le (by linarith [max_le (aCoord_le_one r₁) (aCoord_le_one r₂)]) zero_le_one⟩

lemma continuous_rhoCoord :
    Continuous (fun p : unitInterval × unitInterval => rhoCoord p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.mul
    ((continuous_aCoord.comp continuous_fst).max (continuous_aCoord.comp continuous_snd))).sub
    continuous_const).max continuous_const

lemma rhoCoord_eq_zero_of_le {r₁ r₂ : unitInterval}
    (h : max (aCoord r₁) (aCoord r₂) ≤ 1 / 2) : rhoCoord r₁ r₂ = 0 := by
  apply Subtype.ext
  change max (2 * max (aCoord r₁) (aCoord r₂) - 1) 0 = 0
  exact max_eq_right (by linarith)

lemma rhoCoord_one_left (r₂ : unitInterval) : rhoCoord 1 r₂ = 1 := by
  apply Subtype.ext
  change max (2 * max (aCoord 1) (aCoord r₂) - 1) 0 = 1
  rw [aCoord_one, max_eq_left (aCoord_le_one r₂)]
  norm_num

lemma rhoCoord_one_right (r₁ : unitInterval) : rhoCoord r₁ 1 = 1 := by
  apply Subtype.ext
  change max (2 * max (aCoord r₁) (aCoord 1) - 1) 0 = 1
  rw [aCoord_one, max_eq_right (aCoord_le_one r₁)]
  norm_num

/-- Join interpolation coordinate `s(r₁, r₂) = a(r₂) / (a(r₁) + a(r₂))` when denominator is positive. -/
def sCoord (r₁ r₂ : unitInterval) : unitInterval :=
  if h : 0 < aCoord r₁ + aCoord r₂ then
    ⟨aCoord r₂ / (aCoord r₁ + aCoord r₂),
      div_nonneg (aCoord_nonneg r₂) (le_of_lt h),
      (div_le_one h).mpr (by linarith [aCoord_nonneg r₁])⟩
  else 0

lemma sCoord_val_of_pos {r₁ r₂ : unitInterval} (h : 0 < aCoord r₁ + aCoord r₂) :
    (sCoord r₁ r₂ : ℝ) = aCoord r₂ / (aCoord r₁ + aCoord r₂) := by
  simp [sCoord, h]

lemma sCoord_eq_one_of_zero_left {r₁ r₂ : unitInterval} (h1 : aCoord r₁ = 0)
    (h2 : 0 < aCoord r₂) : sCoord r₁ r₂ = 1 := by
  apply Subtype.ext
  rw [sCoord_val_of_pos (by linarith), h1, zero_add, div_self (ne_of_gt h2)]
  rfl

lemma sCoord_eq_zero_of_zero_right {r₁ r₂ : unitInterval} (h1 : 0 < aCoord r₁)
    (h2 : aCoord r₂ = 0) : sCoord r₁ r₂ = 0 := by
  apply Subtype.ext
  rw [sCoord_val_of_pos (by linarith), h2, zero_div]
  rfl

/-- Apex point of the cone cell inside `LoopP2 Y y₀`. -/
def loopP2Apex (Y : Type) [TopologicalSpace Y] (y₀ : Y) : LoopP2 Y y₀ :=
  loopP2Inl Y y₀ (Quot.mk _ (loopBasepoint y₀, loopBasepoint y₀, 0), 0)

/-- Raw characteristic map `Cone (ΩY) × Cone (ΩY) → P₂(ΩY)`. -/
def loopP2CharFun (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (p : Cone (LoopSpace Y y₀) × Cone (LoopSpace Y y₀)) : LoopP2 Y y₀ :=
  let e := loopBasepoint y₀
  let r₁ := coneRadius (LoopSpace Y y₀) p.1
  let r₂ := coneRadius (LoopSpace Y y₀) p.2
  if max (aCoord r₁) (aCoord r₂) ≤ 1 / 2 then
    loopP2Apex Y y₀
  else
    let γ₁ := (coneUnwrapFun e p.1).1
    let γ₂ := (coneUnwrapFun e p.2).1
    loopP2Inl Y y₀ (Quot.mk _ (γ₂, γ₁, sCoord r₁ r₂), rhoCoord r₁ r₂)

private lemma continuousAt_loopP2CharFun_case1 (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {c₁ c₂ : Cone (LoopSpace Y y₀)}
    (h1 : (coneRadius (LoopSpace Y y₀) c₁ : ℝ) < 2 / 3)
    (h2 : (coneRadius (LoopSpace Y y₀) c₂ : ℝ) < 2 / 3) :
    ContinuousAt (loopP2CharFun Y y₀) (c₁, c₂) := by
  let X := LoopSpace Y y₀
  let W : Set (Cone X × Cone X) :=
    { c : Cone X | (coneRadius X c : ℝ) < 2 / 3 } ×ˢ { c : Cone X | (coneRadius X c : ℝ) < 2 / 3 }
  have hW : IsOpen W :=
    (isOpen_lt (continuous_subtype_val.comp (coneRadius X).continuous) continuous_const).prod
      (isOpen_lt (continuous_subtype_val.comp (coneRadius X).continuous) continuous_const)
  have hmem : (c₁, c₂) ∈ W := ⟨h1, h2⟩
  have hconst : ContinuousAt (fun _ : Cone X × Cone X => loopP2Apex Y y₀) (c₁, c₂) :=
    continuousAt_const
  refine hconst.congr (Filter.eventually_of_mem (hW.mem_nhds hmem) fun q hq => ?_)
  have ha : max (aCoord (coneRadius X q.1)) (aCoord (coneRadius X q.2)) ≤ 1 / 2 :=
    max_le (le_of_lt (aCoord_lt_half_of_lt hq.1)) (le_of_lt (aCoord_lt_half_of_lt hq.2))
  dsimp only [loopP2CharFun]
  exact (if_pos ha).symm

private lemma continuousAt_loopP2CharFun_case2 (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {c₁ c₂ : Cone (LoopSpace Y y₀)}
    (h1 : (1 / 4 : ℝ) < (coneRadius (LoopSpace Y y₀) c₁ : ℝ))
    (h2 : (1 / 4 : ℝ) < (coneRadius (LoopSpace Y y₀) c₂ : ℝ)) :
    ContinuousAt (loopP2CharFun Y y₀) (c₁, c₂) := by
  let X := LoopSpace Y y₀
  let e := loopBasepoint y₀
  let W : Set (Cone X × Cone X) := coneOpenPos X (1 / 4) ×ˢ coneOpenPos X (1 / 4)
  have hW : IsOpen W := (isOpen_coneOpenPos X (1 / 4)).prod (isOpen_coneOpenPos X (1 / 4))
  have hmem : (c₁, c₂) ∈ W := ⟨h1, h2⟩
  have hcont_sub : Continuous (fun z : ↥W => loopP2CharFun Y y₀ z.1) := by
    let u₁ : C(↥W, X × unitInterval) :=
      (coneUnwrap e (by norm_num : (0 : ℝ) < 1 / 4)).comp
        ⟨fun z => ⟨z.1.1, z.2.1⟩, Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _⟩
    let u₂ : C(↥W, X × unitInterval) :=
      (coneUnwrap e (by norm_num : (0 : ℝ) < 1 / 4)).comp
        ⟨fun z => ⟨z.1.2, z.2.2⟩, Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    let r₁f : ↥W → unitInterval := fun z => coneRadius X z.1.1
    let r₂f : ↥W → unitInterval := fun z => coneRadius X z.1.2
    have hr₁ : Continuous r₁f := (coneRadius X).continuous.comp (continuous_fst.comp continuous_subtype_val)
    have hr₂ : Continuous r₂f := (coneRadius X).continuous.comp (continuous_snd.comp continuous_subtype_val)
    let maxA : ↥W → ℝ := fun z => max (aCoord (r₁f z)) (aCoord (r₂f z))
    have hmaxA : Continuous maxA :=
      (continuous_aCoord.comp hr₁).max (continuous_aCoord.comp hr₂)
    let sSafe : ↥W → unitInterval := fun z =>
      ⟨aCoord (r₂f z) / max (aCoord (r₁f z) + aCoord (r₂f z)) (1 / 2),
        div_nonneg (aCoord_nonneg _) (by positivity),
        (div_le_one (by positivity)).mpr (le_trans (by linarith [aCoord_nonneg (r₁f z)]) (le_max_left _ _))⟩
    have hsSafe : Continuous sSafe := by
      refine Continuous.subtype_mk ?_ _
      refine (continuous_aCoord.comp hr₂).div
        (((continuous_aCoord.comp hr₁).add (continuous_aCoord.comp hr₂)).max continuous_const) ?_
      intro z; exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _))
    let g : ↥W → LoopP2 Y y₀ := fun z =>
      loopP2Inl Y y₀ (Quot.mk _ ((u₂ z).1, (u₁ z).1, sSafe z), rhoCoord (r₁f z) (r₂f z))
    have hg : Continuous g :=
      (loopP2Inl Y y₀).continuous.comp
        ((continuous_quot_mk.comp
          ((continuous_fst.comp u₂.continuous).prod_mk
            ((continuous_fst.comp u₁.continuous).prod_mk hsSafe))).prod_mk
          (continuous_rhoCoord.comp (hr₁.prod_mk hr₂)))
    have hpiece : Continuous (fun z : ↥W => if maxA z ≤ 1 / 2 then loopP2Apex Y y₀ else g z) := by
      refine Continuous.if_le continuous_const hg hmaxA continuous_const ?_
      intro z hz
      have hρ : rhoCoord (r₁f z) (r₂f z) = 0 := rhoCoord_eq_zero_of_le (le_of_eq hz)
      dsimp only [g, loopP2Apex]
      rw [hρ]
      exact Quot.sound (LoopP2Rel.apex _ _)
    refine hpiece.congr fun z => ?_
    dsimp only [loopP2CharFun, maxA, r₁f, r₂f]
    split_ifs with hle
    · rfl
    · push_neg at hle
      have hpos : 1 / 2 < aCoord (coneRadius X z.1.1) + aCoord (coneRadius X z.1.2) := by
        have ha1 := aCoord_nonneg (coneRadius X z.1.1)
        have ha2 := aCoord_nonneg (coneRadius X z.1.2)
        rcases le_total (aCoord (coneRadius X z.1.1)) (aCoord (coneRadius X z.1.2)) with h | h
        · rw [max_eq_right h] at hle; linarith
        · rw [max_eq_left h] at hle; linarith
      have hs_eq : sSafe z = sCoord (coneRadius X z.1.1) (coneRadius X z.1.2) := by
        apply Subtype.ext
        rw [sCoord_val_of_pos (by linarith)]
        change aCoord (coneRadius X z.1.2) / max (aCoord (coneRadius X z.1.1) + aCoord (coneRadius X z.1.2)) (1 / 2) = _
        rw [max_eq_left (le_of_lt hpos)]
      dsimp only [g, u₁, u₂, coneUnwrap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hs_eq]
      rfl
  exact (continuousOn_iff_continuous_restrict.mpr hcont_sub).continuousAt (hW.mem_nhds hmem)

private lemma continuousAt_loopP2CharFun_case3 (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {c₁ c₂ : Cone (LoopSpace Y y₀)}
    (h1 : (coneRadius (LoopSpace Y y₀) c₁ : ℝ) < 1 / 3)
    (h2 : (1 / 2 : ℝ) < (coneRadius (LoopSpace Y y₀) c₂ : ℝ)) :
    ContinuousAt (loopP2CharFun Y y₀) (c₁, c₂) := by
  let X := LoopSpace Y y₀
  let e := loopBasepoint y₀
  let W : Set (Cone X × Cone X) :=
    { c : Cone X | (coneRadius X c : ℝ) < 1 / 3 } ×ˢ coneOpenPos X (1 / 2)
  have hW : IsOpen W :=
    (isOpen_lt (continuous_subtype_val.comp (coneRadius X).continuous) continuous_const).prod
      (isOpen_coneOpenPos X (1 / 2))
  have hmem : (c₁, c₂) ∈ W := ⟨h1, h2⟩
  have hcont_sub : Continuous (fun z : ↥W => loopP2CharFun Y y₀ z.1) := by
    let u₂ : C(↥W, X × unitInterval) :=
      (coneUnwrap e (by norm_num : (0 : ℝ) < 1 / 2)).comp
        ⟨fun z => ⟨z.1.2, z.2.2⟩, Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    let r₂f : ↥W → unitInterval := fun z => coneRadius X z.1.2
    have hr₂ : Continuous r₂f := (coneRadius X).continuous.comp (continuous_snd.comp continuous_subtype_val)
    let g : ↥W → LoopP2 Y y₀ := fun z =>
      loopP2Inl Y y₀ (Quot.mk _ ((u₂ z).1, e, 1), rhoCoord 0 (r₂f z))
    have hg : Continuous g :=
      (loopP2Inl Y y₀).continuous.comp
        ((continuous_quot_mk.comp
          ((continuous_fst.comp u₂.continuous).prod_mk (continuous_const.prod_mk continuous_const))).prod_mk
          (continuous_rhoCoord.comp (continuous_const.prod_mk hr₂)))
    have hpiece : Continuous (fun z : ↥W =>
        if aCoord (r₂f z) ≤ 1 / 2 then loopP2Apex Y y₀ else g z) := by
      refine Continuous.if_le continuous_const hg (continuous_aCoord.comp hr₂) continuous_const ?_
      intro z hz
      have hρ : rhoCoord 0 (r₂f z) = 0 := by
        apply rhoCoord_eq_zero_of_le
        rw [aCoord_zero, max_eq_right (aCoord_nonneg _)]; exact le_of_eq hz
      dsimp only [g, loopP2Apex]
      rw [hρ]
      exact Quot.sound (LoopP2Rel.apex _ _)
    refine hpiece.congr fun z => ?_
    have ha1 : aCoord (coneRadius X z.1.1) = 0 := aCoord_eq_zero_of_le (le_of_lt z.2.1)
    have hmax : max (aCoord (coneRadius X z.1.1)) (aCoord (coneRadius X z.1.2)) =
        aCoord (coneRadius X z.1.2) := by
      rw [ha1, max_eq_right (aCoord_nonneg _)]
    dsimp only [loopP2CharFun, r₂f]
    rw [hmax]
    split_ifs with hle
    · rfl
    · push_neg at hle
      have hs1 : sCoord (coneRadius X z.1.1) (coneRadius X z.1.2) = 1 :=
        sCoord_eq_one_of_zero_left ha1 (by linarith)
      have hρeq : rhoCoord 0 (coneRadius X z.1.2) =
          rhoCoord (coneRadius X z.1.1) (coneRadius X z.1.2) := by
        apply Subtype.ext
        change max (2 * max (aCoord 0) (aCoord (coneRadius X z.1.2)) - 1) 0 =
          max (2 * max (aCoord (coneRadius X z.1.1)) (aCoord (coneRadius X z.1.2)) - 1) 0
        rw [aCoord_zero, ha1]
      dsimp only [g, u₂, coneUnwrap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hs1, hρeq]
      exact congrArg (fun j => loopP2Inl Y y₀ (j, rhoCoord (coneRadius X z.1.1) (coneRadius X z.1.2)))
        (Quot.sound (JoinRel.one _ e _))
  exact (continuousOn_iff_continuous_restrict.mpr hcont_sub).continuousAt (hW.mem_nhds hmem)

private lemma continuousAt_loopP2CharFun_case4 (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    {c₁ c₂ : Cone (LoopSpace Y y₀)}
    (h1 : (1 / 2 : ℝ) < (coneRadius (LoopSpace Y y₀) c₁ : ℝ))
    (h2 : (coneRadius (LoopSpace Y y₀) c₂ : ℝ) < 1 / 3) :
    ContinuousAt (loopP2CharFun Y y₀) (c₁, c₂) := by
  let X := LoopSpace Y y₀
  let e := loopBasepoint y₀
  let W : Set (Cone X × Cone X) :=
    coneOpenPos X (1 / 2) ×ˢ { c : Cone X | (coneRadius X c : ℝ) < 1 / 3 }
  have hW : IsOpen W :=
    (isOpen_coneOpenPos X (1 / 2)).prod
      (isOpen_lt (continuous_subtype_val.comp (coneRadius X).continuous) continuous_const)
  have hmem : (c₁, c₂) ∈ W := ⟨h1, h2⟩
  have hcont_sub : Continuous (fun z : ↥W => loopP2CharFun Y y₀ z.1) := by
    let u₁ : C(↥W, X × unitInterval) :=
      (coneUnwrap e (by norm_num : (0 : ℝ) < 1 / 2)).comp
        ⟨fun z => ⟨z.1.1, z.2.1⟩, Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _⟩
    let r₁f : ↥W → unitInterval := fun z => coneRadius X z.1.1
    have hr₁ : Continuous r₁f := (coneRadius X).continuous.comp (continuous_fst.comp continuous_subtype_val)
    let g : ↥W → LoopP2 Y y₀ := fun z =>
      loopP2Inl Y y₀ (Quot.mk _ (e, (u₁ z).1, 0), rhoCoord (r₁f z) 0)
    have hg : Continuous g :=
      (loopP2Inl Y y₀).continuous.comp
        ((continuous_quot_mk.comp
          (continuous_const.prod_mk ((continuous_fst.comp u₁.continuous).prod_mk continuous_const))).prod_mk
          (continuous_rhoCoord.comp (hr₁.prod_mk continuous_const)))
    have hpiece : Continuous (fun z : ↥W =>
        if aCoord (r₁f z) ≤ 1 / 2 then loopP2Apex Y y₀ else g z) := by
      refine Continuous.if_le continuous_const hg (continuous_aCoord.comp hr₁) continuous_const ?_
      intro z hz
      have hρ : rhoCoord (r₁f z) 0 = 0 := by
        apply rhoCoord_eq_zero_of_le
        rw [aCoord_zero, max_eq_left (aCoord_nonneg _)]; exact le_of_eq hz
      dsimp only [g, loopP2Apex]
      rw [hρ]
      exact Quot.sound (LoopP2Rel.apex _ _)
    refine hpiece.congr fun z => ?_
    have ha2 : aCoord (coneRadius X z.1.2) = 0 := aCoord_eq_zero_of_le (le_of_lt z.2.2)
    have hmax : max (aCoord (coneRadius X z.1.1)) (aCoord (coneRadius X z.1.2)) =
        aCoord (coneRadius X z.1.1) := by
      rw [ha2, max_eq_left (aCoord_nonneg _)]
    dsimp only [loopP2CharFun, r₁f]
    rw [hmax]
    split_ifs with hle
    · rfl
    · push_neg at hle
      have hs0 : sCoord (coneRadius X z.1.1) (coneRadius X z.1.2) = 0 :=
        sCoord_eq_zero_of_zero_right (by linarith) ha2
      have hρeq : rhoCoord (coneRadius X z.1.1) 0 =
          rhoCoord (coneRadius X z.1.1) (coneRadius X z.1.2) := by
        apply Subtype.ext
        change max (2 * max (aCoord (coneRadius X z.1.1)) (aCoord 0) - 1) 0 =
          max (2 * max (aCoord (coneRadius X z.1.1)) (aCoord (coneRadius X z.1.2)) - 1) 0
        rw [aCoord_zero, ha2]
      dsimp only [g, u₁, coneUnwrap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hs0, hρeq]
      exact congrArg (fun j => loopP2Inl Y y₀ (j, rhoCoord (coneRadius X z.1.1) (coneRadius X z.1.2)))
        (Quot.sound (JoinRel.zero e _ _))
  exact (continuousOn_iff_continuous_restrict.mpr hcont_sub).continuousAt (hW.mem_nhds hmem)

lemma continuous_loopP2CharFun (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Continuous (loopP2CharFun Y y₀) := by
  let X := LoopSpace Y y₀
  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨c₁, c₂⟩
  have hcover : ((coneRadius X c₁ : ℝ) < 2 / 3 ∧ (coneRadius X c₂ : ℝ) < 2 / 3) ∨
      ((1 / 4 : ℝ) < (coneRadius X c₁ : ℝ) ∧ (1 / 4 : ℝ) < (coneRadius X c₂ : ℝ)) ∨
      ((coneRadius X c₁ : ℝ) < 1 / 3 ∧ (1 / 2 : ℝ) < (coneRadius X c₂ : ℝ)) ∨
      ((1 / 2 : ℝ) < (coneRadius X c₁ : ℝ) ∧ (coneRadius X c₂ : ℝ) < 1 / 3) := by
    by_cases h1 : (coneRadius X c₁ : ℝ) < 2 / 3
    · by_cases h2 : (coneRadius X c₂ : ℝ) < 2 / 3
      · exact Or.inl ⟨h1, h2⟩
      · push_neg at h2
        by_cases h1' : (1 / 4 : ℝ) < (coneRadius X c₁ : ℝ)
        · exact Or.inr (Or.inl ⟨h1', by linarith⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · push_neg at h1
      by_cases h2' : (1 / 4 : ℝ) < (coneRadius X c₂ : ℝ)
      · exact Or.inr (Or.inl ⟨by linarith, h2'⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  rcases hcover with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact continuousAt_loopP2CharFun_case1 Y y₀ h1 h2
  · exact continuousAt_loopP2CharFun_case2 Y y₀ h1 h2
  · exact continuousAt_loopP2CharFun_case3 Y y₀ h1 h2
  · exact continuousAt_loopP2CharFun_case4 Y y₀ h1 h2

/-- The continuous characteristic map `Cone (ΩY) × Cone (ΩY) → LoopP2 Y y₀`. -/
def loopP2CharMap (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Cone (LoopSpace Y y₀) × Cone (LoopSpace Y y₀), LoopP2 Y y₀) where
  toFun := loopP2CharFun Y y₀
  continuous_toFun := continuous_loopP2CharFun Y y₀

lemma loopP2CharMap_mapsTo_lower (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Set.MapsTo (loopP2CharMap Y y₀)
      (coneBase (LoopSpace Y y₀) ×ˢ Set.univ) (loopP2OpenLower Y y₀) := by
  rintro ⟨c₁, c₂⟩ ⟨⟨γ₁, rfl⟩, _⟩
  have hr1 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (γ₁, 1)) = 1 := rfl
  have hmax : ¬ max (aCoord 1) (aCoord (coneRadius (LoopSpace Y y₀) c₂)) ≤ 1 / 2 := by
    rw [aCoord_one, max_eq_left (aCoord_le_one _)]; norm_num
  have hval : loopP2CharMap Y y₀ (Quot.mk (ConeRel _) (γ₁, 1), c₂) =
      loopP2Inr Y y₀ (loopHopfSwap Y y₀
        (Quot.mk _ ((coneUnwrapFun (loopBasepoint y₀) c₂).1, γ₁,
          sCoord 1 (coneRadius (LoopSpace Y y₀) c₂)))) := by
    change loopP2CharFun Y y₀ (Quot.mk (ConeRel _) (γ₁, 1), c₂) = _
    dsimp only [loopP2CharFun]
    rw [hr1, if_neg hmax, rhoCoord_one_left,
      coneUnwrapFun_mk_of_pos (loopBasepoint y₀) (by norm_num : (0 : ℝ) < (1 : unitInterval))]
    exact Quot.sound (LoopP2Rel.attach _)
  rw [hval]
  refine Or.inr ⟨_, rfl, ?_⟩
  dsimp only [Set.mem_setOf_eq, loopHopfSwap, ContinuousMap.coe_mk]
  change (sCoord 1 (coneRadius (LoopSpace Y y₀) c₂) : ℝ) < 2 / 3
  have ha2 := aCoord_nonneg (coneRadius (LoopSpace Y y₀) c₂)
  have ha2' := aCoord_le_one (coneRadius (LoopSpace Y y₀) c₂)
  rw [sCoord_val_of_pos (by rw [aCoord_one]; linarith), aCoord_one]
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma loopP2CharMap_mapsTo_upper (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Set.MapsTo (loopP2CharMap Y y₀)
      (Set.univ ×ˢ coneBase (LoopSpace Y y₀)) (loopP2OpenUpper Y y₀) := by
  rintro ⟨c₁, c₂⟩ ⟨_, ⟨γ₂, rfl⟩⟩
  have hr2 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (γ₂, 1)) = 1 := rfl
  have hmax : ¬ max (aCoord (coneRadius (LoopSpace Y y₀) c₁)) (aCoord 1) ≤ 1 / 2 := by
    rw [aCoord_one, max_eq_right (aCoord_le_one _)]; norm_num
  have hval : loopP2CharMap Y y₀ (c₁, Quot.mk (ConeRel _) (γ₂, 1)) =
      loopP2Inr Y y₀ (loopHopfSwap Y y₀
        (Quot.mk _ (γ₂, (coneUnwrapFun (loopBasepoint y₀) c₁).1,
          sCoord (coneRadius (LoopSpace Y y₀) c₁) 1))) := by
    change loopP2CharFun Y y₀ (c₁, Quot.mk (ConeRel _) (γ₂, 1)) = _
    dsimp only [loopP2CharFun]
    rw [hr2, if_neg hmax, rhoCoord_one_right,
      coneUnwrapFun_mk_of_pos (loopBasepoint y₀) (by norm_num : (0 : ℝ) < (1 : unitInterval))]
    exact Quot.sound (LoopP2Rel.attach _)
  rw [hval]
  refine Or.inr ⟨_, rfl, ?_⟩
  dsimp only [Set.mem_setOf_eq, loopHopfSwap, ContinuousMap.coe_mk]
  change (1 / 3 : ℝ) < (sCoord (coneRadius (LoopSpace Y y₀) c₁) 1 : ℝ)
  have ha1 := aCoord_nonneg (coneRadius (LoopSpace Y y₀) c₁)
  have ha1' := aCoord_le_one (coneRadius (LoopSpace Y y₀) c₁)
  rw [sCoord_val_of_pos (by rw [aCoord_one]; linarith), aCoord_one]
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- Left slice coordinate `r ↦ 1 / (a(r) + 1) ∈ [1/2, 1]`. -/
def sliceLCoord (r : unitInterval) : unitInterval :=
  ⟨1 / (aCoord r + 1),
    div_nonneg zero_le_one (by linarith [aCoord_nonneg r]),
    (div_le_one (by linarith [aCoord_nonneg r])).mpr (by linarith [aCoord_nonneg r])⟩

/-- Right slice coordinate `r ↦ a(r) / (1 + a(r)) ∈ [0, 1/2]`. -/
def sliceRCoord (r : unitInterval) : unitInterval :=
  ⟨aCoord r / (1 + aCoord r),
    div_nonneg (aCoord_nonneg r) (by linarith [aCoord_nonneg r]),
    (div_le_one (by linarith [aCoord_nonneg r])).mpr (by linarith [aCoord_nonneg r])⟩

/-- Explicit left slice `Cone (ΩY) → Σ(ΩY)` factoring `loopP2CharMap ∘ coneSliceL`. -/
def charSliceL (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Cone (LoopSpace Y y₀), Suspension (LoopSpace Y y₀)) where
  toFun := Quot.lift
    (fun p : LoopSpace Y y₀ × unitInterval =>
      Quot.mk (SuspRel (X := LoopSpace Y y₀))
        (loopMul Y y₀ (p.1, loopBasepoint y₀), sliceLCoord p.2))
    (fun _ _ h => by
      cases h with
      | zero γ₁ γ₂ =>
          have h1 : sliceLCoord 0 = 1 := by
            apply Subtype.ext; change 1 / (aCoord 0 + 1) = 1; rw [aCoord_zero]; norm_num
          dsimp only; rw [h1]; exact Quot.sound (SuspRel.one _ _))
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine ((loopMul Y y₀).continuous.comp (continuous_fst.prod_mk continuous_const)).prod_mk ?_
    refine Continuous.subtype_mk (continuous_const.div
      ((continuous_aCoord.comp continuous_snd).add continuous_const) fun p => ?_) _
    have := aCoord_nonneg p.2; dsimp only [Function.comp_apply]; linarith

/-- Explicit right slice `Cone (ΩY) → Σ(ΩY)` factoring `loopP2CharMap ∘ coneSliceR`. -/
def charSliceR (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Cone (LoopSpace Y y₀), Suspension (LoopSpace Y y₀)) where
  toFun := Quot.lift
    (fun p : LoopSpace Y y₀ × unitInterval =>
      Quot.mk (SuspRel (X := LoopSpace Y y₀))
        (loopMul Y y₀ (loopBasepoint y₀, p.1), sliceRCoord p.2))
    (fun _ _ h => by
      cases h with
      | zero γ₁ γ₂ =>
          have h0 : sliceRCoord 0 = 0 := by
            apply Subtype.ext; change aCoord 0 / (1 + aCoord 0) = 0; rw [aCoord_zero]; norm_num
          dsimp only; rw [h0]; exact Quot.sound (SuspRel.zero _ _))
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine ((loopMul Y y₀).continuous.comp (continuous_const.prod_mk continuous_fst)).prod_mk ?_
    refine Continuous.subtype_mk ((continuous_aCoord.comp continuous_snd).div
      (continuous_const.add (continuous_aCoord.comp continuous_snd)) fun p => ?_) _
    have := aCoord_nonneg p.2; dsimp only [Function.comp_apply]; linarith

lemma loopP2CharMap_comp_coneSliceL (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (loopP2CharMap Y y₀).comp (coneSliceL (loopBasepoint y₀)) =
      (loopP2Inr Y y₀).comp (charSliceL Y y₀) := by
  ext c
  induction c using Quot.ind with
  | _ p =>
      rcases p with ⟨γ, r⟩
      change loopP2CharFun Y y₀ (Quot.mk (ConeRel _) (γ, r), Quot.mk (ConeRel _) (loopBasepoint y₀, 1)) = _
      have hr1 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (γ, r)) = r := rfl
      have hr2 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (loopBasepoint y₀, 1)) = 1 := rfl
      have hmax : ¬ max (aCoord r) (aCoord 1) ≤ 1 / 2 := by
        rw [aCoord_one, max_eq_right (aCoord_le_one _)]; norm_num
      dsimp only [loopP2CharFun]
      rw [hr1, hr2, if_neg hmax, rhoCoord_one_right,
        coneUnwrapFun_mk_of_pos (loopBasepoint y₀) (by norm_num : (0 : ℝ) < (1 : unitInterval))]
      trans loopP2Inr Y y₀ (loopHopfSwap Y y₀
        (Quot.mk _ (loopBasepoint y₀, (coneUnwrapFun (loopBasepoint y₀) (Quot.mk (ConeRel _) (γ, r))).1,
          sCoord r 1)))
      · exact Quot.sound (LoopP2Rel.attach _)
      · have hs : sCoord r 1 = sliceLCoord r := by
          apply Subtype.ext
          rw [sCoord_val_of_pos (by rw [aCoord_one]; linarith [aCoord_nonneg r]), aCoord_one]
          rfl
        rw [hs]
        by_cases hr0 : r = 0
        · subst hr0
          have h1 : sliceLCoord 0 = 1 := by
            apply Subtype.ext; change 1 / (aCoord 0 + 1) = 1; rw [aCoord_zero]; norm_num
          dsimp only [charSliceL, ContinuousMap.comp_apply, ContinuousMap.coe_mk, loopHopfSwap]
          rw [h1]
          exact congrArg (loopP2Inr Y y₀) (Quot.sound (SuspRel.one _ _))
        · have hpos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_ne r.2.1 (by
            intro h; exact hr0 (Subtype.ext h.symm))
          rw [coneUnwrapFun_mk_of_pos (loopBasepoint y₀) hpos]
          rfl

lemma loopP2CharMap_comp_coneSliceR (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (loopP2CharMap Y y₀).comp (coneSliceR (loopBasepoint y₀)) =
      (loopP2Inr Y y₀).comp (charSliceR Y y₀) := by
  ext c
  induction c using Quot.ind with
  | _ p =>
      rcases p with ⟨γ, r⟩
      change loopP2CharFun Y y₀ (Quot.mk (ConeRel _) (loopBasepoint y₀, 1), Quot.mk (ConeRel _) (γ, r)) = _
      have hr1 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (loopBasepoint y₀, 1)) = 1 := rfl
      have hr2 : coneRadius (LoopSpace Y y₀) (Quot.mk (ConeRel _) (γ, r)) = r := rfl
      have hmax : ¬ max (aCoord 1) (aCoord r) ≤ 1 / 2 := by
        rw [aCoord_one, max_eq_left (aCoord_le_one _)]; norm_num
      dsimp only [loopP2CharFun]
      rw [hr1, hr2, if_neg hmax, rhoCoord_one_left,
        coneUnwrapFun_mk_of_pos (loopBasepoint y₀) (by norm_num : (0 : ℝ) < (1 : unitInterval))]
      trans loopP2Inr Y y₀ (loopHopfSwap Y y₀
        (Quot.mk _ ((coneUnwrapFun (loopBasepoint y₀) (Quot.mk (ConeRel _) (γ, r))).1,
          loopBasepoint y₀, sCoord 1 r)))
      · exact Quot.sound (LoopP2Rel.attach _)
      · have hs : sCoord 1 r = sliceRCoord r := by
          apply Subtype.ext
          rw [sCoord_val_of_pos (by rw [aCoord_one]; linarith [aCoord_nonneg r]), aCoord_one]
          rfl
        rw [hs]
        by_cases hr0 : r = 0
        · subst hr0
          have h0 : sliceRCoord 0 = 0 := by
            apply Subtype.ext; change aCoord 0 / (1 + aCoord 0) = 0; rw [aCoord_zero]; norm_num
          dsimp only [charSliceR, ContinuousMap.comp_apply, ContinuousMap.coe_mk, loopHopfSwap]
          rw [h0]
          exact congrArg (loopP2Inr Y y₀) (Quot.sound (SuspRel.zero _ _))
        · have hpos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_ne r.2.1 (by
            intro h; exact hr0 (Subtype.ext h.symm))
          rw [coneUnwrapFun_mk_of_pos (loopBasepoint y₀) hpos]
          rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.CharMap

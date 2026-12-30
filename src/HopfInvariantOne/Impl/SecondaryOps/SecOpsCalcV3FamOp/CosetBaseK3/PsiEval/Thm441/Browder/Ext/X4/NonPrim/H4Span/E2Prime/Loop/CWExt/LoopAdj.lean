import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps

/-!
# Basepoint Adjustment, Loop-Suspension Homotopy, and Homotopy-Fiber Lifting on `S³`

Provides four general homotopy lemmas used to classify `ker(u₃^*) ⊆ π₃(E'_2)`:
1. `adjustBasepoint_sphere3`: in a path-connected space `B`, any `g : S³ → B` is freely homotopic
   to a pointed map `g' : S³ → B` with `g' (northPole 3) = b₀`.
2. `sphereSum_homotopic_const_of_free_homotopy`: if `LoopSpace B b₀` is path-connected and two
   pointed maps `h, g : S³ → B` are freely homotopic, then `sphereSum b₀ h g` is nullhomotopic.
3. `loop_homotopic_of_adj_homotopic`: if `LoopSpace K k₀` is path-connected and two maps
   `l₁, l₂ : S³ → Ω(K, k₀)` have freely homotopic adjoints `ΣS³ → K`, then `l₁` and `l₂` are
   homotopic.
4. `homotopyFiber_lift_nullhomotopic`: if `p ∘ f : S³ → B` is homotopic to `const x₀`, then `f`
   is homotopic to `homotopyFiberIncl k x₀ ∘ l` for some `l : S³ → Ω(K, k x₀)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps

noncomputable section

private def clampUnit (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left 0 _, max_le zero_le_one (min_le_left 1 r)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnit_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (clampUnit r : ℝ) = r := by
  simp only [clampUnit, min_eq_right h1, max_eq_right h0]

private lemma clampUnit_zero : clampUnit 0 = 0 := by
  apply Subtype.ext; exact clampUnit_of_mem le_rfl zero_le_one

private lemma clampUnit_one : clampUnit 1 = 1 := by
  apply Subtype.ext; exact clampUnit_of_mem zero_le_one le_rfl

/-- In a path-connected space `B`, every map `g : S³ → B` is freely homotopic to a pointed map
`g'` with `g' (northPole 3) = b₀`. -/
lemma adjustBasepoint_sphere3 {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    (b₀ : B) (g : C(Sphere 3, B)) :
    ∃ g' : C(Sphere 3, B), g' (northPole 3) = b₀ ∧ ContinuousMap.Homotopic g' g := by
  let γ : Path (g (northPole 3)) b₀ := (PathConnectedSpace.joined (g (northPole 3)) b₀).somePath
  have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
    (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
  let g' : C(Sphere 3, B) :=
    ⟨fun x => if x.1 (Fin.last 3) ≤ 0 then g (collapseLower x) else γ (clampUnit (x.1 (Fin.last 3))),
      Continuous.if_le (g.continuous.comp collapseLower.continuous)
        (γ.continuous.comp (continuous_clampUnit.comp hz)) hz continuous_const (fun x hx => by
          rw [collapseLower_of_ge (by linarith), hx, clampUnit_zero, γ.source])⟩
  have hg'_np : g' (northPole 3) = b₀ := by
    have hnp : (northPole 3).1 (Fin.last 3) = 1 := by rw [northPole_apply]; simp
    have hnot : ¬ ((northPole 3).1 (Fin.last 3) ≤ 0) := by linarith
    change (if (northPole 3).1 (Fin.last 3) ≤ 0 then _ else γ (clampUnit ((northPole 3).1 (Fin.last 3)))) = b₀
    rw [if_neg hnot, hnp, clampUnit_one, γ.target]
  have hH1 : ContinuousMap.Homotopic g' (g.comp collapseLower) := ⟨{
    toContinuousMap :=
      ⟨fun tx =>
        if tx.2.1 (Fin.last 3) ≤ 0 then g (collapseLower tx.2)
        else γ (clampUnit ((1 - (tx.1 : ℝ)) * tx.2.1 (Fin.last 3))),
        Continuous.if_le
          (g.continuous.comp (collapseLower.continuous.comp continuous_snd))
          (γ.continuous.comp (continuous_clampUnit.comp
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (hz.comp continuous_snd))))
          (hz.comp continuous_snd) continuous_const (fun tx hx => by
            rw [collapseLower_of_ge (by linarith), hx, mul_zero, clampUnit_zero, γ.source])⟩
    map_zero_left := fun x => by
      change (if x.1 (Fin.last 3) ≤ 0 then g (collapseLower x)
        else γ (clampUnit ((1 - (0 : ℝ)) * x.1 (Fin.last 3)))) = g' x
      simp only [sub_zero, one_mul]; rfl
    map_one_left := fun x => by
      change (if x.1 (Fin.last 3) ≤ 0 then g (collapseLower x)
        else γ (clampUnit ((1 - (1 : ℝ)) * x.1 (Fin.last 3)))) = g (collapseLower x)
      by_cases hx : x.1 (Fin.last 3) ≤ 0
      · rw [if_pos hx]
      · rw [if_neg hx, sub_self, zero_mul, clampUnit_zero, γ.source,
          collapseLower_of_ge (by linarith)] }⟩
  have hH2 : ContinuousMap.Homotopic (g.comp collapseLower) g := by
    obtain ⟨K⟩ := collapseLower_homotopic_id
    exact ⟨{
      toContinuousMap := g.comp K.toContinuousMap
      map_zero_left := fun x => congrArg g (K.map_zero_left x)
      map_one_left := fun x => congrArg g (K.map_one_left x) }⟩
  exact ⟨g', hg'_np, hH1.trans hH2⟩

private lemma sphereSum_congr_left {B : Type} [TopologicalSpace B] (b₀ : B)
    {α₁ α₂ β : C(Sphere 3, B)} (hα₁ : α₁ (northPole 3) = b₀) (hα₂ : α₂ (northPole 3) = b₀)
    (hβ : β (northPole 3) = b₀) (H : α₁.Homotopy α₂)
    (hH_np : ∀ t : unitInterval, H (t, northPole 3) = b₀) :
    ContinuousMap.Homotopic (sphereSum b₀ α₁ β hα₁ hβ) (sphereSum b₀ α₂ β hα₂ hβ) := by
  have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
    (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
  let Hraw : ContinuousMap.Homotopy (sphereSumRaw b₀ α₁ β hα₁ hβ) (sphereSumRaw b₀ α₂ β hα₂ hβ) :=
    { toContinuousMap :=
        ⟨fun tx =>
          if tx.2.1 (Fin.last 3) ≤ 0 then H (tx.1, collapseLower tx.2) else β (collapseUpper tx.2),
          Continuous.if_le
            (H.continuous.comp (continuous_fst.prod_mk (collapseLower.continuous.comp continuous_snd)))
            (β.continuous.comp (collapseUpper.continuous.comp continuous_snd))
            (hz.comp continuous_snd) continuous_const (fun tx hx => by
              rw [collapseLower_of_ge (by linarith), collapseUpper_of_le (by linarith),
                hH_np tx.1, hβ])⟩
      map_zero_left := fun x => by
        change (if x.1 (Fin.last 3) ≤ 0 then H (0, collapseLower x) else β (collapseUpper x)) =
          (if x.1 (Fin.last 3) ≤ 0 then α₁ (collapseLower x) else β (collapseUpper x))
        split_ifs
        · exact H.map_zero_left (collapseLower x)
        · rfl
      map_one_left := fun x => by
        change (if x.1 (Fin.last 3) ≤ 0 then H (1, collapseLower x) else β (collapseUpper x)) =
          (if x.1 (Fin.last 3) ≤ 0 then α₂ (collapseLower x) else β (collapseUpper x))
        split_ifs
        · exact H.map_one_left (collapseLower x)
        · rfl }
  exact ⟨{
    toContinuousMap := Hraw.toContinuousMap.comp
      ((ContinuousMap.id unitInterval).prodMap (swapCoord03 : C(Sphere 3, Sphere 3)))
    map_zero_left := fun x => Hraw.map_zero_left (swapCoord03 x)
    map_one_left := fun x => Hraw.map_one_left (swapCoord03 x) }⟩

/-- If `Ω(B, b₀)` is path-connected and two pointed maps `h, g : S³ → B` are freely homotopic,
then `sphereSum b₀ h g` is nullhomotopic. -/
lemma sphereSum_homotopic_const_of_free_homotopy {B : Type} [TopologicalSpace B] (b₀ : B)
    [PathConnectedSpace (LoopSpace B b₀)]
    (h g : C(Sphere 3, B)) (hh : h (northPole 3) = b₀) (hg : g (northPole 3) = b₀)
    (hfree : ContinuousMap.Homotopic h g) :
    ContinuousMap.Homotopic (sphereSum b₀ h g hh hg) (ContinuousMap.const (Sphere 3) b₀) := by
  obtain ⟨H⟩ := hfree
  let ω : LoopSpace B b₀ :=
    ⟨⟨fun t => H (t, northPole 3), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩,
      (H.map_zero_left (northPole 3)).trans hh,
      (H.map_one_left (northPole 3)).trans hg⟩
  let ω₀ : LoopSpace B b₀ := ⟨ContinuousMap.const unitInterval b₀, rfl, rfl⟩
  let P : Path ω ω₀ := (PathConnectedSpace.joined ω ω₀).somePath
  have hP_eval : Continuous (fun st : unitInterval × unitInterval => (P st.1).1 st.2) :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (P.continuous.comp continuous_fst)).prod_mk continuous_snd)
  have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
    (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
  have hhc : (h.comp collapseLower) (northPole 3) = b₀ := by
    change h (collapseLower (northPole 3)) = b₀
    rw [collapseLower_of_ge (by rw [northPole_apply]; simp; norm_num), hh]
  have hgc : (g.comp collapseLower) (northPole 3) = b₀ := by
    change g (collapseLower (northPole 3)) = b₀
    rw [collapseLower_of_ge (by rw [northPole_apply]; simp; norm_num), hg]
  let Hpt : ContinuousMap.Homotopy (h.comp collapseLower) (g.comp collapseLower) :=
    { toContinuousMap :=
        ⟨fun tx =>
          if tx.2.1 (Fin.last 3) ≤ 0 then H (tx.1, collapseLower tx.2)
          else (P (clampUnit (tx.2.1 (Fin.last 3)))).1 tx.1,
          Continuous.if_le
            (H.continuous.comp (continuous_fst.prod_mk (collapseLower.continuous.comp continuous_snd)))
            (hP_eval.comp ((continuous_clampUnit.comp (hz.comp continuous_snd)).prod_mk continuous_fst))
            (hz.comp continuous_snd) continuous_const (fun tx hx => by
              rw [collapseLower_of_ge (by linarith), hx, clampUnit_zero, P.source]; rfl)⟩
      map_zero_left := fun x => by
        change (if x.1 (Fin.last 3) ≤ 0 then H (0, collapseLower x)
          else (P (clampUnit (x.1 (Fin.last 3)))).1 0) = h (collapseLower x)
        by_cases hx : x.1 (Fin.last 3) ≤ 0
        · rw [if_pos hx]; exact H.map_zero_left (collapseLower x)
        · rw [if_neg hx, (P (clampUnit (x.1 (Fin.last 3)))).2.1,
            collapseLower_of_ge (by linarith), hh]
      map_one_left := fun x => by
        change (if x.1 (Fin.last 3) ≤ 0 then H (1, collapseLower x)
          else (P (clampUnit (x.1 (Fin.last 3)))).1 1) = g (collapseLower x)
        by_cases hx : x.1 (Fin.last 3) ≤ 0
        · rw [if_pos hx]; exact H.map_one_left (collapseLower x)
        · rw [if_neg hx, (P (clampUnit (x.1 (Fin.last 3)))).2.2,
            collapseLower_of_ge (by linarith), hg] }
  have hHpt_np : ∀ t : unitInterval, Hpt (t, northPole 3) = b₀ := fun t => by
    have hnp : (northPole 3).1 (Fin.last 3) = 1 := by rw [northPole_apply]; simp
    have hnot : ¬ ((northPole 3).1 (Fin.last 3) ≤ 0) := by linarith
    change (if (northPole 3).1 (Fin.last 3) ≤ 0 then _ else _) = b₀
    rw [if_neg hnot, hnp, clampUnit_one, P.target]; rfl
  obtain ⟨K, hK_np⟩ := collapseLower_pointed_homotopy
  have hstep1 : ContinuousMap.Homotopic (sphereSum b₀ h g hh hg)
      (sphereSum b₀ (h.comp collapseLower) g hhc hg) :=
    (sphereSum_congr_left b₀ hhc hh hg
      { toContinuousMap := h.comp K.toContinuousMap
        map_zero_left := fun x => congrArg h (K.map_zero_left x)
        map_one_left := fun x => congrArg h (K.map_one_left x) }
      (fun t => by change h (K (t, northPole 3)) = b₀; rw [hK_np t, hh])).symm
  have hstep2 : ContinuousMap.Homotopic (sphereSum b₀ (h.comp collapseLower) g hhc hg)
      (sphereSum b₀ (g.comp collapseLower) g hgc hg) :=
    sphereSum_congr_left b₀ hhc hgc hg Hpt hHpt_np
  have hstep3 : ContinuousMap.Homotopic (sphereSum b₀ (g.comp collapseLower) g hgc hg)
      (sphereSum b₀ g g hg hg) :=
    sphereSum_congr_left b₀ hgc hg hg
      { toContinuousMap := g.comp K.toContinuousMap
        map_zero_left := fun x => congrArg g (K.map_zero_left x)
        map_one_left := fun x => congrArg g (K.map_one_left x) }
      (fun t => by change g (K (t, northPole 3)) = b₀; rw [hK_np t, hg])
  exact (hstep1.trans hstep2).trans (hstep3.trans (sphereSum_self_nullhomotopic b₀ g hg))

/-! ### Loop-suspension homotopy injectivity when `Ω(K, k₀)` is path-connected -/

private def triConcat {K : Type} [TopologicalSpace K] (k₀ : K)
    (a b c : C(unitInterval, K)) (ha0 : a 0 = k₀) (hab : a 1 = b 0)
    (hbc : b 1 = c 0) (hc1 : c 1 = k₀) : LoopSpace K k₀ :=
  ⟨⟨fun u =>
      if (u : ℝ) ≤ 1 / 3 then a (clampUnit (3 * (u : ℝ)))
      else if (u : ℝ) ≤ 2 / 3 then b (clampUnit (3 * (u : ℝ) - 1))
      else c (clampUnit (3 * (u : ℝ) - 2)),
    by
      have hu : Continuous (fun u : unitInterval => (u : ℝ)) := continuous_subtype_val
      refine Continuous.if_le
        (a.continuous.comp (continuous_clampUnit.comp (continuous_const.mul hu)))
        (Continuous.if_le
          (b.continuous.comp (continuous_clampUnit.comp ((continuous_const.mul hu).sub continuous_const)))
          (c.continuous.comp (continuous_clampUnit.comp ((continuous_const.mul hu).sub continuous_const)))
          hu continuous_const (fun u h2 => by
            have h1 : (3 : ℝ) * (u : ℝ) - 1 = 1 := by linarith
            have h0 : (3 : ℝ) * (u : ℝ) - 2 = 0 := by linarith
            rw [h1, h0, clampUnit_one, clampUnit_zero, hbc]))
        hu continuous_const (fun u h1 => by
          have hle : (u : ℝ) ≤ 2 / 3 := by linarith
          rw [if_pos hle]
          have ha1 : (3 : ℝ) * (u : ℝ) = 1 := by linarith
          rw [ha1, sub_self, clampUnit_one, clampUnit_zero, hab])⟩,
    by
      change (if ((0 : unitInterval) : ℝ) ≤ 1 / 3 then _ else _) = k₀
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      rw [if_pos h0]; simp only [Set.Icc.coe_zero, mul_zero, clampUnit_zero, ha0],
    by
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 3 then _ else _) = k₀
      have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 3) := by norm_num
      have h2 : ¬ (((1 : unitInterval) : ℝ) ≤ 2 / 3) := by norm_num
      rw [if_neg h1, if_neg h2]; simp only [Set.Icc.coe_one, mul_one]
      have : (3 : ℝ) - 2 = 1 := by norm_num
      rw [this, clampUnit_one, hc1]⟩

private lemma continuous_triConcat {X K : Type} [TopologicalSpace X] [TopologicalSpace K] (k₀ : K)
    (a b c : X → C(unitInterval, K))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ha0 : ∀ x, a x 0 = k₀) (hab : ∀ x, a x 1 = b x 0)
    (hbc : ∀ x, b x 1 = c x 0) (hc1 : ∀ x, c x 1 = k₀) :
    Continuous (fun x => triConcat k₀ (a x) (b x) (c x) (ha0 x) (hab x) (hbc x) (hc1 x)) := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hu : Continuous (fun xu : X × unitInterval => (xu.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le
    (ContinuousEval.continuous_eval.comp
      ((ha.comp continuous_fst).prod_mk (continuous_clampUnit.comp (continuous_const.mul hu))))
    (Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((hb.comp continuous_fst).prod_mk
          (continuous_clampUnit.comp ((continuous_const.mul hu).sub continuous_const))))
      (ContinuousEval.continuous_eval.comp
        ((hc.comp continuous_fst).prod_mk
          (continuous_clampUnit.comp ((continuous_const.mul hu).sub continuous_const))))
      hu continuous_const (fun xu h2 => by
        have h1 : (3 : ℝ) * (xu.2 : ℝ) - 1 = 1 := by linarith
        have h0 : (3 : ℝ) * (xu.2 : ℝ) - 2 = 0 := by linarith
        rw [h1, h0, clampUnit_one, clampUnit_zero, hbc xu.1]))
    hu continuous_const (fun xu h1 => by
      have hle : (xu.2 : ℝ) ≤ 2 / 3 := by linarith
      rw [if_pos hle]
      have ha1 : (3 : ℝ) * (xu.2 : ℝ) = 1 := by linarith
      rw [ha1, sub_self, clampUnit_one, clampUnit_zero, hab xu.1])

private lemma loop_homotopic_pad {X K : Type} [TopologicalSpace X] [TopologicalSpace K] (k₀ : K)
    (l : C(X, LoopSpace K k₀)) :
    ContinuousMap.Homotopic l
      ⟨fun x => triConcat k₀ (ContinuousMap.const _ k₀) (l x).1 (ContinuousMap.const _ k₀)
        rfl (l x).2.1.symm (l x).2.2 rfl,
        continuous_triConcat k₀ (fun _ => ContinuousMap.const _ k₀) (fun x => (l x).1)
          (fun _ => ContinuousMap.const _ k₀) continuous_const
          (continuous_subtype_val.comp l.continuous) continuous_const
          (fun _ => rfl) (fun x => (l x).2.1.symm) (fun x => (l x).2.2) (fun _ => rfl)⟩ := by
  let reparam : unitInterval × unitInterval → unitInterval := fun tu =>
    clampUnit ((1 + 2 * (tu.1 : ℝ)) * (tu.2 : ℝ) - (tu.1 : ℝ))
  have hrep : Continuous reparam :=
    continuous_clampUnit.comp
      (((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).sub (continuous_subtype_val.comp continuous_fst))
  refine ⟨{
    toContinuousMap :=
      ⟨fun tx =>
        ⟨⟨fun u => (l tx.2).1 (reparam (tx.1, u)),
          (l tx.2).1.continuous.comp (hrep.comp (continuous_const.prod_mk continuous_id))⟩,
          by
            have h0 : reparam (tx.1, 0) = 0 := by
              apply Subtype.ext
              simp only [reparam, clampUnit, Set.Icc.coe_zero, mul_zero, zero_sub]
              exact max_eq_left (min_le_of_right_le (by linarith [tx.1.2.1]))
            change (l tx.2).1 (reparam (tx.1, 0)) = k₀; rw [h0]; exact (l tx.2).2.1,
          by
            have h1 : reparam (tx.1, 1) = 1 := by
              apply Subtype.ext; simp only [reparam, clampUnit, Set.Icc.coe_one, mul_one]
              have : 1 + 2 * (tx.1 : ℝ) - (tx.1 : ℝ) ≥ 1 := by linarith [tx.1.2.1]
              rw [min_eq_left this, max_eq_right zero_le_one]
            change (l tx.2).1 (reparam (tx.1, 1)) = k₀; rw [h1]; exact (l tx.2).2.2⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (l.continuous.comp (continuous_snd.comp continuous_fst))).prod_mk
              (hrep.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))⟩
    map_zero_left := fun x => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (l x).1 (reparam (0, u)) = (l x).1 u
      congr 1; apply Subtype.ext
      simp only [reparam, Set.Icc.coe_zero, mul_zero, add_zero, one_mul, sub_zero]
      exact clampUnit_of_mem u.2.1 u.2.2
    map_one_left := fun x => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (l x).1 (reparam (1, u)) = _
      have hr : reparam (1, u) = clampUnit (3 * (u : ℝ) - 1) := by
        apply Subtype.ext; simp only [reparam, Set.Icc.coe_one]; congr 1; ring
      rw [hr]
      change (l x).1 (clampUnit (3 * (u : ℝ) - 1)) =
        if (u : ℝ) ≤ 1 / 3 then k₀
        else if (u : ℝ) ≤ 2 / 3 then (l x).1 (clampUnit (3 * (u : ℝ) - 1))
        else k₀
      split_ifs with h1 h2
      · have h0 : clampUnit (3 * (u : ℝ) - 1) = 0 := by
          apply Subtype.ext; simp only [clampUnit, Set.Icc.coe_zero,
            max_eq_left (min_le_of_right_le (by linarith : 3 * (u : ℝ) - 1 ≤ 0))]
        rw [h0]; exact (l x).2.1
      · rfl
      · have h1' : clampUnit (3 * (u : ℝ) - 1) = 1 := by
          apply Subtype.ext; simp only [clampUnit, Set.Icc.coe_one]
          rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 * (u : ℝ) - 1), max_eq_right zero_le_one]
        rw [h1']; exact (l x).2.2 }⟩

/-- If `Ω(K, k₀)` is path-connected and two maps `l₁, l₂ : S³ → Ω(K, k₀)` have freely homotopic
adjoints `ΣS³ → K`, then `l₁` and `l₂` are homotopic. -/
lemma loop_homotopic_of_adj_homotopic {K : Type} [TopologicalSpace K] (k₀ : K)
    [PathConnectedSpace (LoopSpace K k₀)]
    (l₁ l₂ : C(Sphere 3, LoopSpace K k₀))
    (hH : ContinuousMap.Homotopic
      ((evalLoop K k₀).comp (suspMap l₁)) ((evalLoop K k₀).comp (suspMap l₂))) :
    ContinuousMap.Homotopic l₁ l₂ := by
  obtain ⟨H⟩ := hH
  have heval : ∀ (l : C(Sphere 3, LoopSpace K k₀)) (s : Sphere 3) (u : unitInterval),
      ((evalLoop K k₀).comp (suspMap l)) (Quot.mk (SuspRel (X := Sphere 3)) (s, u)) = (l s).1 u :=
    fun l s u => by dsimp only [ContinuousMap.comp_apply, evalLoop, suspMap, ContinuousMap.coe_mk]
  let q0 : Suspension (Sphere 3) := Quot.mk (SuspRel (X := Sphere 3)) (northPole 3, 0)
  let q1 : Suspension (Sphere 3) := Quot.mk (SuspRel (X := Sphere 3)) (northPole 3, 1)
  let p₀ : LoopSpace K k₀ :=
    ⟨⟨fun t => H (t, q0), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩,
      (H.map_zero_left q0).trans ((heval l₁ (northPole 3) 0).trans (l₁ (northPole 3)).2.1),
      (H.map_one_left q0).trans ((heval l₂ (northPole 3) 0).trans (l₂ (northPole 3)).2.1)⟩
  let p₁ : LoopSpace K k₀ :=
    ⟨⟨fun t => H (t, q1), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩,
      (H.map_zero_left q1).trans ((heval l₁ (northPole 3) 1).trans (l₁ (northPole 3)).2.2),
      (H.map_one_left q1).trans ((heval l₂ (northPole 3) 1).trans (l₂ (northPole 3)).2.2)⟩
  let p₁rev : LoopSpace K k₀ :=
    ⟨⟨fun t => p₁.1 (unitInterval.symm t), p₁.1.continuous.comp unitInterval.continuous_symm⟩,
      by change p₁.1 (unitInterval.symm 0) = k₀; rw [unitInterval.symm_zero]; exact p₁.2.2,
      by change p₁.1 (unitInterval.symm 1) = k₀; rw [unitInterval.symm_one]; exact p₁.2.1⟩
  let loop0 : LoopSpace K k₀ := ⟨ContinuousMap.const unitInterval k₀, rfl, rfl⟩
  let aH : unitInterval × Sphere 3 → C(unitInterval, K) := fun ts =>
    ⟨fun u => p₀.1 (clampUnit ((ts.1 : ℝ) * (u : ℝ))),
      p₀.1.continuous.comp (continuous_clampUnit.comp (continuous_const.mul continuous_subtype_val))⟩
  let bH : unitInterval × Sphere 3 → C(unitInterval, K) := fun ts =>
    ⟨fun u => H (ts.1, Quot.mk (SuspRel (X := Sphere 3)) (ts.2, u)),
      H.continuous.comp (continuous_const.prod_mk (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id)))⟩
  let cH : unitInterval × Sphere 3 → C(unitInterval, K) := fun ts =>
    ⟨fun u => p₁.1 (clampUnit ((ts.1 : ℝ) * (1 - (u : ℝ)))),
      p₁.1.continuous.comp (continuous_clampUnit.comp
        (continuous_const.mul (continuous_const.sub continuous_subtype_val)))⟩
  have haH : Continuous aH := ContinuousMap.continuous_of_continuous_uncurry _ <|
    p₀.1.continuous.comp (continuous_clampUnit.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)))
  have hbH : Continuous bH := ContinuousMap.continuous_of_continuous_uncurry _ <|
    H.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
      (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
  have hcH : Continuous cH := ContinuousMap.continuous_of_continuous_uncurry _ <|
    p₁.1.continuous.comp (continuous_clampUnit.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))
  have hmid_cont : Continuous (fun ts : unitInterval × Sphere 3 =>
      triConcat k₀ (aH ts) (bH ts) (cH ts)
        (by change p₀.1 (clampUnit ((ts.1 : ℝ) * 0)) = k₀; rw [mul_zero, clampUnit_zero]; exact p₀.2.1)
        (by
          change p₀.1 (clampUnit ((ts.1 : ℝ) * 1)) = H (ts.1, Quot.mk (SuspRel (X := Sphere 3)) (ts.2, 0))
          rw [mul_one, show clampUnit (ts.1 : ℝ) = ts.1 from Subtype.ext (clampUnit_of_mem ts.1.2.1 ts.1.2.2)]
          exact congrArg (fun z => H (ts.1, z)) (Quot.sound (SuspRel.zero (northPole 3) ts.2)))
        (by
          change H (ts.1, Quot.mk (SuspRel (X := Sphere 3)) (ts.2, 1)) = p₁.1 (clampUnit ((ts.1 : ℝ) * (1 - 0)))
          rw [sub_zero, mul_one, show clampUnit (ts.1 : ℝ) = ts.1 from Subtype.ext (clampUnit_of_mem ts.1.2.1 ts.1.2.2)]
          exact congrArg (fun z => H (ts.1, z)) (Quot.sound (SuspRel.one ts.2 (northPole 3))))
        (by
          change p₁.1 (clampUnit ((ts.1 : ℝ) * (1 - 1))) = k₀
          rw [sub_self, mul_zero, clampUnit_zero]; exact p₁.2.1)) :=
    continuous_triConcat k₀ aH bH cH haH hbH hcH _ _ _ _
  let l₁_pad : C(Sphere 3, LoopSpace K k₀) :=
    ⟨fun x => triConcat k₀ (ContinuousMap.const _ k₀) (l₁ x).1 (ContinuousMap.const _ k₀)
      rfl (l₁ x).2.1.symm (l₁ x).2.2 rfl,
      continuous_triConcat k₀
        (fun _ => ContinuousMap.const _ k₀) (fun x => (l₁ x).1) (fun _ => ContinuousMap.const _ k₀)
        continuous_const (continuous_subtype_val.comp l₁.continuous) continuous_const
        (fun _ => rfl) (fun x => (l₁ x).2.1.symm) (fun x => (l₁ x).2.2) (fun _ => rfl)⟩
  let l₂_conj : C(Sphere 3, LoopSpace K k₀) :=
    ⟨fun x => triConcat k₀ p₀.1 (l₂ x).1 p₁rev.1 p₀.2.1
        (p₀.2.2.trans (l₂ x).2.1.symm) ((l₂ x).2.2.trans p₁rev.2.1.symm) p₁rev.2.2,
      continuous_triConcat k₀
        (fun _ => p₀.1) (fun x => (l₂ x).1) (fun _ => p₁rev.1)
        continuous_const (continuous_subtype_val.comp l₂.continuous) continuous_const
        (fun _ => p₀.2.1) (fun x => p₀.2.2.trans (l₂ x).2.1.symm)
        (fun x => (l₂ x).2.2.trans p₁rev.2.1.symm) (fun _ => p₁rev.2.2)⟩
  let l₂_pad : C(Sphere 3, LoopSpace K k₀) :=
    ⟨fun x => triConcat k₀ (ContinuousMap.const _ k₀) (l₂ x).1 (ContinuousMap.const _ k₀)
      rfl (l₂ x).2.1.symm (l₂ x).2.2 rfl,
      continuous_triConcat k₀
        (fun _ => ContinuousMap.const _ k₀) (fun x => (l₂ x).1) (fun _ => ContinuousMap.const _ k₀)
        continuous_const (continuous_subtype_val.comp l₂.continuous) continuous_const
        (fun _ => rfl) (fun x => (l₂ x).2.1.symm) (fun x => (l₂ x).2.2) (fun _ => rfl)⟩
  have hstep_mid : ContinuousMap.Homotopic l₁_pad l₂_conj := ⟨{
    toContinuousMap := ⟨_, hmid_cont⟩
    map_zero_left := fun s => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (if (u : ℝ) ≤ 1 / 3 then p₀.1 (clampUnit (0 * (clampUnit (3 * (u : ℝ)) : ℝ)))
        else if (u : ℝ) ≤ 2 / 3 then H (0, Quot.mk SuspRel (s, clampUnit (3 * (u : ℝ) - 1)))
        else p₁.1 (clampUnit (0 * (1 - (clampUnit (3 * (u : ℝ) - 2) : ℝ))))) =
        (if (u : ℝ) ≤ 1 / 3 then k₀
        else if (u : ℝ) ≤ 2 / 3 then (l₁ s).1 (clampUnit (3 * (u : ℝ) - 1))
        else k₀)
      split_ifs
      · rw [zero_mul, clampUnit_zero]; exact p₀.2.1
      · exact (H.map_zero_left (Quot.mk SuspRel (s, clampUnit (3 * (u : ℝ) - 1)))).trans (heval l₁ s _)
      · rw [zero_mul, clampUnit_zero]; exact p₁.2.1
    map_one_left := fun s => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (if (u : ℝ) ≤ 1 / 3 then p₀.1 (clampUnit (1 * (clampUnit (3 * (u : ℝ)) : ℝ)))
        else if (u : ℝ) ≤ 2 / 3 then H (1, Quot.mk SuspRel (s, clampUnit (3 * (u : ℝ) - 1)))
        else p₁.1 (clampUnit (1 * (1 - (clampUnit (3 * (u : ℝ) - 2) : ℝ))))) =
        (if (u : ℝ) ≤ 1 / 3 then p₀.1 (clampUnit (3 * (u : ℝ)))
        else if (u : ℝ) ≤ 2 / 3 then (l₂ s).1 (clampUnit (3 * (u : ℝ) - 1))
        else p₁.1 (unitInterval.symm (clampUnit (3 * (u : ℝ) - 2))))
      split_ifs
      · rw [one_mul]; congr 1; apply Subtype.ext
        exact clampUnit_of_mem (clampUnit _).2.1 (clampUnit _).2.2
      · exact (H.map_one_left (Quot.mk SuspRel (s, clampUnit (3 * (u : ℝ) - 1)))).trans (heval l₂ s _)
      · rw [one_mul]; congr 1; apply Subtype.ext
        exact clampUnit_of_mem (sub_nonneg.mpr (clampUnit _).2.2)
          (sub_le_self 1 (clampUnit _).2.1) }⟩
  -- Contract `p₀` and `p₁rev` to `loop0` using `PathConnectedSpace (LoopSpace K k₀)`
  let P₀ : Path p₀ loop0 := (PathConnectedSpace.joined p₀ loop0).somePath
  let P₁ : Path p₁rev loop0 := (PathConnectedSpace.joined p₁rev loop0).somePath
  have hstep_unconj : ContinuousMap.Homotopic l₂_conj l₂_pad := ⟨{
    toContinuousMap :=
      ⟨fun ts => triConcat k₀ (P₀ ts.1).1 (l₂ ts.2).1 (P₁ ts.1).1
        (P₀ ts.1).2.1 ((P₀ ts.1).2.2.trans (l₂ ts.2).2.1.symm)
        ((l₂ ts.2).2.2.trans (P₁ ts.1).2.1.symm) (P₁ ts.1).2.2,
        continuous_triConcat k₀
          (fun ts : unitInterval × Sphere 3 => (P₀ ts.1).1)
          (fun ts : unitInterval × Sphere 3 => (l₂ ts.2).1)
          (fun ts : unitInterval × Sphere 3 => (P₁ ts.1).1)
          (continuous_subtype_val.comp (P₀.continuous.comp continuous_fst))
          (continuous_subtype_val.comp (l₂.continuous.comp continuous_snd))
          (continuous_subtype_val.comp (P₁.continuous.comp continuous_fst))
          _ _ _ _⟩
    map_zero_left := fun s => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (if (u : ℝ) ≤ 1 / 3 then (P₀ 0).1 _ else if (u : ℝ) ≤ 2 / 3 then (l₂ s).1 _ else (P₁ 0).1 _) = _
      rw [P₀.source, P₁.source]; rfl
    map_one_left := fun s => by
      apply Subtype.ext; apply ContinuousMap.ext; intro u
      change (if (u : ℝ) ≤ 1 / 3 then (P₀ 1).1 _ else if (u : ℝ) ≤ 2 / 3 then (l₂ s).1 _ else (P₁ 1).1 _) = _
      rw [P₀.target, P₁.target]; rfl }⟩
  exact ((loop_homotopic_pad k₀ l₁).trans hstep_mid).trans
    (hstep_unconj.trans (loop_homotopic_pad k₀ l₂).symm)

/-- If `homotopyFiberProj k (k x₀) ∘ f` is homotopic to `const x₀`, then `f` is homotopic to
`homotopyFiberIncl k x₀ ∘ l` for some `l : C(X, LoopSpace K (k x₀))`. -/
lemma homotopyFiber_lift_nullhomotopic {X B K : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace K] (k : C(B, K)) (x₀ : B) (f : C(X, HomotopyFiber k (k x₀)))
    (hH : ContinuousMap.Homotopic ((homotopyFiberProj k (k x₀)).comp f) (ContinuousMap.const X x₀)) :
    ∃ l : C(X, LoopSpace K (k x₀)),
      ContinuousMap.Homotopic f ((homotopyFiberIncl k x₀).comp l) := by
  obtain ⟨H⟩ := hH
  let f₁ : C(X, B) := (homotopyFiberProj k (k x₀)).comp f
  let α : X → C(unitInterval, K) := fun s =>
    ⟨fun u => k (H (u, s)), k.continuous.comp (H.continuous.comp (continuous_id.prod_mk continuous_const))⟩
  have hα_cont : Continuous α := ContinuousMap.continuous_of_continuous_uncurry _ <|
    k.continuous.comp (H.continuous.comp (continuous_snd.prod_mk continuous_fst))
  have hγ_cont : Continuous (fun s : X => (f s).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp f.continuous)
  let f_rep : C(X, HomotopyFiber k (k x₀)) :=
    ⟨fun s =>
      ⟨(f₁ s, pathConcatFun (f s).1.2 (ContinuousMap.const unitInterval (k (f₁ s))) (f s).2.2),
        by rw [pathConcatFun_zero]; exact (f s).2.1,
        by rw [pathConcatFun_one]; rfl⟩,
      by
        refine Continuous.subtype_mk ?_ _
        have hconst_cont : Continuous (fun s : X => ContinuousMap.const unitInterval (k (f₁ s))) :=
          ContinuousMap.continuous_of_continuous_uncurry _ (k.continuous.comp (f₁.continuous.comp continuous_fst))
        exact f₁.continuous.prod_mk (continuous_pathConcatFun _ _ hγ_cont hconst_cont (fun s => (f s).2.2))⟩
  have hA : ContinuousMap.Homotopic f f_rep := ⟨{
    toContinuousMap :=
      ⟨fun ts =>
        ⟨(f₁ ts.2, pathReparam ts.1 (f ts.2).1.2),
          by rw [pathReparam_zero_val]; exact (f ts.2).2.1,
          by rw [pathReparam_one_val]; exact (f ts.2).2.2⟩,
        Continuous.subtype_mk ((f₁.continuous.comp continuous_snd).prod_mk
          (continuous_pathReparam _ _ continuous_fst (hγ_cont.comp continuous_snd))) _⟩
    map_zero_left := fun s => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact pathReparam_at_zero (f s).1.2
    map_one_left := fun s => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change pathReparam 1 (f s).1.2 =
          pathConcatFun (f s).1.2 (ContinuousMap.const unitInterval (k (f₁ s))) (f s).2.2
        rw [pathReparam_at_one]
        ext u
        simp only [pathConcatFun, ContinuousMap.coe_mk, ContinuousMap.const_apply]
        split_ifs
        · rfl
        · exact (f s).2.2 }⟩
  have hjoin_trunc : ∀ ts : unitInterval × X,
      (f ts.2).1.2 1 = pathTrunc ts.1 (α ts.2) 0 := fun ts => by
    rw [pathTrunc_zero_val]
    change (f ts.2).1.2 1 = k (H (0, ts.2))
    rw [show H (0, ts.2) = f₁ ts.2 from H.map_zero_left ts.2]
    exact (f ts.2).2.2
  let l : C(X, LoopSpace K (k x₀)) :=
    ⟨fun s =>
      ⟨pathConcatFun (f s).1.2 (α s) (by
        change (f s).1.2 1 = k (H (0, s))
        rw [show H (0, s) = f₁ s from H.map_zero_left s]
        exact (f s).2.2),
        by rw [pathConcatFun_zero]; exact (f s).2.1,
        by
          rw [pathConcatFun_one]
          change k (H (1, s)) = k x₀
          rw [show H (1, s) = x₀ from H.map_one_left s]⟩,
      Continuous.subtype_mk (continuous_pathConcatFun _ _ hγ_cont hα_cont (fun s => by
        change (f s).1.2 1 = k (H (0, s))
        rw [show H (0, s) = f₁ s from H.map_zero_left s]
        exact (f s).2.2)) _⟩
  have hB : ContinuousMap.Homotopic f_rep ((homotopyFiberIncl k x₀).comp l) := ⟨{
    toContinuousMap :=
      ⟨fun ts =>
        ⟨(H ts, pathConcatFun (f ts.2).1.2 (pathTrunc ts.1 (α ts.2)) (hjoin_trunc ts)),
          by rw [pathConcatFun_zero]; exact (f ts.2).2.1,
          by rw [pathConcatFun_one, pathTrunc_one_val]; rfl⟩,
        Continuous.subtype_mk (H.continuous.prod_mk
          (continuous_pathConcatFun _ _ (hγ_cont.comp continuous_snd)
            (continuous_pathTrunc _ _ continuous_fst (hα_cont.comp continuous_snd))
            hjoin_trunc)) _⟩
    map_zero_left := fun s => by
      apply Subtype.ext; apply Prod.ext
      · exact H.map_zero_left s
      · ext u
        change (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u)
            else pathTrunc 0 (α s) (rightHalfCoord u)) =
          (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u) else k (f₁ s))
        split_ifs
        · rfl
        · rw [pathTrunc_at_zero]
          change k (H (0, s)) = k (f₁ s)
          rw [show H (0, s) = f₁ s from H.map_zero_left s]
    map_one_left := fun s => by
      apply Subtype.ext; apply Prod.ext
      · exact H.map_one_left s
      · ext u
        change (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u)
            else pathTrunc 1 (α s) (rightHalfCoord u)) =
          (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u) else α s (rightHalfCoord u))
        split_ifs
        · rfl
        · rw [pathTrunc_at_one] }⟩
  exact ⟨l, hA.trans hB⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

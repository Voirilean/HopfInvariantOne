import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-!
# Reparametrization Homotopies on `Σ(ΩY × ΩY)`

Constructs the flat middle-band reparametrizations `fPrime`, `fOne`, `fTwo` of
`ev ∘ Σμ`, `ev ∘ Σπ₁`, `ev ∘ Σπ₂` on `Suspension (LoopSpace Y y₀ × LoopSpace Y y₀)`
together with explicit continuous homotopies.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim

open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

private lemma isQuotientMap_id_prod_unitInterval {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {q : A → B} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨Function.Surjective.prodMap Function.surjective_id hq.surjective, fun U => ?_⟩
  constructor
  · intro hU
    exact hU.preimage (continuous_id.prodMap hq.continuous)
  · intro hpre
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s₀, b₀⟩ hmem
    obtain ⟨a₀, rfl⟩ := hq.surjective b₀
    have hmem_pre : (s₀, a₀) ∈ Prod.map id q ⁻¹' U := hmem
    rcases isOpen_prod_iff.mp hpre s₀ a₀ hmem_pre with ⟨V, W₀, hV, _, hs₀V, ha₀W₀, hVW₀⟩
    obtain ⟨K', hK'_comp, hK'_int, hK'V⟩ := exists_compact_subset hV hs₀V
    have hK'_nhds : K' ∈ nhds s₀ := mem_interior_iff_mem_nhds.mp hK'_int
    let W : Set B := { b : B | ∀ s ∈ K', (s, b) ∈ U }
    have hW_open : IsOpen W := by
      rw [← hq.isOpen_preimage, isOpen_iff_mem_nhds]
      intro a ha
      have hsub : K' ×ˢ ({a} : Set A) ⊆ Prod.map id q ⁻¹' U := by
        rintro ⟨s, a'⟩ ⟨hs, ha'⟩
        rw [Set.mem_singleton_iff] at ha'
        subst ha'
        exact ha s hs
      obtain ⟨U₁, U₂, _, hU₂, hK'U₁, haU₂, hU₁₂⟩ :=
        generalized_tube_lemma hK'_comp isCompact_singleton hpre hsub
      refine Filter.mem_of_superset (hU₂.mem_nhds (haU₂ (Set.mem_singleton a))) fun a' ha' => ?_
      intro s hs
      exact hU₁₂ (Set.mk_mem_prod (hK'U₁ hs) ha')
    have hb₀W : q a₀ ∈ W := fun s hs => hVW₀ (Set.mk_mem_prod (hK'V hs) ha₀W₀)
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hK'_nhds (hW_open.mem_nhds hb₀W)) ?_
    rintro ⟨s, b⟩ ⟨hs, hb⟩
    exact hb s hs

private noncomputable def suspHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(Suspension X, Y)}
    (F : unitInterval × (X × unitInterval) → Y)
    (hF : Continuous F)
    (h0 : ∀ s x x', F (s, (x, 0)) = F (s, (x', 0)))
    (h1 : ∀ s x x', F (s, (x, 1)) = F (s, (x', 1)))
    (hf : ∀ x t, F (0, (x, t)) = f (Quot.mk (SuspRel (X := X)) (x, t)))
    (hg : ∀ x t, F (1, (x, t)) = g (Quot.mk (SuspRel (X := X)) (x, t))) :
    ContinuousMap.Homotopy f g where
  toFun p := Quot.lift (fun q => F (p.1, q)) (by
    intro a b h
    cases h with
    | zero x x' => exact h0 p.1 x x'
    | one x x' => exact h1 p.1 x x') p.2
  continuous_toFun := by
    have hq : Topology.IsQuotientMap
        (Prod.map (id : unitInterval → unitInterval) (Quot.mk (SuspRel (X := X)))) :=
      isQuotientMap_id_prod_unitInterval isQuotientMap_quot_mk
    rw [hq.continuous_iff]
    exact hF
  map_zero_left z := by
    induction z using Quot.ind with
    | _ q => exact hf q.1 q.2
  map_one_left z := by
    induction z using Quot.ind with
    | _ q => exact hg q.1 q.2

private noncomputable def convexI (s a b : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have hs0 := s.2.1; have hs1 := s.2.2
    have ha0 := a.2.1; have hb0 := b.2.1
    nlinarith, by
    have hs0 := s.2.1; have hs1 := s.2.2
    have ha1 := a.2.2; have hb1 := b.2.2
    nlinarith⟩

private lemma continuous_convexI {Z : Type*} [TopologicalSpace Z]
    {s a b : Z → unitInterval} (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => convexI (s z) (a z) (b z)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp hs)).mul
    (continuous_subtype_val.comp ha)).add
    ((continuous_subtype_val.comp hs).mul (continuous_subtype_val.comp hb))

noncomputable def alpha1 : C(unitInterval, unitInterval) where
  toFun t := ⟨min (3 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  continuous_toFun :=
    (Continuous.min (continuous_const.mul continuous_subtype_val) continuous_const).subtype_mk _

noncomputable def alpha2 : C(unitInterval, unitInterval) where
  toFun t := ⟨max (3 * (t : ℝ) - 2) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  continuous_toFun :=
    (Continuous.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      continuous_const).subtype_mk _

lemma alpha1_zero : alpha1 0 = 0 := by
  ext; change min (3 * (0 : ℝ)) 1 = 0; norm_num

lemma alpha1_eq_one {t : unitInterval} (ht : (1 / 3 : ℝ) ≤ t) : alpha1 t = 1 := by
  ext; change min (3 * (t : ℝ)) 1 = 1; exact min_eq_right (by linarith)

lemma alpha2_eq_zero {t : unitInterval} (ht : (t : ℝ) ≤ 2 / 3) : alpha2 t = 0 := by
  ext; change max (3 * (t : ℝ) - 2) 0 = 0; exact max_eq_right (by linarith)

lemma alpha2_one : alpha2 1 = 1 := by
  ext; change max (3 * (1 : ℝ) - 2) 0 = 1; norm_num

noncomputable def suspHeight {X : Type*} [TopologicalSpace X] :
    C(Suspension X, unitInterval) where
  toFun := Quot.lift Prod.snd (by intro a b h; cases h <;> rfl)
  continuous_toFun := continuous_quot_lift _ continuous_snd

noncomputable def fOne (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Suspension (LoopSpace Y y₀ × LoopSpace Y y₀), Y) where
  toFun := Quot.lift (fun q => q.1.1.1 (alpha1 q.2)) (by
    intro a b h
    cases h with
    | zero p p' => simp [alpha1_zero, p.1.2.1, p'.1.2.1]
    | one p p' => simp [alpha1_eq_one (by norm_num : (1 / 3 : ℝ) ≤ (1 : unitInterval)),
        p.1.2.2, p'.1.2.2])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
        (alpha1.continuous.comp continuous_snd))

noncomputable def fTwo (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Suspension (LoopSpace Y y₀ × LoopSpace Y y₀), Y) where
  toFun := Quot.lift (fun q => q.1.2.1 (alpha2 q.2)) (by
    intro a b h
    cases h with
    | zero p p' => simp [alpha2_eq_zero (by norm_num : ((0 : unitInterval) : ℝ) ≤ 2 / 3),
        p.2.2.1, p'.2.2.1]
    | one p p' => simp [alpha2_one, p.2.2.2, p'.2.2.2])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
        (alpha2.continuous.comp continuous_snd))

noncomputable def fPrime (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Suspension (LoopSpace Y y₀ × LoopSpace Y y₀), Y) where
  toFun := Quot.lift
    (fun q => if (q.2 : ℝ) ≤ 1 / 2 then q.1.1.1 (alpha1 q.2) else q.1.2.1 (alpha2 q.2))
    (by
      intro a b h
      cases h with
      | zero p p' =>
          have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
          dsimp only
          rw [if_pos hle, if_pos hle, alpha1_zero, p.1.2.1, p'.1.2.1]
      | one p p' =>
          have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
          dsimp only
          rw [if_neg hnot, if_neg hnot, alpha2_one, p.2.2.2, p'.2.2.2])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
          (alpha1.continuous.comp continuous_snd)))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (alpha2.continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro q hq
    have h1 : alpha1 q.2 = 1 := alpha1_eq_one (by linarith)
    have h2 : alpha2 q.2 = 0 := alpha2_eq_zero (by linarith)
    change q.1.1.1 (alpha1 q.2) = q.1.2.1 (alpha2 q.2)
    rw [h1, h2, q.1.1.2.2, q.1.2.2.1]

noncomputable def htpyOne (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      ((evalLoop Y y₀).comp (suspMap (ContinuousMap.fst :
        C(LoopSpace Y y₀ × LoopSpace Y y₀, LoopSpace Y y₀))))
      (fOne Y y₀) :=
  suspHomotopy
    (fun r => r.2.1.1.1 (convexI r.1 r.2.2 (alpha1 r.2.2)))
    (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).prod_mk
        (continuous_convexI continuous_fst (continuous_snd.comp continuous_snd)
          (alpha1.continuous.comp (continuous_snd.comp continuous_snd)))))
    (fun s p p' => by
      dsimp only
      have hc : convexI s 0 (alpha1 0) = 0 := by ext; simp [convexI, alpha1_zero]
      rw [hc, p.1.2.1, p'.1.2.1])
    (fun s p p' => by
      dsimp only
      have hc : convexI s 1 (alpha1 1) = 1 := by
        ext; simp [convexI, alpha1_eq_one (by norm_num : (1 / 3 : ℝ) ≤ (1 : unitInterval))]
      rw [hc, p.1.2.2, p'.1.2.2])
    (fun p t => by
      dsimp only
      have hc : convexI 0 t (alpha1 t) = t := by ext; simp [convexI]
      rw [hc]
      simp [ContinuousMap.comp_apply, evalLoop, suspMap])
    (fun p t => by
      dsimp only
      have hc : convexI 1 t (alpha1 t) = alpha1 t := by ext; simp [convexI]
      rw [hc]; rfl)

noncomputable def htpyTwo (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      ((evalLoop Y y₀).comp (suspMap (ContinuousMap.snd :
        C(LoopSpace Y y₀ × LoopSpace Y y₀, LoopSpace Y y₀))))
      (fTwo Y y₀) :=
  suspHomotopy
    (fun r => r.2.1.2.1 (convexI r.1 r.2.2 (alpha2 r.2.2)))
    (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prod_mk
        (continuous_convexI continuous_fst (continuous_snd.comp continuous_snd)
          (alpha2.continuous.comp (continuous_snd.comp continuous_snd)))))
    (fun s p p' => by
      dsimp only
      have hc : convexI s 0 (alpha2 0) = 0 := by
        ext; simp [convexI, alpha2_eq_zero (by norm_num : ((0 : unitInterval) : ℝ) ≤ 2 / 3)]
      rw [hc, p.2.2.1, p'.2.2.1])
    (fun s p p' => by
      dsimp only
      have hc : convexI s 1 (alpha2 1) = 1 := by ext; simp [convexI, alpha2_one]
      rw [hc, p.2.2.2, p'.2.2.2])
    (fun p t => by
      dsimp only
      have hc : convexI 0 t (alpha2 t) = t := by ext; simp [convexI]
      rw [hc]
      simp [ContinuousMap.comp_apply, evalLoop, suspMap])
    (fun p t => by
      dsimp only
      have hc : convexI 1 t (alpha2 t) = alpha2 t := by ext; simp [convexI]
      rw [hc]; rfl)

noncomputable def htpyPrime (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      ((evalLoop Y y₀).comp (suspMap (loopMul Y y₀)))
      (fPrime Y y₀) :=
  suspHomotopy
    (fun r => if (r.2.2 : ℝ) ≤ 1 / 2
      then r.2.1.1.1 (convexI r.1 (unitHalfLeft r.2.2) (alpha1 r.2.2))
      else r.2.1.2.1 (convexI r.1 (unitHalfRight r.2.2) (alpha2 r.2.2)))
    (Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).prod_mk
          (continuous_convexI continuous_fst
            (unitHalfLeft.continuous.comp (continuous_snd.comp continuous_snd))
            (alpha1.continuous.comp (continuous_snd.comp continuous_snd)))))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prod_mk
          (continuous_convexI continuous_fst
            (unitHalfRight.continuous.comp (continuous_snd.comp continuous_snd))
            (alpha2.continuous.comp (continuous_snd.comp continuous_snd)))))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const
      (fun r hr => by
        have hu1 : unitHalfLeft r.2.2 = 1 := by
          ext; change min (2 * (r.2.2 : ℝ)) 1 = 1; rw [hr]; norm_num
        have hu2 : unitHalfRight r.2.2 = 0 := by
          ext; change max (2 * (r.2.2 : ℝ) - 1) 0 = 0; rw [hr]; norm_num
        have ha1 : alpha1 r.2.2 = 1 := alpha1_eq_one (by linarith)
        have ha2 : alpha2 r.2.2 = 0 := alpha2_eq_zero (by linarith)
        have hc1 : convexI r.1 (unitHalfLeft r.2.2) (alpha1 r.2.2) = 1 := by
          ext; simp [convexI, hu1, ha1]
        have hc2 : convexI r.1 (unitHalfRight r.2.2) (alpha2 r.2.2) = 0 := by
          ext; simp [convexI, hu2, ha2]
        change r.2.1.1.1 _ = r.2.1.2.1 _
        rw [hc1, hc2, r.2.1.1.2.2, r.2.1.2.2.1]))
    (fun s p p' => by
      dsimp only
      have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      have hu0 : unitHalfLeft 0 = 0 := by ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num
      have hc : convexI s (unitHalfLeft 0) (alpha1 0) = 0 := by
        ext; simp [convexI, hu0, alpha1_zero]
      rw [if_pos hle, if_pos hle, hc, p.1.2.1, p'.1.2.1])
    (fun s p p' => by
      dsimp only
      have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
      have hu1 : unitHalfRight 1 = 1 := by ext; change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num
      have hc : convexI s (unitHalfRight 1) (alpha2 1) = 1 := by
        ext; simp [convexI, hu1, alpha2_one]
      rw [if_neg hnot, if_neg hnot, hc, p.2.2.2, p'.2.2.2])
    (fun p t => by
      dsimp only
      simp only [ContinuousMap.comp_apply, evalLoop, suspMap, loopMul, ContinuousMap.coe_mk]
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · have hc : convexI 0 (unitHalfLeft t) (alpha1 t) = unitHalfLeft t := by ext; simp [convexI]
        rw [if_pos hle, if_pos hle, hc]
      · have hc : convexI 0 (unitHalfRight t) (alpha2 t) = unitHalfRight t := by ext; simp [convexI]
        rw [if_neg hle, if_neg hle, hc])
    (fun p t => by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) =
        (if (t : ℝ) ≤ 1 / 2 then p.1.1 (alpha1 t) else p.2.1 (alpha2 t))
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · have hc : convexI 1 (unitHalfLeft t) (alpha1 t) = alpha1 t := by ext; simp [convexI]
        rw [if_pos hle, if_pos hle, hc]
      · have hc : convexI 1 (unitHalfRight t) (alpha2 t) = alpha2 t := by ext; simp [convexI]
        rw [if_neg hle, if_neg hle, hc])

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim

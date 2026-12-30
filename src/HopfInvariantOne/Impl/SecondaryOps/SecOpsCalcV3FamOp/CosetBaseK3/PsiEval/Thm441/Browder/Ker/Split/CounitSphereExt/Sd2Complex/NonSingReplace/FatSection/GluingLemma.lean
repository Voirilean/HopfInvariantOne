import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.DoubleCylBase

/-!
# Gluing Lemma for Homotopy Equivalences of Pushouts (Left & Right Factors)

Proves `DoubleCyl.cylLeftHtpy_isHtpyEquiv`, `DoubleCyl.map_left_isHtpyEquiv`, and
`DoubleCyl.map_right_isHtpyEquiv`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

/-- Clamp a real number into `unitInterval`. -/
def clampI (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampI_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampI x : ℝ) = x := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

lemma clampI_zero : clampI 0 = 0 := Subtype.ext (clampI_of_mem le_rfl zero_le_one)
lemma clampI_one : clampI 1 = 1 := Subtype.ext (clampI_of_mem zero_le_one le_rfl)

private lemma coe_zero_I : ((0 : unitInterval) : ℝ) = 0 := rfl
private lemma coe_one_I : ((1 : unitInterval) : ℝ) = 1 := rfl

namespace DoubleCyl

/-- Functorial map on double mapping cylinders induced by a commuting map of spans. -/
def map {B' C' D' B C D : Type}
    [TopologicalSpace B'] [TopologicalSpace C'] [TopologicalSpace D']
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {g' : C(C', B')} {i' : C(C', D')} {g : C(C, B)} {i : C(C, D)}
    (fB : C(B', B)) (fC : C(C', C)) (fD : C(D', D))
    (hg : ∀ c, fB (g' c) = g (fC c)) (hi : ∀ c, fD (i' c) = i (fC c)) :
    C(DoubleCyl g' i', DoubleCyl g i) :=
  desc ((inB g i).comp fB)
    ((inMid g i).comp (ContinuousMap.prodMk ContinuousMap.fst (fC.comp ContinuousMap.snd)))
    ((inD g i).comp fD)
    (fun c => by change inMid g i (0, fC c) = inB g i (fB (g' c)); rw [hg c]; exact inMid_zero _)
    (fun c => by change inMid g i (1, fC c) = inD g i (fD (i' c)); rw [hi c]; exact inMid_one _)

/-- Reattaching the left map of `DoubleCyl g₀ i` along a homotopy `H : g₀.Homotopy g₁`. -/
noncomputable def cylLeftHtpy {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {g₀ g₁ : C(C, B)} (H : g₀.Homotopy g₁) (i : C(C, D)) :
    C(DoubleCyl g₀ i, DoubleCyl g₁ i) :=
  desc (inB g₁ i)
    ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then inB g₁ i (H (clampI (2 * p.1.1), p.2))
              else inMid g₁ i (clampI (2 * p.1.1 - 1), p.2), by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      · exact (inB g₁ i).continuous.comp (H.continuous.comp
          ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prod_mk
            continuous_snd))
      · exact (inMid g₁ i).continuous.comp
          ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const)).prod_mk continuous_snd)
      · rintro ⟨t, c⟩ ht
        have h1 : clampI (2 * t.1) = 1 := Subtype.ext (by rw [ht]; norm_num [clampI])
        have h0 : clampI (2 * t.1 - 1) = 0 := Subtype.ext (by rw [ht]; norm_num [clampI])
        rw [h1, h0, H.apply_one, inMid_zero]⟩
    (inD g₁ i)
    (fun c => by
      have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by rw [coe_zero_I]; norm_num
      have h0 : clampI (2 * (0 : unitInterval).1) = 0 := Subtype.ext (by rw [coe_zero_I]; norm_num [clampI])
      simp only [ContinuousMap.coe_mk, if_pos hle, h0, H.apply_zero])
    (fun c => by
      have hgt : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by rw [coe_one_I]; norm_num
      have h1 : clampI (2 * (1 : unitInterval).1 - 1) = 1 := Subtype.ext (by rw [coe_one_I]; norm_num [clampI])
      simp only [ContinuousMap.coe_mk, if_neg hgt, h1, inMid_one])

/-- `cylLeftHtpy H.symm i ∘ cylLeftHtpy H i ≃ id`. -/
noncomputable def cylLeftHtpy_left_inv {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {g₀ g₁ : C(C, B)} (H : g₀.Homotopy g₁) (i : C(C, D)) :
    ((cylLeftHtpy H.symm i).comp (cylLeftHtpy H i)).Homotopy (ContinuousMap.id (DoubleCyl g₀ i)) := by
  let hMid : C(unitInterval × (unitInterval × C), DoubleCyl g₀ i) :=
    ⟨fun p =>
      let u : ℝ := p.1.1
      let t : ℝ := p.2.1.1
      let c : C := p.2.2
      if t ≤ (1 - u) / 2 then
        inB g₀ i (H (clampI (2 * t), c))
      else if t ≤ 3 * (1 - u) / 4 then
        inB g₀ i (H (clampI (3 * (1 - u) - 4 * t), c))
      else
        inMid g₀ i (clampI ((t - 3 * (1 - u) / 4) / ((1 + 3 * u) / 4)), c), by
      have hu : Continuous (fun p : unitInterval × (unitInterval × C) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous (fun p : unitInterval × (unitInterval × C) => (p.2.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      have hc : Continuous (fun p : unitInterval × (unitInterval × C) => p.2.2) :=
        continuous_snd.comp continuous_snd
      have hden : ∀ p : unitInterval × (unitInterval × C), (1 + 3 * (p.1 : ℝ)) / 4 ≠ 0 := fun p => by
        have := p.1.2.1; linarith
      refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ ht
          ((continuous_const.mul (continuous_const.sub hu)).div_const 4) ?_)
        ht ((continuous_const.sub hu).div_const 2) ?_
      · exact (inB g₀ i).continuous.comp (H.continuous.comp
          ((continuous_clampI.comp (continuous_const.mul ht)).prod_mk hc))
      · exact (inB g₀ i).continuous.comp (H.continuous.comp
          ((continuous_clampI.comp ((continuous_const.mul (continuous_const.sub hu)).sub
            (continuous_const.mul ht))).prod_mk hc))
      · exact (inMid g₀ i).continuous.comp
          ((continuous_clampI.comp ((ht.sub ((continuous_const.mul (continuous_const.sub hu)).div_const 4)).div
            ((continuous_const.add (continuous_const.mul hu)).div_const 4) hden)).prod_mk hc)
      · rintro ⟨u, t, c⟩ heq
        have h1 : 3 * (1 - u.1) - 4 * t.1 = 0 := by linarith
        have h2 : (t.1 - 3 * (1 - u.1) / 4) / ((1 + 3 * u.1) / 4) = 0 := by
          rw [heq, sub_self, zero_div]
        simp only [h1, h2, clampI_zero, H.apply_zero, inMid_zero]
      · rintro ⟨u, t, c⟩ heq
        have hle : t.1 ≤ 3 * (1 - u.1) / 4 := by have := u.2.2; linarith
        have h1 : 3 * (1 - u.1) - 4 * t.1 = 2 * t.1 := by linarith
        simp only [if_pos hle, h1]⟩
  exact
    { toContinuousMap := descProd ((inB g₀ i).comp ContinuousMap.snd) hMid
        ((inD g₀ i).comp ContinuousMap.snd)
        (fun u c => by
          have hle : ((0 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
            rw [coe_zero_I]; have := u.2.2; linarith
          have h0 : (2 : ℝ) * (0 : unitInterval).1 = 0 := by rw [coe_zero_I]; norm_num
          simp only [hMid, ContinuousMap.coe_mk, if_pos hle, h0, clampI_zero, H.apply_zero]; rfl)
        (fun u c => by
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
            rw [coe_one_I]; have := u.2.1; linarith
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 3 * (1 - u.1) / 4 := by
            rw [coe_one_I]; have := u.2.1; linarith
          have hdiv : ((1 : unitInterval).1 - 3 * (1 - u.1) / 4) / ((1 + 3 * u.1) / 4) = 1 := by
            have hd : (1 + 3 * u.1) / 4 ≠ 0 := by have := u.2.1; linarith
            rw [div_eq_iff hd, coe_one_I]; ring
          simp only [hMid, ContinuousMap.coe_mk, if_neg h1, if_neg h2, hdiv, clampI_one, inMid_one]; rfl)
      map_zero_left := fun x => by
        refine Quot.inductionOn x ?_
        rintro ((b | ⟨t, c⟩) | d)
        · simp [descProd, cylLeftHtpy, desc, inB]
        · change hMid (0, (t, c)) = cylLeftHtpy H.symm i (cylLeftHtpy H i (inMid g₀ i (t, c)))
          simp only [hMid, cylLeftHtpy, desc_inMid, ContinuousMap.coe_mk, coe_zero_I,
            sub_zero, mul_zero, add_zero]
          by_cases ht1 : (t : ℝ) ≤ 1 / 2
          · simp only [if_pos ht1, desc_inB]
          · simp only [if_neg ht1, desc_inMid, ContinuousMap.coe_mk]
            have hc1 : (clampI (2 * t.1 - 1) : ℝ) = 2 * t.1 - 1 :=
              clampI_of_mem (by linarith) (by have := t.2.2; linarith)
            by_cases ht2 : (t : ℝ) ≤ 3 / 4
            · have hle : (clampI (2 * t.1 - 1) : ℝ) ≤ 1 / 2 := by rw [hc1]; linarith
              have hle' : (t : ℝ) ≤ 3 * 1 / 4 := by linarith
              simp only [if_pos hle, if_pos hle']
              change inB g₀ i (H (clampI (3 * 1 - 4 * t.1), c)) =
                inB g₀ i (H (unitInterval.symm (clampI (2 * (clampI (2 * t.1 - 1) : ℝ))), c))
              congr 2; refine Prod.ext (Subtype.ext ?_) rfl
              have hsym : (unitInterval.symm (clampI (2 * (clampI (2 * t.1 - 1) : ℝ))) : ℝ) =
                  1 - (2 * (2 * t.1 - 1)) := by
                rw [unitInterval.coe_symm_eq, hc1, clampI_of_mem (by linarith) (by linarith)]
              rw [hsym, clampI_of_mem (by linarith) (by linarith)]; ring
            · have hgt : ¬ (clampI (2 * t.1 - 1) : ℝ) ≤ 1 / 2 := by rw [hc1]; linarith
              have hgt' : ¬ (t : ℝ) ≤ 3 * 1 / 4 := by linarith
              simp only [if_neg hgt, if_neg hgt']
              congr 2; apply Subtype.ext
              rw [hc1, clampI_of_mem (by linarith) (by have := t.2.2; linarith),
                clampI_of_mem (by linarith) (by have := t.2.2; linarith)]; ring
        · simp [descProd, cylLeftHtpy, desc, inD]
      map_one_left := fun x => by
        refine Quot.inductionOn x ?_
        rintro ((b | ⟨t, c⟩) | d)
        · rfl
        · change hMid (1, (t, c)) = inMid g₀ i (t, c)
          simp only [hMid, ContinuousMap.coe_mk, coe_one_I, sub_self, zero_div, mul_zero]
          by_cases ht0 : (t : ℝ) ≤ 0
          · have hteq : t = 0 := Subtype.ext (le_antisymm ht0 t.2.1)
            subst hteq
            simp only [coe_zero_I, le_refl, if_true, mul_zero, clampI_zero,
              H.apply_zero, inMid_zero]
          · simp only [if_neg ht0]
            congr 1; ext
            · have hdiv : (t.1 - 0) / ((1 + 3 * 1) / 4) = t.1 := by ring
              rw [hdiv, clampI_of_mem t.2.1 t.2.2]
            · rfl
        · rfl }

/-- `cylLeftHtpy H i` is always a homotopy equivalence. -/
lemma cylLeftHtpy_isHtpyEquiv {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {g₀ g₁ : C(C, B)} (H : g₀.Homotopy g₁) (i : C(C, D)) :
    IsHtpyEquiv (cylLeftHtpy H i) :=
  ⟨cylLeftHtpy H.symm i, ⟨cylLeftHtpy_left_inv H i⟩,
    ⟨by simpa using cylLeftHtpy_left_inv H.symm i⟩⟩

/-- Every `(fB, id, id)` map on `DoubleCyl` with `fB` a homotopy equivalence has a homotopy left inverse. -/
private lemma map_left_has_left_inv {B' B C D : Type} [TopologicalSpace B'] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    {g' : C(C, B')} {i : C(C, D)} (fB : C(B', B)) (hfB : IsHtpyEquiv fB) :
    ∃ ψ : C(DoubleCyl (fB.comp g') i, DoubleCyl g' i),
      Nonempty ((ψ.comp (map (g' := g') (i' := i) (g := fB.comp g') (i := i)
        fB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl))).Homotopy
        (ContinuousMap.id (DoubleCyl g' i))) ∧
      ∃ (sB : C(B, B')) (_ : IsHtpyEquiv sB) (K : (sB.comp (fB.comp g')).Homotopy g'),
        ψ = (cylLeftHtpy K i).comp
          (map (g' := fB.comp g') (i' := i) (g := sB.comp (fB.comp g')) (i := i)
            sB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)) := by
  rcases hfB with ⟨sB, ⟨K_B⟩, ⟨H_B⟩⟩
  have hsB : IsHtpyEquiv sB := ⟨fB, ⟨H_B⟩, ⟨K_B⟩⟩
  let K : (sB.comp (fB.comp g')).Homotopy g' :=
    { toContinuousMap := K_B.toContinuousMap.comp
        (ContinuousMap.prodMk ContinuousMap.fst (g'.comp ContinuousMap.snd))
      map_zero_left := fun c => K_B.apply_zero (g' c)
      map_one_left := fun c => K_B.apply_one (g' c) }
  let φ : C(DoubleCyl g' i, DoubleCyl (fB.comp g') i) :=
    map fB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
  let mS : C(DoubleCyl (fB.comp g') i, DoubleCyl (sB.comp (fB.comp g')) i) :=
    map sB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
  let ψ := (cylLeftHtpy K i).comp mS
  let hMid : C(unitInterval × (unitInterval × C), DoubleCyl g' i) :=
    ⟨fun p =>
      let u : ℝ := p.1.1; let t : ℝ := p.2.1.1; let c : C := p.2.2
      if t ≤ (1 - u) / 2 then inB g' i (K_B (clampI (u + 2 * t), g' c))
      else inMid g' i (clampI ((t - (1 - u) / 2) / ((1 + u) / 2)), c), by
      have hu : Continuous (fun p : unitInterval × (unitInterval × C) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous (fun p : unitInterval × (unitInterval × C) => (p.2.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      have hc : Continuous (fun p : unitInterval × (unitInterval × C) => p.2.2) :=
        continuous_snd.comp continuous_snd
      have hden : ∀ p : unitInterval × (unitInterval × C), (1 + (p.1 : ℝ)) / 2 ≠ 0 := fun p => by
        have := p.1.2.1; linarith
      refine Continuous.if_le ?_ ?_ ht ((continuous_const.sub hu).div_const 2) ?_
      · exact (inB g' i).continuous.comp (K_B.continuous.comp
          ((continuous_clampI.comp (hu.add (continuous_const.mul ht))).prod_mk (g'.continuous.comp hc)))
      · exact (inMid g' i).continuous.comp
          ((continuous_clampI.comp ((ht.sub ((continuous_const.sub hu).div_const 2)).div
            ((continuous_const.add hu).div_const 2) hden)).prod_mk hc)
      · rintro ⟨u, t, c⟩ heq
        have h1 : u.1 + 2 * t.1 = 1 := by linarith
        have h0 : (t.1 - (1 - u.1) / 2) / ((1 + u.1) / 2) = 0 := by rw [heq, sub_self, zero_div]
        simp only [h1, h0, clampI_one, clampI_zero, K_B.apply_one, ContinuousMap.id_apply, inMid_zero]⟩
  refine ⟨ψ, ⟨{
    toContinuousMap := descProd ((inB g' i).comp K_B.toContinuousMap) hMid ((inD g' i).comp ContinuousMap.snd)
      (fun u c => by
        have hle : ((0 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
          rw [coe_zero_I]; have := u.2.2; linarith
        have h1 : clampI (u.1 + 2 * (0 : unitInterval).1) = u :=
          Subtype.ext (by rw [coe_zero_I, mul_zero, add_zero]; exact clampI_of_mem u.2.1 u.2.2)
        simp only [hMid, ContinuousMap.coe_mk, if_pos hle, h1]; rfl)
      (fun u c => by
        have hgt : ¬ ((1 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
          rw [coe_one_I]; have := u.2.1; linarith
        have hdiv : ((1 : unitInterval).1 - (1 - u.1) / 2) / ((1 + u.1) / 2) = 1 := by
          have hd : (1 + u.1) / 2 ≠ 0 := by have := u.2.1; linarith
          rw [div_eq_iff hd, coe_one_I]; ring
        simp only [hMid, ContinuousMap.coe_mk, if_neg hgt, hdiv, clampI_one, inMid_one]; rfl)
    map_zero_left := fun x => by
      refine Quot.inductionOn x ?_
      rintro ((b | ⟨t, c⟩) | d)
      · simp only [descProd, ψ, mS, φ, map, cylLeftHtpy, desc, inB, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        exact congrArg (inB g' i) (K_B.apply_zero b)
      · change hMid (0, (t, c)) = ψ (φ (inMid g' i (t, c)))
        simp only [hMid, ψ, mS, φ, map, cylLeftHtpy, ContinuousMap.comp_apply, desc_inMid,
          ContinuousMap.prodMk, ContinuousMap.fst, ContinuousMap.snd,
          ContinuousMap.id_apply, ContinuousMap.coe_mk, coe_zero_I, sub_zero, zero_add, add_zero]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · simp only [if_pos ht]; rfl
        · simp only [if_neg ht]
          congr 1; refine Prod.ext (Subtype.ext ?_) rfl
          rw [clampI_of_mem (by linarith) (by have := t.2.2; linarith),
            clampI_of_mem (by linarith) (by have := t.2.2; linarith)]; ring
      · simp [descProd, ψ, mS, φ, map, cylLeftHtpy, desc, inD]
    map_one_left := fun x => by
      refine Quot.inductionOn x ?_
      rintro ((b | ⟨t, c⟩) | d)
      · exact congrArg (inB g' i) (K_B.apply_one b)
      · change hMid (1, (t, c)) = inMid g' i (t, c)
        simp only [hMid, ContinuousMap.coe_mk, coe_one_I, sub_self, zero_div]
        by_cases ht0 : (t : ℝ) ≤ 0
        · have hteq : t = 0 := Subtype.ext (le_antisymm ht0 t.2.1)
          subst hteq
          simp only [coe_zero_I, le_refl, if_true, mul_zero, add_zero, clampI_one,
            K_B.apply_one, ContinuousMap.id_apply, inMid_zero]
        · simp only [if_neg ht0]
          congr 1; ext
          · have hdiv : (t.1 - 0) / ((1 + 1) / 2) = t.1 := by ring
            rw [hdiv, clampI_of_mem t.2.1 t.2.2]
          · rfl
      · rfl }⟩, sB, hsB, K, rfl⟩

/-- `(fB, id, id)` induces a homotopy equivalence on `DoubleCyl` whenever `fB` is a homotopy equivalence. -/
lemma map_left_isHtpyEquiv {B' B C D : Type} [TopologicalSpace B'] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    {g' : C(C, B')} {i : C(C, D)} (fB : C(B', B)) (hfB : IsHtpyEquiv fB) :
    IsHtpyEquiv (map (g' := g') (i' := i) (g := fB.comp g') (i := i)
      fB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)) := by
  obtain ⟨ψ, ⟨hL⟩, sB, hsB, K, hψ⟩ := map_left_has_left_inv (g' := g') (i := i) fB hfB
  obtain ⟨χ, ⟨hχ⟩, _, _, _, _⟩ := map_left_has_left_inv (g' := fB.comp g') (i := i) sB hsB
  have hψ_L : ((χ.comp (cylLeftHtpy K.symm i)).comp ψ).Homotopy
      (ContinuousMap.id (DoubleCyl (fB.comp g') i)) := by
    let mS : C(DoubleCyl (fB.comp g') i, DoubleCyl (sB.comp (fB.comp g')) i) :=
      map sB (ContinuousMap.id C) (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
    have h1 := htpyCompLeft χ (htpyCompRight (cylLeftHtpy_left_inv K i) mS)
    have h2 : ((χ.comp (cylLeftHtpy K.symm i)).comp ψ).Homotopy (χ.comp mS) :=
      htpyCongr h1 (by ext x; simp [hψ, mS]) (by ext x; rfl)
    exact h2.trans hχ
  have hψ_eq : IsHtpyEquiv ψ := isHtpyEquiv_of_left_right_inv hψ_L hL
  exact isHtpyEquiv_cancel_left hψ_eq
    (isHtpyEquiv_of_homotopy hL.symm (isHtpyEquiv_id _))

/-- `(id, id, fD)` induces a homotopy equivalence on `DoubleCyl` whenever `fD` is a homotopy equivalence. -/
lemma map_right_isHtpyEquiv {B C D' D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D'] [TopologicalSpace D]
    {g : C(C, B)} {i' : C(C, D')} (fD : C(D', D)) (hfD : IsHtpyEquiv fD) :
    IsHtpyEquiv (map (g' := g) (i' := i') (g := g) (i := fD.comp i')
      (ContinuousMap.id B) (ContinuousMap.id C) fD (fun _ => rfl) (fun _ => rfl)) := by
  let φ : C(DoubleCyl g i', DoubleCyl g (fD.comp i')) :=
    map (ContinuousMap.id B) (ContinuousMap.id C) fD (fun _ => rfl) (fun _ => rfl)
  let φ' : C(DoubleCyl i' g, DoubleCyl (fD.comp i') g) :=
    map fD (ContinuousMap.id C) (ContinuousMap.id B) (fun _ => rfl) (fun _ => rfl)
  have hcomm : ((symmHomeo g (fD.comp i')).toContinuousMap.comp φ) =
      (φ'.comp (symmHomeo g i').toContinuousMap) := by
    ext x; refine Quot.inductionOn x ?_
    rintro ((b | ⟨t, c⟩) | d) <;> simp [φ, φ', map, symmHomeo, desc, inB, inD, inMid]
  have hcomp : IsHtpyEquiv ((symmHomeo g (fD.comp i')).toContinuousMap.comp φ) := by
    rw [hcomm]
    exact isHtpyEquiv_comp (isHtpyEquiv_of_homeo (symmHomeo g i')) (map_left_isHtpyEquiv fD hfD)
  exact isHtpyEquiv_cancel_left (isHtpyEquiv_of_homeo (symmHomeo g (fD.comp i'))) hcomp

end DoubleCyl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

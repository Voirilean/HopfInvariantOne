import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.GluingLemma

/-!
# Gluing Lemma for Homotopy Equivalences of Pushouts (Middle Factor & Full Theorem)

Proves `DoubleCyl.cylRightHtpy_isHtpyEquiv`, `DoubleCyl.map_mid_isHtpyEquiv`,
`DoubleCyl.map_isHtpyEquiv`, and the full `gluing_isHtpyEquiv` theorem.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

private lemma coe_zero_I' : ((0 : unitInterval) : ℝ) = 0 := rfl
private lemma coe_one_I' : ((1 : unitInterval) : ℝ) = 1 := rfl

namespace DoubleCyl

@[simp] private lemma symmHomeo_inB {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) (i : C(C, D)) (b : B) :
    symmHomeo g i (inB g i b) = inD i g b := rfl

@[simp] private lemma symmHomeo_inMid {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) (i : C(C, D)) (p : unitInterval × C) :
    symmHomeo g i (inMid g i p) = inMid i g (unitInterval.symm p.1, p.2) := rfl

@[simp] private lemma symmHomeo_inD {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) (i : C(C, D)) (d : D) :
    symmHomeo g i (inD g i d) = inB i g d := rfl

/-- Reattaching the right map of `DoubleCyl g i₀` along a homotopy `H : i₀.Homotopy i₁`. -/
noncomputable def cylRightHtpy {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) {i₀ i₁ : C(C, D)} (H : i₀.Homotopy i₁) :
    C(DoubleCyl g i₀, DoubleCyl g i₁) :=
  ((symmHomeo i₁ g : C(_, _))).comp ((cylLeftHtpy H g).comp (symmHomeo g i₀ : C(_, _)))

lemma cylRightHtpy_isHtpyEquiv {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) {i₀ i₁ : C(C, D)} (H : i₀.Homotopy i₁) :
    IsHtpyEquiv (cylRightHtpy g H) :=
  isHtpyEquiv_comp (isHtpyEquiv_comp (isHtpyEquiv_of_homeo (symmHomeo g i₀))
    (cylLeftHtpy_isHtpyEquiv H g)) (isHtpyEquiv_of_homeo (symmHomeo i₁ g))

/-- Every `(id, fC, id)` map on `DoubleCyl` with `fC` a homotopy equivalence has a homotopy right inverse. -/
private lemma map_mid_has_right_inv {B C' C D : Type} [TopologicalSpace B] [TopologicalSpace C']
    [TopologicalSpace C] [TopologicalSpace D]
    {g : C(C, B)} {i : C(C, D)} (fC : C(C', C)) (hfC : IsHtpyEquiv fC) :
    ∃ ψ : C(DoubleCyl g i, DoubleCyl (g.comp fC) (i.comp fC)),
      Nonempty (((map (g' := g.comp fC) (i' := i.comp fC) (g := g) (i := i)
        (ContinuousMap.id B) fC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)).comp ψ).Homotopy
        (ContinuousMap.id (DoubleCyl g i))) ∧
      ∃ (sC : C(C, C')) (_ : IsHtpyEquiv sC)
        (Hg : g.Homotopy ((g.comp fC).comp sC)) (Hi : i.Homotopy ((i.comp fC).comp sC)),
        ψ = (map (g' := (g.comp fC).comp sC) (i' := (i.comp fC).comp sC)
              (g := g.comp fC) (i := i.comp fC)
              (ContinuousMap.id B) sC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)).comp
            ((cylRightHtpy ((g.comp fC).comp sC) Hi).comp (cylLeftHtpy Hg i)) := by
  rcases hfC with ⟨sC, ⟨K_C⟩, ⟨H_C⟩⟩
  have hsC : IsHtpyEquiv sC := ⟨fC, ⟨H_C⟩, ⟨K_C⟩⟩
  let Hg : g.Homotopy ((g.comp fC).comp sC) :=
    { toContinuousMap := g.comp (H_C.symm.toContinuousMap)
      map_zero_left := fun c => congrArg g (H_C.symm.apply_zero c)
      map_one_left := fun c => congrArg g (H_C.symm.apply_one c) }
  let Hi : i.Homotopy ((i.comp fC).comp sC) :=
    { toContinuousMap := i.comp (H_C.symm.toContinuousMap)
      map_zero_left := fun c => congrArg i (H_C.symm.apply_zero c)
      map_one_left := fun c => congrArg i (H_C.symm.apply_one c) }
  let φ : C(DoubleCyl (g.comp fC) (i.comp fC), DoubleCyl g i) :=
    map (ContinuousMap.id B) fC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
  let mS : C(DoubleCyl ((g.comp fC).comp sC) ((i.comp fC).comp sC),
      DoubleCyl (g.comp fC) (i.comp fC)) :=
    map (ContinuousMap.id B) sC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
  let ψ := mS.comp ((cylRightHtpy ((g.comp fC).comp sC) Hi).comp (cylLeftHtpy Hg i))
  let hMid : C(unitInterval × (unitInterval × C), DoubleCyl g i) :=
    ⟨fun p =>
      let u : ℝ := p.1.1; let t : ℝ := p.2.1.1; let c : C := p.2.2
      if t ≤ (1 - u) / 2 then
        inB g i (g (H_C (clampI (1 - 2 * t), c)))
      else if t ≤ (3 + u) / 4 then
        inMid g i (clampI ((t - (1 - u) / 2) / ((1 + 3 * u) / 4)), H_C (p.1, c))
      else
        inD g i (i (H_C (clampI (4 * t - 3), c))), by
      have hu : Continuous (fun p : unitInterval × (unitInterval × C) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous (fun p : unitInterval × (unitInterval × C) => (p.2.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      have hc : Continuous (fun p : unitInterval × (unitInterval × C) => p.2.2) :=
        continuous_snd.comp continuous_snd
      have hden : ∀ p : unitInterval × (unitInterval × C), (1 + 3 * (p.1 : ℝ)) / 4 ≠ 0 := fun p => by
        have := p.1.2.1; linarith
      refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ ht
          ((continuous_const.add hu).div_const 4) ?_)
        ht ((continuous_const.sub hu).div_const 2) ?_
      · exact (inB g i).continuous.comp (g.continuous.comp (H_C.continuous.comp
          ((continuous_clampI.comp (continuous_const.sub (continuous_const.mul ht))).prod_mk hc)))
      · exact (inMid g i).continuous.comp
          ((continuous_clampI.comp ((ht.sub ((continuous_const.sub hu).div_const 2)).div
            ((continuous_const.add (continuous_const.mul hu)).div_const 4) hden)).prod_mk
            (H_C.continuous.comp (continuous_fst.prod_mk hc)))
      · exact (inD g i).continuous.comp (i.continuous.comp (H_C.continuous.comp
          ((continuous_clampI.comp ((continuous_const.mul ht).sub continuous_const)).prod_mk hc)))
      · rintro ⟨u, t, c⟩ heq
        have h1 : (t.1 - (1 - u.1) / 2) / ((1 + 3 * u.1) / 4) = 1 := by
          have hd : (1 + 3 * u.1) / 4 ≠ 0 := by have := u.2.1; linarith
          rw [div_eq_iff hd]; linarith
        have h2 : clampI (4 * t.1 - 3) = u := by
          apply Subtype.ext; have : 4 * t.1 - 3 = u.1 := by linarith
          rw [this, clampI_of_mem u.2.1 u.2.2]
        simp only [h1, h2, clampI_one, inMid_one]
      · rintro ⟨u, t, c⟩ heq
        have hle : t.1 ≤ (3 + u.1) / 4 := by have := u.2.1; linarith
        have h0 : (t.1 - (1 - u.1) / 2) / ((1 + 3 * u.1) / 4) = 0 := by rw [heq, sub_self, zero_div]
        have hu' : clampI (1 - 2 * t.1) = u := by
          apply Subtype.ext; have : 1 - 2 * t.1 = u.1 := by linarith
          rw [this, clampI_of_mem u.2.1 u.2.2]
        simp only [if_pos hle, h0, hu', clampI_zero, inMid_zero]⟩
  refine ⟨ψ, ⟨{
    toContinuousMap := descProd ((inB g i).comp ContinuousMap.snd) hMid ((inD g i).comp ContinuousMap.snd)
      (fun u c => by
        have hle : ((0 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
          rw [coe_zero_I']; have := u.2.2; linarith
        have h1 : clampI (1 - 2 * (0 : unitInterval).1) = 1 :=
          Subtype.ext (by rw [coe_zero_I']; norm_num [clampI])
        simp only [hMid, ContinuousMap.coe_mk, if_pos hle, h1, H_C.apply_one, ContinuousMap.id_apply]; rfl)
      (fun u c => by
        have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ (1 - u.1) / 2 := by
          rw [coe_one_I']; have := u.2.1; linarith
        simp only [hMid, ContinuousMap.coe_mk, if_neg h1]
        by_cases h2 : ((1 : unitInterval) : ℝ) ≤ (3 + u.1) / 4
        · have hu1 : u = 1 := Subtype.ext (by rw [coe_one_I'] at h2 ⊢; have := u.2.2; linarith)
          subst hu1
          have hdiv : ((1 : unitInterval).1 - (1 - (1 : unitInterval).1) / 2) /
              ((1 + 3 * (1 : unitInterval).1) / 4) = 1 := by rw [coe_one_I']; norm_num
          simp only [if_pos h2, hdiv, clampI_one, H_C.apply_one, ContinuousMap.id_apply, inMid_one]; rfl
        · have h3 : clampI (4 * (1 : unitInterval).1 - 3) = 1 :=
            Subtype.ext (by rw [coe_one_I']; norm_num [clampI])
          simp only [if_neg h2, h3, H_C.apply_one, ContinuousMap.id_apply]; rfl)
    map_zero_left := fun x => by
      refine Quot.inductionOn x ?_
      rintro ((b | ⟨t, c⟩) | d)
      · simp [descProd, ψ, mS, φ, map, cylRightHtpy, cylLeftHtpy, symmHomeo, desc, inB, inD]
      · change hMid (0, (t, c)) = φ (ψ (inMid g i (t, c)))
        simp only [hMid, ψ, mS, φ, map, cylRightHtpy, cylLeftHtpy,
          ContinuousMap.comp_apply, ContinuousMap.coe_coe,
          symmHomeo_inB, symmHomeo_inMid, symmHomeo_inD,
          desc_inMid, desc_inB, desc_inD, ContinuousMap.prodMk, ContinuousMap.fst, ContinuousMap.snd,
          ContinuousMap.id_apply, ContinuousMap.coe_mk,
          coe_zero_I', sub_zero, add_zero, mul_zero, symmC]
        by_cases ht1 : (t : ℝ) ≤ 1 / 2
        · simp only [if_pos ht1, symmHomeo_inB, symmHomeo_inD, desc_inB, desc_inD,
            ContinuousMap.comp_apply, ContinuousMap.id_apply, ContinuousMap.coe_mk, Hg,
            ContinuousMap.Homotopy.symm_apply]
          have harg : clampI (1 - 2 * t.1) = unitInterval.symm (clampI (2 * t.1)) :=
            Subtype.ext (by
              have ht0 := t.2.1
              rw [unitInterval.coe_symm_eq, clampI_of_mem (by linarith) (by linarith),
                clampI_of_mem (by linarith) (by linarith)])
          rw [harg]; rfl
        · simp only [if_neg ht1, symmHomeo_inMid, desc_inMid, ContinuousMap.comp_apply,
            ContinuousMap.prodMk, ContinuousMap.fst, ContinuousMap.snd, ContinuousMap.coe_mk, symmC]
          have hc1 : (clampI (2 * t.1 - 1) : ℝ) = 2 * t.1 - 1 :=
            clampI_of_mem (by linarith) (by have := t.2.2; linarith)
          have hsym1 : (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ) = 2 - 2 * t.1 := by
            rw [unitInterval.coe_symm_eq, hc1]; ring
          by_cases ht2 : (t : ℝ) ≤ 3 / 4
          · by_cases hle : (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ) ≤ 1 / 2
            · have ht34 : t.1 = 3 / 4 := by linarith
              simp only [if_pos ht2, if_pos hle, symmHomeo_inB, symmHomeo_inD, desc_inB, desc_inD,
                ContinuousMap.comp_apply, ContinuousMap.id_apply, ContinuousMap.coe_mk, Hi,
                ContinuousMap.Homotopy.symm_apply]
              have hleft : clampI ((t.1 - 1 / 2) / (1 / 4)) = 1 :=
                Subtype.ext (by rw [ht34]; norm_num [clampI])
              have hright : unitInterval.symm (clampI (2 * (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ))) = 0 :=
                Subtype.ext (by rw [unitInterval.coe_symm_eq, hsym1, ht34]; norm_num [clampI])
              rw [hleft, inMid_one]
              change inD g i (i (H_C (0, c))) =
                inD g i (i (H_C (unitInterval.symm (clampI (2 * (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ))), c)))
              rw [hright]
            · simp only [if_pos ht2, if_neg hle, symmHomeo_inMid, desc_inMid,
                ContinuousMap.comp_apply, ContinuousMap.prodMk, ContinuousMap.fst, ContinuousMap.snd,
                ContinuousMap.coe_mk, symmC, H_C.apply_zero]
              have harg : clampI ((t.1 - 1 / 2) / (1 / 4)) =
                  unitInterval.symm (clampI (2 * (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ) - 1)) :=
                Subtype.ext (by
                  rw [unitInterval.coe_symm_eq, hsym1,
                    clampI_of_mem (by linarith) (by linarith),
                    clampI_of_mem (by linarith) (by linarith)]; ring)
              rw [harg]
          · have hle : (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ) ≤ 1 / 2 := by
              rw [hsym1]; linarith
            simp only [if_neg ht2, if_pos hle, symmHomeo_inB, symmHomeo_inD, desc_inB, desc_inD,
              ContinuousMap.comp_apply, ContinuousMap.id_apply, ContinuousMap.coe_mk, Hi,
              ContinuousMap.Homotopy.symm_apply]
            have harg : clampI (4 * t.1 - 3) =
                unitInterval.symm (clampI (2 * (unitInterval.symm (clampI (2 * t.1 - 1)) : ℝ))) :=
              Subtype.ext (by
                have ht1' := t.2.2
                rw [unitInterval.coe_symm_eq, hsym1,
                  clampI_of_mem (by linarith) (by linarith),
                  clampI_of_mem (by linarith) (by linarith)]; ring)
            rw [harg]; rfl
      · simp [descProd, ψ, mS, φ, map, cylRightHtpy, cylLeftHtpy, symmHomeo, desc, inB, inD]
    map_one_left := fun x => by
      refine Quot.inductionOn x ?_
      rintro ((b | ⟨t, c⟩) | d)
      · rfl
      · change hMid (1, (t, c)) = inMid g i (t, c)
        simp only [hMid, ContinuousMap.coe_mk, coe_one_I', sub_self, zero_div]
        by_cases ht0 : (t : ℝ) ≤ 0
        · have hteq : t = 0 := Subtype.ext (le_antisymm ht0 t.2.1)
          subst hteq
          have h1 : clampI (1 - 2 * (0 : ℝ)) = 1 := Subtype.ext (by norm_num [clampI])
          simp only [coe_zero_I', le_refl, if_true, h1, H_C.apply_one, ContinuousMap.id_apply, inMid_zero]
        · have ht1 : (t : ℝ) ≤ (3 + 1) / 4 := by have := t.2.2; linarith
          simp only [if_neg ht0, if_pos ht1, H_C.apply_one, ContinuousMap.id_apply]
          congr 1; ext
          · have hdiv : (t.1 - 0) / ((1 + 3 * 1) / 4) = t.1 := by ring
            rw [hdiv, clampI_of_mem t.2.1 t.2.2]
          · rfl
      · rfl }⟩, sC, hsC, Hg, Hi, rfl⟩

/-- `(id, fC, id)` induces a homotopy equivalence on `DoubleCyl` whenever `fC` is a homotopy equivalence. -/
lemma map_mid_isHtpyEquiv {B C' C D : Type} [TopologicalSpace B] [TopologicalSpace C']
    [TopologicalSpace C] [TopologicalSpace D]
    {g : C(C, B)} {i : C(C, D)} (fC : C(C', C)) (hfC : IsHtpyEquiv fC) :
    IsHtpyEquiv (map (g' := g.comp fC) (i' := i.comp fC) (g := g) (i := i)
      (ContinuousMap.id B) fC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)) := by
  obtain ⟨ψ, ⟨hR⟩, sC, hsC, Hg, Hi, hψ⟩ := map_mid_has_right_inv (g := g) (i := i) fC hfC
  obtain ⟨χ, ⟨hχ⟩, _, _, _, _, _⟩ := map_mid_has_right_inv (g := g.comp fC) (i := i.comp fC) sC hsC
  let cBoth := (cylRightHtpy ((g.comp fC).comp sC) Hi).comp (cylLeftHtpy Hg i)
  have hcBoth : IsHtpyEquiv cBoth :=
    isHtpyEquiv_comp (cylLeftHtpy_isHtpyEquiv Hg i) (cylRightHtpy_isHtpyEquiv _ Hi)
  rcases hcBoth with ⟨cInv, _, ⟨hcR⟩⟩
  have hψ_R : (ψ.comp (cInv.comp χ)).Homotopy (ContinuousMap.id (DoubleCyl (g.comp fC) (i.comp fC))) := by
    let mS : C(DoubleCyl ((g.comp fC).comp sC) ((i.comp fC).comp sC),
        DoubleCyl (g.comp fC) (i.comp fC)) :=
      map (ContinuousMap.id B) sC (ContinuousMap.id D) (fun _ => rfl) (fun _ => rfl)
    have h1 := htpyCompLeft mS (htpyCompRight hcR χ)
    have h2 : (ψ.comp (cInv.comp χ)).Homotopy (mS.comp χ) :=
      htpyCongr h1 (by ext x; simp [hψ, mS, cBoth]) (by ext x; rfl)
    exact h2.trans hχ
  have hψ_eq : IsHtpyEquiv ψ := isHtpyEquiv_of_left_right_inv hR hψ_R
  exact isHtpyEquiv_cancel_right hψ_eq
    (isHtpyEquiv_of_homotopy hR.symm (isHtpyEquiv_id _))

private lemma map_mid_isHtpyEquiv' {B C' C D : Type} [TopologicalSpace B] [TopologicalSpace C']
    [TopologicalSpace C] [TopologicalSpace D]
    {g₁ : C(C', B)} {i₁ : C(C', D)} {g : C(C, B)} {i : C(C, D)}
    (fC : C(C', C)) (hg : ∀ c, g₁ c = g (fC c)) (hi : ∀ c, i₁ c = i (fC c))
    (hfC : IsHtpyEquiv fC) :
    IsHtpyEquiv (map (g' := g₁) (i' := i₁) (g := g) (i := i)
      (ContinuousMap.id B) fC (ContinuousMap.id D) hg hi) := by
  have hg' : g₁ = g.comp fC := by ext c; exact hg c
  have hi' : i₁ = i.comp fC := by ext c; exact hi c
  subst hg'; subst hi'
  exact map_mid_isHtpyEquiv fC hfC

/-- Full functoriality: a commuting map of spans `(fB, fC, fD)` of homotopy equivalences
induces a homotopy equivalence on `DoubleCyl`. -/
lemma map_isHtpyEquiv {B' C' D' B C D : Type}
    [TopologicalSpace B'] [TopologicalSpace C'] [TopologicalSpace D']
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {g' : C(C', B')} {i' : C(C', D')} {g : C(C, B)} {i : C(C, D)}
    (fB : C(B', B)) (fC : C(C', C)) (fD : C(D', D))
    (hg : ∀ c, fB (g' c) = g (fC c)) (hi : ∀ c, fD (i' c) = i (fC c))
    (hfB : IsHtpyEquiv fB) (hfC : IsHtpyEquiv fC) (hfD : IsHtpyEquiv fD) :
    IsHtpyEquiv (map fB fC fD hg hi) := by
  let m₁ : C(DoubleCyl g' i', DoubleCyl (fB.comp g') i') :=
    map fB (ContinuousMap.id C') (ContinuousMap.id D') (fun _ => rfl) (fun _ => rfl)
  let m₂ : C(DoubleCyl (fB.comp g') i', DoubleCyl (fB.comp g') (fD.comp i')) :=
    map (ContinuousMap.id B) (ContinuousMap.id C') fD (fun _ => rfl) (fun _ => rfl)
  let m₃ : C(DoubleCyl (fB.comp g') (fD.comp i'), DoubleCyl g i) :=
    map (ContinuousMap.id B) fC (ContinuousMap.id D) hg hi
  have hcomp : map fB fC fD hg hi = m₃.comp (m₂.comp m₁) := by
    ext x; refine Quot.inductionOn x ?_
    rintro ((b | ⟨t, c⟩) | d) <;> simp [m₁, m₂, m₃, map, desc, inB, inD, inMid]
  rw [hcomp]
  exact isHtpyEquiv_comp (isHtpyEquiv_comp (map_left_isHtpyEquiv fB hfB) (map_right_isHtpyEquiv fD hfD))
    (map_mid_isHtpyEquiv' fC hg hi hfC)

end DoubleCyl

/-- **Gluing Lemma**: Given a map between two pushouts with cofibrant right legs (`HasHEP i'` and
`HasHEP i`), if `fB`, `fC`, `fD` are homotopy equivalences, then the induced map `fP : P' → P` is
a homotopy equivalence. -/
theorem gluing_isHtpyEquiv {B' C' D' P' B C D P : Type}
    [TopologicalSpace B'] [TopologicalSpace C'] [TopologicalSpace D'] [TopologicalSpace P']
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace P]
    {g' : C(C', B')} {i' : C(C', D')} {j' : C(B', P')} {h' : C(D', P')}
    {g : C(C, B)} {i : C(C, D)} {j : C(B, P)} {h : C(D, P)}
    (po' : PushoutData g' i' j' h') (po : PushoutData g i j h)
    (hi' : HasHEP i') (hi : HasHEP i)
    (fB : C(B', B)) (fC : C(C', C)) (fD : C(D', D)) (fP : C(P', P))
    (hg : ∀ c, fB (g' c) = g (fC c)) (hi_comm : ∀ c, fD (i' c) = i (fC c))
    (hj : ∀ b, fP (j' b) = j (fB b)) (hh : ∀ d, fP (h' d) = h (fD d))
    (hfB : IsHtpyEquiv fB) (hfC : IsHtpyEquiv fC) (hfD : IsHtpyEquiv fD) :
    IsHtpyEquiv fP := by
  have hsq : fP.comp (DoubleCyl.collapse po') =
      (DoubleCyl.collapse po).comp (DoubleCyl.map fB fC fD hg hi_comm) := by
    ext x; refine Quot.inductionOn x ?_
    rintro ((b | ⟨t, c⟩) | d)
    · simp only [DoubleCyl.collapse, DoubleCyl.map, DoubleCyl.desc, DoubleCyl.inB,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]; exact hj b
    · simp only [DoubleCyl.collapse, DoubleCyl.map, DoubleCyl.desc, DoubleCyl.inMid,
        ContinuousMap.comp_apply, ContinuousMap.prodMk, ContinuousMap.fst, ContinuousMap.snd,
        ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr]
      rw [hj (g' c), hg c]
    · simp only [DoubleCyl.collapse, DoubleCyl.map, DoubleCyl.desc, DoubleCyl.inD,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]; exact hh d
  have h1 : IsHtpyEquiv (fP.comp (DoubleCyl.collapse po')) := by
    rw [hsq]
    exact isHtpyEquiv_comp (DoubleCyl.map_isHtpyEquiv fB fC fD hg hi_comm hfB hfC hfD)
      (DoubleCyl.collapse_isHtpyEquiv po hi)
  exact isHtpyEquiv_cancel_right (DoubleCyl.collapse_isHtpyEquiv po' hi') h1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.SkelHtpy

/-!
# Single-Skeleton Homotopy Extension Property on `GeomReal S`

Proves `GeomRealCellHEP` from `SkelHtpyState`, `extendSkelHtpyState`, and `hornExtendIter`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit hiding NonDeg
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.SkelHtpy

private lemma coherent_state_eq {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x)
    {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n) (hmn : m ≤ n) (x : S.obj d) :
    (seq n).H d hdn x = (seq m).H d hdm x := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    exact (hcoh k d (le_trans hdm hmk) x).trans (ih (le_trans hdm hmk))

private noncomputable def assembleHomotopy {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x) :
    { H : C(unitInterval × GeomReal S, B) //
      (∀ y : GeomReal S, H (0, y) = h y) ∧
      (∀ (d : ℕ) (x : S.obj d) (r : unitInterval) (t : StdSimplex d),
        H (r, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = (seq d).H d le_rfl x (r, t)) } := by
  let Hraw : unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) → B :=
    fun q => (seq q.2.1.1).H q.2.1.1 le_rfl q.2.1.2 (q.1, q.2.2)
  have hrel : ∀ (r : unitInterval)
      (a b : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1),
      GeomRealRel S a b → Hraw (r, a) = Hraw (r, b) := by
    intro r a b hab
    cases hab with
    | @glue m n α x t =>
      dsimp only [Hraw]
      let N := max m n
      rw [← coherent_state_eq seq hcoh le_rfl (le_max_left m n) (le_max_left m n) (S.map α x),
          ← coherent_state_eq seq hcoh le_rfl (le_max_right m n) (le_max_right m n) x]
      exact (seq N).compat m n (le_max_left m n) (le_max_right m n) α x r t
  let Hfun : unitInterval × GeomReal S → B :=
    fun p => Quot.lift (fun a => Hraw (p.1, a)) (hrel p.1) p.2
  have hHraw_cont : Continuous Hraw := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r, ⟨⟨d, x⟩, t⟩⟩
    let idx : Σ n : ℕ, S.obj n := ⟨d, x⟩
    let U : Set (unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1)) :=
      Set.univ ×ˢ (Sigma.mk idx '' Set.univ)
    have hU_open : IsOpen U := isOpen_univ.prod (isOpenMap_sigmaMk _ isOpen_univ)
    have hmem : (r, ⟨idx, t⟩) ∈ U := ⟨Set.mem_univ _, t, Set.mem_univ _, rfl⟩
    have hOn : ContinuousOn Hraw U := by
      rw [continuousOn_iff_continuous_restrict, continuous_def]
      intro V hV
      have hopen_map : IsOpenMap (fun q : unitInterval × StdSimplex d =>
          (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) :=
        IsOpenMap.prodMap IsOpenMap.id isOpenMap_sigmaMk
      have hpre_eq : (Set.restrict U Hraw) ⁻¹' V =
          Subtype.val ⁻¹' ((fun q : unitInterval × StdSimplex d =>
            (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) ''
            (((seq d).H d le_rfl x) ⁻¹' V)) := by
        ext ⟨⟨r', ⟨p', t'⟩⟩, hmem'⟩
        rcases hmem'.2 with ⟨u, _, hu⟩; cases hu
        simp only [Set.mem_preimage, Set.restrict_apply, Set.mem_image, Prod.mk.injEq,
          Sigma.mk.inj_iff, heq_eq_eq]
        constructor
        · intro hV'; exact ⟨(r', u), hV', rfl, trivial, rfl⟩
        · rintro ⟨⟨r'', u''⟩, hV'', hr, _, hu'⟩; cases hr; cases hu'; exact hV''
      rw [hpre_eq]
      exact (hopen_map _ (hV.preimage ((seq d).H d le_rfl x).continuous)).preimage
        continuous_subtype_val
    exact hOn.continuousAt (hU_open.mem_nhds hmem)
  refine ⟨⟨Hfun, continuous_of_id_prod_quot Hfun hHraw_cont⟩, ?_, fun _ _ _ _ => rfl⟩
  intro y
  induction y using Quot.ind with
  | _ p => rcases p with ⟨⟨d, x⟩, t⟩; exact (seq d).H0 d le_rfl x t

private lemma state_cast_H {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {a b : ℕ} (hab : a = b) (st : SkelHtpyState S h a)
    {d : ℕ} (hd : d ≤ b) (x : S.obj d) :
    (hab ▸ st : SkelHtpyState S h b).H d hd x = st.H d (hab ▸ hd) x := by
  subst hab; rfl

private lemma hornExtendIter_cast {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {k m₁ m₂ : ℕ} (st : SkelHtpyState S h k)
    (hm : m₁ = m₂) {d : ℕ} (hd : d ≤ k + m₁) (x : S.obj d) :
    (hornExtendIter st m₁).H d hd x = (hornExtendIter st m₂).H d (hm ▸ hd) x := by
  subst hm; rfl

/-- Single-skeleton homotopy extension property on `GeomReal S`. -/
theorem geomRealCellHEP : GeomRealCellHEP := by
  intro S Y _ k y₀ h hh g hg0 hgb
  have hstk : ∃ st : SkelHtpyState S h k,
      (∀ d (hd : d < k) (x : S.obj d) (s : unitInterval) (t : StdSimplex d),
        st.H d (le_of_lt hd) x (s, t) = y₀) ∧
      (∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (s : unitInterval) (t : StdSimplex k),
        st.H k le_rfl x (s, t) = g x hx (s, t)) := by
    cases k with
    | zero =>
      refine ⟨{
        H := fun d hd x =>
          have hd0 : d = 0 := Nat.le_zero.mp hd
          hd0 ▸ g (hd0 ▸ x) (by rintro ⟨m, _, _, hm, _⟩; exact Nat.not_lt_zero m hm)
        H0 := fun d hd x t => by
          have hd0 : d = 0 := Nat.le_zero.mp hd; subst hd0; exact hg0 x _ t
        compat := fun a b ha hb α x r t => by
          have ha0 : a = 0 := Nat.le_zero.mp ha
          have hb0 : b = 0 := Nat.le_zero.mp hb
          subst ha0; subst hb0
          have hα : α = 𝟙 _ := by
            apply SimplexCategory.Hom.ext; ext i
            exact (Nat.lt_one_iff.mp (α.toOrderHom i).2).trans
              (Nat.lt_one_iff.mp (i.2)).symm
          subst hα; rw [S.map_id, SimplexCategory.toTop.map_id]; rfl
      }, fun d hd => (Nat.not_lt_zero d hd).elim, fun x hx s t => rfl⟩
    | succ k' =>
      let stBelow : SkelHtpyState S h k' :=
        { H := fun _ _ _ => ContinuousMap.const _ y₀
          H0 := fun d hd x t => (hh d (Nat.lt_succ_of_le hd) x t).symm
          compat := fun _ _ _ _ _ _ _ _ => rfl }
      let st := extendSkelHtpyState stBelow (fun x hx => g x hx)
        (fun x hx t => hg0 x hx t)
        (fun x hx i r u => hgb x hx r (faceMap i u) (faceMap_mem_stdSimplexBdry i u))
      refine ⟨st, ?_, ?_⟩
      · intro d hd x s t
        have hle : d ≤ k' := Nat.lt_succ_iff.mp hd
        dsimp only [st, extendSkelHtpyState]; rw [dif_pos hle]; rfl
      · intro x hx s t
        dsimp only [st, extendSkelHtpyState]
        rw [dif_neg (by omega), dif_pos (show SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.NonDeg S (k' + 1) x from hx)]
  obtain ⟨stK, hstK_lt, hstK_eq⟩ := hstk
  let seq : ∀ n, SkelHtpyState S h n := fun n =>
    if hle : n ≤ k then
      { H := fun d hd x => stK.H d (le_trans hd hle) x
        H0 := fun d hd x t => stK.H0 d (le_trans hd hle) x t
        compat := fun a b ha hb α x r t =>
          stK.compat a b (le_trans ha hle) (le_trans hb hle) α x r t }
    else
      have hkn : k + (n - k) = n := by omega
      hkn ▸ hornExtendIter stK (n - k)
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x := by
    intro n d hd x
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      dsimp only [seq]; rw [dif_pos h1, dif_pos h0]
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        dsimp only [seq]; rw [dif_neg h1, dif_pos le_rfl]
        rw [state_cast_H (by omega : n + (n + 1 - n) = n + 1)]
        rw [hornExtendIter_cast stK (by omega : n + 1 - n = 1)]
        dsimp only [hornExtendIter, hornExtendStep, extendSkelHtpyState]
        exact dif_pos hd
      · dsimp only [seq]; rw [dif_neg h1, dif_neg h0]
        rw [state_cast_H (by omega : k + (n + 1 - k) = n + 1),
            state_cast_H (by omega : k + (n - k) = n)]
        rw [hornExtendIter_cast stK (by omega : n + 1 - k = (n - k) + 1)]
        dsimp only [hornExtendIter, hornExtendStep, extendSkelHtpyState]
        exact dif_pos (by omega : d ≤ k + (n - k))
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
  refine ⟨H, hH0, ?_, ?_⟩
  · intro d hd x t s
    rw [hHcell d x s t]
    dsimp only [seq]; rw [dif_pos (le_of_lt hd)]
    exact hstK_lt d hd x s t
  · intro x hx s t
    rw [hHcell k x s t]
    dsimp only [seq]; rw [dif_pos le_rfl]
    exact hstK_eq x hx s t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP

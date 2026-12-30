import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad

/-!
# Hausdorffness of Geometric Realizations (`T2Space (GeomReal S)`)

Builds a separating continuous real-valued function on `GeomReal S` for any two distinct
points `y₀ ≠ y₁` by placing a polynomial bump on the higher-dimensional normal-form cell
and extending inductively to higher skeleta via radial cone extension.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad

/-- A compatible family of continuous real-valued functions on the `k`-skeleton of `S`. -/
private structure SkFunc (S : SimpSet) (k : ℕ) where
  fn : ∀ d ≤ k, S.obj d → C(StdSimplex d, ℝ)
  compat : ∀ (a : ℕ) (ha : a ≤ k) (b : ℕ) (hb : b ≤ k)
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (x : S.obj b) (t : StdSimplex a),
    fn a ha (S.map α x) t = fn b hb x (SimplexCategory.toTop.map α t)

/-- Boundary agreement lemma for `SkFunc S k` on two faces of `Δ^{k+1}`. -/
private lemma skFunc_face_agree (S : SimpSet) (k : ℕ) (F : SkFunc S k) (x : S.obj (k + 1))
    (i j : Fin (k + 2)) (t : StdSimplex (k + 1)) (hi : t.1 i = 0) (hj : t.1 j = 0) :
    F.fn k le_rfl (S.map (SimplexCategory.δ i) x) (dropCoord i t hi) =
    F.fn k le_rfl (S.map (SimplexCategory.δ j) x) (dropCoord j t hj) := by
  by_cases hij : i = j
  · subst hij; rfl
  · cases k with
    | zero =>
      have hsum : (t.1 (0 : Fin 2) : ℝ) + (t.1 (1 : Fin 2) : ℝ) = 1 := by
        have hv := congrArg NNReal.toReal t.2
        rw [NNReal.coe_sum] at hv
        have h : ∑ a : Fin 2, (t.1 a : ℝ) = 1 := hv
        simpa [Fin.sum_univ_two] using h
      have h0 : (t.1 (0 : Fin 2) : ℝ) = 0 := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact_mod_cast hi | exact_mod_cast hj
      have h1 : (t.1 (1 : Fin 2) : ℝ) = 0 := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact_mod_cast hi | exact_mod_cast hj
      linarith
    | succ k' =>
      suffices hlt : ∀ (a b : Fin (k' + 3)) (ha : t.1 a = 0) (hb : t.1 b = 0), a < b →
          F.fn (k' + 1) le_rfl (S.map (SimplexCategory.δ a) x) (dropCoord a t ha) =
          F.fn (k' + 1) le_rfl (S.map (SimplexCategory.δ b) x) (dropCoord b t hb) by
        rcases lt_or_gt_of_ne hij with h | h
        · exact hlt i j hi hj h
        · exact (hlt j i hj hi h).symm
      intro a b ha hb hab
      have hb_ne0 : b ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab)
      let b' : Fin (k' + 2) := b.pred hb_ne0
      have hb' : b'.succ = b := Fin.succ_pred b hb_ne0
      have hab' : a.1 ≤ b'.1 := by
        have : a.1 < b.1 := hab
        have : b'.1 + 1 = b.1 := congrArg Fin.val hb'
        omega
      let a' : Fin (k' + 2) := ⟨a.1, by omega⟩
      have ha'b' : a' ≤ b' := hab'
      have hδ : SimplexCategory.δ a' ≫ SimplexCategory.δ b =
          SimplexCategory.δ b' ≫ SimplexCategory.δ a := by
        have h := SimplexCategory.δ_comp_δ (n := k') ha'b'
        have ha_eq : a'.castSucc = a := Fin.ext rfl
        rw [hb', ha_eq] at h; exact h
      have ha_zero : (dropCoord b t hb).1 a' = 0 := by
        change t.1 (b.succAbove a') = 0
        have hlt_ab : a'.castSucc < b := by show a.1 < b.1; exact hab
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_ab]
        exact ha
      let v : StdSimplex k' := dropCoord a' (dropCoord b t hb) ha_zero
      have hv_b : SimplexCategory.toTop.map (SimplexCategory.δ a') v = dropCoord b t hb :=
        toTopMap_delta_dropCoord a' (dropCoord b t hb) ha_zero
      have hv_a : SimplexCategory.toTop.map (SimplexCategory.δ b') v = dropCoord a t ha := by
        have h1 : SimplexCategory.toTop.map (SimplexCategory.δ a)
            (SimplexCategory.toTop.map (SimplexCategory.δ b') v) = t := by
          change (SimplexCategory.toTop.map (SimplexCategory.δ b') ≫
            SimplexCategory.toTop.map (SimplexCategory.δ a)) v = t
          rw [← SimplexCategory.toTop.map_comp, ← hδ, SimplexCategory.toTop.map_comp]
          change SimplexCategory.toTop.map (SimplexCategory.δ b)
            (SimplexCategory.toTop.map (SimplexCategory.δ a') v) = t
          rw [hv_b, toTopMap_delta_dropCoord]
        rw [← dropCoord_toTopMap_delta a (SimplexCategory.toTop.map (SimplexCategory.δ b') v)]
        congr 1
      rw [← hv_a, ← hv_b,
        ← F.compat k' (Nat.le_succ k') (k' + 1) le_rfl (SimplexCategory.δ b') (S.map (SimplexCategory.δ a) x) v,
        ← F.compat k' (Nat.le_succ k') (k' + 1) le_rfl (SimplexCategory.δ a') (S.map (SimplexCategory.δ b) x) v,
        ← S.map_comp, ← S.map_comp, hδ]

/-- Extend a compatible `SkFunc S k` to `SkFunc S (k + 1)` via radial cone extension. -/
private noncomputable def extendSkFunc (S : SimpSet) (k : ℕ) (F : SkFunc S k) : SkFunc S (k + 1) := by
  classical
  let extND (x : S.obj (k + 1)) : C(StdSimplex (k + 1), ℝ) :=
    let g_fun : simpBoundary (k + 1) → ℝ := fun t =>
      F.fn k le_rfl (S.map (SimplexCategory.δ (Classical.choose t.2)) x)
        (dropCoord (Classical.choose t.2) t.1 (Classical.choose_spec t.2))
    have hg_eq : ∀ (i : Fin (k + 2)) (t : simpBoundary (k + 1)) (hi : t.1.1 i = 0),
        g_fun t = F.fn k le_rfl (S.map (SimplexCategory.δ i) x) (dropCoord i t.1 hi) :=
      fun i t hi => skFunc_face_agree S k F x (Classical.choose t.2) i t.1 (Classical.choose_spec t.2) hi
    have hg_cont : Continuous g_fun := by
      rw [continuous_iff_isClosed]
      intro C hC
      let Fi (i : Fin (k + 2)) : Set (simpBoundary (k + 1)) := { t | t.1.1 i = 0 }
      have hFi_closed : ∀ i, IsClosed (Fi i) := fun i =>
        isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
          continuous_const
      have hEq : g_fun ⁻¹' C = ⋃ i : Fin (k + 2), (g_fun ⁻¹' C) ∩ Fi i := by
        ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Fi, Set.mem_setOf_eq]
        exact ⟨fun ht => let ⟨i, hi⟩ := t.2; ⟨i, ht, hi⟩, fun ⟨_, ht, _⟩ => ht⟩
      rw [hEq]
      refine isClosed_iUnion_of_finite fun i => ?_
      let gi : Fi i → ℝ := fun t =>
        F.fn k le_rfl (S.map (SimplexCategory.δ i) x) (dropCoord i t.1.1 t.2)
      have hgi_cont : Continuous gi := by
        have hval : Continuous (fun t : Fi i => (t.1.1.1 : Fin (k + 2) → NNReal)) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hdrop : Continuous (fun t : Fi i => dropCoord i t.1.1 t.2) :=
          Continuous.subtype_mk (continuous_pi fun j => (continuous_apply (i.succAbove j)).comp hval) _
        exact (F.fn k le_rfl (S.map (SimplexCategory.δ i) x)).continuous.comp hdrop
      have hpre : (g_fun ⁻¹' C) ∩ Fi i = Subtype.val '' (gi ⁻¹' C) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨htC, hti⟩
          refine ⟨⟨t, hti⟩, ?_, rfl⟩
          change gi ⟨t, hti⟩ ∈ C
          simpa [gi, hg_eq i t hti] using htC
        · rintro ⟨⟨t', ht'i⟩, ht'C, rfl⟩
          refine ⟨?_, ht'i⟩
          simpa [gi, hg_eq i t' ht'i] using ht'C
      rw [hpre]
      exact (hFi_closed i).isClosedMap_subtype_val _ (hC.preimage hgi_cont)
    radExtend ⟨g_fun, hg_cont⟩
  have hextND_delta : ∀ (x : S.obj (k + 1)) (i : Fin (k + 2)) (t : StdSimplex k),
      extND x (SimplexCategory.toTop.map (SimplexCategory.δ i) t) =
      F.fn k le_rfl (S.map (SimplexCategory.δ i) x) t := by
    intro x i t
    have hbd : SimplexCategory.toTop.map (SimplexCategory.δ i) t ∈ simpBoundary (k + 1) :=
      ⟨i, toTopMap_delta_zero i t⟩
    dsimp only [extND]
    rw [radExtend_boundary _ _ hbd]
    change F.fn k le_rfl (S.map (SimplexCategory.δ (Classical.choose hbd)) x)
        (dropCoord (Classical.choose hbd) _ (Classical.choose_spec hbd)) = _
    rw [skFunc_face_agree S k F x (Classical.choose hbd) i _ (Classical.choose_spec hbd)
      (toTopMap_delta_zero i t), dropCoord_toTopMap_delta]
  let fn1 (d : ℕ) (hd : d ≤ k + 1) (x : S.obj d) : C(StdSimplex d, ℝ) :=
    if hdk : d ≤ k then F.fn d hdk x
    else
      have hdeq : d = k + 1 := by omega
      let x' : S.obj (k + 1) := hdeq ▸ x
      let f' : C(StdSimplex (k + 1), ℝ) :=
        if hdeg : IsDegenerate S x' then
          let hdec := nondeg_decomp S x'
          let r := Classical.choose hdec
          let hspec := Classical.choose_spec hdec
          let σ := Classical.choose hspec
          let hspec2 := Classical.choose_spec hspec
          let y := Classical.choose hspec2
          have hr : r ≤ k := by
            rcases hdeg with ⟨d₀, σ₀, y₀, hd₀, hσ₀⟩
            obtain ⟨r₀, σ₁, y₁, hσ₁_surj, hy₁_nd, hσ₁y⟩ := nondeg_decomp S y₀
            have hle : r₀ ≤ d₀ := by
              have hcard := Fintype.card_le_of_surjective σ₁.toOrderHom hσ₁_surj
              simp only [Fintype.card_fin] at hcard; change r₀ + 1 ≤ d₀ + 1 at hcard; omega
            have heq : S.map (σ₀ ≫ σ₁) y₁ = x' := by rw [S.map_comp, hσ₁y, hσ₀]
            obtain ⟨r', σ', ι', hr'le, hσ'_surj, _, hfac⟩ := epi_mono_factor (σ₀ ≫ σ₁)
            obtain ⟨r₂, σ₂, y₂, hσ₂_surj, hy₂_nd, hσ₂y⟩ := nondeg_decomp S (S.map ι' y₁)
            have hle2 : r₂ ≤ r' := by
              have hcard := Fintype.card_le_of_surjective σ₂.toOrderHom hσ₂_surj
              simp only [Fintype.card_fin] at hcard; change r₂ + 1 ≤ r' + 1 at hcard; omega
            have hle3 : r' ≤ r₀ := hr'le
            have hcomp : S.map (σ' ≫ σ₂) y₂ = x' := by
              rw [S.map_comp, hσ₂y, ← S.map_comp, hfac, heq]
            have hspec3 := Classical.choose_spec hspec2
            obtain ⟨hr_eq, _, _⟩ := eilenberg_zilber_unique σ (σ' ≫ σ₂) hspec3.1
              (hσ₂_surj.comp hσ'_surj) y y₂ hspec3.2.1 hy₂_nd (hspec3.2.2.trans hcomp.symm)
            omega
          (F.fn r hr y).comp (SimplexCategory.toTop.map σ)
        else extND x'
      hdeq.symm ▸ f'
  have hfn1_le : ∀ (d : ℕ) (hd : d ≤ k) (x : S.obj d), fn1 d (Nat.le_succ_of_le hd) x = F.fn d hd x :=
    fun d hd x => dif_pos hd
  have hfn1_deg : ∀ (x : S.obj (k + 1)) (r : ℕ) (hr : r ≤ k)
      (α : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk r) (y : S.obj r),
      S.map α y = x → ∀ t : StdSimplex (k + 1),
      fn1 (k + 1) le_rfl x t = F.fn r hr y (SimplexCategory.toTop.map α t) := by
    intro x r hr α y hα t
    have hdeg : IsDegenerate S x := ⟨r, α, y, Nat.lt_succ_of_le hr, hα⟩
    set r0 := Classical.choose (nondeg_decomp S x)
    set σ0 := Classical.choose (Classical.choose_spec (nondeg_decomp S x))
    set y0 := Classical.choose (Classical.choose_spec (Classical.choose_spec (nondeg_decomp S x)))
    have hspec0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (nondeg_decomp S x)))
    obtain ⟨r', σ', ι', hr'le, hσ'_surj, _, hfac⟩ := epi_mono_factor α
    obtain ⟨r₂, σ₂, y₂, hσ₂_surj, hy₂_nd, hσ₂y⟩ := nondeg_decomp S (S.map ι' y)
    have hle2 : r₂ ≤ r' := by
      have hcard := Fintype.card_le_of_surjective σ₂.toOrderHom hσ₂_surj
      simp only [Fintype.card_fin] at hcard; change r₂ + 1 ≤ r' + 1 at hcard; omega
    have hr2k : r₂ ≤ k := le_trans hle2 (le_trans hr'le hr)
    have hcomp : S.map (σ' ≫ σ₂) y₂ = x := by rw [S.map_comp, hσ₂y, ← S.map_comp, hfac, hα]
    obtain ⟨hr_eq, hσ_eq, hy_eq⟩ := eilenberg_zilber_unique σ0 (σ' ≫ σ₂) hspec0.1
      (hσ₂_surj.comp hσ'_surj) y0 y₂ hspec0.2.1 hy₂_nd (hspec0.2.2.trans hcomp.symm)
    have hr0 : r0 ≤ k := by change Classical.choose (nondeg_decomp S x) ≤ k; rw [hr_eq]; exact hr2k
    have hfn : fn1 (k + 1) le_rfl x t = F.fn r0 hr0 y0 (SimplexCategory.toTop.map σ0 t) := by
      simp only [fn1, dif_neg (Nat.not_succ_le_self k), dif_pos hdeg]; rfl
    rw [hfn]
    have hstep : ∀ (a : ℕ) (ha : a ≤ k) (σa : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk a)
        (ya : S.obj a) (heq : a = r₂), heq ▸ σa = σ' ≫ σ₂ → heq ▸ ya = y₂ →
        F.fn a ha ya (SimplexCategory.toTop.map σa t) =
        F.fn r₂ hr2k y₂ (SimplexCategory.toTop.map (σ' ≫ σ₂) t) := by
      rintro _ _ _ _ rfl rfl rfl; rfl
    rw [hstep r0 hr0 σ0 y0 hr_eq hσ_eq hy_eq, SimplexCategory.toTop.map_comp]
    change F.fn r₂ hr2k y₂ (SimplexCategory.toTop.map σ₂ (SimplexCategory.toTop.map σ' t)) = _
    rw [← F.compat r' (le_trans hr'le hr) r₂ hr2k σ₂ y₂ (SimplexCategory.toTop.map σ' t), hσ₂y,
      F.compat r' (le_trans hr'le hr) r hr ι' y (SimplexCategory.toTop.map σ' t)]
    change F.fn r hr y ((SimplexCategory.toTop.map σ' ≫ SimplexCategory.toTop.map ι') t) = _
    rw [← SimplexCategory.toTop.map_comp, hfac]
  refine ⟨fn1, fun a ha b hb α x t => ?_⟩
  by_cases hbk : b ≤ k
  · rw [hfn1_le b hbk]
    by_cases hak : a ≤ k
    · rw [hfn1_le a hak]; exact F.compat a hak b hbk α x t
    · have haeq : a = k + 1 := by omega
      subst haeq
      exact hfn1_deg (S.map α x) b hbk α x rfl t
  · have hbeq : b = k + 1 := by omega
    subst hbeq
    by_cases hdeg : IsDegenerate S x
    · rcases hdeg with ⟨d₀, σ₀, y₀, hd₀, rfl⟩
      have hd₀k : d₀ ≤ k := Nat.le_of_lt_succ hd₀
      rw [hfn1_deg (S.map σ₀ y₀) d₀ hd₀k σ₀ y₀ rfl, ← S.map_comp]
      change fn1 a ha (S.map (α ≫ σ₀) y₀) t =
        F.fn d₀ hd₀k y₀ ((SimplexCategory.toTop.map α ≫ SimplexCategory.toTop.map σ₀) t)
      rw [← SimplexCategory.toTop.map_comp]
      by_cases hak : a ≤ k
      · rw [hfn1_le a hak]; exact F.compat a hak d₀ hd₀k (α ≫ σ₀) y₀ t
      · have haeq : a = k + 1 := by omega
        subst haeq
        exact hfn1_deg (S.map (α ≫ σ₀) y₀) d₀ hd₀k (α ≫ σ₀) y₀ rfl t
    · have hfn_x : fn1 (k + 1) le_rfl x = extND x := by
        simp only [fn1, dif_neg (Nat.not_succ_le_self k), dif_neg hdeg]
      obtain ⟨r, σ, ι, hrle, hσ_surj, hι_inj, hfac⟩ := epi_mono_factor α
      by_cases hrk : r ≤ k
      · obtain ⟨i, ι', hι'⟩ := mono_factors_delta hrk ι hι_inj
        have hαeq : α = (σ ≫ ι') ≫ SimplexCategory.δ i := by
          rw [Category.assoc, hι', hfac]
        rw [hαeq, S.map_comp, SimplexCategory.toTop.map_comp]
        change fn1 a ha (S.map (σ ≫ ι') (S.map (SimplexCategory.δ i) x)) t =
          fn1 (k + 1) le_rfl x (SimplexCategory.toTop.map (SimplexCategory.δ i)
            (SimplexCategory.toTop.map (σ ≫ ι') t))
        rw [hfn_x, hextND_delta]
        by_cases hak : a ≤ k
        · rw [hfn1_le a hak]; exact F.compat a hak k le_rfl (σ ≫ ι') _ t
        · have haeq : a = k + 1 := by omega
          subst haeq
          exact hfn1_deg _ k le_rfl (σ ≫ ι') _ rfl t
      · have hreq : r = k + 1 := by omega
        subst hreq
        have haeq : a = k + 1 := by
          have hcard := Fintype.card_le_of_surjective σ.toOrderHom hσ_surj
          simp only [Fintype.card_fin] at hcard; change k + 2 ≤ a + 1 at hcard; omega
        subst haeq
        have hσid : σ = 𝟙 _ := by
          apply SimplexCategory.Hom.ext; ext i
          exact congrArg Fin.val (orderHom_eq_id_of_surj σ.toOrderHom hσ_surj i)
        have hιid : ι = 𝟙 _ := by
          apply SimplexCategory.Hom.ext; ext i
          exact congrArg Fin.val (orderHom_eq_id_of_surj ι.toOrderHom
            (Finite.injective_iff_surjective.mp hι_inj) i)
        have hαid : α = 𝟙 _ := by rw [← hfac, hσid, hιid, Category.id_comp]
        rw [hαid, S.map_id, SimplexCategory.toTop.map_id]; rfl

/-- Separate two distinct points of `GeomReal S` by a continuous real-valued function. -/
private lemma exists_sep_func (S : SimpSet) {y₀ y₁ : GeomReal S} (hne : y₀ ≠ y₁) :
    ∃ φ : C(GeomReal S, ℝ), φ y₀ ≠ φ y₁ := by
  classical
  suffices h : ∀ (y₀ y₁ : GeomReal S), y₀ ≠ y₁ → (normMap S y₁).dim ≤ (normMap S y₀).dim →
      ∃ φ : C(GeomReal S, ℝ), φ y₀ ≠ φ y₁ by
    rcases le_total (normMap S y₁).dim (normMap S y₀).dim with hle | hle
    · exact h y₀ y₁ hne hle
    · obtain ⟨φ, hφ⟩ := h y₁ y₀ hne.symm hle
      exact ⟨φ, hφ.symm⟩
  intro y₀ y₁ hne hdim
  set p₀ := normMap S y₀
  set p₁ := normMap S y₁
  let k0 := p₀.dim
  let bump : C(StdSimplex k0, ℝ) :=
    if hsame : p₁.dim = k0 ∧ HEq p₁.simplex p₀.simplex then
      { toFun := fun t => (∏ i : Fin (k0 + 1), (t.1 i : ℝ)) * dist t (hsame.1 ▸ p₁.pt)
        continuous_toFun := (continuous_finset_prod _ fun i _ =>
          NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).mul
          (continuous_id.dist continuous_const) }
    else
      { toFun := fun t => ∏ i : Fin (k0 + 1), (t.1 i : ℝ)
        continuous_toFun := continuous_finset_prod _ fun i _ =>
          NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val) }
  have hbump_bd : ∀ t : StdSimplex k0, t ∈ simpBoundary k0 → bump t = 0 := by
    intro t ⟨i, hi⟩
    have hprod : (∏ j : Fin (k0 + 1), (t.1 j : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    dsimp only [bump]; split_ifs <;> simp [hprod]
  let F0 : SkFunc S k0 :=
    { fn := fun d hd x =>
        if h : d = k0 ∧ HEq x p₀.simplex then h.1.symm ▸ bump else ContinuousMap.const _ 0
      compat := fun a ha b hb α x t => by
        by_cases h1 : a = k0 ∧ HEq (S.map α x) p₀.simplex
        · rcases h1 with ⟨rfl, hx_eq⟩
          have hbeq : b = k0 := by
            have h1' : k0 ≤ b := by
              obtain ⟨r, σ, ι, hrle, _, _, hfac⟩ := epi_mono_factor α
              have hr_ge : k0 ≤ r := by
                by_contra hlt; push_neg at hlt
                apply p₀.nondeg
                refine ⟨r, σ, S.map ι x, hlt, ?_⟩
                rw [← S.map_comp, hfac]; exact eq_of_heq hx_eq
              omega
            omega
          subst hbeq
          have hx' : S.map α x = p₀.simplex := eq_of_heq hx_eq
          have hα_surj : Function.Surjective α.toOrderHom := by
            obtain ⟨r, σ, ι, hrle, hσ_surj, hι_inj, hfac⟩ := epi_mono_factor α
            have hreq : r = k0 := by
              by_contra hne_r
              have hlt : r < k0 := lt_of_le_of_ne hrle hne_r
              exact p₀.nondeg ⟨r, σ, S.map ι x, hlt, by rw [← S.map_comp, hfac, hx']⟩
            subst hreq
            have hιid : ι = 𝟙 _ := by
              apply SimplexCategory.Hom.ext; ext i
              exact congrArg Fin.val (orderHom_eq_id_of_surj ι.toOrderHom
                (Finite.injective_iff_surjective.mp hι_inj) i)
            rw [← hfac, hιid, Category.comp_id]; exact hσ_surj
          have hαid : α = 𝟙 _ := by
            apply SimplexCategory.Hom.ext; ext i
            exact congrArg Fin.val (orderHom_eq_id_of_surj α.toOrderHom hα_surj i)
          subst hαid
          rw [S.map_id, SimplexCategory.toTop.map_id]; rfl
        · dsimp only
          rw [dif_neg h1]
          by_cases h2 : b = k0 ∧ HEq x p₀.simplex
          · rcases h2 with ⟨rfl, hx_eq⟩
            rw [dif_pos ⟨rfl, hx_eq⟩]
            have hx' : x = p₀.simplex := eq_of_heq hx_eq
            have hbd : SimplexCategory.toTop.map α t ∈ simpBoundary k0 := by
              by_cases hak : a = k0
              · subst hak
                by_cases hsurj : Function.Surjective α.toOrderHom
                · have hαid : α = 𝟙 _ := by
                    apply SimplexCategory.Hom.ext; ext i
                    exact congrArg Fin.val (orderHom_eq_id_of_surj α.toOrderHom hsurj i)
                  subst hαid; rw [S.map_id] at h1
                  exact False.elim (h1 ⟨rfl, hx_eq⟩)
                · obtain ⟨i, hi⟩ : ∃ i : Fin (k0 + 1), i ∉ Set.range α.toOrderHom := by
                    by_contra hall; push_neg at hall; exact hsurj hall
                  refine ⟨i, ?_⟩
                  rw [toTopMap_apply]
                  have hemp : Finset.univ.filter (fun j : Fin (k0 + 1) => α.toOrderHom j = i) = ∅ := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.not_mem_empty, iff_false]; intro h; exact hi ⟨j, h⟩
                  rw [hemp, Finset.sum_empty]
              · have halt : a < k0 := lt_of_le_of_ne ha hak
                have hcard : (Finset.univ.image α.toOrderHom).card < Fintype.card (Fin (k0 + 1)) := by
                  calc (Finset.univ.image α.toOrderHom).card
                      ≤ Finset.univ.card := Finset.card_image_le
                    _ = a + 1 := by simp
                    _ < k0 + 1 := by omega
                    _ = Fintype.card (Fin (k0 + 1)) := by simp
                obtain ⟨i, hi⟩ : ∃ i : Fin (k0 + 1), i ∉ Finset.univ.image α.toOrderHom := by
                  by_contra hall; push_neg at hall
                  have : Finset.univ.image α.toOrderHom = Finset.univ :=
                    Finset.eq_univ_iff_forall.mpr fun j => hall j
                  rw [this, Finset.card_univ] at hcard; exact lt_irrefl _ hcard
                refine ⟨i, ?_⟩
                rw [toTopMap_apply]
                have hemp : Finset.univ.filter (fun j : Fin (a + 1) => α.toOrderHom j = i) = ∅ := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.not_mem_empty, iff_false]
                  intro h; exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
                rw [hemp, Finset.sum_empty]
            exact (hbump_bd _ hbd).symm
          · rw [dif_neg h2]; rfl }
  let seq : ∀ n : ℕ, SkFunc S (k0 + n) :=
    Nat.rec F0 (fun n prev => extendSkFunc S (k0 + n) prev)
  have hseq_ext : ∀ (n : ℕ) (d : ℕ) (hd : d ≤ k0 + n) (x : S.obj d),
      (seq (n + 1)).fn d (Nat.le_succ_of_le hd) x = (seq n).fn d hd x := by
    intro n d hd x
    simp only [seq, extendSkFunc, dif_pos hd]
  have hseq_le : ∀ (m n : ℕ) (hmn : m ≤ n) (d : ℕ) (hd : d ≤ k0 + m) (x : S.obj d),
      (seq n).fn d (le_trans hd (Nat.add_le_add_left hmn k0)) x = (seq m).fn d hd x := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ _; rfl
    | @step n hmn ih =>
      intro d hd x
      exact (hseq_ext n d _ x).trans (ih d hd x)
  let φ : C(GeomReal S, ℝ) :=
    { toFun := Quot.lift (fun p => (seq p.1.1).fn p.1.1 (Nat.le_add_left p.1.1 k0) p.1.2 p.2) (by
        intro a b hab
        cases hab with
        | glue α x t =>
          rename_i m' n'
          let N := max m' n'
          have hm : m' ≤ k0 + N := le_trans (le_max_left m' n') (Nat.le_add_left N k0)
          have hn : n' ≤ k0 + N := le_trans (le_max_right m' n') (Nat.le_add_left N k0)
          have h1 : (seq m').fn m' (Nat.le_add_left m' k0) (S.map α x) t =
              (seq N).fn m' hm (S.map α x) t :=
            (hseq_le m' N (le_max_left m' n') m' (Nat.le_add_left m' k0) (S.map α x) |>
              fun h => congrArg (fun f : C(StdSimplex m', ℝ) => f t) h).symm
          have h2 : (seq n').fn n' (Nat.le_add_left n' k0) x (SimplexCategory.toTop.map α t) =
              (seq N).fn n' hn x (SimplexCategory.toTop.map α t) :=
            (hseq_le n' N (le_max_right m' n') n' (Nat.le_add_left n' k0) x |>
              fun h => congrArg (fun f : C(StdSimplex n', ℝ) => f _) h).symm
          dsimp only
          rw [h1, h2]
          exact (seq N).compat m' hm n' hn α x t)
      continuous_toFun := continuous_quot_lift _ (continuous_sigma fun p =>
        ((seq p.1).fn p.1 (Nat.le_add_left p.1 k0) p.2).continuous) }
  refine ⟨φ, ?_⟩
  have hφ0 : 0 < φ y₀ := by
    rw [← mk_normMap S y₀]
    change 0 < (seq k0).fn k0 (Nat.le_add_left k0 k0) p₀.simplex p₀.pt
    have heq := hseq_le 0 k0 (Nat.zero_le k0) k0 (le_refl k0) p₀.simplex
    rw [congrArg (fun f : C(StdSimplex k0, ℝ) => f p₀.pt) heq]
    change 0 < (if h : k0 = k0 ∧ HEq p₀.simplex p₀.simplex then h.1.symm ▸ bump else ContinuousMap.const _ 0) p₀.pt
    rw [dif_pos ⟨rfl, HEq.rfl⟩]
    dsimp only [bump]
    have hprod_pos : 0 < ∏ i : Fin (k0 + 1), (p₀.pt.1 i : ℝ) :=
      Finset.prod_pos fun i _ => NNReal.coe_pos.mpr (p₀.pos i)
    split_ifs with hsame
    · refine mul_pos hprod_pos (dist_pos.mpr fun hpt => hne ?_)
      have heq_sigma : (⟨⟨p₀.dim, p₀.simplex⟩, p₀.pt⟩ : Σ p : (Σ n, S.obj n), StdSimplex p.1) =
          ⟨⟨p₁.dim, p₁.simplex⟩, p₁.pt⟩ := by
        have hhelp : ∀ (a b : NDPoint S) (hd : b.dim = a.dim), HEq b.simplex a.simplex →
            a.pt = hd ▸ b.pt →
            (⟨⟨a.dim, a.simplex⟩, a.pt⟩ : Σ p : (Σ n, S.obj n), StdSimplex p.1) =
            ⟨⟨b.dim, b.simplex⟩, b.pt⟩ := by
          rintro ⟨da, sa, _, ta, _⟩ ⟨db, sb, _, tb, _⟩ hd hs ht
          dsimp only at hd hs ht
          subst hd; cases eq_of_heq hs; subst ht; rfl
        exact hhelp p₀ p₁ hsame.1 hsame.2 hpt
      rw [← mk_normMap S y₀, ← mk_normMap S y₁]
      exact congrArg (Quot.mk (GeomRealRel S)) heq_sigma
    · exact hprod_pos
  have hφ1 : φ y₁ = 0 := by
    rw [← mk_normMap S y₁]
    change (seq p₁.dim).fn p₁.dim (Nat.le_add_left p₁.dim k0) p₁.simplex p₁.pt = 0
    have heq := hseq_le 0 p₁.dim (Nat.zero_le p₁.dim) p₁.dim hdim p₁.simplex
    rw [congrArg (fun f : C(StdSimplex p₁.dim, ℝ) => f p₁.pt) heq]
    change (if h : p₁.dim = k0 ∧ HEq p₁.simplex p₀.simplex then h.1.symm ▸ bump else ContinuousMap.const _ 0) p₁.pt = 0
    split_ifs with hsame
    · rcases hsame with ⟨hd, hs⟩
      have hcast : ∀ (d : ℕ) (he : d = k0) (t : StdSimplex d), (he.symm ▸ bump) t = bump (he ▸ t) := by
        intro d he t; subst he; rfl
      rw [hcast p₁.dim hd p₁.pt]; dsimp only [bump]; rw [dif_pos ⟨hd, hs⟩]; simp
    · rfl
  linarith

/-- Every geometric realization `GeomReal S` is Hausdorff (`T2Space`). -/
instance instT2SpaceGeomReal (S : SimpSet) : T2Space (GeomReal S) := by
  refine ⟨fun y₀ y₁ hne => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_sep_func S hne
  obtain ⟨U, V, hU, hV, h0, h1, hdisj⟩ := t2_separation hφ
  exact ⟨φ ⁻¹' U, φ ⁻¹' V, hU.preimage φ.continuous, hV.preimage φ.continuous, h0, h1,
    hdisj.preimage φ⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2

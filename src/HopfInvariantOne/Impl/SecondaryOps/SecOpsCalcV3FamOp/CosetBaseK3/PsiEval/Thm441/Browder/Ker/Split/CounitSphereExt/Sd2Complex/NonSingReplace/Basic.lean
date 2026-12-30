import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FinSub
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.Basic

/-!
# Reduction of `FiniteSimpSetNonSingReplace` to `FatBarySubdivStatement` and `FatRealSectionStatement`

1. Proves directly that `fatBarySimpSet A` (`N(Δ_+ ↓ A)`) is always a non-singular simplicial set.
2. Given `s : |A| → ‖A‖` (with `fatRealProj A ∘ s ≃ id_{|A|}`) and `e : ‖A‖ → |fatBarySimpSet A|`
   (with `|fatBaryLastVertex A| ∘ e ≃ fatRealProj A`), factors the compact image of `e ∘ s` through
   a finite simplicial subset `B ⊆ fatBarySimpSet A` using `FinSub.compactFactorsThroughFiniteSubSimpSet`.
   Because `B ⊆ fatBarySimpSet A` preserves non-degeneracy and is levelwise injective, `B` is finite
   and non-singular, and `d := fatBaryLastVertex A ∘ ι : B → A` satisfies `|d| ∘ gB ≃ id_{|A|}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FinSub

/-- Every injective order-preserving self-map of `Fin (d + 1)` is the identity. -/
private lemma orderHom_eq_id_of_injective {d : ℕ} (f : Fin (d + 1) →o Fin (d + 1))
    (hf : Function.Injective f) : f = OrderHom.id := by
  have hsm : StrictMono f := f.monotone.strictMono_of_injective hf
  have hge : ∀ (m : ℕ) (a : Fin (d + 1)), a.1 = m → m ≤ (f a).1 := by
    intro m
    induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro a ha
      let a' : Fin (d + 1) := ⟨m, by omega⟩
      have hlt : a' < a := by rw [Fin.lt_def]; simp [a']; omega
      have h1 : m ≤ (f a').1 := ih a' rfl
      have h2 : (f a').1 < (f a).1 := Fin.lt_def.mp (hsm hlt)
      omega
  have hle : ∀ (r : ℕ) (a : Fin (d + 1)), d - a.1 = r → (f a).1 ≤ a.1 := by
    intro r
    induction r with
    | zero =>
      intro a ha
      have ha' : a.1 = d := by omega
      have hlt : (f a).1 < d + 1 := (f a).2
      omega
    | succ r ih =>
      intro a ha
      let a' : Fin (d + 1) := ⟨a.1 + 1, by omega⟩
      have hlt : a < a' := by rw [Fin.lt_def]; change a.1 < a.1 + 1; omega
      have h1 : (f a').1 ≤ a'.1 := ih a' (by change d - (a.1 + 1) = r; omega)
      have h1' : a'.1 = a.1 + 1 := rfl
      have h2 : (f a).1 < (f a').1 := Fin.lt_def.mp (hsm hlt)
      omega
  ext a
  have h1 : a.1 ≤ (f a).1 := hge a.1 a rfl
  have h2 : (f a).1 ≤ a.1 := hle (d - a.1) a rfl
  exact le_antisymm h2 h1

private lemma simplexHom_eq_id_of_injective {d : ℕ}
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk d)
    (hα : Function.Injective α.toOrderHom) : α = 𝟙 (SimplexCategory.mk d) := by
  apply SimplexCategory.Hom.ext
  exact orderHom_eq_id_of_injective α.toOrderHom hα

private lemma eqToHom_toOrderHom_val {d₁ d₂ : ℕ} (h : d₁ = d₂) (u : Fin (d₁ + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom u).1 = u.1 := by
  subst h; rfl

private lemma eqToHom_toOrderHom_inj {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    Function.Injective (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom := by
  subst h; exact Function.injective_id

private lemma map_eq_of_heq_id {A : SimpSet} {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (f : SimplexCategory.mk d₁ ⟶ SimplexCategory.mk d₂)
    (hf : ∀ a : Fin (d₁ + 1), (f.toOrderHom a).1 = a.1) (y : A.obj d₂) :
    HEq (A.map f y) y := by
  subst h
  have hf' : f = 𝟙 (SimplexCategory.mk d₁) := by
    apply SimplexCategory.Hom.ext
    ext a
    exact hf a
  rw [hf', A.map_id]

private lemma fatBarySimplex_ext {A : SimpSet} {n : ℕ} {x y : FatBarySimplex A n}
    (hdims : x.dims = y.dims)
    (hsimp : ∀ i, HEq (x.simplices i) (y.simplices i))
    (hmorph : ∀ i j (h : i ≤ j), HEq (x.morph h) (y.morph h)) : x = y := by
  cases x
  cases y
  simp only at hdims
  subst hdims
  congr
  · funext i
    exact eq_of_heq (hsimp i)
  · funext i j h
    exact eq_of_heq (hmorph i j h)

private lemma simplexHom_heq_of_val {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : d₁ = d₁') (hd₂ : d₂ = d₂')
    (f : SimplexCategory.mk d₁ ⟶ SimplexCategory.mk d₂)
    (g : SimplexCategory.mk d₁' ⟶ SimplexCategory.mk d₂')
    (hval : ∀ (a : Fin (d₁ + 1)) (a' : Fin (d₁' + 1)),
      a.1 = a'.1 → (f.toOrderHom a).1 = (g.toOrderHom a').1) : HEq f g := by
  subst hd₁
  subst hd₂
  apply heq_of_eq
  apply SimplexCategory.Hom.ext
  ext a
  exact hval a a rfl

private lemma fatBarySimplex_degenerate_of_adj_dim_eq {A : SimpSet} {m : ℕ}
    (x : FatBarySimplex A (m + 1)) (k : Fin (m + 1))
    (hdim : x.dims k.castSucc = x.dims k.succ) :
    IsDegenerateSimp (fatBarySimpSet A) x := by
  have hk_le : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
  have hmorph_id_val : ∀ (a : Fin (x.dims k.castSucc + 1)),
      ((x.morph hk_le).toOrderHom a).1 = a.1 := by
    let α : SimplexCategory.mk (x.dims k.castSucc) ⟶ SimplexCategory.mk (x.dims k.castSucc) :=
      x.morph hk_le ≫ eqToHom (congrArg SimplexCategory.mk hdim.symm)
    have hα_inj : Function.Injective α.toOrderHom := by
      intro a b hab
      exact x.morph_inj hk_le (eqToHom_toOrderHom_inj hdim.symm hab)
    have hα_id : α = 𝟙 (SimplexCategory.mk (x.dims k.castSucc)) :=
      simplexHom_eq_id_of_injective α hα_inj
    intro a
    have ha : (α.toOrderHom a).1 = a.1 := by rw [hα_id]; rfl
    have heq : (α.toOrderHom a).1 = ((x.morph hk_le).toOrderHom a).1 :=
      eqToHom_toOrderHom_val hdim.symm ((x.morph hk_le).toOrderHom a)
    rw [← heq, ha]
  have hsimp_heq : HEq (x.simplices k.castSucc) (x.simplices k.succ) := by
    rw [← x.compat hk_le]
    exact map_eq_of_heq_id hdim (x.morph hk_le) hmorph_id_val (x.simplices k.succ)
  let ι : SimplexCategory.mk m ⟶ SimplexCategory.mk (m + 1) :=
    SimplexCategory.Hom.mk ⟨k.succ.succAbove, k.succ.succAboveOrderEmb.monotone⟩
  let σFun : Fin (m + 2) → Fin (m + 1) := fun r =>
    if h : r ≤ k.castSucc then ⟨r.1, by have h1 : r.1 ≤ k.1 := Fin.le_def.mp h; omega⟩
    else ⟨r.1 - 1, by have hgt : k.castSucc < r := Fin.not_le.mp h; have h1 : k.1 < r.1 := Fin.lt_def.mp hgt; omega⟩
  have hσ_mono : Monotone σFun := by
    intro r₁ r₂ hle
    have h12 : r₁.1 ≤ r₂.1 := Fin.le_def.mp hle
    dsimp only [σFun]
    split_ifs with h1 h2 h2
    · exact h12
    · have hk2 : k.1 < r₂.1 := Fin.lt_def.mp (Fin.not_le.mp h2)
      show r₁.1 ≤ r₂.1 - 1
      have hk1 : r₁.1 ≤ k.1 := Fin.le_def.mp h1
      omega
    · exfalso; exact h1 (hle.trans h2)
    · show r₁.1 - 1 ≤ r₂.1 - 1; omega
  let σ : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk m :=
    SimplexCategory.Hom.mk ⟨σFun, hσ_mono⟩
  let g : Fin (m + 2) → Fin (m + 2) := fun r => ι.toOrderHom (σ.toOrderHom r)
  have hg_eq : ∀ r : Fin (m + 2), g r = if r = k.succ then k.castSucc else r := by
    intro r
    change k.succ.succAbove (σFun r) = if r = k.succ then k.castSucc else r
    dsimp only [σFun]
    by_cases hle : r ≤ k.castSucc
    · have hne : r ≠ k.succ := by
        intro hr; subst hr
        have := Fin.le_def.mp hle; simp at this
      rw [dif_pos hle, if_neg hne]
      have hlt : (⟨r.1, by have h1 : r.1 ≤ k.1 := Fin.le_def.mp hle; omega⟩ : Fin (m + 1)).castSucc < k.succ := by
        rw [Fin.lt_def]
        have h1 : r.1 ≤ k.1 := Fin.le_def.mp hle
        change r.1 < k.1 + 1
        omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      ext; simp
    · rw [dif_neg hle]
      have hgt : k.castSucc < r := Fin.not_le.mp hle
      by_cases hrk : r = k.succ
      · rw [if_pos hrk]
        subst hrk
        have hlt : (⟨k.succ.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < k.succ := by
          rw [Fin.lt_def]
          change k.succ.1 - 1 < k.succ.1
          simp only [Fin.val_succ]
          omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        ext; simp
      · rw [if_neg hrk]
        have hge : k.succ ≤ (⟨r.1 - 1, by have h1 : k.1 < r.1 := Fin.lt_def.mp hgt; omega⟩ : Fin (m + 1)).castSucc := by
          rw [Fin.le_def]
          have h1 : k.1 < r.1 := Fin.lt_def.mp hgt
          have h2 : r.1 ≠ k.1 + 1 := fun h => hrk (Fin.ext (by simp [h]))
          change k.1 + 1 ≤ r.1 - 1
          omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        ext
        have h1 : k.1 < r.1 := Fin.lt_def.mp hgt
        simp only [Fin.val_succ]
        omega
  have hcast_val : ∀ (u v : Fin (m + 2)) (huv : u = v) (b : Fin (x.dims u + 1)),
      (cast (congrArg (fun w => Fin (x.dims w + 1)) huv) b).1 = b.1 := by
    intro u v huv b; subst huv; rfl
  have htransport : ∀ (u₁ u₂ v₁ v₂ : Fin (m + 2)) (hu : u₁ = u₂) (hv : v₁ = v₂)
      (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) (b : Fin (x.dims u₁ + 1)),
      ((x.morph h₁).toOrderHom b).1 =
      ((x.morph h₂).toOrderHom (cast (congrArg (fun w => Fin (x.dims w + 1)) hu) b)).1 := by
    intro u₁ u₂ v₁ v₂ hu hv h₁ h₂ b
    subst hu; subst hv; rfl
  refine ⟨m, Nat.lt_succ_self m, σ, (fatBarySimpSet A).map ι x, ?_⟩
  apply fatBarySimplex_ext
  · funext r
    change x.dims (g r) = x.dims r
    by_cases hr : r = k.succ
    · subst hr; rw [hg_eq, if_pos rfl]; exact hdim
    · rw [hg_eq, if_neg hr]
  · intro r
    change HEq (x.simplices (g r)) (x.simplices r)
    by_cases hr : r = k.succ
    · subst hr
      have hgr' : g k.succ = k.castSucc := by rw [hg_eq, if_pos rfl]
      rw [hgr']; exact hsimp_heq
    · have hgr' : g r = r := by rw [hg_eq, if_neg hr]
      rw [hgr']
  · intro r s hrs
    change HEq (x.morph (ι.toOrderHom.monotone (σ.toOrderHom.monotone hrs))) (x.morph hrs)
    have hgr : x.dims (g r) = x.dims r := by
      by_cases hr : r = k.succ
      · subst hr; rw [hg_eq, if_pos rfl]; exact hdim
      · rw [hg_eq, if_neg hr]
    have hgs : x.dims (g s) = x.dims s := by
      by_cases hs : s = k.succ
      · subst hs; rw [hg_eq, if_pos rfl]; exact hdim
      · rw [hg_eq, if_neg hs]
    apply simplexHom_heq_of_val hgr hgs
    intro a a' ha
    by_cases hr : r = k.succ
    · by_cases hs : s = k.succ
      · subst hr; subst hs
        have hself : ∀ (u : Fin (m + 2)) (h : u ≤ u) (b : Fin (x.dims u + 1)),
            ((x.morph h).toOrderHom b).1 = b.1 := by
          intro u h b; rw [x.morph_id u]; rfl
        rw [hself (g k.succ) _ a, hself k.succ hrs a', ha]
      · subst hr
        have hgr' : g k.succ = k.castSucc := by rw [hg_eq, if_pos rfl]
        have hgs' : g s = s := by rw [hg_eq, if_neg hs]
        rw [htransport (g k.succ) k.castSucc (g s) s hgr' hgs' _ (hk_le.trans hrs) a]
        have hcomp := x.morph_comp hk_le hrs
        rw [← hcomp]
        change ((x.morph hrs).toOrderHom ((x.morph hk_le).toOrderHom
          (cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a))).1 =
          ((x.morph hrs).toOrderHom a').1
        have harg : (x.morph hk_le).toOrderHom
            (cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a) = a' := by
          apply Fin.ext
          rw [hmorph_id_val, hcast_val _ _ hgr' a, ha]
        rw [harg]
    · by_cases hs : s = k.succ
      · subst hs
        have hgr' : g r = r := by rw [hg_eq, if_neg hr]
        have hgs' : g k.succ = k.castSucc := by rw [hg_eq, if_pos rfl]
        have hr_le : r ≤ k.castSucc := by
          have h1 : r.1 ≤ k.succ.1 := Fin.le_def.mp hrs
          have h2 : r.1 ≠ k.succ.1 := fun h => hr (Fin.ext h)
          rw [Fin.le_def]
          change r.1 ≤ k.1
          have hk1 : k.succ.1 = k.1 + 1 := Fin.val_succ k
          omega
        rw [htransport (g r) r (g k.succ) k.castSucc hgr' hgs' _ hr_le a]
        have hcomp := x.morph_comp hr_le hk_le
        have hstep : ((x.morph (hr_le.trans hk_le)).toOrderHom
            (cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a)).1 =
            ((x.morph hr_le).toOrderHom
            (cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a)).1 := by
          rw [← hcomp]
          change ((x.morph hk_le).toOrderHom _).1 = _
          exact hmorph_id_val _
        rw [← hstep]
        have harg : cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a = a' := by
          apply Fin.ext
          rw [hcast_val _ _ hgr' a, ha]
        rw [harg]
      · have hgr' : g r = r := by rw [hg_eq, if_neg hr]
        have hgs' : g s = s := by rw [hg_eq, if_neg hs]
        rw [htransport (g r) r (g s) s hgr' hgs' _ hrs a]
        have harg : cast (congrArg (fun w => Fin (x.dims w + 1)) hgr') a = a' := by
          apply Fin.ext
          rw [hcast_val _ _ hgr' a, ha]
        rw [harg]

private lemma fatBarySimpSet_dims_mono {A : SimpSet} {n : ℕ} (x : FatBarySimplex A n) :
    Monotone x.dims := by
  intro i j hij
  have hcard := Fintype.card_le_of_injective (x.morph hij).toOrderHom (x.morph_inj hij)
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
  omega

/-- The fat barycentric subdivision `fatBarySimpSet A` (`N(Δ_+ ↓ A)`) is always non-singular. -/
theorem fatBarySimpSet_isNonSingular (A : SimpSet) :
    IsNonSingularSimpSet (fatBarySimpSet A) := by
  intro n x hx i j hij
  have hdim_eq : x.dims i = x.dims j := by
    have h0 := congrArg (fun y => y.dims 0) hij
    exact h0
  by_contra hne
  have hcases : i < j ∨ j < i := lt_or_gt_of_ne hne
  have hlt : ∃ (a b : Fin (n + 1)), a < b ∧ x.dims a = x.dims b := by
    rcases hcases with h | h
    · exact ⟨i, j, h, hdim_eq⟩
    · exact ⟨j, i, h, hdim_eq.symm⟩
  rcases hlt with ⟨a, b, hab, hdims_ab⟩
  cases n with
  | zero =>
    have := Fin.lt_def.mp hab; omega
  | succ m =>
    let k : Fin (m + 1) := ⟨a.1, by have := Fin.lt_def.mp hab; omega⟩
    have hka : k.castSucc = a := by ext; rfl
    have hkb : k.succ ≤ b := by
      rw [Fin.le_def]; have := Fin.lt_def.mp hab; simp [k]; omega
    have h1 : x.dims k.castSucc ≤ x.dims k.succ := fatBarySimpSet_dims_mono x (Fin.castSucc_le_succ k)
    have h2 : x.dims k.succ ≤ x.dims b := fatBarySimpSet_dims_mono x hkb
    have hdim_adj : x.dims k.castSucc = x.dims k.succ := by
      rw [hka] at h1 ⊢; omega
    exact hx (fatBarySimplex_degenerate_of_adj_dim_eq x k hdim_adj)

private lemma geomRealMap_comp_eq {S T U : SimpSet} (f : SimpMap S T) (g : SimpMap T U) :
    (geomRealMap g).comp (geomRealMap f) =
      geomRealMap ⟨fun n x => g.toFun n (f.toFun n x), fun α x => by
        dsimp only; rw [f.naturality, g.naturality]⟩ := by
  ext z
  refine Quot.inductionOn z fun p => ?_
  simp only [ContinuousMap.comp_apply, geomRealMap, ContinuousMap.coe_mk]

/-- Main theorem (`M10M_BROWDER_COUNIT_SD2_NONSING_REPLACE`): every finite simplicial set `A`
homotopy-retracts from a finite non-singular simplicial set `B` via a simplicial map `d : B → A`. -/
theorem finiteSimpSetNonSingReplace : FiniteSimpSetNonSingReplace := by
  intro A hA
  obtain ⟨s, ⟨hs⟩⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.Basic.fatRealSection A hA
  obtain ⟨e, ⟨he⟩⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.Basic.fatBarySubdiv A
  haveI : CompactSpace (GeomReal A) := compactSpace_geomReal_of_isFiniteSimpSet A hA
  let g : C(GeomReal A, GeomReal (fatBarySimpSet A)) := e.comp s
  obtain ⟨B, hB_fin, ι, gB, hι_nd, hι_inj, hfac⟩ := compactFactorsThroughFiniteSubSimpSet g
  have hB_ns : IsNonSingularSimpSet B := by
    intro n x hx i j hij
    have hx' : ¬ IsDegenerateSimp (fatBarySimpSet A) (ι.toFun n x) := hι_nd x hx
    apply fatBarySimpSet_isNonSingular A (ι.toFun n x) hx'
    dsimp only at hij ⊢
    rw [← ι.naturality (simpVertexHom i) x, ← ι.naturality (simpVertexHom j) x, hij]
  let d : SimpMap B A :=
    ⟨fun n x => (fatBaryLastVertex A).toFun n (ι.toFun n x),
     fun α x => by dsimp only; rw [ι.naturality, (fatBaryLastVertex A).naturality]⟩
  let H1 : ((geomRealMap d).comp gB).Homotopy ((fatRealProj A).comp s) :=
    { toFun := fun p => he (p.1, s p.2)
      continuous_toFun :=
        he.continuous.comp (continuous_fst.prod_mk (s.continuous.comp continuous_snd))
      map_zero_left := fun z => by
        have h0 : he (0, s z) = ((geomRealMap (fatBaryLastVertex A)).comp e) (s z) :=
          he.map_zero_left (s z)
        have hcomp : geomRealMap d = (geomRealMap (fatBaryLastVertex A)).comp (geomRealMap ι) :=
          (geomRealMap_comp_eq ι (fatBaryLastVertex A)).symm
        have hgz : (geomRealMap ι) (gB z) = e (s z) := congrFun (congrArg DFunLike.coe hfac) z
        change he (0, s z) = (geomRealMap d) (gB z)
        rw [h0, hcomp]
        change (geomRealMap (fatBaryLastVertex A)) (e (s z)) =
          (geomRealMap (fatBaryLastVertex A)) ((geomRealMap ι) (gB z))
        rw [hgz]
      map_one_left := fun z => he.map_one_left (s z) }
  exact ⟨B, hB_fin, hB_ns, gB, d, ⟨H1.trans hs⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.Basic

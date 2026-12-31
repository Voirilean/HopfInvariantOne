import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.FiberEdge
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.RelKunneth

/-!
# Local Trivializations, Gluing, and Cup-Product Restriction for `emPathPullbackSimp φ`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-! ## Section 1: Eilenberg–Zilber Factorization and Uniqueness -/

lemma monotone_surj_eq_id' {p : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk p)
    (hsurj : Function.Surjective α.toOrderHom) : α = 𝟙 (SimplexCategory.mk p) := by
  have hinj : Function.Injective α.toOrderHom := Finite.injective_iff_surjective.mpr hsurj
  have hstrict : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hinj
  have hge : ∀ i : Fin (p + 1), i.1 ≤ (α.toOrderHom i).1 := by
    intro ⟨i, hi⟩; induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hsum : ∑ i : Fin (p + 1), (α.toOrderHom i).1 = ∑ i : Fin (p + 1), i.1 :=
    Fintype.sum_bijective α.toOrderHom ⟨hinj, hsurj⟩ _ _ (fun _ => rfl)
  have heq : ∀ i : Fin (p + 1), (α.toOrderHom i).1 = i.1 := fun i =>
    ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hge j)).mp hsum.symm i
      (Finset.mem_univ i)).symm
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.ext (heq i)

lemma factor_through_delta_of_not_surj {m p' : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk (p' + 1))
    (hns : ¬ Function.Surjective α.toOrderHom) :
    ∃ (j : Fin (p' + 2)) (γ : SimplexCategory.mk m ⟶ SimplexCategory.mk p'),
      γ ≫ SimplexCategory.δ j = α := by
  have ⟨j, hj⟩ : ∃ j : Fin (p' + 2), ∀ i, α.toOrderHom i ≠ j := by simpa [Function.Surjective] using hns
  have hmem : ∀ i : Fin (m + 1), ∃ z : Fin (p' + 1), j.succAbove z = α.toOrderHom i := fun i => by
    rw [← Set.mem_range, Fin.range_succAbove]; exact hj i
  let g : Fin (m + 1) → Fin (p' + 1) := fun i => (hmem i).choose
  have hg : ∀ i, j.succAbove (g i) = α.toOrderHom i := fun i => (hmem i).choose_spec
  let γ : SimplexCategory.mk m ⟶ SimplexCategory.mk p' :=
    SimplexCategory.mkHom ⟨g, fun a b hab =>
      (Fin.succAbove_le_succAbove_iff (p := j)).mp (by rw [hg a, hg b]; exact α.toOrderHom.monotone hab)⟩
  refine ⟨j, γ, ?_⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact hg i

lemma exists_section_at {m p : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk p)
    (hsurj : Function.Surjective α.toOrderHom) (i : Fin (m + 1)) :
    ∃ s : SimplexCategory.mk p ⟶ SimplexCategory.mk m,
      s ≫ α = 𝟙 (SimplexCategory.mk p) ∧ s.toOrderHom (α.toOrderHom i) = i := by
  let f : Fin (p + 1) → Fin (m + 1) := fun j => if j = α.toOrderHom i then i else (hsurj j).choose
  have hf : ∀ j, α.toOrderHom (f j) = j := fun j => by
    dsimp only [f]; split_ifs with h
    · exact h.symm
    · exact (hsurj j).choose_spec
  have hmono : Monotone f := by
    intro j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_contra hnot
      have h1 : α.toOrderHom (f j₂) ≤ α.toOrderHom (f j₁) := α.toOrderHom.monotone (le_of_lt (lt_of_not_ge hnot))
      rw [hf j₂, hf j₁] at h1; exact not_lt_of_ge h1 hlt
  refine ⟨SimplexCategory.mkHom ⟨f, hmono⟩, ?_, by change f (α.toOrderHom i) = i; simp [f]⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact hf j

lemma ez_surj_unique (B : SimpSet) {m p : ℕ}
    (α₁ α₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk p) (β₁ β₂ : B.obj p)
    (hα₁ : Function.Surjective α₁.toOrderHom)
    (hβ₁ : ¬ IsDegenerate B β₁) (heq : B.map α₁ β₁ = B.map α₂ β₂) :
    β₁ = β₂ ∧ α₁ = α₂ := by
  have hstep : ∀ i : Fin (m + 1), β₁ = β₂ ∧ α₂.toOrderHom i = α₁.toOrderHom i := by
    intro i
    obtain ⟨s, hs, hsi⟩ := exists_section_at α₁ hα₁ i
    have hmap : β₁ = B.map (s ≫ α₂) β₂ := by
      have h1 := congrArg (B.map s) heq
      rwa [← B.map_comp, ← B.map_comp, hs, B.map_id] at h1
    have hinj2 : Function.Injective (s ≫ α₂).toOrderHom := by
      by_contra hni
      cases p with
      | zero => exact hni (fun a b _ => Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega))
      | succ p' =>
        obtain ⟨r, γ, hfac⟩ := factor_through_sigma (s ≫ α₂) hni
        exact hβ₁ ⟨p', SimplexCategory.σ r, B.map γ β₂, Nat.lt_succ_self p', by rw [← B.map_comp, hfac, ← hmap]⟩
    have hid : s ≫ α₂ = 𝟙 (SimplexCategory.mk p) :=
      monotone_surj_eq_id' (s ≫ α₂) (Finite.injective_iff_surjective.mp hinj2)
    refine ⟨by rw [hmap, hid, B.map_id], ?_⟩
    have h2 : (s ≫ α₂).toOrderHom (α₁.toOrderHom i) = α₁.toOrderHom i := by rw [hid]; rfl
    change α₂.toOrderHom (s.toOrderHom (α₁.toOrderHom i)) = α₁.toOrderHom i at h2
    rwa [hsi] at h2
  refine ⟨(hstep 0).1, ?_⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact (hstep i).2.symm

lemma ez_not_inSkel_of_surj (B : SimpSet) {m p' : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk (p' + 1)) (β : B.obj (p' + 1))
    (hα : Function.Surjective α.toOrderHom) (hβ : ¬ IsDegenerate B β) :
    ¬ InSkel B p' (B.map α β) := by
  rintro ⟨k, γ, τ, hk, hEq⟩
  obtain ⟨s, hs, _⟩ := exists_section_at α hα 0
  have h1 := congrArg (B.map s) hEq
  rw [← B.map_comp, ← B.map_comp, hs, B.map_id] at h1
  exact hβ ⟨k, s ≫ γ, τ, by omega, h1⟩

lemma ez_exists_surj_nondeg (B : SimpSet) {m p' : ℕ} (τ : B.obj m)
    (hin : InSkel B (p' + 1) τ) (hnot : ¬ InSkel B p' τ) :
    ∃ (α : SimplexCategory.mk m ⟶ SimplexCategory.mk (p' + 1)) (β : B.obj (p' + 1)),
      Function.Surjective α.toOrderHom ∧ ¬ IsDegenerate B β ∧ B.map α β = τ := by
  rcases hin with ⟨k, α, β, hk, hEq⟩
  have hkeq : k = p' + 1 := by by_contra hne; exact hnot ⟨k, α, β, by omega, hEq⟩
  subst hkeq
  have hsurj : Function.Surjective α.toOrderHom := by
    by_contra hns
    obtain ⟨j, γ, hfac⟩ := factor_through_delta_of_not_surj α hns
    exact hnot ⟨p', γ, B.map (SimplexCategory.δ j) β, le_rfl, by rw [← B.map_comp, hfac, hEq]⟩
  have hnd : ¬ IsDegenerate B β := by
    rintro ⟨r, γ, ρ, hr, hβ⟩
    exact hnot ⟨r, α ≫ γ, ρ, by omega, by rw [B.map_comp, hβ, hEq]⟩
  exact ⟨α, β, hsurj, hnd, hEq⟩

/-! ## Section 2: Local Trivialization `trivMap` and Relative Gluing -/

/-- Local trivialization `Δ^p × emSimpSet 2 → emPathPullbackSimp φ` over `β : (emSimpSet 2).obj p`. -/
def trivMap (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (p : ℕ) (β : (emSimpSet 2).obj p) :
    SimpMap (simpProd (stdSimp p) (emSimpSet 2)) (emPathPullbackSimp φ) where
  toFun m x :=
    ⟨((emSimpSet 2).map x.1 β,
      addEMCochain ((emPathSimpSet 2).map x.1 (pullbackConeSec φ p β).1.2)
        ((emPathFiberIncl 2).toFun m x.2)),
     by
       apply Subtype.ext; funext γ
       have h1 := (emPathProj 2).naturality x.1 (pullbackConeSec φ p β).1.2
       have h2 : (emPathProj 2).toFun p (pullbackConeSec φ p β).1.2 = φ.toFun p β :=
         (pullbackConeSec φ p β).2.symm
       have h3 : (emSimpSet 3).map x.1 (φ.toFun p β) = φ.toFun m ((emSimpSet 2).map x.1 β) :=
         (φ.naturality x.1 β).symm
       have hbase := congrFun (congrArg Subtype.val (h1.trans (by rw [h2, h3]))) γ
       change (φ.toFun m ((emSimpSet 2).map x.1 β)).1 γ =
         ∑ i : Fin 4, (((emPathSimpSet 2).map x.1 (pullbackConeSec φ p β).1.2).1 (SimplexCategory.δ i ≫ γ) +
           x.2.1 (SimplexCategory.δ i ≫ γ))
       rw [Finset.sum_add_distrib, x.2.2.2 γ, add_zero]; exact hbase.symm⟩
  naturality f x := by
    apply Subtype.ext; apply Prod.ext
    · exact ((emSimpSet 2).map_comp f x.1 β).symm
    · apply Subtype.ext; funext γ; rfl

lemma trivMap_proj (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (p m : ℕ)
    (β : (emSimpSet 2).obj p) (α : (stdSimp p).obj m) (f : (emSimpSet 2).obj m) :
    (emPathPullbackProj φ).toFun m ((trivMap φ p β).toFun m (α, f)) = (emSimpSet 2).map α β := rfl

lemma trivMap_fiber_unique (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) {p m : ℕ}
    (β : (emSimpSet 2).obj p) (α : (stdSimp p).obj m) (σ : (emPathPullbackSimp φ).obj m)
    (hproj : σ.1.1 = (emSimpSet 2).map α β) :
    ∃! f : (emSimpSet 2).obj m, (trivMap φ p β).toFun m (α, f) = σ := by
  let s := (emPathSimpSet 2).map α (pullbackConeSec φ p β).1.2
  let f : (emSimpSet 2).obj m :=
    ⟨fun γ => σ.1.2.1 γ + s.1 γ,
     fun γ hγ => by dsimp only; rw [σ.1.2.2 γ hγ, s.2 γ hγ, add_zero],
     fun γ => by
       rw [Finset.sum_add_distrib]
       have hp1 : (emPathProj 2).toFun m σ.1.2 = φ.toFun m ((emSimpSet 2).map α β) := by rw [← σ.2, hproj]
       have hp2 : (emPathProj 2).toFun m s = φ.toFun m ((emSimpSet 2).map α β) := by
         rw [(emPathProj 2).naturality, (pullbackConeSec φ p β).2.symm, φ.naturality]; rfl
       have heq := congrFun (congrArg Subtype.val (hp1.trans hp2.symm)) γ
       change ((emPathProj 2).toFun m σ.1.2).1 γ + ((emPathProj 2).toFun m s).1 γ = 0
       rw [heq]; exact CharTwo.add_self_eq_zero _⟩
  refine ⟨f, ?_, ?_⟩
  · apply Subtype.ext; apply Prod.ext
    · exact hproj.symm
    · apply Subtype.ext; funext γ
      change s.1 γ + (σ.1.2.1 γ + s.1 γ) = σ.1.2.1 γ
      rw [add_comm (σ.1.2.1 γ), ← add_assoc, CharTwo.add_self_eq_zero (s.1 γ), zero_add]
  · intro f' hf'
    apply Subtype.ext; funext γ
    have h1 := congrFun (congrArg (fun u => u.1.2.1) hf') γ
    change s.1 γ + f'.1 γ = σ.1.2.1 γ at h1
    change f'.1 γ = σ.1.2.1 γ + s.1 γ
    rw [← h1, add_comm (s.1 γ), add_assoc, CharTwo.add_self_eq_zero (s.1 γ), add_zero]

lemma isRelCochain_pullback_trivMap (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) {p' m : ℕ}
    (β : (emSimpSet 2).obj (p' + 1)) (w : SimpCochain (emPathPullbackSimp φ) m)
    (hw : w ∈ skelFilt (emPathPullbackProj φ) (p' + 1) m) :
    IsRelCochain (p' + 1) (emSimpSet 2) m (simpCochainPullback (trivMap φ (p' + 1) β) m w) := by
  intro α f hns
  obtain ⟨j, γ, hfac⟩ := factor_through_delta_of_not_surj α hns
  apply hw
  refine ⟨p', γ, (emSimpSet 2).map (SimplexCategory.δ j) β, le_rfl, ?_⟩
  change (emSimpSet 2).map γ ((emSimpSet 2).map (SimplexCategory.δ j) β) = (emSimpSet 2).map α β
  rw [← (emSimpSet 2).map_comp, hfac]

/-- Glue a family of relative cochains indexed by nondegenerate `(p'+1)`-simplices of `emSimpSet 2`. -/
noncomputable def glueRelCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (p' m : ℕ)
    (η : ∀ β : (emSimpSet 2).obj (p' + 1), ¬ IsDegenerate (emSimpSet 2) β →
      SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) m) :
    SimpCochain (emPathPullbackSimp φ) m :=
  fun σ =>
    if h : InSkel (emSimpSet 2) (p' + 1) σ.1.1 ∧ ¬ InSkel (emSimpSet 2) p' σ.1.1 then
      let hex := ez_exists_surj_nondeg (emSimpSet 2) σ.1.1 h.1 h.2
      let α := hex.choose
      let β := hex.choose_spec.choose
      let hspec := hex.choose_spec.choose_spec
      η β hspec.2.1 (α, (trivMap_fiber_unique φ β α σ hspec.2.2.symm).choose)
    else 0

lemma glueRelCochain_mem_filt (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (p' m : ℕ)
    (η : ∀ β : (emSimpSet 2).obj (p' + 1), ¬ IsDegenerate (emSimpSet 2) β →
      SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) m) :
    glueRelCochain φ p' m η ∈ skelFilt (emPathPullbackProj φ) (p' + 1) m := by
  intro σ hσ; dsimp only [glueRelCochain]; rw [dif_neg (fun h => h.2 hσ)]

lemma pullback_trivMap_glueRelCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (p' m : ℕ)
    (η : ∀ β : (emSimpSet 2).obj (p' + 1), ¬ IsDegenerate (emSimpSet 2) β →
      SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) m)
    (hη : ∀ β hβ, IsRelCochain (p' + 1) (emSimpSet 2) m (η β hβ))
    (β : (emSimpSet 2).obj (p' + 1)) (hβ : ¬ IsDegenerate (emSimpSet 2) β) :
    simpCochainPullback (trivMap φ (p' + 1) β) m (glueRelCochain φ p' m η) = η β hβ := by
  funext ⟨α, f⟩
  by_cases hsurj : Function.Surjective α.toOrderHom
  · have hin : InSkel (emSimpSet 2) (p' + 1) ((emSimpSet 2).map α β) := ⟨p' + 1, α, β, le_rfl, rfl⟩
    have hnot : ¬ InSkel (emSimpSet 2) p' ((emSimpSet 2).map α β) :=
      ez_not_inSkel_of_surj (emSimpSet 2) α β hsurj hβ
    change glueRelCochain φ p' m η ((trivMap φ (p' + 1) β).toFun m (α, f)) = η β hβ (α, f)
    dsimp only [glueRelCochain]; rw [dif_pos ⟨hin, hnot⟩]
    have hres : ∀ (α' : (stdSimp (p' + 1)).obj m) (β' : (emSimpSet 2).obj (p' + 1))
        (hα' : Function.Surjective α'.toOrderHom) (hβ' : ¬ IsDegenerate (emSimpSet 2) β')
        (heq : (emSimpSet 2).map α' β' = (emSimpSet 2).map α β),
        η β' hβ' (α', (trivMap_fiber_unique φ β' α' ((trivMap φ (p' + 1) β).toFun m (α, f)) heq.symm).choose) =
          η β hβ (α, f) := by
      intro α' β' hα' hβ' heq
      have ⟨hβeq, hαeq⟩ := ez_surj_unique (emSimpSet 2) α' α β' β hα' hβ' heq
      subst hβeq; subst hαeq
      rw [← (trivMap_fiber_unique φ β' α' ((trivMap φ (p' + 1) β').toFun m (α', f)) rfl).choose_spec.2 f rfl]
    exact hres _ _ (ez_exists_surj_nondeg (emSimpSet 2) ((emSimpSet 2).map α β) hin hnot).choose_spec.choose_spec.1 _
      (ez_exists_surj_nondeg (emSimpSet 2) ((emSimpSet 2).map α β) hin hnot).choose_spec.choose_spec.2.2
  · rw [hη β hβ α f hsurj]
    obtain ⟨j, γ, hfac⟩ := factor_through_delta_of_not_surj α hsurj
    have hsk : InSkel (emSimpSet 2) p' ((emSimpSet 2).map α β) :=
      ⟨p', γ, (emSimpSet 2).map (SimplexCategory.δ j) β, le_rfl, by rw [← (emSimpSet 2).map_comp, hfac]⟩
    change glueRelCochain φ p' m η ((trivMap φ (p' + 1) β).toFun m (α, f)) = 0
    dsimp only [glueRelCochain]; rw [dif_neg (fun h => h.2 hsk)]

/-! ## Section 3: Exact Cup-Product Pullback along `trivMap` -/

private lemma emPathSimpSet2_obj_zero (s : (emPathSimpSet 2).obj 0) : s = zeroEMCochain 2 0 := by
  apply Subtype.ext; funext γ; apply s.2 γ; intro hinj
  have hcard := Fintype.card_le_of_injective γ.toOrderHom hinj
  simp only [Fintype.card_fin] at hcard; change 3 ≤ 1 at hcard; omega

lemma pullback_trivMap_cup (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
    (p' q : ℕ) (β : (emSimpSet 2).obj (p' + 1))
    (a : NormSimpCochain (emSimpSet 2) (p' + 1))
    (y : SimpCochain (emPathPullbackSimp φ) q) :
    simpCochainPullback (trivMap φ (p' + 1) β) (p' + q + 1)
      (simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
        (simpCup (emPathPullbackSimp φ) (p' + 1) q
          (simpCochainPullback (emPathPullbackProj φ) (p' + 1) a.1) y)) =
    a.1 β • simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
      (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) q
        (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
        (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) q
          (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) q y))) := by
  funext ⟨α, f⟩
  have hcast : (p' + 1) + q = p' + q + 1 := by omega
  let e : SimplexCategory.mk ((p' + 1) + q) ⟶ SimplexCategory.mk (p' + q + 1) :=
    eqToHom (congrArg SimplexCategory.mk hcast)
  let α' : SimplexCategory.mk ((p' + 1) + q) ⟶ SimplexCategory.mk (p' + 1) := e ≫ α
  let αF : SimplexCategory.mk (p' + 1) ⟶ SimplexCategory.mk (p' + 1) := frontSimplexHom (p' + 1) q ≫ α'
  let αB : SimplexCategory.mk q ⟶ SimplexCategory.mk (p' + 1) := backSimplexHom (p' + 1) q ≫ α'
  have hnat : ∀ {k : ℕ} (g : SimplexCategory.mk k ⟶ SimplexCategory.mk (p' + q + 1)),
      (emPathPullbackSimp φ).map g ((trivMap φ (p' + 1) β).toFun (p' + q + 1) (α, f)) =
        (trivMap φ (p' + 1) β).toFun k (g ≫ α, (emSimpSet 2).map g f) := fun g =>
    ((trivMap φ (p' + 1) β).naturality g (α, f)).symm
  change a.1 ((emPathPullbackProj φ).toFun (p' + 1)
        ((emPathPullbackSimp φ).map (frontSimplexHom (p' + 1) q)
          ((emPathPullbackSimp φ).map e ((trivMap φ (p' + 1) β).toFun (p' + q + 1) (α, f))))) *
      y ((emPathPullbackSimp φ).map (backSimplexHom (p' + 1) q)
        ((emPathPullbackSimp φ).map e ((trivMap φ (p' + 1) β).toFun (p' + q + 1) (α, f)))) =
    a.1 β * (deltaIdSimp (p' + 1) αF *
      y ((emPathPullbackFiberIncl φ hφ0).toFun q
        ((emSimpSet 2).map (backSimplexHom (p' + 1) q) ((emSimpSet 2).map e f))))
  rw [← (emPathPullbackSimp φ).map_comp, ← (emPathPullbackSimp φ).map_comp, hnat, hnat]
  change a.1 ((emSimpSet 2).map αF β) *
      y ((trivMap φ (p' + 1) β).toFun q (αB, (emSimpSet 2).map (backSimplexHom (p' + 1) q ≫ e) f)) =
    a.1 β * (deltaIdSimp (p' + 1) αF *
      y ((emPathPullbackFiberIncl φ hφ0).toFun q
        ((emSimpSet 2).map (backSimplexHom (p' + 1) q) ((emSimpSet 2).map e f))))
  rw [← (emSimpSet 2).map_comp]
  by_cases hid : αF = 𝟙 (SimplexCategory.mk (p' + 1))
  · rw [hid, (emSimpSet 2).map_id, show deltaIdSimp (p' + 1) (𝟙 (SimplexCategory.mk (p' + 1))) = 1 from if_pos rfl,
      one_mul]
    congr 1
    have hconst : αB = SimplexCategory.const (SimplexCategory.mk q) (SimplexCategory.mk 0) 0 ≫
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (p' + 1)) (Fin.last (p' + 1)) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
      let v : Fin (((p' + 1) + q) + 1) := (frontSimplexHom (p' + 1) q).toOrderHom (Fin.last (p' + 1))
      have hlast : α'.toOrderHom v = Fin.last (p' + 1) :=
        congrArg (fun u : SimplexCategory.mk (p' + 1) ⟶ SimplexCategory.mk (p' + 1) => u.toOrderHom (Fin.last (p' + 1))) hid
      have hge : Fin.last (p' + 1) ≤ αB.toOrderHom j := by
        rw [← hlast]; exact α'.toOrderHom.monotone (by change p' + 1 ≤ (p' + 1) + j.1; omega)
      exact le_antisymm (Fin.le_last _) hge
    congr 1; apply Subtype.ext; apply Prod.ext
    · change (emSimpSet 2).map αB β = zeroEMSimplex 2 q
      rw [hconst, (emSimpSet 2).map_comp, emSimpSet2_obj_le_one (Nat.zero_le 1) ((emSimpSet 2).map _ β)]
      apply Subtype.ext; funext _; rfl
    · change addEMCochain ((emPathSimpSet 2).map αB (pullbackConeSec φ (p' + 1) β).1.2)
          ((emPathFiberIncl 2).toFun q ((emSimpSet 2).map (backSimplexHom (p' + 1) q ≫ e) f)) =
        (emPathFiberIncl 2).toFun q ((emSimpSet 2).map (backSimplexHom (p' + 1) q ≫ e) f)
      rw [hconst, (emPathSimpSet 2).map_comp, emPathSimpSet2_obj_zero ((emPathSimpSet 2).map _ _)]
      apply Subtype.ext; funext γ; exact zero_add _
  · have hns : ¬ Function.Surjective αF.toOrderHom := fun hs => hid (monotone_surj_eq_id' αF hs)
    obtain ⟨j, γ, hfac⟩ := factor_through_delta_of_not_surj αF hns
    have hdeg : IsDegenerate (emSimpSet 2) ((emSimpSet 2).map αF β) :=
      ⟨p', γ, (emSimpSet 2).map (SimplexCategory.δ j) β, Nat.lt_succ_self p',
        by rw [← (emSimpSet 2).map_comp, hfac]⟩
    rw [show deltaIdSimp (p' + 1) αF = 0 from if_neg hid, zero_mul, mul_zero, a.2 _ hdeg, zero_mul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

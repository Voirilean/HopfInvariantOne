import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.SimpEZ
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-!
# Quotient Simplicial Set `Δ^p / ∂Δ^p` and Reduced Cohomology

Defines `stdSimpQuot p` (`Δ^p / ∂Δ^p`), `RedSimpCochain p k`, and computes its reduced mod 2
simplicial cohomology via `normSimpCohomIso`: exact in degrees `k + 1 ≠ p` and 1-dimensional
spanned by `deltaIdQuotRed p` in degree `p ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-- Quotient simplicial set `Δ^p / ∂Δ^p`: surjective maps `Δ^k → Δ^p` plus a collapsed basepoint. -/
noncomputable def stdSimpQuot (p : ℕ) : SimpSet where
  obj k := Option { α : SimplexCategory.mk k ⟶ SimplexCategory.mk p // Function.Surjective α.toOrderHom }
  map f x := match x with
    | none => none
    | some ⟨α, _⟩ =>
      if h : Function.Surjective (f ≫ α).toOrderHom then some ⟨f ≫ α, h⟩ else none
  map_id x := by
    cases x with
    | none => rfl
    | some u =>
      have h : Function.Surjective (𝟙 _ ≫ u.1).toOrderHom := by rw [Category.id_comp]; exact u.2
      dsimp only; rw [dif_pos h]; congr 1; exact Subtype.ext (Category.id_comp u.1)
  map_comp f g x := by
    cases x with
    | none => rfl
    | some u =>
      dsimp only
      by_cases h1 : Function.Surjective (g ≫ u.1).toOrderHom
      · rw [dif_pos h1]; dsimp only
        by_cases h2 : Function.Surjective (f ≫ g ≫ u.1).toOrderHom
        · have h2' : Function.Surjective ((f ≫ g) ≫ u.1).toOrderHom := by rwa [Category.assoc]
          rw [dif_pos h2', dif_pos h2]; congr 1
        · have h2' : ¬ Function.Surjective ((f ≫ g) ≫ u.1).toOrderHom := by rwa [Category.assoc]
          rw [dif_neg h2', dif_neg h2]
      · have h2 : ¬ Function.Surjective ((f ≫ g) ≫ u.1).toOrderHom := by
          intro h; apply h1; intro y; obtain ⟨a, ha⟩ := h y
          exact ⟨f.toOrderHom a, by simpa using ha⟩
        rw [dif_neg h1, dif_neg h2]

/-- Quotient projection `Δ^p → Δ^p / ∂Δ^p`. -/
noncomputable def stdSimpQuotProj (p : ℕ) : SimpMap (stdSimp p) (stdSimpQuot p) where
  toFun _ α := if h : Function.Surjective α.toOrderHom then some ⟨α, h⟩ else none
  naturality f α := by
    dsimp only [stdSimp, stdSimpQuot]
    by_cases h1 : Function.Surjective α.toOrderHom
    · rw [dif_pos h1]
    · have h2 : ¬ Function.Surjective (f ≫ α).toOrderHom := by
        intro h; apply h1; intro y; obtain ⟨a, ha⟩ := h y
        exact ⟨f.toOrderHom a, by simpa using ha⟩
      rw [dif_neg h1, dif_neg h2]

/-- Basepoint inclusion `Δ^0 → Δ^p / ∂Δ^p` hitting `none`. -/
def stdSimpQuotPt (p : ℕ) : SimpMap (stdSimp 0) (stdSimpQuot p) := ⟨fun _ _ => none, fun _ _ => rfl⟩

/-- The unique non-degenerate `p`-simplex of `Δ^p / ∂Δ^p`. -/
def idQuot (p : ℕ) : (stdSimpQuot p).obj p := some ⟨𝟙 (SimplexCategory.mk p), Function.surjective_id⟩

/-- Indicator `p`-cochain of `idQuot p` on `Δ^p / ∂Δ^p`. -/
noncomputable def deltaIdQuot (p : ℕ) : SimpCochain (stdSimpQuot p) p := fun x => if x = idQuot p then 1 else 0

/-- Indicator `p`-cochain of `𝟙 Δ^p` on `Δ^p`. -/
noncomputable def deltaIdSimp (p : ℕ) : SimpCochain (stdSimp p) p := fun α => if α = 𝟙 (SimplexCategory.mk p) then 1 else 0

lemma deltaIdQuot_proj (p : ℕ) (α : (stdSimp p).obj p) :
    deltaIdQuot p ((stdSimpQuotProj p).toFun p α) = deltaIdSimp p α := by
  by_cases h : α = 𝟙 (SimplexCategory.mk p)
  · subst h
    have hp : (stdSimpQuotProj p).toFun p (𝟙 (SimplexCategory.mk p)) = idQuot p :=
      dif_pos Function.surjective_id
    rw [hp]; simp [deltaIdQuot, deltaIdSimp]
  · have hne : (stdSimpQuotProj p).toFun p α ≠ idQuot p := by
      intro heq
      by_cases hs : Function.Surjective α.toOrderHom
      · have h1 : (stdSimpQuotProj p).toFun p α = some ⟨α, hs⟩ := dif_pos hs
        rw [h1] at heq; exact h (congrArg Subtype.val (Option.some.inj heq))
      · have h1 : (stdSimpQuotProj p).toFun p α = none := dif_neg hs
        rw [h1] at heq; exact Option.noConfusion heq
    simp [deltaIdQuot, deltaIdSimp, h, hne]

private lemma monotone_surj_eq_id {p : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk p)
    (hsurj : Function.Surjective α.toOrderHom) : α = 𝟙 (SimplexCategory.mk p) := by
  have hinj : Function.Injective α.toOrderHom := Finite.injective_iff_surjective.mpr hsurj
  have hstrict : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hinj
  have hge : ∀ i : Fin (p + 1), i.1 ≤ (α.toOrderHom i).1 := by
    intro ⟨i, hi⟩; induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : k < p + 1 := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk) (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hsum : ∑ i : Fin (p + 1), (α.toOrderHom i).1 = ∑ i : Fin (p + 1), i.1 :=
    Fintype.sum_bijective α.toOrderHom ⟨hinj, hsurj⟩ _ _ (fun _ => rfl)
  have heq : ∀ i : Fin (p + 1), (α.toOrderHom i).1 = i.1 := fun i =>
    ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hge j)).mp hsum.symm i
      (Finset.mem_univ i)).symm
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.ext (heq i)

lemma stdSimpQuot_obj_zero {p : ℕ} (hp : 0 < p) (x : (stdSimpQuot p).obj 0) : x = none := by
  cases x with
  | none => rfl
  | some u =>
    exfalso
    have hcard := Fintype.card_le_of_surjective u.1.toOrderHom u.2
    simp only [Fintype.card_fin] at hcard; change p + 1 ≤ 1 at hcard; omega

lemma isDegenerate_stdSimpQuot_none (p : ℕ) {k : ℕ} (hk : 0 < k) :
    IsDegenerate (stdSimpQuot p) (none : (stdSimpQuot p).obj k) :=
  ⟨0, SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, none, hk, rfl⟩

private lemma exists_adj_eq_of_gt {k p : ℕ}
    (α : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk p) (hkp : p < k + 1) :
    ∃ j : Fin (k + 1), α.toOrderHom j.castSucc = α.toOrderHom j.succ := by
  by_contra h; push_neg at h
  have hge : ∀ (i : ℕ) (hi : i < k + 2), i ≤ (α.toOrderHom ⟨i, hi⟩).1 := by
    intro i; induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : α.toOrderHom (⟨m, by omega⟩ : Fin (k + 1)).castSucc <
          α.toOrderHom (⟨m, by omega⟩ : Fin (k + 1)).succ :=
        lt_of_le_of_ne (α.toOrderHom.monotone (Fin.castSucc_le_succ _)) (h ⟨m, by omega⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
  have h1 := hge (k + 1) (Nat.lt_succ_self _)
  have h2 : (α.toOrderHom ⟨k + 1, Nat.lt_succ_self _⟩).1 < p + 1 :=
    (α.toOrderHom ⟨k + 1, Nat.lt_succ_self _⟩).2
  omega

private lemma factor_through_sigma' {k p : ℕ}
    (α : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk p) (j : Fin (k + 1))
    (hj : α.toOrderHom j.castSucc = α.toOrderHom j.succ) :
    SimplexCategory.σ j ≫ (SimplexCategory.δ j.castSucc ≫ α) = α := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change α.toOrderHom (Fin.succAbove j.castSucc (Fin.predAbove j i)) = α.toOrderHom i
  by_cases hi : i.1 < j.1
  · congr 1
    rw [Fin.predAbove_of_le_castSucc j i (Fin.le_def.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt j.castSucc _ (Fin.lt_def.mpr (by simp; omega))]
    exact Fin.ext (by simp)
  · by_cases hi2 : i.1 = j.1
    · have hieq : i = j.castSucc := Fin.ext (by simp [hi2]); subst hieq
      have h1 : Fin.succAbove j.castSucc (Fin.predAbove j j.castSucc) = j.succ := by
        rw [Fin.predAbove_of_le_castSucc j j.castSucc le_rfl,
          Fin.succAbove_of_le_castSucc j.castSucc _ (Fin.le_def.mpr (by simp))]
        exact Fin.ext (by simp)
      rw [h1, hj]
    · congr 1
      rw [Fin.predAbove_of_castSucc_lt j i (Fin.lt_def.mpr (by simp; omega)),
        Fin.succAbove_of_le_castSucc j.castSucc _ (Fin.le_def.mpr (by simp; omega))]
      exact Fin.ext (by simp)

lemma isDegenerate_stdSimpQuot_of_ne {p k : ℕ} (hk : 0 < k) (hne : k ≠ p)
    (x : (stdSimpQuot p).obj k) : IsDegenerate (stdSimpQuot p) x := by
  cases x with
  | none => exact isDegenerate_stdSimpQuot_none p hk
  | some u =>
    have hcard := Fintype.card_le_of_surjective u.1.toOrderHom u.2
    simp only [Fintype.card_fin] at hcard
    have hpk : p < k := by change p + 1 ≤ k + 1 at hcard; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, hj⟩ := exists_adj_eq_of_gt u.1 hpk
    have hfac := factor_through_sigma' u.1 j hj
    have hsurj' : Function.Surjective (SimplexCategory.δ j.castSucc ≫ u.1).toOrderHom := by
      intro y; obtain ⟨a, ha⟩ := u.2 y
      refine ⟨(SimplexCategory.σ j).toOrderHom a, ?_⟩
      have := congrArg (fun f : SimplexCategory.mk (k' + 1) ⟶ SimplexCategory.mk p => f.toOrderHom a) hfac
      simpa using this.trans ha
    refine ⟨k', SimplexCategory.σ j, some ⟨SimplexCategory.δ j.castSucc ≫ u.1, hsurj'⟩,
      Nat.lt_succ_self k', ?_⟩
    change (if h : Function.Surjective (SimplexCategory.σ j ≫ SimplexCategory.δ j.castSucc ≫ u.1).toOrderHom
      then some ⟨_, h⟩ else none) = some u
    have hs : Function.Surjective (SimplexCategory.σ j ≫ SimplexCategory.δ j.castSucc ≫ u.1).toOrderHom := by
      rw [hfac]; exact u.2
    rw [dif_pos hs]; congr 1; exact Subtype.ext hfac

lemma deltaIdQuot_mem_norm {p : ℕ} : deltaIdQuot p ∈ NormSimpCochain (stdSimpQuot p) p := by
  rintro x ⟨m, α, y, hm, rfl⟩
  cases y with
  | none => simp [stdSimpQuot, deltaIdQuot, idQuot]
  | some u =>
    exfalso; have hcard := Fintype.card_le_of_surjective u.1.toOrderHom u.2
    simp only [Fintype.card_fin] at hcard; change p + 1 ≤ m + 1 at hcard; omega

lemma deltaIdQuot_cocycle {p : ℕ} : simpCoboundary (stdSimpQuot p) p (deltaIdQuot p) = 0 := by
  have hnorm := simpCoboundary_mem_normSimpCochain (stdSimpQuot p) p ⟨deltaIdQuot p, deltaIdQuot_mem_norm⟩
  funext x; exact hnorm x (isDegenerate_stdSimpQuot_of_ne (by omega) (by omega) x)

/-- Reduced mod 2 simplicial cochains on `Δ^p / ∂Δ^p` (vanishing on `none`). -/
def RedSimpCochain (p k : ℕ) : Submodule (ZMod 2) (SimpCochain (stdSimpQuot p) k) where
  carrier := { f | f none = 0 }
  add_mem' := fun {a b} (ha : a none = 0) (hb : b none = 0) => show a none + b none = 0 by rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := fun r {f} (hf : f none = 0) => show r * f none = 0 by rw [hf, mul_zero]

@[simp] lemma mem_redSimpCochain {p k : ℕ} {f : SimpCochain (stdSimpQuot p) k} : f ∈ RedSimpCochain p k ↔ f none = 0 := Iff.rfl

/-- Coboundary on reduced cochains of `Δ^p / ∂Δ^p`. -/
noncomputable def redDiff (p k : ℕ) : RedSimpCochain p k →ₗ[ZMod 2] RedSimpCochain p (k + 1) where
  toFun f := ⟨simpCoboundary (stdSimpQuot p) k f.1, by
    rw [mem_redSimpCochain]; change ∑ _ : Fin (k + 2), f.1 none = 0; simp [mem_redSimpCochain.mp f.2]⟩
  map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  map_smul' r f := Subtype.ext (map_smul _ r f.1)

lemma redDiff_comp (p k : ℕ) (f : RedSimpCochain p k) : redDiff p (k + 1) (redDiff p k f) = 0 :=
  Subtype.ext (LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (stdSimpQuot p) k) f.1)

/-- The canonical reduced `p`-cocycle `deltaIdQuot p`. -/
noncomputable def deltaIdQuotRed (p : ℕ) : RedSimpCochain p p :=
  ⟨deltaIdQuot p, mem_redSimpCochain.mpr (by simp [deltaIdQuot, idQuot])⟩

private lemma red_coboundary_lift {p m : ℕ} (hp : 0 < p) {z : RedSimpCochain p (m + 1)}
    (b₀ : SimpCochain (stdSimpQuot p) m) (hb₀ : simpCoboundary (stdSimpQuot p) m b₀ = z.1) :
    ∃ b : RedSimpCochain p m, redDiff p m b = z := by
  by_cases hm : m = 0
  · subst hm
    have hz0 : z.1 = 0 := by
      rw [← hb₀]; funext x
      change ∑ i : Fin 2, b₀ ((stdSimpQuot p).map (SimplexCategory.δ i) x) = 0
      rw [Fin.sum_univ_two, stdSimpQuot_obj_zero hp ((stdSimpQuot p).map _ x),
        stdSimpQuot_obj_zero hp ((stdSimpQuot p).map _ x)]
      exact CharTwo.add_self_eq_zero _
    exact ⟨0, Subtype.ext (by simp [redDiff, hz0])⟩
  · by_cases heven : Even m
    · refine ⟨⟨b₀ + fun _ => b₀ none, mem_redSimpCochain.mpr (CharTwo.add_self_eq_zero _)⟩,
        Subtype.ext ?_⟩
      change simpCoboundary (stdSimpQuot p) m (b₀ + fun _ => b₀ none) = z.1
      rw [map_add, hb₀]
      have hconst : simpCoboundary (stdSimpQuot p) m (fun _ => b₀ none) = 0 := by
        funext x; change ∑ _ : Fin (m + 2), b₀ none = 0
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rcases heven with ⟨t, rfl⟩
        have h2 : t + t + 2 = (t + 1) * 2 := by omega
        rw [h2, mul_smul, two_smul, CharTwo.add_self_eq_zero, smul_zero]
      rw [hconst, add_zero]
    · have hbnone : b₀ none = 0 := by
        have h0 := congrFun hb₀ none
        rw [mem_redSimpCochain.mp z.2] at h0
        change ∑ _ : Fin (m + 2), b₀ none = 0 at h0
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h0
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp heven
        have h2 : m + 2 = (t + 1) * 2 + 1 := by omega
        rw [h2, add_smul, mul_smul, two_smul, CharTwo.add_self_eq_zero, smul_zero, zero_add,
          one_smul] at h0
        exact h0
      exact ⟨⟨b₀, mem_redSimpCochain.mpr hbnone⟩, Subtype.ext hb₀⟩

lemma red_cocycle_exact_ne {p k : ℕ} (hp : 0 < p) (hne : k + 1 ≠ p)
    (z : RedSimpCochain p (k + 1)) (hz : redDiff p (k + 1) z = 0) :
    ∃ b : RedSimpCochain p k, redDiff p k b = z := by
  have hzc : simpCoboundary (stdSimpQuot p) (k + 1) z.1 = 0 := congrArg Subtype.val hz
  obtain ⟨u, hu⟩ := (normSimpCohomIso (stdSimpQuot p) (k + 1)).2 (simpToCohomologyClass _ _ ⟨z.1, hzc⟩)
  have hu0 : u = 0 := by
    refine Submodule.Quotient.induction_on _ u fun c => ?_
    have hc0 : c = 0 := Subtype.ext (Subtype.ext (funext fun x =>
      c.1.2 x (isDegenerate_stdSimpQuot_of_ne (Nat.succ_pos k) hne x)))
    rw [hc0]; rfl
  rw [hu0, map_zero] at hu
  have hmem : (⟨z.1, hzc⟩ : LinearMap.ker (simpCoboundary (stdSimpQuot p) (k + 1))) ∈
      LinearMap.range (simpCoboundaryToKer (stdSimpQuot p) k) :=
    (Submodule.Quotient.mk_eq_zero _).mp hu.symm
  rcases hmem with ⟨b₀, hb₀⟩
  exact red_coboundary_lift hp b₀ (congrArg Subtype.val hb₀)

lemma red_cocycle_decomp_p {p' : ℕ} (z : RedSimpCochain (p' + 1) (p' + 1))
    (hz : redDiff (p' + 1) (p' + 1) z = 0) :
    ∃ (a : ZMod 2) (b : RedSimpCochain (p' + 1) p'),
      z = a • deltaIdQuotRed (p' + 1) + redDiff (p' + 1) p' b := by
  have hzc : simpCoboundary (stdSimpQuot (p' + 1)) (p' + 1) z.1 = 0 := congrArg Subtype.val hz
  obtain ⟨u, hu⟩ := (normSimpCohomIso (stdSimpQuot (p' + 1)) (p' + 1)).2
    (simpToCohomologyClass _ _ ⟨z.1, hzc⟩)
  refine Submodule.Quotient.induction_on _ u (fun c hc => ?_) hu
  have hc_eq : c.1.1 = c.1.1 (idQuot (p' + 1)) • deltaIdQuot (p' + 1) := by
    funext x; cases x with
    | none =>
      simp [c.1.2 none (isDegenerate_stdSimpQuot_none (p' + 1) (Nat.succ_pos p')), deltaIdQuot, idQuot]
    | some v =>
      have hx : some v = idQuot (p' + 1) := by
        change some v = some ⟨𝟙 _, _⟩; congr 1; exact Subtype.ext (monotone_surj_eq_id v.1 v.2)
      rw [hx]; simp [deltaIdQuot]
  let a := c.1.1 (idQuot (p' + 1))
  have ha_ker : a • deltaIdQuot (p' + 1) ∈ LinearMap.ker (simpCoboundary (stdSimpQuot (p' + 1)) (p' + 1)) := by
    rw [LinearMap.mem_ker, map_smul, deltaIdQuot_cocycle, smul_zero]
  have hdiff_ker : (z + a • deltaIdQuotRed (p' + 1)).1 ∈
      LinearMap.ker (simpCoboundary (stdSimpQuot (p' + 1)) (p' + 1)) := by
    rw [LinearMap.mem_ker]; change simpCoboundary _ _ (z.1 + a • deltaIdQuot (p' + 1)) = 0
    rw [map_add, hzc, LinearMap.mem_ker.mp ha_ker, add_zero]
  have hdiff : simpToCohomologyClass (stdSimpQuot (p' + 1)) (p' + 1) ⟨_, hdiff_ker⟩ = 0 := by
    have h1 : normToSimpCohom (stdSimpQuot (p' + 1)) (p' + 1) (Submodule.Quotient.mk c) =
        simpToCohomologyClass (stdSimpQuot (p' + 1)) (p' + 1) ⟨a • deltaIdQuot (p' + 1), ha_ker⟩ := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; congr 1; exact Subtype.ext hc_eq
    rw [h1] at hc
    have h2 : simpToCohomologyClass _ _ ⟨z.1, hzc⟩ +
        simpToCohomologyClass _ _ ⟨a • deltaIdQuot (p' + 1), ha_ker⟩ = 0 := by
      rw [← hc, ← map_add]
      have hzero : (⟨a • deltaIdQuot (p' + 1), ha_ker⟩ :
          LinearMap.ker (simpCoboundary (stdSimpQuot (p' + 1)) (p' + 1))) +
          ⟨a • deltaIdQuot (p' + 1), ha_ker⟩ = 0 :=
        Subtype.ext (funext fun x => CharTwo.add_self_eq_zero ((a • deltaIdQuot (p' + 1)) x))
      rw [hzero, map_zero]
    simpa [← map_add] using h2
  have hmem : (⟨_, hdiff_ker⟩ : LinearMap.ker (simpCoboundary (stdSimpQuot (p' + 1)) (p' + 1))) ∈
      LinearMap.range (simpCoboundaryToKer (stdSimpQuot (p' + 1)) p') :=
    (Submodule.Quotient.mk_eq_zero _).mp hdiff
  rcases hmem with ⟨b₀, hb₀⟩
  obtain ⟨b, hb⟩ := red_coboundary_lift (Nat.succ_pos p') (z := z + a • deltaIdQuotRed (p' + 1))
    b₀ (congrArg Subtype.val hb₀)
  refine ⟨a, b, ?_⟩
  rw [hb, add_comm z, ← add_assoc]
  have h2a : a • deltaIdQuotRed (p' + 1) + a • deltaIdQuotRed (p' + 1) = 0 :=
    Subtype.ext (funext fun x => CharTwo.add_self_eq_zero ((a • deltaIdQuot (p' + 1)) x))
  rw [h2a, zero_add]

lemma deltaIdQuotRed_not_mem_range (p' : ℕ) :
    deltaIdQuotRed (p' + 1) ∉ LinearMap.range (redDiff (p' + 1) p') := by
  rintro ⟨b, hb⟩
  let c : LinearMap.ker (normSimpCoboundary (stdSimpQuot (p' + 1)) (p' + 1)) :=
    ⟨⟨deltaIdQuot (p' + 1), deltaIdQuot_mem_norm⟩, Subtype.ext deltaIdQuot_cocycle⟩
  have h0 : normToSimpCohom (stdSimpQuot (p' + 1)) (p' + 1) (Submodule.Quotient.mk c) = 0 := by
    change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
    have hb' : simpCoboundary (stdSimpQuot (p' + 1)) p' b.1 = deltaIdQuot (p' + 1) := congrArg Subtype.val hb
    exact ⟨b.1, Subtype.ext hb'⟩
  have hq0 : (Submodule.Quotient.mk c : NormSimpCohomology (stdSimpQuot (p' + 1)) (p' + 1)) = 0 :=
    (normSimpCohomIso (stdSimpQuot (p' + 1)) (p' + 1)).1 (by simpa using h0)
  rw [Submodule.Quotient.mk_eq_zero] at hq0; rcases hq0 with ⟨u, hu⟩
  have hu_val : simpCoboundary (stdSimpQuot (p' + 1)) p' u.1 = deltaIdQuot (p' + 1) := congrArg (fun x => x.1.1) hu
  have hu0 : simpCoboundary (stdSimpQuot (p' + 1)) p' u.1 = 0 := by
    cases p' with
    | zero =>
      funext x; change ∑ i : Fin 2, u.1 ((stdSimpQuot 1).map (SimplexCategory.δ i) x) = 0
      rw [Fin.sum_univ_two, stdSimpQuot_obj_zero Nat.one_pos ((stdSimpQuot 1).map _ x),
        stdSimpQuot_obj_zero Nat.one_pos ((stdSimpQuot 1).map _ x)]; exact CharTwo.add_self_eq_zero _
    | succ q' =>
      have hux : u.1 = 0 := funext fun x => u.2 x (isDegenerate_stdSimpQuot_of_ne (Nat.succ_pos q') (by omega) x)
      rw [hux, map_zero]
  have h1 := congrFun (hu0.symm.trans hu_val) (idQuot (p' + 1)); simp [deltaIdQuot] at h1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

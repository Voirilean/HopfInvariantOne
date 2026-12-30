import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.TopCocycle

/-!
# Simplicial cone-cocycle suspension for `M10M_SQFAM_SQ_UNIQUE_EM_SUSP`

Defines `restrictBase` and `suspCocycle` on `EMCocycle n m`, together with naturality
(`suspCocycle_natural`), last-face vanishing (`suspCocycle_last_face`), and preservation of
`zeroCocycle` and `topCocycle`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Restrict an injective morphism `α : [n + 1] ⟶ [m + 1]` hitting the last vertex to `[n] ⟶ [m]`. -/
def restrictBase {n m : ℕ} (α : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (m + 1))
    (hinj : Function.Injective α.toOrderHom)
    (hlast : α.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)) :
    SimplexCategory.mk n ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun i : Fin (n + 1) =>
      ⟨(α.toOrderHom i.castSucc).1, by
        have hlt : α.toOrderHom i.castSucc < α.toOrderHom (Fin.last (n + 1)) :=
          (α.toOrderHom.monotone.strictMono_of_injective hinj) (Fin.castSucc_lt_last i)
        rw [hlast] at hlt
        exact hlt⟩,
     fun i j hij => α.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mpr hij)⟩

private lemma succAbove_castSucc_castSucc {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1)) :
    i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc := by
  ext
  simp [Fin.succAbove, Fin.lt_def]
  split_ifs <;> rfl

/-- The simplicial cone-cocycle suspension `EMCocycle n m → EMCocycle (n + 1) (m + 1)`. -/
noncomputable def suspCocycle {n m : ℕ} (x : EMCocycle n m) : EMCocycle (n + 1) (m + 1) := by
  classical
  refine ⟨fun α =>
    if h : Function.Injective α.toOrderHom ∧ α.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)
    then x.1 (restrictBase α h.1 h.2) else 0, ?_, ?_⟩
  · intro α hα
    dsimp only
    rw [dif_neg (fun h => hα h.1)]
  · intro γ
    dsimp only
    by_cases htop : γ.toOrderHom (Fin.last (n + 2)) = Fin.last (m + 1)
    · by_cases hprev : γ.toOrderHom (Fin.last (n + 1)).castSucc = Fin.last (m + 1)
      · have hzero : ∀ i : Fin (n + 3),
            i ≠ (Fin.last (n + 1)).castSucc → i ≠ Fin.last (n + 2) →
            (if h : Function.Injective (SimplexCategory.δ i ≫ γ).toOrderHom ∧
                (SimplexCategory.δ i ≫ γ).toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)
             then x.1 (restrictBase (SimplexCategory.δ i ≫ γ) h.1 h.2) else 0) = 0 := by
          intro i hi1 hi2
          rw [dif_neg]
          rintro ⟨hinj, _⟩
          have hi_lt : i.1 < n + 1 := by
            have h1 : i.1 ≠ n + 1 := fun heq => hi1 (Fin.ext heq)
            have h2 : i.1 ≠ n + 2 := fun heq => hi2 (Fin.ext heq)
            have hlt3 := i.isLt
            omega
          have ha : i.succAbove ⟨n, by omega⟩ = (Fin.last (n + 1)).castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨n, by omega⟩ : Fin (n + 2)).castSucc by
              change i.1 ≤ n; omega)]
            ext; simp [Fin.val_last]
          have hb : i.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ (Fin.last (n + 1)).castSucc by
              change i.1 ≤ n + 1; omega)]
            ext; simp [Fin.val_last]
          have heq := hinj (show γ.toOrderHom (i.succAbove ⟨n, by omega⟩) =
              γ.toOrderHom (i.succAbove (Fin.last (n + 1))) by
            rw [ha, hb, hprev, htop])
          have hv := congrArg Fin.val heq
          simp [Fin.val_last] at hv
        have heq_last :
            SimplexCategory.δ (Fin.last (n + 1)).castSucc ≫ γ =
              SimplexCategory.δ (Fin.last (n + 2)) ≫ γ := by
          apply SimplexCategory.Hom.ext; ext (j : Fin (n + 2))
          change (γ.toOrderHom (((Fin.last (n + 1)).castSucc).succAbove j)).1 =
            (γ.toOrderHom ((Fin.last (n + 2)).succAbove j)).1
          refine Fin.lastCases ?_ ?_ j
          · have h1 : ((Fin.last (n + 1)).castSucc).succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            have h2 : (Fin.last (n + 2)).succAbove (Fin.last (n + 1)) = (Fin.last (n + 1)).castSucc := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            rw [h1, h2, htop, hprev]
          · intro j'
            have hj' : j'.1 < n + 1 := j'.isLt
            have h1 : ((Fin.last (n + 1)).castSucc).succAbove j'.castSucc = j'.castSucc.castSucc := by
              ext; simp [Fin.succAbove, Fin.lt_def, hj']
            have h2 : (Fin.last (n + 2)).succAbove j'.castSucc = j'.castSucc.castSucc := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (show j'.castSucc.castSucc < Fin.last (n + 2) by
                change j'.1 < n + 2; omega)]
            rw [h1, h2]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hinit : ∑ i : Fin (n + 1),
            (if h : Function.Injective (SimplexCategory.δ i.castSucc.castSucc ≫ γ).toOrderHom ∧
                (SimplexCategory.δ i.castSucc.castSucc ≫ γ).toOrderHom (Fin.last (n + 1)) =
                  Fin.last (m + 1)
             then x.1 (restrictBase (SimplexCategory.δ i.castSucc.castSucc ≫ γ) h.1 h.2)
             else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact hzero i.castSucc.castSucc
            (fun h => by have := congrArg Fin.val h; simp [Fin.val_last] at this; omega)
            (fun h => by have := congrArg Fin.val h; simp [Fin.val_last] at this; omega)
        rw [hinit, zero_add]
        simp only [heq_last]
        exact CharTwo.add_self_eq_zero _
      · have hlt_prev : (γ.toOrderHom (Fin.last (n + 1)).castSucc).1 < m + 1 := by
          have hle : (γ.toOrderHom (Fin.last (n + 1)).castSucc).1 < m + 2 :=
            (γ.toOrderHom (Fin.last (n + 1)).castSucc).isLt
          have hne : (γ.toOrderHom (Fin.last (n + 1)).castSucc).1 ≠ m + 1 :=
            fun heq => hprev (Fin.ext heq)
          omega
        let γ' : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m :=
          SimplexCategory.mkHom
            ⟨fun i : Fin (n + 2) =>
              ⟨(γ.toOrderHom i.castSucc).1, by
                have hle : γ.toOrderHom i.castSucc ≤ γ.toOrderHom (Fin.last (n + 1)).castSucc :=
                  γ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
                exact lt_of_le_of_lt hle hlt_prev⟩,
             fun i j hij => γ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
        rw [Fin.sum_univ_castSucc]
        have hlast_zero :
            (if h : Function.Injective (SimplexCategory.δ (Fin.last (n + 2)) ≫ γ).toOrderHom ∧
                (SimplexCategory.δ (Fin.last (n + 2)) ≫ γ).toOrderHom (Fin.last (n + 1)) =
                  Fin.last (m + 1)
             then x.1 (restrictBase (SimplexCategory.δ (Fin.last (n + 2)) ≫ γ) h.1 h.2)
             else 0) = 0 := by
          rw [dif_neg]
          rintro ⟨_, h⟩
          have hsu : (Fin.last (n + 2)).succAbove (Fin.last (n + 1)) = (Fin.last (n + 1)).castSucc := by
            ext; simp [Fin.succAbove, Fin.lt_def]
          change γ.toOrderHom ((Fin.last (n + 2)).succAbove (Fin.last (n + 1))) = _ at h
          rw [hsu] at h
          exact hprev h
        rw [hlast_zero, add_zero]
        have hmatch : ∀ i : Fin (n + 2),
            (if h : Function.Injective (SimplexCategory.δ i.castSucc ≫ γ).toOrderHom ∧
                (SimplexCategory.δ i.castSucc ≫ γ).toOrderHom (Fin.last (n + 1)) =
                  Fin.last (m + 1)
             then x.1 (restrictBase (SimplexCategory.δ i.castSucc ≫ γ) h.1 h.2) else 0) =
            x.1 (SimplexCategory.δ i ≫ γ') := by
          intro i
          have htop_i : (SimplexCategory.δ i.castSucc ≫ γ).toOrderHom (Fin.last (n + 1)) =
              Fin.last (m + 1) := by
            change γ.toOrderHom (i.castSucc.succAbove (Fin.last (n + 1))) = Fin.last (m + 1)
            have hi_lt : i.1 < n + 2 := i.isLt
            have hsu : i.castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
              rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ (Fin.last (n + 1)).castSucc by
                change i.1 ≤ n + 1; omega)]
              ext; simp [Fin.val_last]
            rw [hsu, htop]
          by_cases hinj : Function.Injective (SimplexCategory.δ i.castSucc ≫ γ).toOrderHom
          · rw [dif_pos ⟨hinj, htop_i⟩]
            exact congrArg x.1 (by
              apply SimplexCategory.Hom.ext; ext (j : Fin (n + 1))
              change (γ.toOrderHom (i.castSucc.succAbove j.castSucc)).1 =
                (γ.toOrderHom (i.succAbove j).castSucc).1
              rw [succAbove_castSucc_castSucc])
          · rw [dif_neg (fun h => hinj h.1)]
            symm
            apply x.2.1 (SimplexCategory.δ i ≫ γ')
            intro hinj'
            apply hinj
            intro (a : Fin (n + 2)) (b : Fin (n + 2))
            refine Fin.lastCases ?_ ?_ a
            · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
              exfalso
              have hval_b : ((SimplexCategory.δ i.castSucc ≫ γ).toOrderHom b'.castSucc).1 < m + 1 := by
                change (γ.toOrderHom (i.castSucc.succAbove b'.castSucc)).1 < m + 1
                rw [succAbove_castSucc_castSucc]
                have hle : γ.toOrderHom (i.succAbove b').castSucc ≤
                    γ.toOrderHom (Fin.last (n + 1)).castSucc :=
                  γ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
                exact lt_of_le_of_lt hle hlt_prev
              rw [← hab, htop_i] at hval_b
              simp [Fin.val_last] at hval_b
            · intro a'
              refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
              · exfalso
                have hval_a : ((SimplexCategory.δ i.castSucc ≫ γ).toOrderHom a'.castSucc).1 < m + 1 := by
                  change (γ.toOrderHom (i.castSucc.succAbove a'.castSucc)).1 < m + 1
                  rw [succAbove_castSucc_castSucc]
                  have hle : γ.toOrderHom (i.succAbove a').castSucc ≤
                      γ.toOrderHom (Fin.last (n + 1)).castSucc :=
                    γ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
                  exact lt_of_le_of_lt hle hlt_prev
                rw [hab, htop_i] at hval_a
                simp [Fin.val_last] at hval_a
              · congr 1
                apply hinj'
                apply Fin.ext
                have hv := congrArg Fin.val hab
                change (γ.toOrderHom (i.castSucc.succAbove a'.castSucc)).1 =
                  (γ.toOrderHom (i.castSucc.succAbove b'.castSucc)).1 at hv
                rw [succAbove_castSucc_castSucc, succAbove_castSucc_castSucc] at hv
                exact hv
        simp_rw [hmatch]
        exact x.2.2 γ'
    · apply Finset.sum_eq_zero
      intro i _
      rw [dif_neg]
      rintro ⟨_, h⟩
      have hle : (SimplexCategory.δ i ≫ γ).toOrderHom (Fin.last (n + 1)) ≤
          γ.toOrderHom (Fin.last (n + 2)) :=
        γ.toOrderHom.monotone (Fin.le_last _)
      rw [h] at hle
      exact htop (le_antisymm (Fin.le_last _) hle)

private lemma suspHom_of_lt {m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (i : Fin (m + 2)) (hlt : i.1 < m + 1) :
    (suspHom α).toOrderHom i = (α.toOrderHom ⟨i.1, hlt⟩).castSucc := by
  simp [suspHom, hlt]

lemma suspCocycle_natural {n m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (x : EMCocycle n k) :
    (emSimpSet (n + 1)).map (suspHom α) (suspCocycle x) =
      suspCocycle ((emSimpSet n).map α x) := by
  classical
  apply Subtype.ext; funext β
  change (if h : Function.Injective (β ≫ suspHom α).toOrderHom ∧
      (β ≫ suspHom α).toOrderHom (Fin.last (n + 1)) = Fin.last (k + 1)
    then x.1 (restrictBase (β ≫ suspHom α) h.1 h.2) else 0) =
    (if h : Function.Injective β.toOrderHom ∧ β.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)
    then x.1 (restrictBase β h.1 h.2 ≫ α) else 0)
  by_cases hβ : Function.Injective β.toOrderHom ∧ β.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)
  · rw [dif_pos hβ]
    have hlast_comp : (β ≫ suspHom α).toOrderHom (Fin.last (n + 1)) = Fin.last (k + 1) := by
      change (suspHom α).toOrderHom (β.toOrderHom (Fin.last (n + 1))) = Fin.last (k + 1)
      rw [hβ.2, suspHom_last]
    by_cases hcomp : Function.Injective (β ≫ suspHom α).toOrderHom
    · rw [dif_pos ⟨hcomp, hlast_comp⟩]
      exact congrArg x.1 (by
        apply SimplexCategory.Hom.ext; ext (i : Fin (n + 1))
        change ((suspHom α).toOrderHom (β.toOrderHom i.castSucc)).1 =
          (α.toOrderHom ((restrictBase β hβ.1 hβ.2).toOrderHom i)).1
        have hlt : (β.toOrderHom i.castSucc).1 < m + 1 := by
          have := (β.toOrderHom.monotone.strictMono_of_injective hβ.1) (Fin.castSucc_lt_last i)
          rw [hβ.2] at this; exact this
        rw [suspHom_of_lt α _ hlt]
        rfl)
    · rw [dif_neg (fun h => hcomp h.1)]
      symm
      apply x.2.1 (restrictBase β hβ.1 hβ.2 ≫ α)
      intro hinj'
      apply hcomp
      intro (a : Fin (n + 2)) (b : Fin (n + 2))
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
        exfalso
        have hlt_b : (β.toOrderHom b'.castSucc).1 < m + 1 := by
          have := (β.toOrderHom.monotone.strictMono_of_injective hβ.1) (Fin.castSucc_lt_last b')
          rw [hβ.2] at this; exact this
        have hval_b : ((β ≫ suspHom α).toOrderHom b'.castSucc).1 < k + 1 := by
          change ((suspHom α).toOrderHom (β.toOrderHom b'.castSucc)).1 < k + 1
          rw [suspHom_of_lt α _ hlt_b]
          exact (α.toOrderHom ⟨(β.toOrderHom b'.castSucc).1, hlt_b⟩).isLt
        rw [← hab, hlast_comp] at hval_b
        simp [Fin.val_last] at hval_b
      · intro a'
        refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
        · exfalso
          have hlt_a : (β.toOrderHom a'.castSucc).1 < m + 1 := by
            have := (β.toOrderHom.monotone.strictMono_of_injective hβ.1) (Fin.castSucc_lt_last a')
            rw [hβ.2] at this; exact this
          have hval_a : ((β ≫ suspHom α).toOrderHom a'.castSucc).1 < k + 1 := by
            change ((suspHom α).toOrderHom (β.toOrderHom a'.castSucc)).1 < k + 1
            rw [suspHom_of_lt α _ hlt_a]
            exact (α.toOrderHom ⟨(β.toOrderHom a'.castSucc).1, hlt_a⟩).isLt
          rw [hab, hlast_comp] at hval_a
          simp [Fin.val_last] at hval_a
        · congr 1
          apply hinj'
          apply Fin.ext
          have hlt_a : (β.toOrderHom a'.castSucc).1 < m + 1 := by
            have := (β.toOrderHom.monotone.strictMono_of_injective hβ.1) (Fin.castSucc_lt_last a')
            rw [hβ.2] at this; exact this
          have hlt_b : (β.toOrderHom b'.castSucc).1 < m + 1 := by
            have := (β.toOrderHom.monotone.strictMono_of_injective hβ.1) (Fin.castSucc_lt_last b')
            rw [hβ.2] at this; exact this
          have hv := congrArg Fin.val hab
          change ((suspHom α).toOrderHom (β.toOrderHom a'.castSucc)).1 =
            ((suspHom α).toOrderHom (β.toOrderHom b'.castSucc)).1 at hv
          rw [suspHom_of_lt α _ hlt_a, suspHom_of_lt α _ hlt_b] at hv
          exact hv
  · rw [dif_neg hβ, dif_neg]
    rintro ⟨hcomp, hlast_comp⟩
    apply hβ
    refine ⟨Function.Injective.of_comp (f := (suspHom α).toOrderHom) hcomp, ?_⟩
    by_contra hne
    have hlt : (β.toOrderHom (Fin.last (n + 1))).1 < m + 1 := by
      have hlt2 : (β.toOrderHom (Fin.last (n + 1))).1 < m + 2 := (β.toOrderHom (Fin.last (n + 1))).isLt
      have hne1 : (β.toOrderHom (Fin.last (n + 1))).1 ≠ m + 1 := fun h => hne (Fin.ext h)
      omega
    have hv := congrArg Fin.val hlast_comp
    change ((suspHom α).toOrderHom (β.toOrderHom (Fin.last (n + 1)))).1 = (Fin.last (k + 1)).1 at hv
    rw [suspHom_of_lt α _ hlt] at hv
    simp [Fin.val_last] at hv
    have hlt_k : (α.toOrderHom ⟨(β.toOrderHom (Fin.last (n + 1))).1, hlt⟩).1 < k + 1 :=
      (α.toOrderHom ⟨(β.toOrderHom (Fin.last (n + 1))).1, hlt⟩).isLt
    omega

lemma suspCocycle_last_face {n m : ℕ} (x : EMCocycle n m) :
    (emSimpSet (n + 1)).map (SimplexCategory.δ (Fin.last (m + 1))) (suspCocycle x) =
      zeroCocycle (n + 1) m := by
  classical
  apply Subtype.ext; funext β
  change (if h : Function.Injective (β ≫ SimplexCategory.δ (Fin.last (m + 1))).toOrderHom ∧
      (β ≫ SimplexCategory.δ (Fin.last (m + 1))).toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)
    then x.1 (restrictBase _ h.1 h.2) else 0) = 0
  rw [dif_neg]
  rintro ⟨_, h⟩
  have hlt : (β.toOrderHom (Fin.last (n + 1))).1 < m + 1 := (β.toOrderHom (Fin.last (n + 1))).isLt
  have hv := congrArg Fin.val h
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, Fin.val_last, hlt] at hv
  omega

lemma suspCocycle_zero (n m : ℕ) :
    suspCocycle (zeroCocycle n m) = zeroCocycle (n + 1) (m + 1) := by
  classical
  apply Subtype.ext; funext α
  simp [suspCocycle, zeroCocycle]

lemma suspCocycle_top (n : ℕ) :
    suspCocycle (topCocycle n) = topCocycle (n + 1) := by
  classical
  apply Subtype.ext; funext α
  change (if h : Function.Injective α.toOrderHom ∧ α.toOrderHom (Fin.last (n + 1)) = Fin.last (n + 1)
    then (if restrictBase α h.1 h.2 = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0) else 0) =
    (if α = 𝟙 (SimplexCategory.mk (n + 1)) then 1 else 0)
  by_cases hid : α = 𝟙 (SimplexCategory.mk (n + 1))
  · subst hid
    rw [if_pos rfl, dif_pos ⟨Function.injective_id, rfl⟩, if_pos]
    apply SimplexCategory.Hom.ext; ext i; rfl
  · rw [if_neg hid]
    split_ifs with h hres
    · exfalso
      apply hid
      apply SimplexCategory.Hom.ext; ext (i : Fin (n + 2))
      refine Fin.lastCases ?_ ?_ i
      · exact congrArg Fin.val h.2
      · intro i'
        have := congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n => (f.toOrderHom i').1) hres
        simpa [restrictBase] using this
    · rfl
    · rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

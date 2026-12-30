import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef

/-!
# Acyclic Horn Cochain Complex `HornProdCochain F p`

Defines the horn cochain complex `HornProdCochain F p` of `(Δ^{p+1} × F, Λ^{p+1}_0 × F)`,
the short exact sequence `0 → RelProdCochain F (p+1) → HornProdCochain F p → RelProdCochain F p → 0`,
and the explicit prism contracting homotopy `hornPrism` proving `HornProdCochain F p` is exact
in every degree `k ≥ 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdHorn

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef

/-! ### Part 1: Horn cochain complex and short exact sequence -/

/-- `α : [k] → [p + 1]` lies in the 0-th horn `Λ^{p+1}_0` iff it misses some nonzero vertex. -/
def InHorn (p : ℕ) {k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1)) : Prop :=
  ∃ j : Fin (p + 1), ∀ a : Fin (k + 1), α.toOrderHom a ≠ j.succ

/-- Cochains on `Δ^{p+1} × F` vanishing on `Λ^{p+1}_0 × F`. -/
def HornProdCochain (F : SimpSet) (p k : ℕ) :
    Submodule (ZMod 2) (SimpCochain (simpProd (stdSimp (p + 1)) F) k) where
  carrier := { φ | ∀ α x, InHorn p α → φ (α, x) = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ α x hh := by simp only [Pi.add_apply, h₁ α x hh, h₂ α x hh, add_zero]
  smul_mem' r _ h α x hh := by simp only [Pi.smul_apply, smul_eq_mul, h α x hh, mul_zero]

/-- Coboundary on `HornProdCochain F p`. -/
def hornProdCoboundary (F : SimpSet) (p k : ℕ) :
    HornProdCochain F p k →ₗ[ZMod 2] HornProdCochain F p (k + 1) where
  toFun φ :=
    ⟨simpCoboundary (simpProd (stdSimp (p + 1)) F) k φ.1, fun α x ⟨j, hj⟩ => by
      change ∑ i : Fin (k + 2), φ.1 (SimplexCategory.δ i ≫ α, F.map (SimplexCategory.δ i) x) = 0
      refine Finset.sum_eq_zero fun i _ =>
        φ.2 _ _ ⟨j, fun a => hj ((SimplexCategory.δ i).toOrderHom a)⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma hornProdCoboundary_comp_eq_zero (F : SimpSet) (p k : ℕ) (φ : HornProdCochain F p k) :
    hornProdCoboundary F p (k + 1) (hornProdCoboundary F p k φ) = 0 :=
  Subtype.ext (congrArg (fun f => f φ.1)
    (simpCoboundary_comp_simpCoboundary (simpProd (stdSimp (p + 1)) F) k))

/-- Inclusion `RelProdCochain F (p + 1) k →ₗ HornProdCochain F p k`. -/
def relToHorn (F : SimpSet) (p k : ℕ) :
    RelProdCochain F (p + 1) k →ₗ[ZMod 2] HornProdCochain F p k where
  toFun φ := ⟨φ.1, fun α x ⟨j, hj⟩ => φ.2 α x (fun hs => let ⟨a, ha⟩ := hs j.succ; hj a ha)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma relToHorn_coboundary (F : SimpSet) (p k : ℕ) (φ : RelProdCochain F (p + 1) k) :
    hornProdCoboundary F p k (relToHorn F p k φ) =
      relToHorn F p (k + 1) (relProdCoboundary F (p + 1) k φ) :=
  rfl

/-- Restriction along `δ 0 : [p] → [p + 1]`: `HornProdCochain F p k →ₗ RelProdCochain F p k`. -/
def hornToRel (F : SimpSet) (p k : ℕ) :
    HornProdCochain F p k →ₗ[ZMod 2] RelProdCochain F p k where
  toFun φ :=
    ⟨fun ⟨β, x⟩ => φ.1 (β ≫ SimplexCategory.δ 0, x), fun β x hns => by
      have hmiss : ∃ j : Fin ((SimplexCategory.mk p).len + 1),
          ∀ a : Fin ((SimplexCategory.mk k).len + 1), β.toOrderHom a ≠ j := by
        by_contra hall; push_neg at hall; exact hns hall
      rcases hmiss with ⟨j, hj⟩
      refine φ.2 (β ≫ SimplexCategory.δ 0) x ⟨j, fun a heq => hj a ?_⟩
      exact Fin.succ_injective _ heq⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hornToRel_coboundary (F : SimpSet) (p k : ℕ) (φ : HornProdCochain F p k) :
    hornToRel F p (k + 1) (hornProdCoboundary F p k φ) =
      relProdCoboundary F p k (hornToRel F p k φ) := by
  apply Subtype.ext; ext ⟨β, x⟩
  change ∑ i : Fin (k + 2), φ.1 (SimplexCategory.δ i ≫ (β ≫ SimplexCategory.δ 0), _) =
    ∑ i : Fin (k + 2), φ.1 ((SimplexCategory.δ i ≫ β) ≫ SimplexCategory.δ 0, _)
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc]

lemma hornToRel_relToHorn (F : SimpSet) (p k : ℕ) (φ : RelProdCochain F (p + 1) k) :
    hornToRel F p k (relToHorn F p k φ) = 0 := by
  apply Subtype.ext; ext ⟨β, x⟩
  exact φ.2 (β ≫ SimplexCategory.δ 0) x (fun hs => by
    rcases hs 0 with ⟨a, ha⟩
    exact Fin.succ_ne_zero (β.toOrderHom a) ha)

/-- Predecessor morphism `[k] → [p]` when `α : [k] → [p + 1]` avoids `0`. -/
def predHom {p k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1))
    (h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0) :
    SimplexCategory.mk k ⟶ SimplexCategory.mk p :=
  SimplexCategory.Hom.mk ⟨fun a => (α.toOrderHom a).pred (h a), fun a b hab => by
    rw [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]
    exact α.toOrderHom.monotone hab⟩

lemma predHom_comp_d0 {p k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1))
    (h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0) :
    predHom α h ≫ SimplexCategory.δ 0 = α := by
  apply SimplexCategory.Hom.ext; ext a
  change (Fin.succ ((α.toOrderHom a).pred (h a))).1 = (α.toOrderHom a).1
  rw [Fin.succ_pred]

lemma predHom_d0_eq {p k : ℕ} (β : SimplexCategory.mk k ⟶ SimplexCategory.mk p)
    (h : ∀ a : Fin (k + 1), (β ≫ SimplexCategory.δ 0).toOrderHom a ≠ 0) :
    predHom (β ≫ SimplexCategory.δ 0) h = β := by
  apply SimplexCategory.Hom.ext; ext a
  change (Fin.pred (Fin.succ (β.toOrderHom a)) (h a)).1 = (β.toOrderHom a).1
  rw [Fin.pred_succ]

/-- Section `RelProdCochain F p k →ₗ HornProdCochain F p k` of `hornToRel`. -/
noncomputable def hornLift (F : SimpSet) (p k : ℕ) :
    RelProdCochain F p k →ₗ[ZMod 2] HornProdCochain F p k where
  toFun ψ :=
    ⟨fun ⟨α, x⟩ => if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then ψ.1 (predHom α h, x) else 0,
     fun α x ⟨j, hj⟩ => by
       dsimp only; split_ifs with h
       · refine ψ.2 (predHom α h) x (fun hs => ?_)
         rcases hs j with ⟨a, ha⟩
         exact hj a (by have := congrArg Fin.succ ha; simpa [predHom] using this)
       · rfl⟩
  map_add' ψ₁ ψ₂ := Subtype.ext (by
    ext ⟨α, x⟩
    change (if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then (ψ₁.1 + ψ₂.1) (predHom α h, x) else 0) =
      (if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then ψ₁.1 (predHom α h, x) else 0) +
      (if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then ψ₂.1 (predHom α h, x) else 0)
    by_cases h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [dif_neg h, add_zero])
  map_smul' r ψ := Subtype.ext (by
    ext ⟨α, x⟩
    change (if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then (r • ψ.1) (predHom α h, x) else 0) =
      r • (if h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0 then ψ.1 (predHom α h, x) else 0)
    by_cases h : ∀ a : Fin (k + 1), α.toOrderHom a ≠ 0
    · simp only [dif_pos h, Pi.smul_apply]
    · simp only [dif_neg h, smul_zero])

lemma hornToRel_hornLift (F : SimpSet) (p k : ℕ) (ψ : RelProdCochain F p k) :
    hornToRel F p k (hornLift F p k ψ) = ψ := by
  apply Subtype.ext; ext ⟨β, x⟩
  have h : ∀ a : Fin (k + 1), (β ≫ SimplexCategory.δ 0).toOrderHom a ≠ 0 :=
    fun a => Fin.succ_ne_zero (β.toOrderHom a)
  change (if h' : ∀ a : Fin (k + 1), (β ≫ SimplexCategory.δ 0).toOrderHom a ≠ 0
    then ψ.1 (predHom (β ≫ SimplexCategory.δ 0) h', x) else 0) = ψ.1 (β, x)
  rw [dif_pos h, predHom_d0_eq]

lemma mem_rel_of_hornToRel_eq_zero {F : SimpSet} {p k : ℕ} (φ : HornProdCochain F p k)
    (h0 : hornToRel F p k φ = 0) :
    ∃ ψ : RelProdCochain F (p + 1) k, relToHorn F p k ψ = φ := by
  refine ⟨⟨φ.1, fun α x hns => ?_⟩, rfl⟩
  have hmiss : ∃ b : Fin ((SimplexCategory.mk (p + 1)).len + 1),
      ∀ a : Fin ((SimplexCategory.mk k).len + 1), α.toOrderHom a ≠ b := by
    by_contra hall; push_neg at hall; exact hns hall
  rcases hmiss with ⟨b, hb⟩
  revert hb
  refine Fin.cases ?_ (fun j => ?_) b
  · intro hb
    have hpred : predHom α hb ≫ SimplexCategory.δ 0 = α := predHom_comp_d0 α hb
    have := congrArg (fun f : RelProdCochain F p k => f.1 (predHom α hb, x)) h0
    simpa [hornToRel, hpred] using this
  · intro hb
    exact φ.2 α x ⟨j, hb⟩

/-! ### Part 2: Prism contracting homotopy on `HornProdCochain F p` -/

/-- Cone-contraction map `[k + 1] → [p + 1]` sending `a ≤ j` to `0` and `a > j` to `α(a - 1)`. -/
def hornContractHom {p k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1))
    (j : Fin (k + 1)) :
    SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk (p + 1) :=
  SimplexCategory.Hom.mk
    ⟨fun a => if h : a.1 ≤ j.1 then 0 else α.toOrderHom ⟨a.1 - 1, by
        have ha := a.isLt; simp only [SimplexCategory.len_mk] at ha ⊢; omega⟩,
     fun a b hab => by
       dsimp only; split_ifs with ha hb hb
       · exact le_rfl
       · exact Fin.zero_le _
       · exfalso; exact ha (le_trans hab hb)
       · exact α.toOrderHom.monotone (show (⟨a.1 - 1, _⟩ : Fin (k + 1)) ≤ ⟨b.1 - 1, _⟩ by
           show a.1 - 1 ≤ b.1 - 1; omega)⟩

private lemma hornContractHom_inHorn {p k : ℕ}
    {α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1)} (h : InHorn p α) (j : Fin (k + 1)) :
    InHorn p (hornContractHom α j) := by
  rcases h with ⟨r, hr⟩
  refine ⟨r, fun a => ?_⟩
  change (if h' : a.1 ≤ j.1 then (0 : Fin (p + 2)) else α.toOrderHom ⟨a.1 - 1, _⟩) ≠ r.succ
  split_ifs
  · exact (Fin.succ_ne_zero r).symm
  · exact hr _

/-- Prism contracting homotopy `hornPrism : HornProdCochain F p (k + 1) →ₗ HornProdCochain F p k`. -/
def hornPrism (F : SimpSet) (p k : ℕ) :
    HornProdCochain F p (k + 1) →ₗ[ZMod 2] HornProdCochain F p k where
  toFun φ :=
    ⟨fun ⟨α, x⟩ => ∑ j : Fin (k + 1), φ.1 (hornContractHom α j, F.map (SimplexCategory.σ j) x),
     fun α x hh => Finset.sum_eq_zero fun j _ => φ.2 _ _ (hornContractHom_inHorn hh j)⟩
  map_add' φ₁ φ₂ := Subtype.ext (by ext ⟨α, x⟩; simp [Finset.sum_add_distrib])
  map_smul' r φ := Subtype.ext (by ext ⟨α, x⟩; simp [Finset.mul_sum])

private lemma d0_hornContractHom_zero {p k : ℕ}
    (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1)) :
    SimplexCategory.δ 0 ≫ hornContractHom α 0 = α := by
  apply SimplexCategory.Hom.ext; ext a
  change (if h : (a.succ).1 ≤ 0 then (0 : Fin (p + 2)) else α.toOrderHom ⟨(a.succ).1 - 1, _⟩).1 =
    (α.toOrderHom a).1
  rw [dif_neg (by simp)]; rfl

private lemma dlast_hornContractHom_last_inHorn {p k : ℕ}
    (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1)) :
    InHorn p (SimplexCategory.δ (Fin.last (k + 1)) ≫ hornContractHom α (Fin.last k)) := by
  refine ⟨0, fun a => ?_⟩
  have hle : ((Fin.last (k + 1)).succAbove a).1 ≤ (Fin.last k).1 := by
    rw [Fin.succAbove_last]; exact Nat.le_of_lt_succ a.isLt
  change (if h : ((Fin.last (k + 1)).succAbove a).1 ≤ (Fin.last k).1
    then (0 : Fin (p + 2)) else _) ≠ (0 : Fin (p + 1)).succ
  rw [dif_pos hle]; exact (Fin.succ_ne_zero 0).symm

private lemma dsucc_hornContractHom_eq {p k : ℕ}
    (α : SimplexCategory.mk k ⟶ SimplexCategory.mk (p + 1)) (j : Fin k) :
    SimplexCategory.δ j.castSucc.succ ≫ hornContractHom α j.castSucc =
      SimplexCategory.δ j.succ.castSucc ≫ hornContractHom α j.succ := by
  apply SimplexCategory.Hom.ext; ext a
  change (if h₁ : (j.castSucc.succ.succAbove a).1 ≤ j.castSucc.1 then (0 : Fin (p + 2))
      else α.toOrderHom ⟨(j.castSucc.succ.succAbove a).1 - 1, _⟩).1 =
    (if h₂ : (j.succ.castSucc.succAbove a).1 ≤ j.succ.1 then (0 : Fin (p + 2))
      else α.toOrderHom ⟨(j.succ.castSucc.succAbove a).1 - 1, _⟩).1
  by_cases ha : a.1 ≤ j.1
  · have h1 : j.castSucc.succ.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < j.castSucc.succ by show a.1 < j.1 + 1; omega)
    have h2 : j.succ.castSucc.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < j.succ.castSucc by show a.1 < j.1 + 1; omega)
    simp only [h1, h2, Fin.coe_castSucc, Fin.val_succ]
    rw [dif_pos (show a.1 ≤ j.1 from ha), dif_pos (show a.1 ≤ j.1 + 1 by omega)]
  · have h1 : j.castSucc.succ.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc _ _ (show j.castSucc.succ ≤ a.castSucc by show j.1 + 1 ≤ a.1; omega)
    have h2 : j.succ.castSucc.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc _ _ (show j.succ.castSucc ≤ a.castSucc by show j.1 + 1 ≤ a.1; omega)
    simp only [h1, h2, Fin.coe_castSucc, Fin.val_succ]
    rw [dif_neg (show ¬ (a.1 + 1 ≤ j.1) by omega), dif_neg (show ¬ (a.1 + 1 ≤ j.1 + 1) by omega)]

private lemma d_hornContractHom_lt {p k : ℕ}
    (α : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk (p + 1))
    (i : Fin (k + 2)) (j : Fin (k + 1)) (hij : i.1 ≤ j.1) :
    SimplexCategory.δ i.castSucc ≫ hornContractHom α j.succ =
      hornContractHom (SimplexCategory.δ i ≫ α) j := by
  apply SimplexCategory.Hom.ext; ext a
  change (if h₁ : (i.castSucc.succAbove a).1 ≤ j.1 + 1 then (0 : Fin (p + 2))
      else α.toOrderHom ⟨(i.castSucc.succAbove a).1 - 1, _⟩).1 =
    (if h₂ : a.1 ≤ j.1 then (0 : Fin (p + 2))
      else α.toOrderHom (i.succAbove ⟨a.1 - 1, _⟩)).1
  by_cases ha : a.1 ≤ j.1
  · have hle : (i.castSucc.succAbove a).1 ≤ j.1 + 1 := by
      by_cases hlt : a.castSucc < i.castSucc
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; show a.1 ≤ j.1 + 1; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; show a.1 + 1 ≤ j.1 + 1; omega
    rw [dif_pos hle, dif_pos ha]
  · have halt : a.1 - 1 < k + 1 := by
      have := a.isLt; simp only [SimplexCategory.len_mk] at this; omega
    have h1 : i.castSucc.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ a.castSucc by show i.1 ≤ a.1; omega)
    have h2 : i.succAbove ⟨a.1 - 1, halt⟩ = (⟨a.1 - 1, halt⟩ : Fin (k + 1)).succ :=
      Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨a.1 - 1, halt⟩ : Fin (k + 1)).castSucc by
        show i.1 ≤ a.1 - 1; omega)
    simp only [h1, Fin.val_succ]
    rw [dif_neg (show ¬ (a.1 + 1 ≤ j.1 + 1) by omega), dif_neg ha, h2]
    congr 2; ext; show a.1 + 1 - 1 = a.1 - 1 + 1; omega

private lemma d_hornContractHom_gt {p k : ℕ}
    (α : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk (p + 1))
    (i : Fin (k + 2)) (j : Fin (k + 1)) (hji : j.1 < i.1) :
    SimplexCategory.δ i.succ ≫ hornContractHom α j.castSucc =
      hornContractHom (SimplexCategory.δ i ≫ α) j := by
  apply SimplexCategory.Hom.ext; ext a
  change (if h₁ : (i.succ.succAbove a).1 ≤ j.1 then (0 : Fin (p + 2))
      else α.toOrderHom ⟨(i.succ.succAbove a).1 - 1, _⟩).1 =
    (if h₂ : a.1 ≤ j.1 then (0 : Fin (p + 2))
      else α.toOrderHom (i.succAbove ⟨a.1 - 1, _⟩)).1
  by_cases ha : a.1 ≤ j.1
  · have h1 : i.succ.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < i.succ by show a.1 < i.1 + 1; omega)
    simp only [h1, Fin.coe_castSucc]
    rw [dif_pos ha, dif_pos ha]
  · have halt : a.1 - 1 < k + 1 := by
      have := a.isLt; simp only [SimplexCategory.len_mk] at this; omega
    by_cases hai : a.1 ≤ i.1
    · have h1 : i.succ.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < i.succ by show a.1 < i.1 + 1; omega)
      have h2 : i.succAbove ⟨a.1 - 1, halt⟩ = (⟨a.1 - 1, halt⟩ : Fin (k + 1)).castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (show (⟨a.1 - 1, halt⟩ : Fin (k + 1)).castSucc < i by
          show a.1 - 1 < i.1; omega)
      simp only [h1, Fin.coe_castSucc]
      rw [dif_neg ha, dif_neg ha, h2]
      rfl
    · have h1 : i.succ.succAbove a = a.succ :=
        Fin.succAbove_of_le_castSucc _ _ (show i.succ ≤ a.castSucc by show i.1 + 1 ≤ a.1; omega)
      have h2 : i.succAbove ⟨a.1 - 1, halt⟩ = (⟨a.1 - 1, halt⟩ : Fin (k + 1)).succ :=
        Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨a.1 - 1, halt⟩ : Fin (k + 1)).castSucc by
          show i.1 ≤ a.1 - 1; omega)
      simp only [h1, Fin.val_succ]
      rw [dif_neg (show ¬ (a.1 + 1 ≤ j.1) by omega), dif_neg ha, h2]
      congr 2; ext; show a.1 + 1 - 1 = a.1 - 1 + 1; omega

private lemma diag_sum_aux {k : ℕ} (T : Fin (k + 2) → Fin (k + 1) → ZMod 2)
    (hpair : ∀ j : Fin k, T j.castSucc.succ j.castSucc = T j.succ.castSucc j.succ) :
    (∑ j : Fin (k + 1), (T j.castSucc j + T j.succ j)) =
      T 0 0 + T (Fin.last (k + 1)) (Fin.last k) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i j => T i.castSucc j.castSucc) (fun j => by
      dsimp only
      have h := hpair j.castSucc
      have hcs1 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
      have hcs2 : j.succ.castSucc.castSucc = j.castSucc.succ.castSucc := by ext; simp
      have hcs3 : j.succ.castSucc = j.castSucc.succ := by ext; simp
      rw [hcs1, hcs2, hcs3]; exact h)
    have hlast_eq : T (Fin.last (k + 1)).castSucc (Fin.last k).castSucc =
        T (Fin.last (k + 1)).castSucc (Fin.last (k + 1)) := by
      have h := hpair (Fin.last k)
      have h1 : (Fin.last k).castSucc.succ = (Fin.last (k + 1)).castSucc := by ext; simp
      have h2 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
      rw [h1, h2] at h; exact h
    have hsum : (∑ x : Fin (k + 1), (T x.castSucc.castSucc x.castSucc + T x.castSucc.succ x.castSucc)) =
        T 0 0 + T (Fin.last (k + 1)).castSucc (Fin.last (k + 1)) := by
      have h0 : (0 : Fin (k + 2)).castSucc = 0 := rfl
      have h0' : (0 : Fin (k + 1)).castSucc = 0 := rfl
      have hcast : ∀ x : Fin (k + 1), x.succ.castSucc = x.castSucc.succ := fun x => by ext; simp
      simp_rw [hcast] at hih
      rw [hih, h0, h0', hlast_eq]
    rw [hsum, Fin.succ_last (k + 1)]
    have hcancel : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := fun a b c => by
      calc a + b + (b + c) = a + (b + b) + c := by ring
        _ = a + 0 + c := by rw [CharTwo.add_self_eq_zero]
        _ = a + c := by rw [add_zero]
    exact hcancel _ _ _

private lemma diag_sum_eq {k : ℕ} (T : Fin (k + 2) → Fin (k + 1) → ZMod 2)
    (hpair : ∀ j : Fin k, T j.castSucc.succ j.castSucc = T j.succ.castSucc j.succ)
    (hlast : T (Fin.last (k + 1)) (Fin.last k) = 0) :
    (∑ j : Fin (k + 1), (T j.castSucc j + T j.succ j)) = T 0 0 := by
  rw [diag_sum_aux T hpair, hlast, add_zero]

private lemma sum_fin_split_two {m : ℕ} (j : Fin (m + 1)) (f : Fin (m + 2) → ZMod 2) :
    (∑ i : Fin (m + 2), f i) =
      (f j.castSucc + f j.succ) +
      (∑ i : Fin (m + 1), if i.1 < j.1 then f i.castSucc else 0) +
      (∑ i : Fin (m + 1), if j.1 < i.1 then f i.succ else 0) := by
  rw [Fin.sum_univ_succAbove f j.succ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj : j.succ.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ j)
  rw [hj]
  have hlt_zero : (if j.1 < j.1 then f j.castSucc else 0) = 0 := if_neg (lt_irrefl _)
  have hgt_zero : (if j.1 < j.1 then f j.succ else 0) = 0 := if_neg (lt_irrefl _)
  rw [← Finset.add_sum_erase _ (fun i : Fin (m + 1) => if i.1 < j.1 then f i.castSucc else 0) (Finset.mem_univ j),
    hlt_zero, zero_add]
  rw [← Finset.add_sum_erase _ (fun i : Fin (m + 1) => if j.1 < i.1 then f i.succ else 0) (Finset.mem_univ j),
    hgt_zero, zero_add]
  have hsum : (∑ i ∈ Finset.univ.erase j, f (j.succ.succAbove i)) =
      (∑ i ∈ Finset.univ.erase j, if i.1 < j.1 then f i.castSucc else 0) +
      (∑ i ∈ Finset.univ.erase j, if j.1 < i.1 then f i.succ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases h : i.1 < j.1
    · rw [if_pos h, if_neg (by omega), add_zero]
      rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < j.succ by show i.1 < j.1 + 1; omega)]
    · have hgt : j.1 < i.1 := by omega
      rw [if_neg h, if_pos hgt, zero_add]
      rw [Fin.succAbove_of_le_castSucc _ _ (show j.succ ≤ i.castSucc by show j.1 + 1 ≤ i.1; omega)]
  rw [hsum]; ring

private lemma sum_fin_split_diag {m : ℕ} (T : Fin (m + 2) → Fin (m + 1) → ZMod 2) :
    (∑ j : Fin (m + 1), ∑ i : Fin (m + 2), T i j) =
      (∑ j : Fin (m + 1), (T j.castSucc j + T j.succ j)) +
      (∑ i : Fin (m + 1), ∑ j : Fin m,
        (if i.1 ≤ j.1 then T i.castSucc j.succ else T i.succ j.castSucc)) := by
  have h1 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 2), T i j) =
      (∑ j : Fin (m + 1), (T j.castSucc j + T j.succ j)) +
      (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), if i.1 < j.1 then T i.castSucc j else 0) +
      (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), if j.1 < i.1 then T i.succ j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => sum_fin_split_two j (fun i => T i j)
  have hA : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), if i.1 < j.1 then T i.castSucc j else 0) =
      ∑ i : Fin (m + 1), ∑ j : Fin m, if i.1 ≤ j.1 then T i.castSucc j.succ else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Nat.lt_succ_iff]
  have hB : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), if j.1 < i.1 then T i.succ j else 0) =
      ∑ i : Fin (m + 1), ∑ j : Fin m, if ¬ i.1 ≤ j.1 then T i.succ j.castSucc else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ i : Fin (m + 1), if (Fin.last m).1 < i.1 then T i.succ (Fin.last m) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (by show ¬ (m < i.1); omega)
    rw [hlast, add_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [not_le]
  rw [h1, hA, hB, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.1 ≤ j.1 <;> simp [h]

lemma hornPrism_coboundary_zero (F : SimpSet) (p : ℕ) (φ : HornProdCochain F p 0) :
    hornPrism F p 0 (hornProdCoboundary F p 0 φ) = φ := by
  apply Subtype.ext; ext ⟨α, x⟩
  change ∑ j : Fin 1, ∑ i : Fin 2,
      φ.1 (SimplexCategory.δ i ≫ hornContractHom α j,
        F.map (SimplexCategory.δ i) (F.map (SimplexCategory.σ j) x)) = φ.1 (α, x)
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have hd0s0 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
      𝟙 (SimplexCategory.mk 0) :=
    SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))
  rw [d0_hornContractHom_zero, ← F.map_comp, hd0s0, F.map_id]
  have h1 : φ.1 (SimplexCategory.δ 1 ≫ hornContractHom α 0,
      F.map (SimplexCategory.δ 1) (F.map (SimplexCategory.σ 0) x)) = 0 :=
    φ.2 _ _ (dlast_hornContractHom_last_inHorn α)
  rw [h1, add_zero]

lemma hornPrism_homotopy_succ (F : SimpSet) (p k : ℕ) (φ : HornProdCochain F p (k + 1)) :
    hornProdCoboundary F p k (hornPrism F p k φ) +
      hornPrism F p (k + 1) (hornProdCoboundary F p (k + 1) φ) = φ := by
  apply Subtype.ext; ext ⟨α, x⟩
  let T : Fin (k + 3) → Fin (k + 2) → ZMod 2 := fun i j =>
    φ.1 (SimplexCategory.δ i ≫ hornContractHom α j,
      F.map (SimplexCategory.δ i ≫ SimplexCategory.σ j) x)
  have hR : (hornPrism F p (k + 1) (hornProdCoboundary F p (k + 1) φ)).1 (α, x) =
      ∑ j : Fin (k + 2), ∑ i : Fin (k + 3), T i j := by
    change ∑ j : Fin (k + 2), ∑ i : Fin (k + 3),
      φ.1 (SimplexCategory.δ i ≫ hornContractHom α j,
        F.map (SimplexCategory.δ i) (F.map (SimplexCategory.σ j) x)) = _
    congr 1; ext j; congr 1; ext i; rw [← F.map_comp]
  have hL : (hornProdCoboundary F p k (hornPrism F p k φ)).1 (α, x) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
        (if i.1 ≤ j.1 then T i.castSucc j.succ else T i.succ j.castSucc) := by
    change ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
      φ.1 (hornContractHom (SimplexCategory.δ i ≫ α) j,
        F.map (SimplexCategory.σ j) (F.map (SimplexCategory.δ i) x)) = _
    congr 1; ext i; congr 1; ext j
    rw [← F.map_comp]
    by_cases hij : i.1 ≤ j.1
    · rw [if_pos hij]
      have h1 := d_hornContractHom_lt α i j hij
      have h2 : SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ j.succ =
          SimplexCategory.σ j ≫ SimplexCategory.δ i :=
        SimplexCategory.δ_comp_σ_of_le (Fin.le_iff_val_le_val.mpr hij)
      simp only [T, h1, h2]
    · rw [if_neg hij]
      have hji : j.1 < i.1 := by omega
      have h1 := d_hornContractHom_gt α i j hji
      have h2 : SimplexCategory.δ i.succ ≫ SimplexCategory.σ j.castSucc =
          SimplexCategory.σ j ≫ SimplexCategory.δ i :=
        SimplexCategory.δ_comp_σ_of_gt (Fin.lt_iff_val_lt_val.mpr hji)
      simp only [T, h1, h2]
  have hdiag : (∑ j : Fin (k + 2), (T j.castSucc j + T j.succ j)) = T 0 0 :=
    diag_sum_eq T
      (fun j => by
        simp only [T, dsucc_hornContractHom_eq α j,
          SimplexCategory.δ_comp_σ_succ, SimplexCategory.δ_comp_σ_self])
      (φ.2 _ _ (dlast_hornContractHom_last_inHorn α))
  have hT00 : T 0 0 = φ.1 (α, x) := by
    have hd0s0 : SimplexCategory.δ (0 : Fin (k + 3)) ≫ SimplexCategory.σ (0 : Fin (k + 2)) =
        𝟙 (SimplexCategory.mk (k + 1)) :=
      SimplexCategory.δ_comp_σ_self (i := (0 : Fin (k + 2)))
    simp only [T, d0_hornContractHom_zero, hd0s0, F.map_id]
  change (hornProdCoboundary F p k (hornPrism F p k φ)).1 (α, x) +
    (hornPrism F p (k + 1) (hornProdCoboundary F p (k + 1) φ)).1 (α, x) = φ.1 (α, x)
  rw [hL, hR, sum_fin_split_diag T, hdiag, hT00, add_comm (φ.1 (α, x)), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdHorn

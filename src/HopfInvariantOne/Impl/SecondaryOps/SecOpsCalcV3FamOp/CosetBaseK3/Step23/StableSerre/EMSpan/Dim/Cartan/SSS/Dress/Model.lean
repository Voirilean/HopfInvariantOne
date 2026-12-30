import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

/-!
# Dress Bisimplicial Model for the Contractible Eilenberg–MacLane Fibration

Constructs:
- The standard `k`-simplex simplicial set `stdSimp k`.
- Normalized mod-2 `n`-cochains `EMCochain n m` and simplicial set `emCochainSimpSet n`.
- The coboundary simplicial map `emCoboundaryMap n : emCochainSimpSet n → emSimpSet (n + 1)`
  with kernel `emSimpSet n` (`emFiberIncl n`), pointwise cone section `emConeSection`, and
  simplicial contraction `emCochainContract` of `emCochainSimpSet n` to `0`.
- The Dress bisimplicial set `DressObj n p q` with strictly commuting horizontal and vertical
  simplicial structure maps `dressMapH` and `dressMapV`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

/-- The standard `k`-simplex simplicial set `Δ^k`. -/
def stdSimp (k : ℕ) : SimpSet where
  obj m := SimplexCategory.mk m ⟶ SimplexCategory.mk k
  map f u := f ≫ u
  map_id u := Category.id_comp u
  map_comp f g u := Category.assoc f g u

/-- Normalized mod-2 `n`-cochains on the standard `m`-simplex `Δ^m`. -/
def EMCochain (n m : ℕ) : Type :=
  { c : (SimplexCategory.mk n ⟶ SimplexCategory.mk m) → ZMod 2 //
    ∀ α : SimplexCategory.mk n ⟶ SimplexCategory.mk m,
      ¬ Function.Injective α.toOrderHom → c α = 0 }

namespace EMCochain

instance instZero (n m : ℕ) : Zero (EMCochain n m) :=
  ⟨⟨0, fun _ _ => rfl⟩⟩

instance instAdd (n m : ℕ) : Add (EMCochain n m) :=
  ⟨fun a b => ⟨a.1 + b.1, fun α hα => by simp [a.2 α hα, b.2 α hα]⟩⟩

instance instNeg (n m : ℕ) : Neg (EMCochain n m) :=
  ⟨fun a => a⟩

instance instSub (n m : ℕ) : Sub (EMCochain n m) :=
  ⟨fun a b => a + b⟩

@[ext]
lemma ext {n m : ℕ} {a b : EMCochain n m} (h : ∀ α, a.1 α = b.1 α) : a = b :=
  Subtype.ext (funext h)

@[simp] lemma zero_val {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (0 : EMCochain n m).1 α = 0 := rfl

@[simp] lemma add_val {n m : ℕ} (a b : EMCochain n m)
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (a + b).1 α = a.1 α + b.1 α := rfl

lemma add_self {n m : ℕ} (a : EMCochain n m) : a + a = 0 := by
  ext α; exact CharTwo.add_self_eq_zero (a.1 α)

lemma add_comm' {n m : ℕ} (a b : EMCochain n m) : a + b = b + a := by
  ext α; exact add_comm (a.1 α) (b.1 α)

lemma add_assoc' {n m : ℕ} (a b c : EMCochain n m) : (a + b) + c = a + (b + c) := by
  ext α; exact add_assoc (a.1 α) (b.1 α) (c.1 α)

lemma zero_add' {n m : ℕ} (a : EMCochain n m) : 0 + a = a := by
  ext α; exact zero_add (a.1 α)

lemma add_zero' {n m : ℕ} (a : EMCochain n m) : a + 0 = a := by
  ext α; exact add_zero (a.1 α)

end EMCochain

/-- The simplicial set `C^n_norm(Δ^•; ℤ₂)` of normalized mod-2 `n`-cochains. -/
def emCochainSimpSet (n : ℕ) : SimpSet where
  obj m := EMCochain n m
  map f c := ⟨fun α => c.1 (α ≫ f), fun α hα =>
    c.2 (α ≫ f) (fun hinj => hα (Function.Injective.of_comp hinj))⟩
  map_id c := EMCochain.ext fun α => by simp
  map_comp f g c := EMCochain.ext fun α => by simp [Category.assoc]

/-- Non-injective order-preserving maps on `Fin (k + 2)` have two equal adjacent values. -/
private lemma exists_adj_eq_of_not_inj {k m : ℕ}
    (γ : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk m)
    (hγ : ¬ Function.Injective γ.toOrderHom) :
    ∃ r : Fin (k + 1), γ.toOrderHom r.castSucc = γ.toOrderHom r.succ := by
  by_contra hall
  push_neg at hall
  apply hγ
  have hlt : ∀ r : Fin (k + 1), γ.toOrderHom r.castSucc < γ.toOrderHom r.succ := fun r =>
    lt_of_le_of_ne (γ.toOrderHom.monotone (Fin.castSucc_le_succ r)) (hall r)
  have hstrict : StrictMono γ.toOrderHom := by
    intro a b hab
    have hrec : ∀ d : ℕ, ∀ (a b : Fin (k + 2)), b.1 = a.1 + d + 1 →
        γ.toOrderHom a < γ.toOrderHom b := by
      intro d
      induction d with
      | zero =>
        intro a b hba
        let r : Fin (k + 1) := ⟨a.1, by omega⟩
        have ha : a = r.castSucc := Fin.ext rfl
        have hb : b = r.succ := Fin.ext (by simp [r, hba])
        rw [ha, hb]; exact hlt r
      | succ d ih =>
        intro a b hba
        let mid : Fin (k + 2) := ⟨a.1 + d + 1, by omega⟩
        have h1 : γ.toOrderHom a < γ.toOrderHom mid := ih a mid rfl
        let r : Fin (k + 1) := ⟨a.1 + d + 1, by omega⟩
        have hmid : mid = r.castSucc := Fin.ext rfl
        have hb : b = r.succ := Fin.ext (by simp [r]; omega)
        exact lt_trans h1 (by rw [hmid, hb]; exact hlt r)
    exact hrec (b.1 - a.1 - 1) a b (by omega)
  exact hstrict.injective

/-- Coboundary of a normalized `n`-cochain is a normalized `(n+1)`-cocycle. -/
def emCoboundaryMap (n : ℕ) : SimpMap (emCochainSimpSet n) (emSimpSet (n + 1)) where
  toFun m c :=
    ⟨fun γ => ∑ i : Fin (n + 2), c.1 (SimplexCategory.δ i ≫ γ),
     by
       intro γ hγ
       dsimp only
       obtain ⟨r, hr⟩ := exists_adj_eq_of_not_inj γ hγ
       have hpair : SimplexCategory.δ r.castSucc ≫ γ = SimplexCategory.δ r.succ ≫ γ := by
         apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
         change γ.toOrderHom (r.castSucc.succAbove j) = γ.toOrderHom (r.succ.succAbove j)
         by_cases hlt : j.1 < r.1
         · have h1 : r.castSucc.succAbove j = j.castSucc :=
             Fin.succAbove_of_castSucc_lt _ _ (by show j.1 < r.1; exact hlt)
           have h2 : r.succ.succAbove j = j.castSucc :=
             Fin.succAbove_of_castSucc_lt _ _ (by show j.1 < r.1 + 1; omega)
           rw [h1, h2]
         · by_cases heq : j.1 = r.1
           · have h1 : r.castSucc.succAbove j = r.succ := by
               rw [Fin.succAbove_of_le_castSucc _ _ (by show r.1 ≤ j.1; omega)]
               exact Fin.ext (by simp [heq])
             have h2 : r.succ.succAbove j = r.castSucc := by
               rw [Fin.succAbove_of_castSucc_lt _ _ (by show j.1 < r.1 + 1; omega)]
               exact Fin.ext (by simp [heq])
             rw [h1, h2, hr]
           · have h1 : r.castSucc.succAbove j = j.succ :=
               Fin.succAbove_of_le_castSucc _ _ (by show r.1 ≤ j.1; omega)
             have h2 : r.succ.succAbove j = j.succ :=
               Fin.succAbove_of_le_castSucc _ _ (by show r.1 + 1 ≤ j.1; omega)
             rw [h1, h2]
       have hother : ∀ i : Fin (n + 2), i ≠ r.castSucc → i ≠ r.succ →
           c.1 (SimplexCategory.δ i ≫ γ) = 0 := by
         intro i hi1 hi2
         apply c.2
         intro hinj
         have hne1 : r.castSucc ≠ i := hi1.symm
         have hne2 : r.succ ≠ i := hi2.symm
         obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne1
         obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne2
         have hab : a = b := hinj (by
           change γ.toOrderHom (i.succAbove a) = γ.toOrderHom (i.succAbove b)
           rw [ha, hb, hr])
         subst hab
         exact ne_of_lt (Fin.castSucc_lt_succ r) (ha.symm.trans hb)
       have hne : r.castSucc ≠ r.succ := ne_of_lt (Fin.castSucc_lt_succ r)
       rw [← Finset.sum_subset (Finset.subset_univ ({r.castSucc, r.succ} : Finset (Fin (n + 2))))]
       · rw [Finset.sum_pair hne, hpair]
         exact CharTwo.add_self_eq_zero _
       · intro i _ hi
         simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
         exact hother i hi.1 hi.2,
     by
       intro β
       have hsplit :
           (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
             c.1 (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ β)) =
           ∑ p : Fin (n + 3) × Fin (n + 2),
             c.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ β) := by
         rw [Fintype.sum_prod_type]
         refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
         rw [Category.assoc]
       rw [hsplit]
       let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
         Finset.univ.filter (fun p => p.2.1 < p.1.1)
       let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
         Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
       rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
         (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)]
       have heq :
           (∑ p ∈ S₁, c.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ β)) =
           (∑ p ∈ S₂, c.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ β)) := by
         refine Finset.sum_bij
           (fun p hp => (p.2.castSucc, p.1.pred (by
             intro h0; have hlt := (Finset.mem_filter.mp hp).2
             rw [h0] at hlt; simp at hlt)))
           ?_ ?_ ?_ ?_
         · intro p hp
           have hlt := (Finset.mem_filter.mp hp).2
           refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
           simp only [Fin.coe_castSucc, Fin.coe_pred]; omega
         · intro p₁ hp₁ p₂ hp₂ heq_pair
           have h1 := (Finset.mem_filter.mp hp₁).2
           have h2 := (Finset.mem_filter.mp hp₂).2
           rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
           ext
           · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
             omega
           · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
         · intro q hq
           have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
           refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
           · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
             simp only [Fin.val_succ]; omega
           · ext <;> simp
         · intro p hp
           have hlt := (Finset.mem_filter.mp hp).2
           have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
           let j : Fin (n + 2) := p.1.pred hpne
           have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
           have hij : p.2 ≤ j := by show p.2.1 ≤ p.1.1 - 1; omega
           have hδ := SimplexCategory.δ_comp_δ hij
           rw [hj] at hδ; rw [hδ]
       rw [heq]; exact CharTwo.add_self_eq_zero _⟩
  naturality f c := by
    apply Subtype.ext; ext γ
    change ∑ i : Fin (n + 2), c.1 ((SimplexCategory.δ i ≫ γ) ≫ f) =
      ∑ i : Fin (n + 2), c.1 (SimplexCategory.δ i ≫ γ ≫ f)
    simp only [Category.assoc]

lemma emCoboundaryMap_add (n m : ℕ) (a b : EMCochain n m) (γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) :
    ((emCoboundaryMap n).toFun m (a + b)).1 γ =
      ((emCoboundaryMap n).toFun m a).1 γ + ((emCoboundaryMap n).toFun m b).1 γ := by
  change ∑ i : Fin (n + 2), (a.1 _ + b.1 _) = _
  rw [Finset.sum_add_distrib]; rfl

/-- Inclusion of the fiber `emSimpSet n` as the kernel of `emCoboundaryMap n`. -/
def emFiberIncl (n : ℕ) : SimpMap (emSimpSet n) (emCochainSimpSet n) where
  toFun _ c := ⟨c.1, c.2.1⟩
  naturality _ _ := rfl

lemma emCoboundaryMap_fiberIncl (n m : ℕ) (c : EMCocycle n m)
    (γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) :
    ((emCoboundaryMap n).toFun m ((emFiberIncl n).toFun m c)).1 γ = 0 :=
  c.2.2 γ

/-- Prepend vertex `0` to a simplex morphism `α : [k] → [m]`. -/
def coneHom {k m : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk m) :
    SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨Fin.cases (0 : Fin (m + 1)) (fun i => α.toOrderHom i), by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a
      · intro _; exact Fin.zero_le _
      · refine Fin.cases ?_ (fun j => ?_) b
        · intro hab; exfalso; exact not_le_of_gt (Fin.succ_pos i) hab
        · intro hab; exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)⟩

/-- Pointwise cone section `s : B_m → E_m` of `emCoboundaryMap n`. -/
def emConeSection (n m : ℕ) (b : EMCocycle (n + 1) m) : EMCochain n m :=
  ⟨fun α => b.1 (coneHom α), fun α hα => by
    apply b.2.1
    intro hinj
    apply hα
    intro i j hij
    exact Fin.succ_injective _ (hinj (by simpa [coneHom] using hij))⟩

lemma emCoboundaryMap_coneSection (n m : ℕ) (b : EMCocycle (n + 1) m) :
    (emCoboundaryMap n).toFun m (emConeSection n m b) = b := by
  apply Subtype.ext; ext γ
  change ∑ i : Fin (n + 2), b.1 (coneHom (SimplexCategory.δ i ≫ γ)) = b.1 γ
  have hcoc := b.2.2 (coneHom γ)
  rw [Fin.sum_univ_succ] at hcoc
  have h0 : SimplexCategory.δ (0 : Fin (n + 3)) ≫ coneHom γ = γ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
  have hsucc : ∀ i : Fin (n + 2),
      SimplexCategory.δ i.succ ≫ coneHom γ = coneHom (SimplexCategory.δ i ≫ γ) := by
    intro i
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (coneHom γ).toOrderHom (i.succ.succAbove 0) = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)]; rfl
    · change (coneHom γ).toOrderHom (i.succ.succAbove k.succ) =
        γ.toOrderHom (i.succAbove k)
      rw [Fin.succ_succAbove_succ]; rfl
  rw [h0] at hcoc
  simp_rw [hsucc] at hcoc
  have hadd := congrArg (fun z : ZMod 2 => b.1 γ + z) hcoc
  dsimp only at hadd
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at hadd
  exact hadd

/-- Simplicial contraction of `emCochainSimpSet n` to `0`. -/
def emCochainContract (n : ℕ) :
    SimpMap (simpProd (emCochainSimpSet n) stdSimpSet1) (emCochainSimpSet n) where
  toFun m p :=
    ⟨fun α => if ∀ i : Fin (n + 1), p.2.toOrderHom (α.toOrderHom i) = 1 then p.1.1 α else 0,
     fun α hα => by dsimp only; rw [p.1.2 α hα, ite_self]⟩
  naturality f p := by
    apply EMCochain.ext; intro α
    rfl

lemma emCochainContract_zero (n m : ℕ) (c : EMCochain n m) :
    (emCochainContract n).toFun m (c, const0Hom m) = (0 : EMCochain n m) := by
  apply EMCochain.ext; intro α
  have h : ¬ ∀ i : Fin (n + 1), (const0Hom m).toOrderHom (α.toOrderHom i) = 1 := by
    intro hall
    have h0 := hall 0
    simp [const0Hom] at h0
  change (if ∀ i : Fin (n + 1), (const0Hom m).toOrderHom (α.toOrderHom i) = 1 then c.1 α else 0) = 0
  exact if_neg h

lemma emCochainContract_one (n m : ℕ) (c : EMCochain n m) :
    (emCochainContract n).toFun m (c, const1Hom m) = c := by
  apply EMCochain.ext; intro α
  change (if ∀ i : Fin (n + 1), (const1Hom m).toOrderHom (α.toOrderHom i) = 1 then c.1 α else 0) = c.1 α
  exact if_pos fun _ => rfl

/-- The `(p, q)`-bisimplices of Dress's bisimplicial model for `emCoboundaryMap n`. -/
structure DressObj (n p q : ℕ) : Type where
  base : (emSimpSet (n + 1)).obj p
  lift : SimpMap (simpProd (stdSimp p) (stdSimp q)) (emCochainSimpSet n)
  comm : ∀ (m : ℕ) (u : SimplexCategory.mk m ⟶ SimplexCategory.mk p)
    (v : SimplexCategory.mk m ⟶ SimplexCategory.mk q),
    (emCoboundaryMap n).toFun m (lift.toFun m (u, v)) = (emSimpSet (n + 1)).map u base

@[ext]
lemma DressObj.ext {n p q : ℕ} {x y : DressObj n p q}
    (hb : x.base = y.base)
    (hl : ∀ (m : ℕ) (u : SimplexCategory.mk m ⟶ SimplexCategory.mk p)
      (v : SimplexCategory.mk m ⟶ SimplexCategory.mk q),
      x.lift.toFun m (u, v) = y.lift.toFun m (u, v)) : x = y := by
  cases x with | mk xb xl xc =>
  cases y with | mk yb yl yc =>
  cases hb
  have hleq : xl = yl := by
    cases xl; cases yl; congr; funext m uv; exact hl m uv.1 uv.2
  cases hleq; rfl

/-- Horizontal simplicial map on `DressObj n • q`. -/
def dressMapH {n p₁ p₂ q : ℕ} (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (x : DressObj n p₂ q) : DressObj n p₁ q where
  base := (emSimpSet (n + 1)).map f x.base
  lift :=
    { toFun := fun m uv => x.lift.toFun m (uv.1 ≫ f, uv.2)
      naturality := fun α uv => by
        simpa only [Category.assoc] using x.lift.naturality α (uv.1 ≫ f, uv.2) }
  comm m u v := by
    simpa only [(emSimpSet (n + 1)).map_comp] using x.comm m (u ≫ f) v

/-- Vertical simplicial map on `DressObj n p •`. -/
def dressMapV {n p q₁ q₂ : ℕ} (g : SimplexCategory.mk q₁ ⟶ SimplexCategory.mk q₂)
    (x : DressObj n p q₂) : DressObj n p q₁ where
  base := x.base
  lift :=
    { toFun := fun m uv => x.lift.toFun m (uv.1, uv.2 ≫ g)
      naturality := fun α uv => by
        simpa only [Category.assoc] using x.lift.naturality α (uv.1, uv.2 ≫ g) }
  comm m u v := x.comm m u (v ≫ g)

lemma dressMapH_id {n p q : ℕ} (x : DressObj n p q) :
    dressMapH (𝟙 (SimplexCategory.mk p)) x = x :=
  DressObj.ext ((emSimpSet (n + 1)).map_id x.base) (fun _ _ _ => by simp [dressMapH])

lemma dressMapH_comp {n p₁ p₂ p₃ q : ℕ}
    (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (g : SimplexCategory.mk p₂ ⟶ SimplexCategory.mk p₃)
    (x : DressObj n p₃ q) :
    dressMapH (f ≫ g) x = dressMapH f (dressMapH g x) :=
  DressObj.ext ((emSimpSet (n + 1)).map_comp f g x.base)
    (fun _ _ _ => by simp [dressMapH, Category.assoc])

lemma dressMapV_id {n p q : ℕ} (x : DressObj n p q) :
    dressMapV (𝟙 (SimplexCategory.mk q)) x = x :=
  DressObj.ext rfl (fun _ _ _ => by simp [dressMapV])

lemma dressMapV_comp {n p q₁ q₂ q₃ : ℕ}
    (f : SimplexCategory.mk q₁ ⟶ SimplexCategory.mk q₂)
    (g : SimplexCategory.mk q₂ ⟶ SimplexCategory.mk q₃)
    (x : DressObj n p q₃) :
    dressMapV (f ≫ g) x = dressMapV f (dressMapV g x) :=
  DressObj.ext rfl (fun _ _ _ => by simp [dressMapV, Category.assoc])

lemma dressMapH_dressMapV_comm {n p₁ p₂ q₁ q₂ : ℕ}
    (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (g : SimplexCategory.mk q₁ ⟶ SimplexCategory.mk q₂)
    (x : DressObj n p₂ q₂) :
    dressMapH f (dressMapV g x) = dressMapV g (dressMapH f x) := rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

import Mathlib

/-!
# Double Mapping Cylinder and Pushout Equivalence

Provides:
1. Whitehead's product-quotient lemma `continuous_of_id_prod_quot`.
2. `IsHtpyEquiv` (homotopy equivalence predicate on continuous maps) with composition,
   homotopy invariance, and 2-out-of-3 cancellation.
3. `HasHEP` (homotopy extension property) and `PushoutData` (topological pushout interface).
4. `DoubleCyl g i` (double mapping cylinder of `B ←g— C —i→ D`), its symmetry homeomorphism,
   and `DoubleCyl.collapse_isHtpyEquiv`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

/-- Reversal `t ↦ 1 - t` as a continuous map on `unitInterval`. -/
def symmC : C(unitInterval, unitInterval) :=
  ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- Whitehead's lemma: if `f : unitInterval × Quot r → Y` is continuous after precomposing with
`id × Quot.mk r`, then `f` is continuous. -/
lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : K ×ˢ ({e'} : Set E) ⊆
        (fun p : unitInterval × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hK_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hK_V ht) he'')
  refine ⟨interior K ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩; exact hx' t (interior_subset ht)
  · exact ⟨hK_int, fun t ht => hK_sub ht⟩

/-- Helper: transport a `ContinuousMap.Homotopy` along endpoint equalities. -/
def htpyCongr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ g₁ g₂ : C(X, Y)} (h : f₁.Homotopy g₁) (hf : f₁ = f₂) (hg : g₁ = g₂) :
    f₂.Homotopy g₂ := hf ▸ hg ▸ h

/-- Postcompose a homotopy with a continuous map. -/
def htpyCompLeft {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (k : C(Y, Z)) {f g : C(X, Y)} (h : f.Homotopy g) : (k.comp f).Homotopy (k.comp g) where
  toContinuousMap := k.comp h.toContinuousMap
  map_zero_left x := congrArg k (h.map_zero_left x)
  map_one_left x := congrArg k (h.map_one_left x)

/-- Precompose a homotopy with a continuous map. -/
def htpyCompRight {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y, Z)} (h : f.Homotopy g) (k : C(X, Y)) : (f.comp k).Homotopy (g.comp k) where
  toContinuousMap := h.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (k.comp ContinuousMap.snd))
  map_zero_left x := h.map_zero_left (k x)
  map_one_left x := h.map_one_left (k x)

/-- A continuous map `f : C(X, Y)` is a homotopy equivalence. -/
def IsHtpyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X),
    Nonempty ((g.comp f).Homotopy (ContinuousMap.id X)) ∧
    Nonempty ((f.comp g).Homotopy (ContinuousMap.id Y))

lemma isHtpyEquiv_id (X : Type) [TopologicalSpace X] : IsHtpyEquiv (ContinuousMap.id X) :=
  ⟨ContinuousMap.id X, ⟨ContinuousMap.Homotopy.refl _⟩, ⟨ContinuousMap.Homotopy.refl _⟩⟩

lemma isHtpyEquiv_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsHtpyEquiv (e : C(X, Y)) :=
  ⟨(e.symm : C(Y, X)),
    ⟨htpyCongr (ContinuousMap.Homotopy.refl _) (by ext x; exact (e.symm_apply_apply x).symm) rfl⟩,
    ⟨htpyCongr (ContinuousMap.Homotopy.refl _) (by ext y; exact (e.apply_symm_apply y).symm) rfl⟩⟩

lemma isHtpyEquiv_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : IsHtpyEquiv f) (hg : IsHtpyEquiv g) : IsHtpyEquiv (g.comp f) := by
  rcases hf with ⟨f', ⟨hfL⟩, ⟨hfR⟩⟩; rcases hg with ⟨g', ⟨hgL⟩, ⟨hgR⟩⟩
  exact ⟨f'.comp g',
    ⟨(htpyCongr (htpyCompLeft f' (htpyCompRight hgL f)) (by ext x; rfl) (by ext x; rfl)).trans hfL⟩,
    ⟨(htpyCongr (htpyCompLeft g (htpyCompRight hfR g')) (by ext z; rfl) (by ext z; rfl)).trans hgR⟩⟩

lemma isHtpyEquiv_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ : C(X, Y)} (h : f₁.Homotopy f₂) (hf₁ : IsHtpyEquiv f₁) : IsHtpyEquiv f₂ := by
  rcases hf₁ with ⟨g, ⟨hL⟩, ⟨hR⟩⟩
  exact ⟨g, ⟨(htpyCompLeft g h.symm).trans hL⟩, ⟨(htpyCompRight h.symm g).trans hR⟩⟩

lemma isHtpyEquiv_of_left_right_inv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {g k : C(Y, X)}
    (hL : (g.comp f).Homotopy (ContinuousMap.id X)) (hR : (f.comp k).Homotopy (ContinuousMap.id Y)) :
    IsHtpyEquiv f :=
  let hgk : g.Homotopy k :=
    (htpyCongr (htpyCompLeft g hR.symm) (by ext y; rfl) (by ext y; rfl)).trans
      (htpyCongr (htpyCompRight hL k) (by ext y; rfl) (by ext y; rfl))
  ⟨g, ⟨hL⟩, ⟨(htpyCompLeft f hgk).trans hR⟩⟩

lemma isHtpyEquiv_cancel_left {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} (hg : IsHtpyEquiv g)
    (hgf : IsHtpyEquiv (g.comp f)) : IsHtpyEquiv f := by
  rcases hg with ⟨g', ⟨hgL⟩, ⟨hgR⟩⟩
  exact isHtpyEquiv_of_homotopy
    (htpyCongr (htpyCompRight hgL f) (by ext x; rfl) (by ext x; rfl))
    (isHtpyEquiv_comp hgf ⟨g, ⟨hgR⟩, ⟨hgL⟩⟩)

lemma isHtpyEquiv_cancel_right {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} (hf : IsHtpyEquiv f)
    (hgf : IsHtpyEquiv (g.comp f)) : IsHtpyEquiv g := by
  rcases hf with ⟨f', ⟨hfL⟩, ⟨hfR⟩⟩
  exact isHtpyEquiv_of_homotopy
    (htpyCongr (htpyCompLeft g hfR) (by ext y; rfl) (by ext y; rfl))
    (isHtpyEquiv_comp ⟨f, ⟨hfR⟩, ⟨hfL⟩⟩ hgf)

/-- Homotopy extension property (cofibration) for a continuous map `i : C(C, D)`. -/
def HasHEP {C D : Type} [TopologicalSpace C] [TopologicalSpace D] (i : C(C, D)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : C(D, Z)) (H : C(unitInterval × C, Z)),
    (∀ c, H (0, c) = f (i c)) →
    ∃ H' : C(unitInterval × D, Z),
      (∀ d, H' (0, d) = f d) ∧ (∀ r c, H' (r, i c) = H (r, c))

/-- Topological pushout interface for a square `C → B, C → D, B → P, D → P`. -/
structure PushoutData {B C D P : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] [TopologicalSpace P]
    (g : C(C, B)) (i : C(C, D)) (j : C(B, P)) (h : C(D, P)) : Type 1 where
  comm : ∀ c, j (g c) = h (i c)
  desc : ∀ {Z : Type} [TopologicalSpace Z] (fB : C(B, Z)) (fD : C(D, Z)),
    (∀ c, fB (g c) = fD (i c)) →
    { f : C(P, Z) // (∀ b, f (j b) = fB b) ∧ (∀ d, f (h d) = fD d) }
  descProd : ∀ {Z : Type} [TopologicalSpace Z]
    (hB : C(unitInterval × B, Z)) (hD : C(unitInterval × D, Z)),
    (∀ r c, hB (r, g c) = hD (r, i c)) →
    { H : C(unitInterval × P, Z) //
      (∀ r b, H (r, j b) = hB (r, b)) ∧ (∀ r d, H (r, h d) = hD (r, d)) }
  uniq : ∀ {Z : Type} (f₁ f₂ : P → Z),
    (∀ b, f₁ (j b) = f₂ (j b)) → (∀ d, f₁ (h d) = f₂ (h d)) → ∀ p, f₁ p = f₂ p

/-- Raw disjoint union underlying the double mapping cylinder of `B ←g— C —i→ D`. -/
abbrev DoubleCylRaw (B C D : Type) := (B ⊕ (unitInterval × C)) ⊕ D

/-- Gluing relation for the double mapping cylinder `DoubleCyl g i`. -/
inductive DoubleCylRel {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) (i : C(C, D)) :
    DoubleCylRaw B C D → DoubleCylRaw B C D → Prop
  | left (c : C) : DoubleCylRel g i (Sum.inl (Sum.inr (0, c))) (Sum.inl (Sum.inl (g c)))
  | right (c : C) : DoubleCylRel g i (Sum.inl (Sum.inr (1, c))) (Sum.inr (i c))

/-- Double mapping cylinder `B ∪_{C×{0}} (I × C) ∪_{C×{1}} D`. -/
def DoubleCyl {B C D : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (g : C(C, B)) (i : C(C, D)) : Type :=
  Quot (DoubleCylRel g i)

instance instTopologicalSpaceDoubleCyl {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (g : C(C, B)) (i : C(C, D)) : TopologicalSpace (DoubleCyl g i) :=
  inferInstanceAs (TopologicalSpace (Quot (DoubleCylRel g i)))

namespace DoubleCyl

variable {B C D : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

def inB (g : C(C, B)) (i : C(C, D)) : C(B, DoubleCyl g i) :=
  ⟨fun b => Quot.mk _ (Sum.inl (Sum.inl b)),
    continuous_quot_mk.comp (continuous_inl.comp continuous_inl)⟩

def inMid (g : C(C, B)) (i : C(C, D)) : C(unitInterval × C, DoubleCyl g i) :=
  ⟨fun p => Quot.mk _ (Sum.inl (Sum.inr p)),
    continuous_quot_mk.comp (continuous_inl.comp continuous_inr)⟩

def inD (g : C(C, B)) (i : C(C, D)) : C(D, DoubleCyl g i) :=
  ⟨fun d => Quot.mk _ (Sum.inr d), continuous_quot_mk.comp continuous_inr⟩

lemma inMid_zero {g : C(C, B)} {i : C(C, D)} (c : C) : inMid g i (0, c) = inB g i (g c) :=
  Quot.sound (DoubleCylRel.left c)

lemma inMid_one {g : C(C, B)} {i : C(C, D)} (c : C) : inMid g i (1, c) = inD g i (i c) :=
  Quot.sound (DoubleCylRel.right c)

/-- Universal property of `DoubleCyl g i` for continuous maps. -/
def desc {g : C(C, B)} {i : C(C, D)} {Z : Type} [TopologicalSpace Z]
    (fB : C(B, Z)) (fMid : C(unitInterval × C, Z)) (fD : C(D, Z))
    (h0 : ∀ c, fMid (0, c) = fB (g c)) (h1 : ∀ c, fMid (1, c) = fD (i c)) :
    C(DoubleCyl g i, Z) where
  toFun := Quot.lift (Sum.elim (Sum.elim fB fMid) fD)
    (by rintro _ _ (⟨c⟩ | ⟨c⟩); exact h0 c; exact h1 c)
  continuous_toFun :=
    continuous_quot_lift _ ((fB.continuous.sum_elim fMid.continuous).sum_elim fD.continuous)

@[simp] lemma desc_inB {g : C(C, B)} {i : C(C, D)} {Z : Type} [TopologicalSpace Z]
    (fB : C(B, Z)) (fMid : C(unitInterval × C, Z)) (fD : C(D, Z))
    (h0 : ∀ c, fMid (0, c) = fB (g c)) (h1 : ∀ c, fMid (1, c) = fD (i c)) (b : B) :
    desc fB fMid fD h0 h1 (inB g i b) = fB b := rfl

@[simp] lemma desc_inMid {g : C(C, B)} {i : C(C, D)} {Z : Type} [TopologicalSpace Z]
    (fB : C(B, Z)) (fMid : C(unitInterval × C, Z)) (fD : C(D, Z))
    (h0 : ∀ c, fMid (0, c) = fB (g c)) (h1 : ∀ c, fMid (1, c) = fD (i c)) (p : unitInterval × C) :
    desc fB fMid fD h0 h1 (inMid g i p) = fMid p := rfl

@[simp] lemma desc_inD {g : C(C, B)} {i : C(C, D)} {Z : Type} [TopologicalSpace Z]
    (fB : C(B, Z)) (fMid : C(unitInterval × C, Z)) (fD : C(D, Z))
    (h0 : ∀ c, fMid (0, c) = fB (g c)) (h1 : ∀ c, fMid (1, c) = fD (i c)) (d : D) :
    desc fB fMid fD h0 h1 (inD g i d) = fD d := rfl

private lemma continuous_prod_sum {X Y₁ Y₂ Z : Type*} [TopologicalSpace X] [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [TopologicalSpace Z]
    {f₁ : X × Y₁ → Z} {f₂ : X × Y₂ → Z} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun p : X × (Y₁ ⊕ Y₂) => Sum.elim (fun y => f₁ (p.1, y)) (fun y => f₂ (p.1, y)) p.2) := by
  let e : X × (Y₁ ⊕ Y₂) ≃ₜ (X × Y₁) ⊕ (X × Y₂) := Homeomorph.prodSumDistrib
  have heq : (fun p : X × (Y₁ ⊕ Y₂) => Sum.elim (fun y => f₁ (p.1, y)) (fun y => f₂ (p.1, y)) p.2) =
      (Sum.elim f₁ f₂) ∘ e := by
    ext ⟨x, y₁ | y₂⟩ <;> rfl
  rw [heq]
  exact (h₁.sum_elim h₂).comp e.continuous

/-- Universal property of `unitInterval × DoubleCyl g i` for homotopies. -/
def descProd {g : C(C, B)} {i : C(C, D)} {Z : Type} [TopologicalSpace Z]
    (hB : C(unitInterval × B, Z)) (hMid : C(unitInterval × (unitInterval × C), Z))
    (hD : C(unitInterval × D, Z))
    (h0 : ∀ u c, hMid (u, (0, c)) = hB (u, g c))
    (h1 : ∀ u c, hMid (u, (1, c)) = hD (u, i c)) :
    C(unitInterval × DoubleCyl g i, Z) where
  toFun p := Quot.lift
    (Sum.elim (Sum.elim (fun b => hB (p.1, b)) (fun q => hMid (p.1, q))) (fun d => hD (p.1, d)))
    (by rintro _ _ (⟨c⟩ | ⟨c⟩); exact h0 p.1 c; exact h1 p.1 c) p.2
  continuous_toFun := by
    apply continuous_of_id_prod_quot
    exact continuous_prod_sum (continuous_prod_sum hB.continuous hMid.continuous) hD.continuous

/-- Symmetry homeomorphism `DoubleCyl g i ≃ₜ DoubleCyl i g`. -/
def symmHomeo (g : C(C, B)) (i : C(C, D)) : DoubleCyl g i ≃ₜ DoubleCyl i g where
  toFun := desc (g := g) (i := i) (inD i g)
    ((inMid i g).comp (ContinuousMap.prodMk (symmC.comp ContinuousMap.fst) ContinuousMap.snd)) (inB i g)
    (fun c => by change inMid i g (unitInterval.symm 0, c) = inD i g (g c); rw [unitInterval.symm_zero]; exact inMid_one c)
    (fun c => by change inMid i g (unitInterval.symm 1, c) = inB i g (i c); rw [unitInterval.symm_one]; exact inMid_zero c)
  invFun := desc (g := i) (i := g) (inD g i)
    ((inMid g i).comp (ContinuousMap.prodMk (symmC.comp ContinuousMap.fst) ContinuousMap.snd)) (inB g i)
    (fun c => by change inMid g i (unitInterval.symm 0, c) = inD g i (i c); rw [unitInterval.symm_zero]; exact inMid_one c)
    (fun c => by change inMid g i (unitInterval.symm 1, c) = inB g i (g c); rw [unitInterval.symm_one]; exact inMid_zero c)
  left_inv x := by refine Quot.inductionOn x ?_; rintro ((b | ⟨t, c⟩) | d) <;> simp [desc, inB, inD, inMid, symmC]
  right_inv x := by refine Quot.inductionOn x ?_; rintro ((d | ⟨t, c⟩) | b) <;> simp [desc, inB, inD, inMid, symmC]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- Canonical collapse map `DoubleCyl g i → P` into a pushout `P` of `B ←g— C —i→ D`. -/
def collapse {g : C(C, B)} {i : C(C, D)} {P : Type} [TopologicalSpace P] {j : C(B, P)} {h : C(D, P)}
    (po : PushoutData g i j h) : C(DoubleCyl g i, P) :=
  desc j (j.comp (g.comp ContinuousMap.snd)) h (fun _ => rfl) (fun c => po.comm c)

/-- If `i : C → D` has HEP, then the collapse map `DoubleCyl g i → P` is a homotopy equivalence. -/
theorem collapse_isHtpyEquiv {g : C(C, B)} {i : C(C, D)} {P : Type} [TopologicalSpace P]
    {j : C(B, P)} {h : C(D, P)}
    (po : PushoutData g i j h) (hi : HasHEP i) : IsHtpyEquiv (collapse po) := by
  let H_cyl : C(unitInterval × C, DoubleCyl g i) :=
    (inMid g i).comp (ContinuousMap.prodMk (symmC.comp ContinuousMap.fst) ContinuousMap.snd)
  obtain ⟨Φ, hΦ0, hΦi⟩ := hi (DoubleCyl g i) (inD g i) H_cyl (fun c => by
    change inMid g i (unitInterval.symm 0, c) = inD g i (i c)
    rw [unitInterval.symm_zero]; exact inMid_one c)
  let Φ1 : C(D, DoubleCyl g i) :=
    Φ.comp (ContinuousMap.prodMk (ContinuousMap.const D 1) (ContinuousMap.id D))
  let secRes := po.desc (inB g i) Φ1 (fun c => by
    change inB g i (g c) = Φ (1, i c)
    rw [hΦi 1 c]
    change inB g i (g c) = inMid g i (unitInterval.symm 1, c)
    rw [unitInterval.symm_one]; exact (inMid_zero c).symm)
  let sec : C(P, DoubleCyl g i) := secRes.1
  have hsecj : ∀ b, sec (j b) = inB g i b := secRes.2.1
  have hsech : ∀ d, sec (h d) = Φ (1, d) := secRes.2.2
  let H_Rres := po.descProd
    (j.comp ContinuousMap.snd)
    ((collapse po).comp (Φ.comp (ContinuousMap.prodMk
      (symmC.comp ContinuousMap.fst) ContinuousMap.snd)))
    (fun r c => by
      change j (g c) = collapse po (Φ (unitInterval.symm r, i c))
      rw [hΦi (unitInterval.symm r) c]; rfl)
  have hR : ((collapse po).comp sec).Homotopy (ContinuousMap.id P) :=
    { toContinuousMap := H_Rres.1
      map_zero_left := fun p => by
        refine po.uniq (fun x => H_Rres.1 (0, x)) (fun x => collapse po (sec x)) ?_ ?_ p
        · intro b; dsimp only; rw [H_Rres.2.1 0 b, hsecj b]; rfl
        · intro d; dsimp only; rw [H_Rres.2.2 0 d, hsech d]
          change collapse po (Φ (unitInterval.symm 0, d)) = collapse po (Φ (1, d))
          rw [unitInterval.symm_zero]
      map_one_left := fun p => by
        refine po.uniq (fun x => H_Rres.1 (1, x)) id ?_ ?_ p
        · intro b; dsimp only; exact H_Rres.2.1 1 b
        · intro d; dsimp only; rw [H_Rres.2.2 1 d]
          change collapse po (Φ (unitInterval.symm 1, d)) = h d
          rw [unitInterval.symm_one, hΦ0 d]; rfl }
  let prodMul : C(unitInterval × (unitInterval × C), unitInterval) :=
    ⟨fun p => ⟨p.1.1 * p.2.1.1, mul_nonneg p.1.2.1 p.2.1.2.1,
      mul_le_one₀ p.1.2.2 p.2.1.2.1 p.2.1.2.2⟩,
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _⟩
  let H_L : C(unitInterval × DoubleCyl g i, DoubleCyl g i) :=
    descProd ((inB g i).comp ContinuousMap.snd)
      ((inMid g i).comp (ContinuousMap.prodMk prodMul (ContinuousMap.snd.comp ContinuousMap.snd)))
      (Φ.comp (ContinuousMap.prodMk (symmC.comp ContinuousMap.fst) ContinuousMap.snd))
      (fun u c => by
        change inMid g i (prodMul (u, (0, c)), c) = inB g i (g c)
        have hz : prodMul (u, (0, c)) = 0 := Subtype.ext (mul_zero u.1)
        rw [hz]; exact inMid_zero c)
      (fun u c => by
        change inMid g i (prodMul (u, (1, c)), c) = Φ (unitInterval.symm u, i c)
        rw [hΦi (unitInterval.symm u) c]
        have ho : prodMul (u, (1, c)) = u := Subtype.ext (mul_one u.1)
        change inMid g i (prodMul (u, (1, c)), c) = inMid g i (unitInterval.symm (unitInterval.symm u), c)
        rw [ho, unitInterval.symm_symm])
  have hL : (sec.comp (collapse po)).Homotopy (ContinuousMap.id (DoubleCyl g i)) :=
    { toContinuousMap := H_L
      map_zero_left := fun x => by
        refine Quot.inductionOn x ?_
        rintro ((b | ⟨t, c⟩) | d)
        · exact (hsecj b).symm
        · change inMid g i (prodMul (0, (t, c)), c) = sec (j (g c))
          have hz : prodMul (0, (t, c)) = 0 := Subtype.ext (zero_mul t.1)
          rw [hz, hsecj (g c)]; exact inMid_zero c
        · change Φ (unitInterval.symm 0, d) = sec (h d)
          rw [unitInterval.symm_zero, hsech d]
      map_one_left := fun x => by
        refine Quot.inductionOn x ?_
        rintro ((b | ⟨t, c⟩) | d)
        · rfl
        · change inMid g i (prodMul (1, (t, c)), c) = inMid g i (t, c)
          have ho : prodMul (1, (t, c)) = t := Subtype.ext (one_mul t.1)
          rw [ho]
        · change Φ (unitInterval.symm 1, d) = inD g i d
          rw [unitInterval.symm_one, hΦ0 d] }
  exact ⟨sec, ⟨hL⟩, ⟨hR⟩⟩

end DoubleCyl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

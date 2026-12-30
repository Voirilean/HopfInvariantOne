import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.KDeltaCohom
import Mathlib.Data.Finset.Order
import Mathlib.Topology.Compactness.Compact

/-!
# Iterated Faces, Face Embeddings, and Simplex Normal Form for Δ-Sets

Establishes:
1. Iterated face operators `iterFace D α` for order embeddings `α : Fin (d + 1) ↪o Fin (q + 1)`
   satisfying `iterFace D (α.trans (Fin.succAboveOrderEmb i)) σ = iterFace D α (D.face i σ)`.
2. Face embeddings `faceMapEmb α : C(StdSimplex d, StdSimplex q)` compatible with `deltaSetLift`.
3. `IntSimplex d` and `preNormalForm D : DeltaSetPre D → Σ d : ℕ, D.simplex d × IntSimplex d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open CategoryTheory
open scoped Classical

/-! ### Peeling an omitted index from an order embedding -/

lemma emb_le_dim {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) : d ≤ q := by
  have h := Fintype.card_le_of_injective α α.injective
  simp only [Fintype.card_fin] at h
  omega

/-- The set of indices in `Fin (q + 1)` not in the range of `α`. -/
noncomputable def omittedFinset {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) : Finset (Fin (q + 1)) :=
  Finset.univ.filter (fun j => j ∉ Set.range α)

lemma omittedFinset_nonempty {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (h : d < q) :
    (omittedFinset α).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsurj : Function.Surjective α := by
    intro j
    by_contra hj
    have hmem : j ∈ omittedFinset α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at hmem
    exact Finset.not_mem_empty j hmem
  have hle := Fintype.card_le_of_surjective α hsurj
  simp only [Fintype.card_fin] at hle
  omega

/-- The smallest index in `Fin (q + 1)` omitted by `α : Fin (d + 1) ↪o Fin (q + 1)` when `d < q`. -/
noncomputable def minOmitted {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (h : d < q) : Fin (q + 1) :=
  (omittedFinset α).min' (omittedFinset_nonempty α h)

lemma minOmitted_not_mem_range {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (h : d < q) :
    minOmitted α h ∉ Set.range α :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (omittedFinset_nonempty α h))).2

lemma minOmitted_le {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (h : d < q)
    {j : Fin (q + 1)} (hj : j ∉ Set.range α) : minOmitted α h ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Factor `α : Fin (d + 1) ↪o Fin (q + 2)` through `Fin.succAboveOrderEmb i` when `i ∉ range α`. -/
noncomputable def peelEmb {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 2))
    (i : Fin (q + 2)) (hi : i ∉ Set.range α) : Fin (d + 1) ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono
    (fun x => Classical.choose (Fin.exists_succAbove_eq (fun h : α x = i => hi ⟨x, h⟩)))
    (by
      intro x y hxy
      have hx := Classical.choose_spec (Fin.exists_succAbove_eq (fun h : α x = i => hi ⟨x, h⟩))
      have hy := Classical.choose_spec (Fin.exists_succAbove_eq (fun h : α y = i => hi ⟨y, h⟩))
      have hlt : i.succAbove (Classical.choose (Fin.exists_succAbove_eq (fun h : α x = i => hi ⟨x, h⟩))) <
          i.succAbove (Classical.choose (Fin.exists_succAbove_eq (fun h : α y = i => hi ⟨y, h⟩))) := by
        rw [hx, hy]
        exact α.strictMono hxy
      exact (Fin.succAbove_lt_succAbove_iff (p := i)).mp hlt)

lemma peelEmb_trans {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 2))
    (i : Fin (q + 2)) (hi : i ∉ Set.range α) :
    (peelEmb α i hi).trans (Fin.succAboveOrderEmb i) = α := by
  ext x
  exact congrArg Fin.val
    (Classical.choose_spec (Fin.exists_succAbove_eq (fun h : α x = i => hi ⟨x, h⟩)))

/-! ### Iterated face operator `iterFace` -/

/-- Iterated face map `D.simplex q → D.simplex d` along `α : Fin (d + 1) ↪o Fin (q + 1)`. -/
noncomputable def iterFace (D : DeltaSet) :
    ∀ {q d : ℕ}, (Fin (d + 1) ↪o Fin (q + 1)) → D.simplex q → D.simplex d
  | 0, d, α, σ => by
      have hd : d = 0 := Nat.eq_zero_of_le_zero (emb_le_dim α)
      subst hd
      exact σ
  | q + 1, d, α, σ =>
      if h : d < q + 1 then
        let i := minOmitted α h
        iterFace D (peelEmb α i (minOmitted_not_mem_range α h)) (D.face i σ)
      else by
        have hd : d = q + 1 := by have := emb_le_dim α; omega
        subst hd
        exact σ

lemma iterFace_refl (D : DeltaSet) (q : ℕ) (σ : D.simplex q) :
    iterFace D (reflOrderEmb q) σ = σ := by
  cases q with
  | zero => rfl
  | succ q => simp [iterFace]

/-- Simplicial compatibility: `iterFace D (α.trans (succAbove i)) σ = iterFace D α (D.face i σ)`. -/
theorem iterFace_comp_succAbove (D : DeltaSet) :
    ∀ {q d : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (i : Fin (q + 2)) (σ : D.simplex (q + 1)),
      iterFace D (α.trans (Fin.succAboveOrderEmb i)) σ = iterFace D α (D.face i σ)
  | q, d, α, i, σ => by
    have hdq : d ≤ q := emb_le_dim α
    have hlt : d < q + 1 := by omega
    let β := α.trans (Fin.succAboveOrderEmb i)
    have hi_not : i ∉ Set.range β := by
      rintro ⟨x, hx⟩
      exact Fin.succAbove_ne i (α x) hx
    have hmin_le_i : minOmitted β hlt ≤ i := minOmitted_le β hlt hi_not
    by_cases heq : minOmitted β hlt = i
    · simp only [iterFace, hlt, ↓reduceDIte]
      have hpeel : peelEmb β (minOmitted β hlt) (minOmitted_not_mem_range β hlt) = α := by
        ext x
        have h1 := congrArg (fun e : Fin (d + 1) ↪o Fin (q + 2) => e x)
          (peelEmb_trans β (minOmitted β hlt) (minOmitted_not_mem_range β hlt))
        change (minOmitted β hlt).succAbove (peelEmb β (minOmitted β hlt) _ x) =
          i.succAbove (α x) at h1
        have h2 : (minOmitted β hlt).succAbove
            (peelEmb β (minOmitted β hlt) (minOmitted_not_mem_range β hlt) x) =
            (minOmitted β hlt).succAbove (α x) :=
          h1.trans (congrArg (fun p : Fin (q + 2) => p.succAbove (α x)) heq.symm)
        exact congrArg Fin.val (Fin.succAbove_right_injective h2)
      rw [hpeel, heq]
    · have hmin_lt_i : minOmitted β hlt < i := lt_of_le_of_ne hmin_le_i heq
      cases q with
      | zero =>
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdq
        subst hd0
        have hα : α = reflOrderEmb 0 := orderEmb_fin_eq_refl 0 α
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (ne_of_lt hmin_lt_i)
        exact absurd ⟨y, by change i.succAbove (α y) = _; rw [hα]; exact hy⟩
          (minOmitted_not_mem_range β hlt)
      | succ q' =>
        have hdlt : d < q' + 1 := by
          by_contra hge
          have hdeq : d = q' + 1 := by omega
          subst hdeq
          have hα := orderEmb_fin_eq_refl (q' + 1) α
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (ne_of_lt hmin_lt_i)
          exact minOmitted_not_mem_range β hlt
            ⟨y, by change i.succAbove (α y) = _; rw [hα]; exact hy⟩
        let k := minOmitted α hdlt
        have hk_not : k ∉ Set.range α := minOmitted_not_mem_range α hdlt
        let α₁ := peelEmb α k hk_not
        have hα₁ : α₁.trans (Fin.succAboveOrderEmb k) = α := peelEmb_trans α k hk_not
        have hi_ne0 : i ≠ 0 := by
          intro h0; rw [h0] at hmin_lt_i; exact Fin.not_lt_zero _ hmin_lt_i
        let j : Fin (q' + 2) := i.pred hi_ne0
        have hj_succ : j.succ = i := Fin.succ_pred i hi_ne0
        have hmin_eq : minOmitted β hlt = k.castSucc := by
          have hk_cast_not : i.succAbove k ∉ Set.range β := by
            rintro ⟨x, hx⟩
            exact hk_not ⟨x, Fin.succAbove_right_injective hx⟩
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (ne_of_lt hmin_lt_i)
          have hm_not : m ∉ Set.range α := by
            rintro ⟨x, hx⟩
            exact minOmitted_not_mem_range β hlt ⟨x, by change i.succAbove (α x) = _; rw [hx, hm]⟩
          have hkm : k.1 ≤ m.1 := minOmitted_le α hdlt hm_not
          have hm_lt_i : m.castSucc < i := by
            by_contra hge
            have hsucc : i.succAbove m = m.succ := by simp [Fin.succAbove, hge]
            rw [hsucc] at hm
            have him : i.1 ≤ m.1 := by
              have : ¬ (m.1 < i.1) := by simpa [Fin.lt_def, Fin.coe_castSucc] using hge
              omega
            have hlt' : (minOmitted β hlt).1 < i.1 := hmin_lt_i
            rw [← hm] at hlt'
            simp only [Fin.val_succ] at hlt'
            omega
          have hm_eq : minOmitted β hlt = m.castSucc := by
            rw [← hm]; simp [Fin.succAbove, hm_lt_i]
          have hm_val : m.1 < i.1 := hm_lt_i
          have hk_lt_i : k.castSucc < i := show k.1 < i.1 by omega
          have hik : i.succAbove k = k.castSucc := by simp [Fin.succAbove, hk_lt_i]
          have hle1 : minOmitted β hlt ≤ k.castSucc := by
            rw [← hik]; exact minOmitted_le β hlt hk_cast_not
          have hle2 : k.castSucc ≤ minOmitted β hlt := by
            rw [hm_eq]; exact show k.1 ≤ m.1 from hkm
          exact le_antisymm hle1 hle2
        have hkj : k ≤ j := by
          have hk_lt_i : k.castSucc < i := by rw [← hmin_eq]; exact hmin_lt_i
          rw [← hj_succ] at hk_lt_i
          have : k.1 < j.1 + 1 := by simpa [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] using hk_lt_i
          show k.1 ≤ j.1; omega
        have hβ_eq : β = (α₁.trans (Fin.succAboveOrderEmb j)).trans (Fin.succAboveOrderEmb k.castSucc) := by
          change α.trans (Fin.succAboveOrderEmb i) = _
          rw [← hα₁, ← hj_succ]
          ext x
          exact congrArg (fun e : Fin (q' + 1) ↪o Fin (q' + 3) => (e (α₁ x) : ℕ))
            (succAbove_comp_succAbove hkj)
        have hpeel_β : peelEmb β (minOmitted β hlt) (minOmitted_not_mem_range β hlt) =
            α₁.trans (Fin.succAboveOrderEmb j) := by
          ext x
          have h1 := congrArg (fun e : Fin (d + 1) ↪o Fin (q' + 3) => e x)
            ((peelEmb_trans β (minOmitted β hlt) (minOmitted_not_mem_range β hlt)).trans hβ_eq)
          change (minOmitted β hlt).succAbove (peelEmb β (minOmitted β hlt) _ x) =
            k.castSucc.succAbove ((α₁.trans (Fin.succAboveOrderEmb j)) x) at h1
          have h2 : (minOmitted β hlt).succAbove
              (peelEmb β (minOmitted β hlt) (minOmitted_not_mem_range β hlt) x) =
              (minOmitted β hlt).succAbove ((α₁.trans (Fin.succAboveOrderEmb j)) x) :=
            h1.trans (congrArg (fun p : Fin (q' + 3) =>
              p.succAbove ((α₁.trans (Fin.succAboveOrderEmb j)) x)) hmin_eq.symm)
          exact congrArg Fin.val (Fin.succAbove_right_injective h2)
        calc iterFace D β σ
            = iterFace D (peelEmb β (minOmitted β hlt) (minOmitted_not_mem_range β hlt))
                (D.face (minOmitted β hlt) σ) := by simp only [iterFace, hlt, ↓reduceDIte]
          _ = iterFace D (α₁.trans (Fin.succAboveOrderEmb j)) (D.face k.castSucc σ) := by
              rw [hpeel_β, hmin_eq]
          _ = iterFace D α₁ (D.face j (D.face k.castSucc σ)) :=
              iterFace_comp_succAbove D α₁ j (D.face k.castSucc σ)
          _ = iterFace D α₁ (D.face k (D.face j.succ σ)) := by rw [D.face_comp hkj]
          _ = iterFace D α (D.face i σ) := by
              rw [hj_succ]
              simp only [iterFace, hdlt, ↓reduceDIte]
              rfl

/-! ### Face-embedding maps on `StdSimplex` and `preNormalForm` -/

/-- The simplicial morphism `[d] ⟶ [q]` induced by an order embedding `α`. -/
def embToSimplexHom {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) :
    SimplexCategory.mk d ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom α.toOrderHom

/-- The face inclusion `Δ^d → Δ^q` induced by `α : Fin (d + 1) ↪o Fin (q + 1)`. -/
noncomputable def faceMapEmb {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) :
    C(StdSimplex d, StdSimplex q) :=
  SimplexCategory.toTop.map (embToSimplexHom α)

lemma faceMapEmb_apply_mem {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1))
    (t : StdSimplex d) (k : Fin (d + 1)) :
    (faceMapEmb α t).1 (α k) = t.1 k := by
  dsimp [faceMapEmb, embToSimplexHom, SimplexCategory.toTop, SimplexCategory.toTopMap]
  refine Finset.sum_eq_single_of_mem k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩) ?_
  intro b hb hbk
  exact absurd (α.injective (Finset.mem_filter.mp hb).2) hbk

lemma faceMapEmb_apply_not_mem {d q : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1))
    (t : StdSimplex d) {j : Fin (q + 1)} (hj : j ∉ Set.range α) :
    (faceMapEmb α t).1 j = 0 := by
  dsimp [faceMapEmb, embToSimplexHom, SimplexCategory.toTop, SimplexCategory.toTopMap]
  exact Finset.sum_eq_zero (fun x hx => absurd ⟨x, (Finset.mem_filter.mp hx).2⟩ hj)

lemma faceMapEmb_comp {d q r : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1))
    (β : Fin (q + 1) ↪o Fin (r + 1)) :
    faceMapEmb (α.trans β) = (faceMapEmb β).comp (faceMapEmb α) := by
  have hhom : embToSimplexHom (α.trans β) = embToSimplexHom α ≫ embToSimplexHom β := rfl
  simp only [faceMapEmb, hhom, Functor.map_comp]
  rfl

lemma deltaSetLift_faceMapEmb (D : DeltaSet) :
    ∀ {q d : ℕ} (α : Fin (d + 1) ↪o Fin (q + 1)) (σ : D.simplex q) (t : StdSimplex d),
      deltaSetLift D q σ (faceMapEmb α t) = deltaSetLift D d (iterFace D α σ) t
  | 0, d, α, σ, t => by
      have hd : d = 0 := Nat.eq_zero_of_le_zero (emb_le_dim α)
      subst hd
      have hα := orderEmb_fin_eq_refl 0 α
      subst hα
      have hmap : faceMapEmb (reflOrderEmb 0) t = t :=
        Subtype.ext (funext fun j => faceMapEmb_apply_mem (reflOrderEmb 0) t j)
      rw [hmap, iterFace_refl]
  | q + 1, d, α, σ, t => by
      by_cases h : d < q + 1
      · let i := minOmitted α h
        let α' := peelEmb α i (minOmitted_not_mem_range α h)
        have hα' : α'.trans (Fin.succAboveOrderEmb i) = α :=
          peelEmb_trans α i (minOmitted_not_mem_range α h)
        rw [← hα', faceMapEmb_comp]
        have hface : deltaSetLift D (q + 1) σ (faceMap i (faceMapEmb α' t)) =
            deltaSetLift D q (D.face i σ) (faceMapEmb α' t) :=
          (Quot.sound (DeltaSetRel.face q σ i (faceMapEmb α' t))).symm
        change deltaSetLift D (q + 1) σ (faceMap i (faceMapEmb α' t)) = _
        rw [hface, deltaSetLift_faceMapEmb D α' (D.face i σ) t, iterFace_comp_succAbove]
      · have hd : d = q + 1 := by have := emb_le_dim α; omega
        subst hd
        have hα := orderEmb_fin_eq_refl (q + 1) α
        subst hα
        have hmap : faceMapEmb (reflOrderEmb (q + 1)) t = t :=
          Subtype.ext (funext fun j => faceMapEmb_apply_mem (reflOrderEmb (q + 1)) t j)
        rw [hmap, iterFace_refl]

/-! ### Open interior of `StdSimplex d` and `preNormalForm` -/

/-- The open interior of `StdSimplex d`: points with all barycentric coordinates strictly positive. -/
abbrev IntSimplex (d : ℕ) : Type := {t : StdSimplex d // ∀ i : Fin (d + 1), 0 < t.1 i}

/-- The support of `t : StdSimplex q`, i.e. the finset of coordinates with `t.1 i ≠ 0`. -/
noncomputable def simplexSupport {q : ℕ} (t : StdSimplex q) : Finset (Fin (q + 1)) :=
  Finset.univ.filter (fun i => t.1 i ≠ 0)

lemma simplexSupport_pos {q : ℕ} (t : StdSimplex q) : 1 ≤ (simplexSupport t).card := by
  by_contra h
  have h0 : (simplexSupport t).card = 0 := by omega
  have hemp : simplexSupport t = ∅ := Finset.card_eq_zero.mp h0
  have hsum : ∑ i : Fin (q + 1), t.1 i = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_contra hne
    have hmem : i ∈ simplexSupport t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at hmem
    exact Finset.not_mem_empty i hmem
  have h1 : (∑ i : Fin (q + 1), t.1 i) = 1 := t.2
  rw [hsum] at h1
  exact zero_ne_one h1

/-- Normal form of a pre-point `(q, σ, t) : DeltaSetPre D` as `(d, τ, u)` with `u ∈ IntSimplex d`. -/
noncomputable def preNormalForm (D : DeltaSet) (p : DeltaSetPre D) :
    Σ d : ℕ, D.simplex d × IntSimplex d :=
  let S := simplexSupport p.2.2
  let d := S.card - 1
  have hd : S.card = d + 1 := (Nat.sub_add_cancel (simplexSupport_pos p.2.2)).symm
  let α : Fin (d + 1) ↪o Fin (p.1 + 1) := S.orderEmbOfFin hd
  let u : IntSimplex d :=
    ⟨⟨fun k => p.2.2.1 (α k), by
      change ∑ k : Fin (d + 1), p.2.2.1 (α k) = 1
      rw [← Finset.sum_image (f := fun j : Fin (p.1 + 1) => p.2.2.1 j)
        (fun _ _ _ _ h => α.injective h)]
      have himg : Finset.univ.image α = S := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ Finset.orderEmbOfFin_mem S hd k,
          fun hj => Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin S hd]; exact hj)⟩
      rw [himg]
      have htot : ∑ i : Fin (p.1 + 1), p.2.2.1 i = 1 := p.2.2.2
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)⟩,
      fun k => pos_iff_ne_zero.mpr
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hd k)).2⟩
  ⟨d, iterFace D α p.2.1.val, u⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.RadialExt
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.EilenbergZilber

/-!
# Boundary Map Assembly on `SimplexBdry (m + 1)` from a Compatible `m`-Skeleton Family

Given a compatible family `SkelFamily T Y m` of continuous maps on all simplices of `T` of
dimension `≤ m`, and any `(m + 1)`-simplex `z : T.obj (m + 1)`, assembles the induced continuous
map `bdryMap F z : C(SimplexBdry (m + 1), Y)` agreeing with `F` on every codimension-1 face.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.BdryMap

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

/-- A compatible family of continuous maps on all simplices of `T` of dimension `≤ m`. -/
structure SkelFamily (T : SimpSet) (Y : Type) [TopologicalSpace Y] (m : ℕ) where
  map : ∀ (d : ℕ), d ≤ m → T.obj d → C(StdSimplex d, Y)
  compat : ∀ {r d : ℕ} (hr : r ≤ m) (hd : d ≤ m)
    (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (z : T.obj d) (t : StdSimplex r),
    map r hr (T.map α z) t = map d hd z (SimplexCategory.toTop.map α t)

/-- Coordinate formula for `SimplexCategory.toTop.map (δ i) u` at `i`: it equals `0`. -/
lemma toTopMap_delta_self {m : ℕ} (i : Fin (m + 2)) (u : StdSimplex m) :
    (SimplexCategory.toTop.map (SimplexCategory.δ i) u).1 i = 0 := by
  rw [toTopMap_apply]
  have hfilt : Finset.univ.filter (fun j : Fin (m + 1) =>
      (SimplexCategory.δ i).toOrderHom j = i) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
    exact Fin.succAbove_ne i j
  rw [hfilt, Finset.sum_empty]

/-- Coordinate formula for `SimplexCategory.toTop.map (δ i) u` at `i.succAbove k`: it equals `u.1 k`. -/
lemma toTopMap_delta_succAbove {m : ℕ} (i : Fin (m + 2)) (u : StdSimplex m) (k : Fin (m + 1)) :
    (SimplexCategory.toTop.map (SimplexCategory.δ i) u).1 (i.succAbove k) = u.1 k := by
  rw [toTopMap_apply]
  have hfilt : Finset.univ.filter (fun j : Fin (m + 1) =>
      (SimplexCategory.δ i).toOrderHom j = i.succAbove k) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.succAbove_right_injective h, fun h => h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- `SimplexCategory.toTop.map (δ i)` is injective. -/
lemma toTopMap_delta_injective {m : ℕ} (i : Fin (m + 2)) :
    Function.Injective (SimplexCategory.toTop.map (SimplexCategory.δ i)) := by
  intro u v huv
  apply Subtype.ext; funext k
  have h := congrArg (fun t : StdSimplex (m + 1) => t.1 (i.succAbove k)) huv
  simpa only [toTopMap_delta_succAbove] using h

/-- Given `t : StdSimplex (m + 1)` with `t.1 i = 0`, extract `u : StdSimplex m` with
`SimplexCategory.toTop.map (δ i) u = t`. -/
def faceUnembed {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex (m + 1)) (hi : t.1 i = 0) :
    StdSimplex m :=
  ⟨fun k => t.1 (i.succAbove k), by
    change ∑ k : Fin (m + 1), t.1 (i.succAbove k) = 1
    have hsum : ∑ j : Fin (m + 2), t.1 j = 1 := t.2
    have hsplit : ∑ j : Fin (m + 2), t.1 j =
        t.1 i + ∑ k : Fin (m + 1), t.1 (i.succAbove k) :=
      Fin.sum_univ_succAbove (fun j => t.1 j) i
    rw [hsplit, hi, zero_add] at hsum
    exact hsum⟩

lemma toTopMap_delta_faceUnembed {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex (m + 1))
    (hi : t.1 i = 0) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) (faceUnembed i t hi) = t := by
  apply Subtype.ext; funext j
  by_cases hji : j = i
  · subst hji; rw [toTopMap_delta_self, hi]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [toTopMap_delta_succAbove]; rfl

lemma continuous_faceUnembed {m : ℕ} (i : Fin (m + 2)) :
    Continuous (fun p : { t : StdSimplex (m + 1) // t.1 i = 0 } => faceUnembed i p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact (continuous_apply (i.succAbove k)).comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Factor any morphism `α : [r] ⟶ [m + 1]` missing vertex `i : Fin (m + 2)` through `δ i`. -/
lemma factor_through_delta_of_miss {r m : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk (m + 1))
    (i : Fin (m + 2)) (hmiss : ∀ k : Fin (r + 1), α.toOrderHom k ≠ i) :
    ∃ α' : SimplexCategory.mk r ⟶ SimplexCategory.mk m,
      α' ≫ SimplexCategory.δ i = α := by
  classical
  let f : Fin (r + 1) → Fin (m + 1) := fun k =>
    Classical.choose (Fin.exists_succAbove_eq (hmiss k))
  have hf : ∀ k : Fin (r + 1), i.succAbove (f k) = α.toOrderHom k := fun k =>
    Classical.choose_spec (Fin.exists_succAbove_eq (hmiss k))
  have hf_mono : Monotone f := by
    intro a b hab
    have hle : i.succAbove (f a) ≤ i.succAbove (f b) := by
      rw [hf a, hf b]; exact α.toOrderHom.monotone hab
    exact (Fin.succAbove_le_succAbove_iff (p := i)).mp hle
  refine ⟨SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext; ext k
  exact congrArg Fin.val (hf k)

/-- Any morphism `α : [r] ⟶ [m + 1]` with `r ≤ m` factors through some codimension-1 face `δ i`. -/
lemma factor_through_some_delta {r m : ℕ} (hr : r ≤ m)
    (α : SimplexCategory.mk r ⟶ SimplexCategory.mk (m + 1)) :
    ∃ (i : Fin (m + 2)) (α' : SimplexCategory.mk r ⟶ SimplexCategory.mk m),
      α' ≫ SimplexCategory.δ i = α := by
  have hcard : (Finset.univ.image α.toOrderHom).card < (Finset.univ : Finset (Fin (m + 2))).card := by
    calc (Finset.univ.image α.toOrderHom).card ≤ (Finset.univ : Finset (Fin (r + 1))).card :=
          Finset.card_image_le
      _ = r + 1 := by simp
      _ < m + 2 := by omega
      _ = (Finset.univ : Finset (Fin (m + 2))).card := by simp
  have hdiff_ne : (Finset.univ \ Finset.univ.image α.toOrderHom).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff (Finset.subset_univ _)]
    omega
  obtain ⟨i, hi⟩ := hdiff_ne
  have hi_not : i ∉ Finset.univ.image α.toOrderHom := (Finset.mem_sdiff.mp hi).2
  have hmiss : ∀ k : Fin (r + 1), α.toOrderHom k ≠ i := fun k hk =>
    hi_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  obtain ⟨α', hα'⟩ := factor_through_delta_of_miss α i hmiss
  exact ⟨i, α', hα'⟩

/-- Independence of face choice on `SimplexBdry (m + 1)` for a compatible `SkelFamily`. -/
lemma bdry_face_eq {T : SimpSet} {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (F : SkelFamily T Y m) (z : T.obj (m + 1)) (t : StdSimplex (m + 1))
    (i j : Fin (m + 2)) (hi : t.1 i = 0) (hj : t.1 j = 0) :
    F.map m le_rfl (T.map (SimplexCategory.δ i) z) (faceUnembed i t hi) =
      F.map m le_rfl (T.map (SimplexCategory.δ j) z) (faceUnembed j t hj) := by
  obtain ⟨r, ι, t₀, hι_inj, ht⟩ := support_decomp t
  have hmiss : ∀ l : Fin (m + 2), t.1 l = 0 → ∀ k : Fin (r + 1), ι.toOrderHom k ≠ l := by
    intro l hl k hkl
    have hval := congrArg (fun v : StdSimplex (m + 1) => v.1 l) ht
    dsimp only at hval
    rw [toTopMap_apply] at hval
    have hpos : 0 < t.1 l := by
      rw [← hval]
      exact lt_of_lt_of_le (t₀.2 k) (Finset.single_le_sum (fun _ _ => zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkl⟩))
    rw [hl] at hpos
    exact lt_irrefl _ hpos
  have hr_le : r ≤ m := by
    have hsub : Finset.univ.image ι.toOrderHom ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => by
        have hmem : i ∈ Finset.univ.image ι.toOrderHom := heq ▸ Finset.mem_univ i
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        exact hmiss i hi k hk
    have hc := Finset.card_lt_card hsub
    rw [Finset.card_image_of_injective _ hι_inj] at hc
    simp only [Finset.card_univ, Fintype.card_fin, SimplexCategory.len_mk] at hc
    omega
  have hface_eq : ∀ (l : Fin (m + 2)) (hl : t.1 l = 0),
      F.map m le_rfl (T.map (SimplexCategory.δ l) z) (faceUnembed l t hl) =
        F.map r hr_le (T.map ι z) t₀.1 := by
    intro l hl
    obtain ⟨ι', hι'⟩ := factor_through_delta_of_miss ι l (hmiss l hl)
    have hu : faceUnembed l t hl = SimplexCategory.toTop.map ι' t₀.1 := by
      apply toTopMap_delta_injective l
      rw [toTopMap_delta_faceUnembed]
      change t = SimplexCategory.toTop.map (SimplexCategory.δ l) (SimplexCategory.toTop.map ι' t₀.1)
      have hcomp : SimplexCategory.toTop.map (ι' ≫ SimplexCategory.δ l) t₀.1 =
          SimplexCategory.toTop.map (SimplexCategory.δ l) (SimplexCategory.toTop.map ι' t₀.1) := by
        rw [SimplexCategory.toTop.map_comp]; rfl
      rw [← hcomp, hι', ht]
    rw [hu, ← F.compat hr_le le_rfl ι' (T.map (SimplexCategory.δ l) z) t₀.1, ← T.map_comp, hι']
  rw [hface_eq i hi, hface_eq j hj]

/-- Assemble the continuous boundary map `SimplexBdry (m + 1) → Y` for `z : T.obj (m + 1)`. -/
noncomputable def bdryMap {T : SimpSet} {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (F : SkelFamily T Y m) (z : T.obj (m + 1)) : C(SimplexBdry (m + 1), Y) := by
  classical
  let gfun : SimplexBdry (m + 1) → Y := fun p =>
    let i := Classical.choose p.2
    let hi := Classical.choose_spec p.2
    F.map m le_rfl (T.map (SimplexCategory.δ i) z) (faceUnembed i p.1 hi)
  have hg_at : ∀ (p : SimplexBdry (m + 1)) (i : Fin (m + 2)) (hi : p.1.1 i = 0),
      gfun p = F.map m le_rfl (T.map (SimplexCategory.δ i) z) (faceUnembed i p.1 hi) := by
    intro p i hi
    exact bdry_face_eq F z p.1 (Classical.choose p.2) i (Classical.choose_spec p.2) hi
  have hg_cont : Continuous gfun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let faceSet : Fin (m + 2) → Set (SimplexBdry (m + 1)) := fun i => { p | p.1.1 i = 0 }
    have hcover : gfun ⁻¹' C = ⋃ i : Fin (m + 2), (faceSet i ∩ gfun ⁻¹' C) := by
      ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, faceSet,
        Set.mem_setOf_eq]
      constructor
      · intro hp; obtain ⟨i, hi⟩ := p.2; exact ⟨i, hi, hp⟩
      · rintro ⟨_, _, hp⟩; exact hp
    rw [hcover]
    refine isClosed_iUnion_of_finite fun i => ?_
    have hface_closed : IsClosed (faceSet i) := by
      have hcoord : Continuous (fun p : SimplexBdry (m + 1) => p.1.1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_subtype_val (p := fun x : StdSimplex (m + 1) => ∃ j : Fin (m + 2), x.1 j = 0)))
      exact isClosed_eq hcoord continuous_const
    let emb : { p : SimplexBdry (m + 1) // p ∈ faceSet i } → { t : StdSimplex (m + 1) // t.1 i = 0 } :=
      fun q => ⟨q.1.1, q.2⟩
    have hemb_cont : Continuous emb :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hgi_cont : Continuous (fun q : { p : SimplexBdry (m + 1) // p ∈ faceSet i } => gfun q.1) := by
      have heq : (fun q : { p : SimplexBdry (m + 1) // p ∈ faceSet i } => gfun q.1) =
          fun q => F.map m le_rfl (T.map (SimplexCategory.δ i) z) (faceUnembed i (emb q).1 (emb q).2) := by
        ext q; exact hg_at q.1 i q.2
      rw [heq]
      exact (F.map m le_rfl (T.map (SimplexCategory.δ i) z)).continuous.comp
        ((continuous_faceUnembed i).comp hemb_cont)
    have hsub_closed : IsClosed ((fun q : { p : SimplexBdry (m + 1) // p ∈ faceSet i } => gfun q.1) ⁻¹' C) :=
      hC.preimage hgi_cont
    have hval_closed : IsClosed ((Subtype.val : { p : SimplexBdry (m + 1) // p ∈ faceSet i } → _) ''
        ((fun q : { p : SimplexBdry (m + 1) // p ∈ faceSet i } => gfun q.1) ⁻¹' C)) :=
      hface_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed
    convert hval_closed using 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨hp, hgp⟩; exact ⟨p, hp, hgp, rfl⟩
    · rintro ⟨p', hp', hgp', rfl⟩; exact ⟨hp', hgp'⟩
  exact ⟨gfun, hg_cont⟩

lemma bdryMap_delta {T : SimpSet} {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (F : SkelFamily T Y m) (z : T.obj (m + 1)) (i : Fin (m + 2)) (u : StdSimplex m) :
    bdryMap F z ⟨SimplexCategory.toTop.map (SimplexCategory.δ i) u, ⟨i, toTopMap_delta_self i u⟩⟩ =
      F.map m le_rfl (T.map (SimplexCategory.δ i) z) u := by
  classical
  let p : SimplexBdry (m + 1) :=
    ⟨SimplexCategory.toTop.map (SimplexCategory.δ i) u, ⟨i, toTopMap_delta_self i u⟩⟩
  change F.map m le_rfl (T.map (SimplexCategory.δ (Classical.choose p.2)) z)
      (faceUnembed (Classical.choose p.2) p.1 (Classical.choose_spec p.2)) = _
  rw [bdry_face_eq F z p.1 (Classical.choose p.2) i (Classical.choose_spec p.2) (toTopMap_delta_self i u)]
  congr 1
  apply toTopMap_delta_injective i
  exact toTopMap_delta_faceUnembed i p.1 (toTopMap_delta_self i u)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.BdryMap

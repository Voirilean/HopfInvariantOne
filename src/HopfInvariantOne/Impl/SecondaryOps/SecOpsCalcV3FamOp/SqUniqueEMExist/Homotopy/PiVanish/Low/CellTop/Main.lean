import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.RadialRetract

/-!
# Open-Cell Topology and Puncture Deformation Retraction for `GeomReal S`

Assembles `geomRealCellTop` matching `verify_m10m_sqfam_em_hom_vanish_low_celltop`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

/-- Punctured `k`-skeleton `sk S k \ {charMap S x p}`. -/
abbrev PunctSk (S : SimpSet) {k : ℕ} (x : S.obj k) (p : StdSimplexInt k) : Type :=
  { y : GeomReal S //
    (∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
      Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = y) ∧
    y ≠ Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, p.1⟩ }

/-- Underlying function of the puncture deformation retraction `I × (sk S k \ {φ p}) → |S|`. -/
noncomputable def retractFun (S : SimpSet) {k : ℕ} {x : S.obj k} (_hx : NonDeg S k x)
    (p : StdSimplexInt k) (sy : unitInterval × PunctSk S x p) : GeomReal S :=
  open Classical in
  if h : sy.2.1 ∈ Set.range (charMap S x) then
    have hup : h.choose.1 ≠ p.1 := fun heq =>
      sy.2.2.2 (by rw [← h.choose_spec]; exact congrArg (charMap S x) (Subtype.ext heq))
    Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, radMap p (sy.1, ⟨h.choose.1, hup⟩)⟩
  else
    sy.2.1

lemma retractFun_zero (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) (y : PunctSk S x p) :
    retractFun S hx p (0, y) = y.1 := by
  classical
  unfold retractFun
  split_ifs with h
  · dsimp only
    rw [radMap_zero]
    exact h.choose_spec
  · rfl

lemma retractFun_not_mem (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) (s : unitInterval) (y : PunctSk S x p)
    (hy : y.1 ∉ Set.range (charMap S x)) :
    retractFun S hx p (s, y) = y.1 := by
  classical
  unfold retractFun
  exact dif_neg hy

lemma retractFun_one_mem (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) (y : PunctSk S x p) (hy : y.1 ∈ Set.range (charMap S x)) :
    ∃ (d : ℕ) (_ : d ≤ k - 1) (w : S.obj d) (t : StdSimplex d),
      Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = retractFun S hx p (1, y) := by
  classical
  have hup : hy.choose.1 ≠ p.1 := fun heq =>
    y.2.2 (by rw [← hy.choose_spec]; exact congrArg (charMap S x) (Subtype.ext heq))
  have hval : retractFun S hx p (1, y) =
      Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, radMap p (1, ⟨hy.choose.1, hup⟩)⟩ := by
    unfold retractFun; exact dif_pos hy
  rw [hval]
  obtain ⟨i₀, hi₀⟩ := radMap_one_exists_zero p ⟨hy.choose.1, hup⟩
  have hlt := geomRealNF_dim_lt_of_zero_coord S x _ i₀ hi₀
  have hmem : Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, radMap p (1, ⟨hy.choose.1, hup⟩)⟩ ∈ sk S (k - 1) := by
    rw [mem_sk_iff]; omega
  exact hmem

lemma retractFun_on_simplex_x (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) (s : unitInterval) (u : StdSimplex k)
    (hy : Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, u⟩ ∈ sk S k ∧
      Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, u⟩ ≠ charMap S x p) :
    retractFun S hx p (s, ⟨Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, u⟩, hy⟩) =
      Quot.mk (GeomRealRel S)
        ⟨⟨k, x⟩, radMap p (s, ⟨u, fun h => hy.2 (by rw [h]; rfl)⟩)⟩ := by
  classical
  by_cases hint : ∀ i : Fin (k + 1), 0 < u.1 i
  · have hmem : Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, u⟩ ∈ Set.range (charMap S x) :=
      ⟨⟨u, hint⟩, rfl⟩
    unfold retractFun
    rw [dif_pos hmem]
    dsimp only
    have hch : hmem.choose = ⟨u, hint⟩ := charMap_injective S hx hmem.choose_spec
    have hval : hmem.choose.1 = u := congrArg Subtype.val hch
    have hup : hmem.choose.1 ≠ p.1 := fun h => hy.2 (by rw [← hval, h]; rfl)
    have hsub : (⟨hmem.choose.1, hup⟩ : { v : StdSimplex k // v ≠ p.1 }) =
        ⟨u, fun h => hy.2 (by rw [h]; rfl)⟩ := Subtype.ext hval
    exact congrArg (fun v => Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, radMap p (s, v)⟩) hsub
  · push_neg at hint
    obtain ⟨i₀, hi₀⟩ := hint
    have hi₀0 : u.1 i₀ = 0 := le_antisymm hi₀ (zero_le _)
    have hnot : Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, u⟩ ∉ Set.range (charMap S x) := by
      rintro ⟨v, hv⟩
      have hlt := geomRealNF_dim_lt_of_zero_coord S x u i₀ hi₀0
      rw [← hv] at hlt
      dsimp only [charMap] at hlt
      rw [geomRealNF_nonDeg S x hx v] at hlt
      dsimp only at hlt
      omega
    rw [retractFun_not_mem S hx p s _ hnot, radMap_of_zero_coord p s _ i₀ hi₀0]

/-- Finite closed pasting: if a finite family of closed sets covers `α` and `f` is continuous
on each closed piece, then `f` is continuous on `α`. -/
lemma continuous_of_finite_closed_cover {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Finite ι] (C : ι → Set α) (hC : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ)
    {f : α → β} (hf : ∀ i, Continuous (fun x : C i => f x.1)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  have heq : f ⁻¹' F = ⋃ i, Subtype.val '' ((fun x : C i => f x.1) ⁻¹' F) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
    constructor
    · intro ha
      have : a ∈ ⋃ i, C i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
      exact ⟨i, a, hi, ha, rfl⟩
    · rintro ⟨_, _, _, ha, rfl⟩; exact ha
  rw [heq]
  exact isClosed_iUnion_of_finite fun i =>
    (hC i).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage (hf i))

/-- The quotient map `q_Y : E_Y → PunctSk S x p` is a quotient map. -/
lemma isQuotientMap_punctSk (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) :
    Topology.IsQuotientMap (fun a : { a : (Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) //
        Quot.mk (GeomRealRel S) a ∈ sk S k ∧ Quot.mk (GeomRealRel S) a ≠ charMap S x p } =>
      (⟨Quot.mk (GeomRealRel S) a.1, a.2⟩ : PunctSk S x p)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨fun ⟨z, hsk, hne⟩ => ?_, fun U => ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep z
    exact ⟨⟨a, hsk, hne⟩, rfl⟩
  · constructor
    · intro hU
      exact hU.preimage ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)
    · intro hpre
      rw [isOpen_induced_iff] at hpre
      obtain ⟨O, hO_open, hO_eq⟩ := hpre
      have hsk_cl : IsClosed (sk S k) := isClosed_sk S k
      have hpt_cl : IsClosed ({charMap S x p} : Set (GeomReal S)) := by
        have := isClosed_image_compact S hx {p} isCompact_singleton
        rwa [Set.image_singleton] at this
      have hF_cl : IsClosed (sk S k \ Subtype.val '' U) := by
        rw [isClosed_coinduced]
        have heq : Quot.mk (GeomRealRel S) ⁻¹' (sk S k \ Subtype.val '' U) =
            (Quot.mk (GeomRealRel S) ⁻¹' sk S k \ O) ∪
              Quot.mk (GeomRealRel S) ⁻¹' ({charMap S x p} : Set (GeomReal S)) := by
          ext a
          simp only [Set.mem_preimage, Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
          by_cases hsk : Quot.mk (GeomRealRel S) a ∈ sk S k
          · by_cases hpt : Quot.mk (GeomRealRel S) a = charMap S x p
            · simp only [hpt, or_true, iff_true]
              refine ⟨hpt ▸ hsk, ?_⟩
              rintro ⟨y, _, hy⟩; exact y.2.2 hy
            · simp only [hsk, hpt, true_and, or_false]
              have hmem : (⟨a, hsk, hpt⟩ : { a // Quot.mk (GeomRealRel S) a ∈ sk S k ∧
                  Quot.mk (GeomRealRel S) a ≠ charMap S x p }) ∈ Subtype.val ⁻¹' O ↔
                  (⟨Quot.mk (GeomRealRel S) a, hsk, hpt⟩ : PunctSk S x p) ∈ U := by
                rw [hO_eq]; rfl
              simp only [Set.mem_preimage] at hmem
              constructor
              · intro hnot haO
                exact hnot ⟨⟨Quot.mk (GeomRealRel S) a, hsk, hpt⟩, hmem.mp haO, rfl⟩
              · intro hnotO
                rintro ⟨y, hyU, hy⟩
                have hy_eq : y = ⟨Quot.mk (GeomRealRel S) a, hsk, hpt⟩ := Subtype.ext hy
                exact hnotO (hmem.mpr (hy_eq ▸ hyU))
          · simp only [hsk, false_and, false_or, false_iff]
            intro hpt
            exact hsk (hpt ▸ ⟨k, le_rfl, x, p.1, rfl⟩)
        rw [heq]
        exact ((hsk_cl.preimage continuous_quot_mk).sdiff hO_open).union
          (hpt_cl.preimage continuous_quot_mk)
      rw [isOpen_induced_iff]
      refine ⟨(sk S k \ Subtype.val '' U)ᶜ, hF_cl.isOpen_compl, ?_⟩
      ext ⟨z, hsk, hne⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_diff, Set.mem_image]
      constructor
      · intro h
        by_contra hnot
        exact h ⟨hsk, fun ⟨y, hyU, hyz⟩ => hnot (by
          have : y = ⟨z, hsk, hne⟩ := Subtype.ext hyz
          exact this ▸ hyU)⟩
      · intro hu ⟨_, hnot⟩
        exact hnot ⟨⟨z, hsk, hne⟩, hu, rfl⟩

/-- Continuity of `retractFun` on each simplex slice `(m, y)`. -/
lemma continuous_retractFun_slice (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) (m : ℕ) (y : S.obj m) :
    Continuous (fun st : unitInterval × { t : StdSimplex m //
        Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ sk S k ∧
        Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ≠ charMap S x p } =>
      retractFun S hx p (st.1, ⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.2.1⟩, st.2.2⟩)) := by
  let E := { t : StdSimplex m //
    Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ sk S k ∧
    Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ≠ charMap S x p }
  let Ix := Σ (r : Fin (m + 1)), { ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m //
    Function.Injective ι.toOrderHom }
  let Piece :=
    (Σ (a : Ix) (d : Fin k), { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk d.1 //
        ∃ w : S.obj d.1, S.map σ w = S.map a.2.1 y }) ⊕
    (Σ (a : Ix), { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk k //
        ∃ w : S.obj k, NonDeg S k w ∧ w ≠ x ∧ S.map σ w = S.map a.2.1 y }) ⊕
    (Σ (a : Ix), { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk k //
        S.map σ x = S.map a.2.1 y })
  haveI : Finite Ix := Finite.instSigma
  haveI : Finite Piece := by
    haveI : ∀ a : Ix, Finite { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk k //
        ∃ w : S.obj k, NonDeg S k w ∧ w ≠ x ∧ S.map σ w = S.map a.2.1 y } := fun _ => Subtype.finite
    haveI : ∀ a : Ix, Finite { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk k //
        S.map σ x = S.map a.2.1 y } := fun _ => Subtype.finite
    haveI : ∀ (a : Ix) (d : Fin k), Finite { σ : SimplexCategory.mk a.1.1 ⟶ SimplexCategory.mk d.1 //
        ∃ w : S.obj d.1, S.map σ w = S.map a.2.1 y } := fun _ _ => Subtype.finite
    exact Finite.instSum
  let faceOf : Piece → Set (unitInterval × E) := fun
    | Sum.inl ⟨a, _, _⟩ => { st | st.2.1 ∈ faceClosed a.2.1 }
    | Sum.inr (Sum.inl ⟨a, _⟩) => { st | st.2.1 ∈ faceClosed a.2.1 }
    | Sum.inr (Sum.inr ⟨a, _⟩) => { st | st.2.1 ∈ faceClosed a.2.1 }
  refine continuous_of_finite_closed_cover faceOf ?_ ?_ ?_
  · intro pc
    rcases pc with ⟨a, _, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ <;>
      exact (isClosed_faceClosed a.2.1).preimage (continuous_subtype_val.comp continuous_snd)
  · ext ⟨s, ⟨t, hsk, hne⟩⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
    obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι y)
    have hr_le : r ≤ m := by
      have := Fintype.card_le_of_injective ι.toOrderHom hι
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
    have hd_le : d ≤ k := by
      rw [mem_sk_iff] at hsk
      change (rawNF S ⟨⟨m, y⟩, t⟩).1 ≤ k at hsk
      rwa [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw] at hsk
    have ht_face : t ∈ faceClosed ι := ht ▸ mem_faceClosed_of_toTopMap ι t₀.1
    by_cases hdk : d < k
    · exact ⟨Sum.inl ⟨⟨⟨r, by omega⟩, ⟨ι, hι⟩⟩, ⟨d, hdk⟩, ⟨σ, ⟨w, hw⟩⟩⟩, ht_face⟩
    · have hdeq : d = k := by omega
      subst hdeq
      by_cases hwx : w = x
      · subst hwx
        exact ⟨Sum.inr (Sum.inr ⟨⟨⟨r, by omega⟩, ⟨ι, hι⟩⟩, ⟨σ, hw⟩⟩), ht_face⟩
      · exact ⟨Sum.inr (Sum.inl ⟨⟨⟨r, by omega⟩, ⟨ι, hι⟩⟩, ⟨σ, ⟨w, hn, hwx, hw⟩⟩⟩), ht_face⟩
  · intro pc
    rcases pc with ⟨⟨r, ι, hι⟩, d, σ, ⟨w, hw⟩⟩ | ⟨⟨r, ι, hι⟩, σ, ⟨w, hn, hwx, hw⟩⟩ |
      ⟨⟨r, ι, hι⟩, σ, hmap⟩
    · have heq : (fun st : faceOf (Sum.inl ⟨⟨r, ι, hι⟩, d, σ, ⟨w, hw⟩⟩) =>
          retractFun S hx p (st.1.1, ⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩, st.1.2.2⟩)) =
          (fun st => Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩) := by
        funext ⟨⟨s, ⟨t, hsk, hne⟩⟩, ht⟩
        apply retractFun_not_mem
        dsimp only
        rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht⟩]
        rintro ⟨u, hu⟩
        have hnf := congrArg (fun z => (geomRealNF S z).1) hu
        dsimp only [charMap] at hnf
        rw [geomRealNF_nonDeg S x hx u] at hnf
        dsimp only at hnf
        have hle := geomRealNF_dim_le S w (faceMapProj ι hι σ ⟨t, ht⟩)
        omega
      rw [heq]
      exact continuous_quot_mk.comp
        ((continuous_sigmaMk (σ := fun q : (Σ n : ℕ, S.obj n) => StdSimplex q.1)
          (i := ⟨m, y⟩)).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))
    · have heq : (fun st : faceOf (Sum.inr (Sum.inl ⟨⟨r, ι, hι⟩, σ, ⟨w, hn, hwx, hw⟩⟩)) =>
          retractFun S hx p (st.1.1, ⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩, st.1.2.2⟩)) =
          (fun st => Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩) := by
        funext ⟨⟨s, ⟨t, hsk, hne⟩⟩, ht⟩
        apply retractFun_not_mem
        dsimp only
        rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht⟩]
        rintro ⟨u, hu⟩
        by_cases hint : ∀ i : Fin (k + 1), 0 < (faceMapProj ι hι σ ⟨t, ht⟩).1 i
        · have hnf := congrArg (geomRealNF S) hu
          dsimp only [charMap] at hnf
          rw [geomRealNF_nonDeg S x hx u,
            geomRealNF_nonDeg S w hn ⟨faceMapProj ι hι σ ⟨t, ht⟩, hint⟩] at hnf
          exact hwx (congrArg Subtype.val
            (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hnf).2)).1).symm
        · push_neg at hint
          obtain ⟨i₀, hi₀⟩ := hint
          have hlt := geomRealNF_dim_lt_of_zero_coord S w (faceMapProj ι hι σ ⟨t, ht⟩) i₀
            (le_antisymm hi₀ (zero_le _))
          rw [← hu] at hlt
          dsimp only [charMap] at hlt
          rw [geomRealNF_nonDeg S x hx u] at hlt
          dsimp only at hlt
          omega
      rw [heq]
      exact continuous_quot_mk.comp
        ((continuous_sigmaMk (σ := fun q : (Σ n : ℕ, S.obj n) => StdSimplex q.1)
          (i := ⟨m, y⟩)).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))
    · have hne_p : ∀ st : faceOf (Sum.inr (Sum.inr ⟨⟨r, ι, hι⟩, σ, hmap⟩)),
          faceMapProj ι hι σ ⟨st.1.2.1, st.2⟩ ≠ p.1 := by
        intro st heq_p
        apply st.1.2.2.2
        rw [quot_mk_eq_of_faceClosed S ι hι σ y x hmap ⟨st.1.2.1, st.2⟩, heq_p]
        rfl
      have heq : (fun st : faceOf (Sum.inr (Sum.inr ⟨⟨r, ι, hι⟩, σ, hmap⟩)) =>
          retractFun S hx p (st.1.1, ⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩, st.1.2.2⟩)) =
          (fun st => Quot.mk (GeomRealRel S)
            ⟨⟨k, x⟩, radMap p (st.1.1, ⟨faceMapProj ι hι σ ⟨st.1.2.1, st.2⟩, hne_p st⟩)⟩) := by
        funext st
        have hqeq := quot_mk_eq_of_faceClosed S ι hι σ y x hmap ⟨st.1.2.1, st.2⟩
        have hpt : (⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.1.2.1⟩, st.1.2.2⟩ : PunctSk S x p) =
            ⟨Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, faceMapProj ι hι σ ⟨st.1.2.1, st.2⟩⟩,
              hqeq ▸ st.1.2.2⟩ := Subtype.ext hqeq
        rw [hpt]
        exact retractFun_on_simplex_x S hx p st.1.1 (faceMapProj ι hι σ ⟨st.1.2.1, st.2⟩) _
      rw [heq]
      have hproj : Continuous (fun st : faceOf (Sum.inr (Sum.inr ⟨⟨r, ι, hι⟩, σ, hmap⟩)) =>
          (⟨faceMapProj ι hι σ ⟨st.1.2.1, st.2⟩, hne_p st⟩ : { u : StdSimplex k // u ≠ p.1 })) :=
        ((continuous_faceMapProj ι hι σ).comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
      exact continuous_quot_mk.comp
        ((continuous_sigmaMk (σ := fun q : (Σ n : ℕ, S.obj n) => StdSimplex q.1)
          (i := ⟨k, x⟩)).comp ((radMap p).continuous.comp
            ((continuous_fst.comp continuous_subtype_val).prod_mk hproj)))

/-- Continuity of `retractFun` on `unitInterval × PunctSk S x p`. -/
lemma continuous_retractFun (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (p : StdSimplexInt k) : Continuous (retractFun S hx p) := by
  have hq := isQuotientMap_id_prod_unitInterval (isQuotientMap_punctSk S hx p)
  rw [hq.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨s₀, ⟨⟨⟨m, y⟩, t₀⟩, h₀⟩⟩
  let U : Set (unitInterval × { a : (Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) //
      Quot.mk (GeomRealRel S) a ∈ sk S k ∧ Quot.mk (GeomRealRel S) a ≠ charMap S x p }) :=
    { sa | sa.2.1.1 = ⟨m, y⟩ }
  have hU_open : IsOpen U := by
    have hsig : IsOpen { a : (Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) | a.1 = ⟨m, y⟩ } := by
      rw [isOpen_sigma_iff]
      intro q
      by_cases hq : q = ⟨m, y⟩
      · subst hq; convert isOpen_univ; ext t; simp
      · convert isOpen_empty; ext t; simp [hq]
    exact hsig.preimage (continuous_subtype_val.comp continuous_snd)
  let toSlice : U → unitInterval × { t : StdSimplex m //
      Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ sk S k ∧
      Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ≠ charMap S x p } := fun ⟨⟨s, ⟨⟨q, t⟩, hq⟩⟩, hEq⟩ =>
    ⟨s, ⟨cast (congrArg (fun p : (Σ n : ℕ, S.obj n) => StdSimplex p.1) hEq) t, by
      have hq_eq : q = ⟨m, y⟩ := hEq
      revert t hq hEq
      rw [hq_eq]
      intro t hq _
      exact hq⟩⟩
  have htoSlice_cont : Continuous toSlice := by
    refine (continuous_fst.comp continuous_subtype_val).prod_mk (Continuous.subtype_mk ?_ _)
    rw [continuous_def]
    intro V hV
    have hsig : IsOpen { a : (Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) |
        ∃ h : a.1 = ⟨m, y⟩, cast (congrArg (fun p : (Σ n : ℕ, S.obj n) => StdSimplex p.1) h) a.2 ∈ V } := by
      rw [isOpen_sigma_iff]
      intro q
      by_cases hq : q = ⟨m, y⟩
      · subst hq; simpa using hV
      · convert isOpen_empty; ext t; simp [hq]
    have heq : (fun x : U => (toSlice x).2.1) ⁻¹' V =
        (fun x : U => x.1.2.1) ⁻¹' { a : (Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) |
          ∃ h : a.1 = ⟨m, y⟩, cast (congrArg (fun p : (Σ n : ℕ, S.obj n) => StdSimplex p.1) h) a.2 ∈ V } := by
      ext ⟨⟨s, ⟨⟨q, t⟩, hq⟩⟩, hEq⟩
      have hq_eq : q = ⟨m, y⟩ := hEq
      revert t hq hEq
      rw [hq_eq]
      intro t hq _
      simp [toSlice]
    rw [heq]
    exact hsig.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hcomp_cont : Continuous (U.restrict
      (retractFun S hx p ∘ Prod.map id (fun a => ⟨Quot.mk (GeomRealRel S) a.1, a.2⟩))) := by
    have heq : U.restrict
        (retractFun S hx p ∘ Prod.map id (fun a => ⟨Quot.mk (GeomRealRel S) a.1, a.2⟩)) =
        (fun st => retractFun S hx p (st.1, ⟨Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, st.2.1⟩, st.2.2⟩)) ∘ toSlice := by
      funext ⟨⟨s, ⟨⟨q, t⟩, hq⟩⟩, hEq⟩
      have hq_eq : q = ⟨m, y⟩ := hEq
      revert t hq hEq
      rw [hq_eq]
      intro t hq _
      rfl
    rw [heq]
    exact (continuous_retractFun_slice S hx p m y).comp htoSlice_cont
  exact (continuousOn_iff_continuous_restrict.mpr hcomp_cont).continuousAt (hU_open.mem_nhds rfl)

/-- Main theorem matching `verify_m10m_sqfam_em_hom_vanish_low_celltop`. -/
theorem geomRealCellTop :
    ∀ (S : SimpSet) (k : ℕ), 1 ≤ k → ∀ (x : S.obj k),
      ¬ (∃ (d : ℕ) (σ : SimplexCategory.mk k ⟶ SimplexCategory.mk d) (y : S.obj d),
          d < k ∧ S.map σ y = x) →
      IsOpen { y : { z : GeomReal S | ∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
          Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = z } |
        y.1 ∈ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
          Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) } ∧
      (∃ e : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } ≃ₜ
          Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
            Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩),
        ∀ t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i },
          (e t).1 = Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) ∧
      (∀ C : Set { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }, IsCompact C →
        IsClosed ((fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
          Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) '' C)) ∧
      (∀ p : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i },
        ∃ R : C(unitInterval ×
            { y : GeomReal S //
              (∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
                Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = y) ∧
              y ≠ Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, p.1⟩ },
            GeomReal S),
          (∀ y, R (0, y) = y.1) ∧
          (∀ s y, y.1 ∉ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
              Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) → R (s, y) = y.1) ∧
          (∀ y, y.1 ∈ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
              Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) →
            ∃ (d : ℕ) (_ : d ≤ k - 1) (w : S.obj d) (t : StdSimplex d),
              Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = R (1, y))) := by
  intro S k hk x hx
  refine ⟨isOpen_cell_in_sk S hk hx, ⟨cellHomeomorph S hk hx, fun _ => rfl⟩,
    isClosed_image_compact S hx, fun p => ?_⟩
  exact ⟨⟨retractFun S hx p, continuous_retractFun S hx p⟩,
    retractFun_zero S hx p, retractFun_not_mem S hx p, retractFun_one_mem S hx p⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main

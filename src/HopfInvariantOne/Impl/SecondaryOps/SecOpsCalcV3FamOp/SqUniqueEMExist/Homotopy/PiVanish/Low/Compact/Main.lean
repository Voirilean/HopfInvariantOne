import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

/-!
# Compact Subsets of `|S|` Lie in Finite Skeleta

Proves `geomRealCompactSkel`: every compact subset `K ⊆ GeomReal S` is contained
in some finite skeleton `sk S k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

private def sk (S : SimpSet) (k : ℕ) : Set (GeomReal S) :=
  { y | ∃ (d : ℕ) (_ : d ≤ k) (x : S.obj d) (t : StdSimplex d),
    Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩ = y }

private lemma mem_sk_iff (S : SimpSet) (k : ℕ) (y : GeomReal S) :
    y ∈ sk S k ↔ (normMap S y).dim ≤ k := by
  constructor
  · rintro ⟨d, hd, x, t, rfl⟩
    exact le_trans (normMap_dim_le_of_mk S d x t) hd
  · intro hle
    exact ⟨(normMap S y).dim, hle, (normMap S y).simplex, (normMap S y).pt, mk_normMap S y⟩

private lemma finite_simplexHom (a b : ℕ) : Finite (SimplexCategory.mk a ⟶ SimplexCategory.mk b) := by
  refine Finite.of_injective (fun α : SimplexCategory.mk a ⟶ SimplexCategory.mk b =>
    (α.toOrderHom : Fin (a + 1) → Fin (b + 1))) ?_
  intro α β h
  apply SimplexCategory.Hom.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- Every singleton `{z}` in `GeomReal S` is closed. -/
private lemma isClosed_singleton_geomReal (S : SimpSet) (z : GeomReal S) :
    IsClosed ({z} : Set (GeomReal S)) := by
  classical
  let p := normMap S z
  have hz : Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, p.pt⟩ = z := mk_normMap S z
  rw [isClosed_coinduced]
  rw [isClosed_sigma_iff]
  rintro ⟨m, x⟩
  let cell (t : StdSimplex m) : GeomReal S := Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, t⟩
  change IsClosed (cell ⁻¹' {z})
  let Piece (r : ℕ) (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
      (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk p.dim) : Set (StdSimplex m) :=
    { t : StdSimplex m |
      (∀ j : Fin (m + 1), j ∉ Set.range ι.toOrderHom → t.1 j = 0) ∧
      (∀ a : Fin (p.dim + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => σ.toOrderHom j = a),
          t.1 (ι.toOrderHom j) = p.pt.1 a) }
  have hPiece_closed : ∀ r ι σ, IsClosed (Piece r ι σ) := by
    intro r ι σ
    have hP : Piece r ι σ =
        (⋂ j : Fin (m + 1), ⋂ (_ : j ∉ Set.range ι.toOrderHom),
          { t : StdSimplex m | t.1 j = 0 }) ∩
        (⋂ a : Fin (p.dim + 1),
          { t : StdSimplex m |
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => σ.toOrderHom j = a),
              t.1 (ι.toOrderHom j) = p.pt.1 a }) := by
      ext t
      simp [Piece]
    rw [hP]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
    · refine isClosed_iInter fun a => ?_
      have hcont : Continuous (fun t : StdSimplex m =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => σ.toOrderHom j = a),
            t.1 (ι.toOrderHom j)) :=
        continuous_finset_sum _ fun j _ =>
          (continuous_apply (ι.toOrderHom j)).comp continuous_subtype_val
      exact isClosed_eq hcont continuous_const
  let Idx : Type :=
    Σ r : Fin (m + 1),
      { pair : (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m) ×
               (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk p.dim) //
        Function.Injective pair.1.toOrderHom ∧
        Function.Surjective pair.2.toOrderHom ∧
        S.map pair.1 x = S.map pair.2 p.simplex }
  haveI : Finite Idx := by
    haveI : ∀ r : Fin (m + 1),
        Finite ((SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m) ×
                (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk p.dim)) := fun r => by
      haveI := finite_simplexHom r.1 m
      haveI := finite_simplexHom r.1 p.dim
      infer_instance
    infer_instance
  have hEq : cell ⁻¹' {z} = ⋃ idx : Idx, Piece idx.1.1 idx.2.1.1 idx.2.1.2 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro ht
      have hnorm : normMap S (cell t) = p := congrArg (normMap S) ht
      have hrep_p : IsNDRep S ⟨⟨m, x⟩, t⟩ p :=
        hnorm ▸ Classical.choose_spec (exists_isNDRep S ⟨⟨m, x⟩, t⟩)
      obtain ⟨r, ι, t_int, σ, hι_inj, _, hι_t, hσ_surj, hx, hσ_t⟩ := hrep_p
      dsimp only at hι_t hx
      have hrm : r < m + 1 := by
        have hle := Fintype.card_le_of_injective ι.toOrderHom hι_inj
        simp only [Fintype.card_fin] at hle
        change r + 1 ≤ m + 1 at hle
        omega
      refine ⟨⟨⟨r, hrm⟩, ⟨(ι, σ), hι_inj, hσ_surj, hx⟩⟩, ?_, ?_⟩
      · intro j hj
        dsimp only at hj
        rw [← hι_t, toTopMap_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact False.elim (hj ⟨i, (Finset.mem_filter.mp hi).2⟩)
      · intro a
        dsimp only
        have h1 : ∀ j : Fin (r + 1), t.1 (ι.toOrderHom j) = t_int.1 j := by
          intro j
          rw [← hι_t, toTopMap_apply]
          apply Finset.sum_eq_single j
          · intro i hi hne; exact False.elim (hne (hι_inj (Finset.mem_filter.mp hi).2))
          · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))
        have h2 := congrArg (fun s : StdSimplex _ => s.1 a) hσ_t
        dsimp only at h2
        rw [toTopMap_apply] at h2
        rw [← h2]
        exact Finset.sum_congr (by ext j; simp) fun j _ => h1 j
    · rintro ⟨⟨⟨r, _⟩, ⟨⟨ι, σ⟩, hι_inj, _, hx⟩⟩, hzero, hsum_a⟩
      have hsum_t' : ∑ j : Fin (r + 1), t.1 (ι.toOrderHom j) = 1 := by
        have h1 : ∑ j : Fin (r + 1), t.1 (ι.toOrderHom j) =
            ∑ a ∈ Finset.univ.image ι.toOrderHom, t.1 a := by
          refine Finset.sum_bij (fun j _ => ι.toOrderHom j)
            (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
            (fun a _ b _ h => hι_inj h) ?_ (fun _ _ => rfl)
          intro a ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
          exact ⟨j, Finset.mem_univ j, rfl⟩
        have h2 : ∑ a ∈ Finset.univ.image ι.toOrderHom, t.1 a = ∑ a : Fin (m + 1), t.1 a := by
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hzero a ?_
          rintro ⟨j, rfl⟩
          exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have ht2 : ∑ a : Fin (m + 1), t.1 a = 1 := t.2
        exact h1.trans (h2.trans ht2)
      let t' : StdSimplex r := ⟨fun j => t.1 (ι.toOrderHom j), hsum_t'⟩
      have hι_t' : SimplexCategory.toTop.map ι t' = t := by
        apply Subtype.ext
        funext (a : Fin (m + 1))
        rw [toTopMap_apply]
        by_cases ha : a ∈ Set.range ι.toOrderHom
        · rcases ha with ⟨j₀, rfl⟩
          have hsing : Finset.univ.filter (fun j : Fin (r + 1) =>
              ι.toOrderHom j = ι.toOrderHom j₀) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hι_inj h, fun h => by rw [h]⟩
          rw [hsing, Finset.sum_singleton]
        · have hemp : Finset.univ.filter (fun j : Fin (r + 1) => ι.toOrderHom j = a) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
            intro h; exact ha ⟨j, h⟩
          rw [hemp, Finset.sum_empty, hzero a ha]
      have hσ_t' : SimplexCategory.toTop.map σ t' = p.pt := by
        apply Subtype.ext
        funext (a : Fin (p.dim + 1))
        rw [toTopMap_apply]
        exact hsum_a a
      calc
        cell t = Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, SimplexCategory.toTop.map ι t'⟩ := by rw [hι_t']
        _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ι x⟩, t'⟩ :=
            (Quot.sound (GeomRealRel.glue ι x t')).symm
        _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map σ p.simplex⟩, t'⟩ := by rw [hx]
        _ = Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, SimplexCategory.toTop.map σ t'⟩ :=
            Quot.sound (GeomRealRel.glue σ p.simplex t')
        _ = z := by rw [hσ_t', hz]
  rw [hEq]
  exact isClosed_iUnion_of_finite fun idx => hPiece_closed idx.1.1 idx.2.1.1 idx.2.1.2

theorem geomRealCompactSkel :
    ∀ (S : SimpSet) (K : Set (GeomReal S)), IsCompact K →
      ∃ k : ℕ, K ⊆ sk S k := by
  classical
  intro S K hK
  by_contra hnot
  push_neg at hnot
  have hstep : ∀ k : ℕ, ∃ y : GeomReal S, y ∈ K ∧ y ∉ sk S k := by
    intro k
    obtain ⟨y, hyK, hysk⟩ := Set.not_subset.mp (hnot k)
    exact ⟨y, hyK, hysk⟩
  -- Build sequence y : ℕ → GeomReal S in K with strictly increasing normal-form dimension
  let seq : ℕ → GeomReal S :=
    Nat.rec (Classical.choose (hstep 0))
      (fun _ prev => Classical.choose (hstep (normMap S prev).dim))
  have hseq_K : ∀ n, seq n ∈ K := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).1
    | succ n => exact (Classical.choose_spec (hstep (normMap S (seq n)).dim)).1
  have hseq_gt : ∀ n, (normMap S (seq n)).dim < (normMap S (seq (n + 1))).dim := by
    intro n
    have hnot_sk := (Classical.choose_spec (hstep (normMap S (seq n)).dim)).2
    rw [mem_sk_iff] at hnot_sk
    exact lt_of_not_ge hnot_sk
  have hdim_ge : ∀ n, n ≤ (normMap S (seq n)).dim := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hseq_gt n; omega
  have hseq_inj : Function.Injective seq := by
    have hstrict : StrictMono (fun n => (normMap S (seq n)).dim) :=
      strictMono_nat_of_lt_succ hseq_gt
    intro a b hab
    exact hstrict.injective (congrArg (fun z => (normMap S z).dim) hab)
  let D : Set (GeomReal S) := Set.range seq
  have hsub_closed : ∀ A : Set (GeomReal S), A ⊆ D → IsClosed A := by
    intro A hAD
    rw [isClosed_coinduced]
    rw [isClosed_sigma_iff]
    rintro ⟨m, x⟩
    let cell (t : StdSimplex m) : GeomReal S := Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, t⟩
    change IsClosed (cell ⁻¹' A)
    have hEq : cell ⁻¹' A =
        ⋃ n ∈ (Finset.range (m + 1)).filter (fun n => seq n ∈ A), cell ⁻¹' {seq n} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        Set.mem_singleton_iff]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := hAD ht
        have hdm : (normMap S (cell t)).dim ≤ m := normMap_dim_le_of_mk S m x t
        have hnm : n < m + 1 := by
          have := hdim_ge n
          rw [hn] at this
          omega
        exact ⟨n, ⟨hnm, hn.symm ▸ ht⟩, hn.symm⟩
      · rintro ⟨n, ⟨_, hnA⟩, htn⟩
        rwa [htn]
    rw [hEq]
    refine isClosed_biUnion_finset fun n _ => ?_
    exact (isClosed_singleton_geomReal S (seq n)).preimage
      ((geomRealUnit S).toFun m x : C(StdSimplex m, GeomReal S)).continuous
  let U : ℕ → Set (GeomReal S) := fun n => (D \ {seq n})ᶜ
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    (hsub_closed (D \ {seq n}) Set.diff_subset).isOpen_compl
  have hcov : K ⊆ ⋃ n : ℕ, U n := by
    intro z _
    rcases Classical.em (z ∈ D) with ⟨n, rfl⟩ | hz
    · exact Set.mem_iUnion.mpr ⟨n, fun h => h.2 rfl⟩
    · exact Set.mem_iUnion.mpr ⟨0, fun h => hz h.1⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hcov
  let N : ℕ := s.sup id + 1
  have hN_not : N ∉ s := fun h => by
    have hle : N ≤ s.sup id := Finset.le_sup (f := id) h
    omega
  have hmem := hs (hseq_K N)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨n, hns, hmemU⟩ := hmem
  have hEqN : seq N = seq n := by
    by_contra hne
    exact hmemU ⟨⟨N, rfl⟩, hne⟩
  have hNn : N = n := hseq_inj hEqN
  rw [hNn] at hN_not
  exact hN_not hns

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main

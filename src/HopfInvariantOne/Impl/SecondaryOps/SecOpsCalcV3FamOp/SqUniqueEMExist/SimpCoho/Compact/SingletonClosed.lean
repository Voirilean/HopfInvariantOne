import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.NormalForm

/-!
# Closedness of Singletons in `GeomReal S`

Proves that every singleton `{p}` is closed in `GeomReal S` (`T1Space` property), by expressing
its preimage in each `StdSimplex n` as a finite union of closed coordinate-sum slices indexed by
nonempty subsets `I ⊆ Fin (n + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

open Classical in
/-- Closed slice of `StdSimplex n` corresponding to a nonempty support candidate `I ⊆ Fin (n + 1)`. -/
private noncomputable def singletonSlice (S : SimpSet) {n k : ℕ} (x : S.obj n)
    (y : NonDeg S k) (s : StdSimplexInt k)
    (I : { I : Finset (Fin (n + 1)) // I.Nonempty }) : Set (StdSimplex n) :=
  let r := I.1.card - 1
  let hr : I.1.card = r + 1 := by have := I.2.card_pos; omega
  let e : Fin (r + 1) ≃o I.1 := I.1.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩
  let hez := ez_exists S r (S.map ι x)
  let kI := hez.choose
  let ρI := hez.choose_spec.choose
  let yI := hez.choose_spec.choose_spec.choose
  if hk : kI = k then
    if (hk ▸ yI : NonDeg S k) = y then
      { t : StdSimplex n |
        (∀ j : Fin (n + 1), j ∉ I.1 → t.1 j = 0) ∧
        (∀ a : Fin (k + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) =>
            (ρI.toOrderHom i).cast (congrArg (· + 1) hk) = a),
            t.1 (ι.toOrderHom i) = s.1.1 a) }
    else ∅
  else ∅

/-- Each `singletonSlice` is closed in `StdSimplex n`. -/
private lemma isClosed_singletonSlice (S : SimpSet) {n k : ℕ} (x : S.obj n)
    (y : NonDeg S k) (s : StdSimplexInt k)
    (I : { I : Finset (Fin (n + 1)) // I.Nonempty }) :
    IsClosed (singletonSlice S x y s I) := by
  classical
  unfold singletonSlice
  dsimp only
  split_ifs
  · apply IsClosed.inter
    · change IsClosed { t : StdSimplex n | ∀ j : Fin (n + 1), j ∉ I.1 → t.1 j = 0 }
      have h1 : { t : StdSimplex n | ∀ j : Fin (n + 1), j ∉ I.1 → t.1 j = 0 } =
          ⋂ j : Fin (n + 1), { t : StdSimplex n | j ∉ I.1 → t.1 j = 0 } := by
        ext t; simp
      rw [h1]
      apply isClosed_iInter
      intro j
      by_cases hj : j ∉ I.1
      · simp only [hj, forall_true_left, not_false_eq_true]
        exact isClosed_eq
          ((continuous_apply (π := fun _ : Fin (n + 1) => NNReal) j).comp continuous_subtype_val)
          continuous_const
      · simp only [hj, IsEmpty.forall_iff, Set.setOf_true]
        exact isClosed_univ
    · have h2 : ∀ (F : Fin (k + 1) → Finset (Fin (I.1.card - 1 + 1)))
          (g : Fin (I.1.card - 1 + 1) → Fin (n + 1)),
          IsClosed { t : StdSimplex n | ∀ a : Fin (k + 1), ∑ i ∈ F a, t.1 (g i) = s.1.1 a } := by
        intro F g
        have heq : { t : StdSimplex n | ∀ a : Fin (k + 1), ∑ i ∈ F a, t.1 (g i) = s.1.1 a } =
            ⋂ a : Fin (k + 1), { t : StdSimplex n | ∑ i ∈ F a, t.1 (g i) = s.1.1 a } := by
          ext t; simp
        rw [heq]
        apply isClosed_iInter
        intro a
        exact isClosed_eq
          (continuous_finset_sum _ (fun i _ => (continuous_apply (g i)).comp continuous_subtype_val))
          continuous_const
      exact h2 _ _
  · exact isClosed_empty
  · exact isClosed_empty

/-- A point `t : StdSimplex n` in `singletonSlice` projects to `Quot.mk _ ⟨⟨k, y⟩, s⟩`. -/
private lemma singletonSlice_subset_preimage (S : SimpSet) {n k : ℕ} (x : S.obj n)
    (y : NonDeg S k) (s : StdSimplexInt k)
    (I : { I : Finset (Fin (n + 1)) // I.Nonempty }) (t : StdSimplex n)
    (ht : t ∈ singletonSlice S x y s I) :
    Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩ = Quot.mk (GeomRealRel S) ⟨⟨k, y.1⟩, s.1⟩ := by
  classical
  unfold singletonSlice at ht
  dsimp only at ht
  set r := I.1.card - 1
  have hr : I.1.card = r + 1 := by have := I.2.card_pos; omega
  set e : Fin (r + 1) ≃o I.1 := I.1.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩
  have hι_strict : StrictMono ι.toOrderHom := fun _ _ h => e.strictMono h
  set hez := ez_exists S r (S.map ι x)
  set kI := hez.choose
  set ρI := hez.choose_spec.choose
  set yI := hez.choose_spec.choose_spec.choose
  have hyI : S.map ρI yI.1 = S.map ι x := hez.choose_spec.choose_spec.choose_spec.2
  split_ifs at ht with hk hy
  swap
  · exact absurd ht (Set.not_mem_empty t)
  swap
  · exact absurd ht (Set.not_mem_empty t)
  rcases ht with ⟨hzero, hsum_eq⟩
  have hsum_u : ∑ i : Fin (r + 1), t.1 (ι.toOrderHom i) = 1 := by
    have h1 : ∑ i : Fin (r + 1), t.1 (e i).1 = ∑ j ∈ I.1, t.1 j := by
      rw [← Finset.sum_attach I.1 (fun j : Fin (n + 1) => t.1 j)]
      exact Fintype.sum_equiv e (fun i => t.1 (e i).1) (fun j : I.1 => t.1 j.1) (fun _ => rfl)
    have h2 : ∑ j ∈ I.1, t.1 j = ∑ j : Fin (n + 1), t.1 j := by
      apply Finset.sum_subset (Finset.subset_univ I.1)
      intro j _ hj
      exact hzero j hj
    exact h1.trans (h2.trans t.2)
  let u : StdSimplex r := ⟨fun i => t.1 (ι.toOrderHom i), hsum_u⟩
  have htu : SimplexCategory.toTop.map ι u = t := by
    apply Subtype.ext; funext j
    rw [toTop_map_mono_apply ι hι_strict.injective u j]
    split_ifs with h
    · exact congrArg t.1 h.choose_spec
    · apply (hzero j _).symm
      intro hj
      exact h ⟨e.symm ⟨j, hj⟩, by change (e (e.symm ⟨j, hj⟩)).1 = j; rw [e.apply_symm_apply]⟩
  have hchain : Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩ =
      Quot.mk (GeomRealRel S) ⟨⟨kI, yI.1⟩, SimplexCategory.toTop.map ρI u⟩ := by
    calc Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩
        = Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, SimplexCategory.toTop.map ι u⟩ := by rw [htu]
      _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ι x⟩, u⟩ :=
          (Quot.sound (GeomRealRel.glue ι x u)).symm
      _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ρI yI.1⟩, u⟩ := by rw [hyI]
      _ = Quot.mk (GeomRealRel S) ⟨⟨kI, yI.1⟩, SimplexCategory.toTop.map ρI u⟩ :=
          Quot.sound (GeomRealRel.glue ρI yI.1 u)
  rw [hchain]
  cases hk
  dsimp only at hy
  subst hy
  congr 1
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun a => ?_)))
  rw [toTop_map_apply]
  exact hsum_eq a

/-- Every `t : StdSimplex n` with `geomRealNF (mk ⟨⟨n, x⟩, t⟩) = ⟨k, y, s⟩` lies in some slice. -/
private lemma mem_singletonSlice_of_nf (S : SimpSet) {n k : ℕ} (x : S.obj n)
    (y : NonDeg S k) (s : StdSimplexInt k) (t : StdSimplex n)
    (ht : geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩) = ⟨k, y, s⟩) :
    ∃ I : { I : Finset (Fin (n + 1)) // I.Nonempty }, t ∈ singletonSlice S x y s I := by
  classical
  let I0 : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) => t.1 j ≠ 0)
  have hIne : I0.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ j : Fin (n + 1), t.1 j = 0 := by
      intro j; by_contra hne
      have hj : j ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [h] at hj; exact Finset.not_mem_empty _ hj
    have hsum : ∑ j : Fin (n + 1), t.1 j = 1 := t.2
    simp [hzero] at hsum
  refine ⟨⟨I0, hIne⟩, ?_⟩
  unfold singletonSlice
  dsimp only
  set r := I0.card - 1
  have hr : I0.card = r + 1 := by have := hIne.card_pos; omega
  set e : Fin (r + 1) ≃o I0 := I0.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩
  have hι_strict : StrictMono ι.toOrderHom := fun _ _ h => e.strictMono h
  have hsum_u : ∑ i : Fin (r + 1), t.1 (ι.toOrderHom i) = 1 := by
    have h1 : ∑ i : Fin (r + 1), t.1 (e i).1 = ∑ j ∈ I0, t.1 j := by
      rw [← Finset.sum_attach I0 (fun j : Fin (n + 1) => t.1 j)]
      exact Fintype.sum_equiv e (fun i => t.1 (e i).1) (fun j : I0 => t.1 j.1) (fun _ => rfl)
    have h2 : ∑ j ∈ I0, t.1 j = ∑ j : Fin (n + 1), t.1 j := by
      apply Finset.sum_subset (Finset.subset_univ I0)
      intro j _ hj
      simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    exact h1.trans (h2.trans t.2)
  let u : StdSimplexInt r :=
    ⟨⟨fun i => t.1 (ι.toOrderHom i), hsum_u⟩, fun i =>
      pos_iff_ne_zero.mpr (Finset.mem_filter.mp (e i).2).2⟩
  have htu : SimplexCategory.toTop.map ι u.1 = t := by
    apply Subtype.ext; funext j
    rw [toTop_map_mono_apply ι hι_strict.injective u.1 j]
    split_ifs with h
    · exact congrArg t.1 h.choose_spec
    · by_contra hne
      have hj : j ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      exact h ⟨e.symm ⟨j, hj⟩, by change (e (e.symm ⟨j, hj⟩)).1 = j; rw [e.apply_symm_apply]⟩
  set hez := ez_exists S r (S.map ι x)
  set kI := hez.choose
  set ρI := hez.choose_spec.choose
  set yI := hez.choose_spec.choose_spec.choose
  have hρI : Function.Surjective ρI.toOrderHom := hez.choose_spec.choose_spec.choose_spec.1
  have hyI : S.map ρI yI.1 = S.map ι x := hez.choose_spec.choose_spec.choose_spec.2
  have hnf_t : (⟨kI, yI, toTopInt ρI hρI u⟩ : NFType S) = ⟨k, y, s⟩ := by
    rw [← ht]
    exact (nfRaw_eq_of_decomp x t ι u hι_strict htu ρI yI hρI hyI).symm
  have hk_eq : k = kI := (congrArg Sigma.fst hnf_t).symm
  subst hk_eq
  have hpair : (yI, toTopInt ρI hρI u) = (y, s) := eq_of_heq (Sigma.mk.inj_iff.mp hnf_t).2
  have hy_eq : yI = y := congrArg Prod.fst hpair
  have hs_eq : toTopInt ρI hρI u = s := congrArg Prod.snd hpair
  subst hy_eq
  subst hs_eq
  rw [dif_pos rfl, if_pos rfl]
  refine ⟨fun j hj => ?_, fun a => ?_⟩
  · simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  · have hval := toTop_map_apply ρI u.1 a
    exact hval.symm

/-- Every singleton `{p}` is closed in `GeomReal S`. -/
lemma isClosed_singleton_geomReal (S : SimpSet) (p : GeomReal S) :
    IsClosed ({p} : Set (GeomReal S)) := by
  rcases hnf : geomRealNF S p with ⟨k, y, s⟩
  have hp_eq : p = Quot.mk (GeomRealRel S) ⟨⟨k, y.1⟩, s.1⟩ := by
    have h := geomReal_eq_mk_nf S p
    rw [hnf] at h
    exact h
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro ⟨n, x⟩
  have hpre : Sigma.mk ⟨n, x⟩ ⁻¹' (Quot.mk (GeomRealRel S) ⁻¹' ({p} : Set (GeomReal S))) =
      ⋃ I : { I : Finset (Fin (n + 1)) // I.Nonempty }, singletonSlice S x y s I := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro ht
      have ht' : geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩) = ⟨k, y, s⟩ := by
        rw [ht, hnf]
      exact mem_singletonSlice_of_nf S x y s t ht'
    · rintro ⟨I, ht⟩
      exact (singletonSlice_subset_preimage S x y s I t ht).trans hp_eq.symm
  rw [hpre]
  exact isClosed_iUnion_of_finite (fun I => isClosed_singletonSlice S x y s I)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Skeleton
import Mathlib.Topology.Separation.Hausdorff

/-!
# Normal Form Bijection, Closed Skeleta, and Compactness of `DeltaSetReal D`

Proves:
1. `normalForm D : DeltaSetReal D → Σ d : ℕ, D.simplex d × IntSimplex d` is well-defined and
   bijective with inverse `⟨d, σ, u⟩ ↦ deltaSetLift D d σ u.1`.
2. `Skel D k = {x | dimOf D x ≤ k}` is closed in `DeltaSetReal D`.
3. Every compact subset `K ⊆ DeltaSetReal D` is contained in `Skel D N` for some `N`
   (`compact_subset_skel`), and every singular simplex in `|D|` lands in some `Skel D N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open scoped Classical

/-! ### Helper for rewriting `preNormalForm` with an explicit dimension `d` -/

lemma preNormalForm_eq_mk (D : DeltaSet) {q : ℕ} (σ : D.simplex q) (t : StdSimplex q)
    {d : ℕ} (hd : (simplexSupport t).card = d + 1) :
    ∃ (hsum : ∑ k : Fin (d + 1), t.1 (((simplexSupport t).orderEmbOfFin hd) k) = 1)
      (hpos : ∀ k : Fin (d + 1), 0 < t.1 (((simplexSupport t).orderEmbOfFin hd) k)),
      preNormalForm D ⟨q, ⟨σ⟩, t⟩ =
        ⟨d, iterFace D ((simplexSupport t).orderEmbOfFin hd) σ,
          ⟨⟨fun k => t.1 (((simplexSupport t).orderEmbOfFin hd) k), hsum⟩, hpos⟩⟩ := by
  have heq : (simplexSupport t).card - 1 = d := by omega
  revert hd
  rw [← heq]
  intro hd
  exact ⟨_, _, rfl⟩

/-! ### Invariance of `preNormalForm` under face identifications -/

lemma simplexSupport_faceMap {q : ℕ} (i : Fin (q + 2)) (t : StdSimplex q) :
    simplexSupport (faceMap i t) = (simplexSupport t).image i.succAbove := by
  ext j
  simp only [simplexSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hj
    have hne : j ≠ i := by
      intro hji
      rw [hji] at hj
      have h0 : (faceMap i t).1 i = 0 := by
        change (faceMapEmb (Fin.succAboveOrderEmb i) t).1 i = 0
        exact faceMapEmb_apply_not_mem _ t (by rintro ⟨x, hx⟩; exact Fin.succAbove_ne i x hx)
      exact hj h0
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    have hk : (faceMap i t).1 (i.succAbove k) = t.1 k :=
      faceMapEmb_apply_mem (Fin.succAboveOrderEmb i) t k
    exact ⟨k, by rwa [← hk], rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hval : (faceMap i t).1 (i.succAbove k) = t.1 k :=
      faceMapEmb_apply_mem (Fin.succAboveOrderEmb i) t k
    rwa [hval]

lemma preNormalForm_face (D : DeltaSet) (q : ℕ) (σ : D.simplex (q + 1))
    (i : Fin (q + 2)) (t : StdSimplex q) :
    preNormalForm D ⟨q, ⟨D.face i σ⟩, t⟩ = preNormalForm D ⟨q + 1, ⟨σ⟩, faceMap i t⟩ := by
  set S₁ := simplexSupport t
  set S₂ := simplexSupport (faceMap i t)
  have hS₂ : S₂ = S₁.image i.succAbove := simplexSupport_faceMap i t
  have hcard : S₂.card = S₁.card := by
    rw [hS₂, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  set d := S₁.card - 1
  have hd₁ : S₁.card = d + 1 := (Nat.sub_add_cancel (simplexSupport_pos t)).symm
  have hd₂ : S₂.card = d + 1 := hcard.trans hd₁
  obtain ⟨_, _, hL⟩ := preNormalForm_eq_mk D (D.face i σ) t hd₁
  obtain ⟨_, _, hR⟩ := preNormalForm_eq_mk D σ (faceMap i t) hd₂
  rw [hL, hR]
  set α₁ : Fin (d + 1) ↪o Fin (q + 1) := S₁.orderEmbOfFin hd₁
  set α₂ : Fin (d + 1) ↪o Fin (q + 2) := S₂.orderEmbOfFin hd₂
  have hα₂ : α₂ = α₁.trans (Fin.succAboveOrderEmb i) := by
    have hfun := Finset.orderEmbOfFin_unique hd₂
      (fun k => by rw [hS₂, Finset.mem_image]; exact ⟨α₁ k, Finset.orderEmbOfFin_mem S₁ hd₁ k, rfl⟩)
      (OrderEmbedding.strictMono (α₁.trans (Fin.succAboveOrderEmb i)))
    ext k
    exact congrArg Fin.val (congrFun hfun.symm k)
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only
    change iterFace D α₁ (D.face i σ) = iterFace D α₂ σ
    rw [hα₂, iterFace_comp_succAbove]
  · apply Subtype.ext; apply Subtype.ext
    funext k
    change t.1 (α₁ k) = (faceMap i t).1 (α₂ k)
    rw [hα₂]
    exact (faceMapEmb_apply_mem (Fin.succAboveOrderEmb i) t (α₁ k)).symm

/-- Canonical normal form `|D| → Σ d, D.simplex d × IntSimplex d`. -/
noncomputable def normalForm (D : DeltaSet) :
    DeltaSetReal D → Σ d : ℕ, D.simplex d × IntSimplex d :=
  Quot.lift (preNormalForm D) (by
    intro a b h
    cases h with
    | face q σ i t => exact preNormalForm_face D q σ i t)

lemma normalForm_lift_int (D : DeltaSet) (d : ℕ) (σ : D.simplex d) (u : IntSimplex d) :
    normalForm D (deltaSetLift D d σ u.1) = ⟨d, σ, u⟩ := by
  have hS : simplexSupport u.1 = Finset.univ := by
    ext i
    simp only [simplexSupport, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_of_gt (u.2 i)
  have hcard : (simplexSupport u.1).card = d + 1 := by
    rw [hS, Finset.card_univ, Fintype.card_fin]
  obtain ⟨_, _, hL⟩ := preNormalForm_eq_mk D σ u.1 hcard
  change preNormalForm D ⟨d, ⟨σ⟩, u.1⟩ = ⟨d, σ, u⟩
  rw [hL]
  have hα : (simplexSupport u.1).orderEmbOfFin hcard = reflOrderEmb d :=
    orderEmb_fin_eq_refl d _
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [hα, iterFace_refl]
  · apply Subtype.ext; apply Subtype.ext
    funext k
    dsimp only
    rw [hα]
    rfl

lemma lift_normalForm (D : DeltaSet) (x : DeltaSetReal D) :
    deltaSetLift D (normalForm D x).1 (normalForm D x).2.1 (normalForm D x).2.2.1 = x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨q, ⟨σ⟩, t⟩
    set S := simplexSupport t
    set d := S.card - 1
    have hd : S.card = d + 1 := (Nat.sub_add_cancel (simplexSupport_pos t)).symm
    obtain ⟨hsum, hpos, hnf⟩ := preNormalForm_eq_mk D σ t hd
    change deltaSetLift D (preNormalForm D ⟨q, ⟨σ⟩, t⟩).1
      (preNormalForm D ⟨q, ⟨σ⟩, t⟩).2.1 (preNormalForm D ⟨q, ⟨σ⟩, t⟩).2.2.1 =
      deltaSetLift D q σ t
    rw [hnf]
    dsimp only
    set α : Fin (d + 1) ↪o Fin (q + 1) := S.orderEmbOfFin hd
    rw [← deltaSetLift_faceMapEmb D α σ]
    congr 1
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Set.range α
    · rcases hj with ⟨k, rfl⟩
      exact faceMapEmb_apply_mem α _ k
    · rw [faceMapEmb_apply_not_mem α _ hj]
      by_contra hne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
      have hrange : Set.range α = (S : Set (Fin (q + 1))) := Finset.range_orderEmbOfFin S hd
      exact hj (hrange ▸ hmem)

lemma normalForm_injective (D : DeltaSet) : Function.Injective (normalForm D) := by
  intro x y h
  rw [← lift_normalForm D x, ← lift_normalForm D y, h]

/-! ### Dimension, Skeleta, Closedness, and Compactness -/

/-- The cell dimension of a point `x ∈ |D|`. -/
noncomputable def dimOf (D : DeltaSet) (x : DeltaSetReal D) : ℕ :=
  (normalForm D x).1

/-- The `k`-skeleton `Skel D k ⊆ |D|`: all points of cell dimension `≤ k`. -/
def Skel (D : DeltaSet) (k : ℕ) : Set (DeltaSetReal D) :=
  {x | dimOf D x ≤ k}

lemma dimOf_lift (D : DeltaSet) (q : ℕ) (σ : D.simplex q) (t : StdSimplex q) :
    dimOf D (deltaSetLift D q σ t) = (simplexSupport t).card - 1 := rfl

lemma dimOf_lift_le (D : DeltaSet) (q : ℕ) (σ : D.simplex q) (t : StdSimplex q) :
    dimOf D (deltaSetLift D q σ t) ≤ q := by
  rw [dimOf_lift]
  have hle : (simplexSupport t).card ≤ q + 1 := by
    calc (simplexSupport t).card ≤ (Finset.univ : Finset (Fin (q + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = q + 1 := by simp
  omega

lemma deltaSetLift_mem_skel (D : DeltaSet) {q k : ℕ} (hq : q ≤ k) (σ : D.simplex q)
    (t : StdSimplex q) : deltaSetLift D q σ t ∈ Skel D k :=
  le_trans (dimOf_lift_le D q σ t) hq

lemma skel_mono (D : DeltaSet) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : Skel D k₁ ⊆ Skel D k₂ :=
  fun _ hx => le_trans hx h

/-- For any point `y ∈ |D|`, its preimage in a single simplex `StdSimplex q` is finite. -/
lemma finite_preimage_deltaSetLift_singleton (D : DeltaSet) (q : ℕ) (σ : D.simplex q)
    (y : DeltaSetReal D) :
    Set.Finite {t : StdSimplex q | deltaSetLift D q σ t = y} := by
  set d := (normalForm D y).1
  set u := (normalForm D y).2.2
  have hsub : {t : StdSimplex q | deltaSetLift D q σ t = y} ⊆
      Set.range (fun α : Fin (d + 1) ↪o Fin (q + 1) => faceMapEmb α u.1) := by
    intro t ht
    have hnf : normalForm D (deltaSetLift D q σ t) = normalForm D y := congrArg (normalForm D) ht
    have hd_eq : (simplexSupport t).card - 1 = d := congrArg Sigma.fst hnf
    have hd : (simplexSupport t).card = d + 1 := by
      have := simplexSupport_pos t; omega
    obtain ⟨hsum, hpos, hL⟩ := preNormalForm_eq_mk D σ t hd
    have hnf' : (⟨d, iterFace D ((simplexSupport t).orderEmbOfFin hd) σ,
        ⟨⟨fun k => t.1 (((simplexSupport t).orderEmbOfFin hd) k), hsum⟩, hpos⟩⟩ :
        Σ m, D.simplex m × IntSimplex m) = ⟨d, (normalForm D y).2⟩ := by
      rw [← hL]
      exact hnf
    have hu_eq : (⟨⟨fun k => t.1 (((simplexSupport t).orderEmbOfFin hd) k), hsum⟩, hpos⟩ :
        IntSimplex d) = u :=
      congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp hnf').2)
    let α : Fin (d + 1) ↪o Fin (q + 1) := (simplexSupport t).orderEmbOfFin hd
    refine ⟨α, ?_⟩
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Set.range α
    · rcases hj with ⟨k, rfl⟩
      rw [faceMapEmb_apply_mem]
      exact (congrFun (congrArg Subtype.val (congrArg Subtype.val hu_eq)) k).symm
    · rw [faceMapEmb_apply_not_mem _ _ hj]
      by_contra hne
      have hmem : j ∈ simplexSupport t := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
      have hrange : Set.range α = ((simplexSupport t) : Set (Fin (q + 1))) :=
        Finset.range_orderEmbOfFin _ hd
      exact hj (hrange ▸ hmem)
  exact (Set.finite_range _).subset hsub

lemma isClosed_iff_deltaSetLift (D : DeltaSet) (S : Set (DeltaSetReal D)) :
    IsClosed S ↔ ∀ (q : ℕ) (σ : D.simplex q), IsClosed (deltaSetLift D q σ ⁻¹' S) := by
  rw [isClosed_coinduced, isClosed_sigma_iff]
  constructor
  · intro h q σ
    exact (h q).preimage (continuous_const.prod_mk continuous_id)
  · intro h q
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨⟨σ⟩, t⟩ hmem
    refine ⟨{DiscreteIdx.mk σ} ×ˢ (deltaSetLift D q σ ⁻¹' S)ᶜ, ?_,
      (isOpen_discrete _).prod (h q σ).isOpen_compl, ⟨Set.mem_singleton _, hmem⟩⟩
    rintro ⟨⟨σ'⟩, t'⟩ ⟨hσ', ht'⟩
    have hEq : σ' = σ := congrArg DiscreteIdx.val (Set.mem_singleton_iff.mp hσ')
    subst hEq
    exact ht'

/-- Every finite subset of `DeltaSetReal D` is closed. -/
lemma isClosed_of_finite_deltaSetReal (D : DeltaSet) {S : Set (DeltaSetReal D)} (hS : S.Finite) :
    IsClosed S := by
  rw [isClosed_iff_deltaSetLift]
  intro q σ
  have heq : deltaSetLift D q σ ⁻¹' S =
      ⋃ y ∈ S, {t : StdSimplex q | deltaSetLift D q σ t = y} := by
    ext t; simp
  rw [heq]
  exact (hS.biUnion (fun y _ => finite_preimage_deltaSetLift_singleton D q σ y)).isClosed

/-- Every skeleton `Skel D k` is closed in `DeltaSetReal D`. -/
theorem isClosed_skel (D : DeltaSet) (k : ℕ) : IsClosed (Skel D k) := by
  rw [isClosed_iff_deltaSetLift]
  intro q σ
  have heq : deltaSetLift D q σ ⁻¹' Skel D k =
      ⋂ (A : Finset (Fin (q + 1))), ⋂ (_ : A.card = k + 2),
        ⋃ i ∈ A, {t : StdSimplex q | t.1 i = 0} := by
    ext t
    simp only [Set.mem_preimage, Skel, Set.mem_setOf_eq, dimOf_lift, Set.mem_iInter, Set.mem_iUnion]
    have hpos := simplexSupport_pos t
    constructor
    · intro hle A hA
      by_contra hall
      push_neg at hall
      have hsub : A ⊆ simplexSupport t := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
      have hcard := Finset.card_le_card hsub
      omega
    · intro hall
      by_contra hgt
      have hge : k + 2 ≤ (simplexSupport t).card := by omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨i, hiA, hi0⟩ := hall A hAcard
      exact (Finset.mem_filter.mp (hAsub hiA)).2 hi0
  rw [heq]
  refine isClosed_iInter (fun A => isClosed_iInter (fun _ => ?_))
  refine Set.Finite.isClosed_biUnion A.finite_toSet (fun i _ => ?_)
  exact isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- Compactness theorem: every compact subset of `|D|` lies in some finite skeleton `Skel D N`. -/
theorem compact_subset_skel (D : DeltaSet) (K : Set (DeltaSetReal D)) (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ Skel D N := by
  by_contra hnot
  push_neg at hnot
  have hstep : ∀ n : ℕ, ∃ x ∈ K, n < dimOf D x := by
    intro n
    obtain ⟨x, hxK, hxnot⟩ := Set.not_subset.mp (hnot n)
    exact ⟨x, hxK, by change ¬ dimOf D x ≤ n at hxnot; omega⟩
  let seq : ℕ → DeltaSetReal D := Nat.rec
    (Classical.choose (hstep 0))
    (fun _ prev => Classical.choose (hstep (dimOf D prev)))
  have hseq_mem : ∀ n, seq n ∈ K := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).1
    | succ n => exact (Classical.choose_spec (hstep (dimOf D (seq n)))).1
  have hseq_strict : StrictMono (fun n => dimOf D (seq n)) :=
    strictMono_nat_of_lt_succ (fun n => (Classical.choose_spec (hstep (dimOf D (seq n)))).2)
  have hseq_inj : Function.Injective seq := fun _ _ h =>
    hseq_strict.injective (congrArg (dimOf D) h)
  have hT_closed : ∀ T : Set (DeltaSetReal D), T ⊆ Set.range seq → IsClosed T := by
    intro T hT
    rw [isClosed_iff_deltaSetLift]
    intro q σ
    have hfin_T : (T ∩ Skel D q).Finite := by
      have hsub : T ∩ Skel D q ⊆ seq '' (Set.Iic q) := by
        rintro x ⟨hxT, hxSkel⟩
        rcases hT hxT with ⟨n, rfl⟩
        exact ⟨n, le_trans (hseq_strict.id_le n) hxSkel, rfl⟩
      exact ((Set.finite_Iic q).image seq).subset hsub
    have hpre_eq : deltaSetLift D q σ ⁻¹' T = deltaSetLift D q σ ⁻¹' (T ∩ Skel D q) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, iff_self_and]
      intro _; exact deltaSetLift_mem_skel D (le_refl q) σ t
    rw [hpre_eq]
    exact (isClosed_of_finite_deltaSetReal D hfin_T).preimage (deltaSetLift D q σ).continuous
  let S : Set (DeltaSetReal D) := Set.range seq
  have hS_compact : IsCompact S := hK.of_isClosed_subset (hT_closed S subset_rfl)
    (by rintro _ ⟨n, rfl⟩; exact hseq_mem n)
  let U : ℕ → Set (DeltaSetReal D) := fun n => (S \ {seq n})ᶜ
  obtain ⟨F, hF⟩ := hS_compact.elim_finite_subcover U
    (fun n => (hT_closed (S \ {seq n}) Set.diff_subset).isOpen_compl)
    (by rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, fun h => h.2 rfl⟩)
  let N := (F.sup id) + 1
  rcases Set.mem_iUnion₂.mp (hF ⟨N, rfl⟩) with ⟨n, hnF, hnU⟩
  exact hnU ⟨⟨N, rfl⟩, fun heq => by
    have hNn : N = n := hseq_inj heq
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
    omega⟩

/-- The standard topological `m`-simplex `StdSimplex m` is compact. -/
lemma isCompact_univ_stdSimplex (m : ℕ) : IsCompact (Set.univ : Set (StdSimplex m)) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : NNReal) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hclosed : IsClosed {f : Fin (m + 1) → NNReal | ∑ i, f i = 1} :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hsub : {f : Fin (m + 1) → NNReal | ∑ i, f i = 1} ⊆
      Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    calc f i ≤ ∑ j : Fin (m + 1), f j :=
          Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)
      _ = 1 := hf
  have hcomp : IsCompact {f : Fin (m + 1) → NNReal | ∑ i, f i = 1} :=
    hbox.of_isClosed_subset hclosed hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

/-- Every singular simplex `σ : Δ^m → |D|` lands inside some finite skeleton `Skel D N`. -/
theorem singSimplex_range_subset_skel (D : DeltaSet) {m : ℕ} (σ : SingSimplex (DeltaSetReal D) m) :
    ∃ N : ℕ, Set.range σ ⊆ Skel D N := by
  have hK : IsCompact (Set.range σ) := by
    rw [← Set.image_univ]
    exact (isCompact_univ_stdSimplex m).image σ.continuous
  exact compact_subset_skel D (Set.range σ) hK

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

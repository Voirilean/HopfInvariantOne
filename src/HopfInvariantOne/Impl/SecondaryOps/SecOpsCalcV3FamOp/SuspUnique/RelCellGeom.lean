import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SkelLimit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexBdry

/-!
# Geometry of the Relative Cell Pair `(Skel D (k + 1), skelSub D k)`

Establishes the topological ingredients for the excision computation of
`H^q(Skel D (k + 1), skelSub D k; ℤ₂)`:
1. Quotient-like closed-set and continuity criteria on `Skel D k` and its closed subspaces.
2. Global continuous coordinate `skelMinCoord D k : Skel D (k + 1) → NNReal` measuring the
   minimum barycentric coordinate inside open `(k + 1)`-cells.
3. Closed collar `skelCollar D k c` and open collar `skelOpenCollar D k c`, excision inclusion
   `closure (skelOpenCollar D k c₁) ⊆ interior (skelCollar D k c₂)`, homeomorphism
   `DiscreteIdx (D.simplex (k + 1)) × StdSimplex (k + 1) ≃ₜ ↑((skelOpenCollar D k c₁)ᶜ)`,
   and deformation retraction of `skelCollar D k c₂` onto `skelSub D k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open scoped Classical

/-! ### Closed sets and continuity on `Skel D k` -/
/-- Lift of a `q`-simplex (`q ≤ k`) into `Skel D k`. -/
noncomputable def skelLift (D : DeltaSet) (q : ℕ) {k : ℕ} (hq : q ≤ k) (σ : D.simplex q) :
    C(StdSimplex q, Skel D k) where
  toFun t := ⟨deltaSetLift D q σ t, deltaSetLift_mem_skel D hq σ t⟩
  continuous_toFun := (deltaSetLift D q σ).continuous.subtype_mk _

lemma isClosed_skel_iff (D : DeltaSet) (k : ℕ) (S : Set (Skel D k)) :
    IsClosed S ↔ ∀ (q : ℕ) (hq : q ≤ k) (σ : D.simplex q), IsClosed (skelLift D q hq σ ⁻¹' S) := by
  constructor
  · intro hS q hq σ
    exact hS.preimage (skelLift D q hq σ).continuous
  · intro h
    have hval : IsClosed ((Subtype.val : Skel D k → DeltaSetReal D) '' S) := by
      rw [isClosed_iff_deltaSetLift]
      intro q σ
      have heq : deltaSetLift D q σ ⁻¹' (Subtype.val '' S) =
          ⋃ (d : Fin (k + 1)), ⋃ (α : Fin (d.1 + 1) ↪o Fin (q + 1)),
            faceMapEmb α '' (skelLift D d.1 (Nat.le_of_lt_succ d.2) (iterFace D α σ) ⁻¹' S) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
        constructor
        · rintro ⟨x, hxS, hxt⟩
          set Supp := simplexSupport t
          set d := Supp.card - 1
          have hd : Supp.card = d + 1 := (Nat.sub_add_cancel (simplexSupport_pos t)).symm
          have hdk : d ≤ k := by
            have h1 : dimOf D (deltaSetLift D q σ t) = d := rfl
            rw [← hxt] at h1
            exact h1 ▸ x.2
          let α : Fin (d + 1) ↪o Fin (q + 1) := Supp.orderEmbOfFin hd
          let u : StdSimplex d :=
            ⟨fun j => t.1 (α j), by
              change ∑ j : Fin (d + 1), t.1 (α j) = 1
              rw [show ∑ j : Fin (d + 1), t.1 (α j) = ∑ i ∈ Supp, t.1 i from
                Finset.sum_bij (fun j _ => α j)
                  (fun j _ => Finset.orderEmbOfFin_mem Supp hd j)
                  (fun _ _ _ _ he => α.injective he)
                  (fun i hi => by
                    obtain ⟨j, hj⟩ := Set.mem_range.mp
                      (by rw [Finset.range_orderEmbOfFin Supp hd]; exact hi)
                    exact ⟨j, Finset.mem_univ j, hj⟩)
                  (fun _ _ => rfl)]
              have htot : ∑ i : Fin (q + 1), t.1 i = 1 := t.2
              rw [← htot]
              refine Finset.sum_subset (Finset.subset_univ Supp) (fun i _ hi => ?_)
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)⟩
          have hfu : faceMapEmb α u = t := by
            apply Subtype.ext; funext j
            by_cases hj : j ∈ Set.range α
            · rcases hj with ⟨r, rfl⟩; exact faceMapEmb_apply_mem α u r
            · rw [faceMapEmb_apply_not_mem α u hj]
              by_contra hne
              have hmem : j ∈ Supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
              exact hj ((Finset.range_orderEmbOfFin Supp hd) ▸ hmem)
          refine ⟨⟨d, Nat.lt_succ_of_le hdk⟩, α, u, ?_, hfu⟩
          have hEq : skelLift D d hdk (iterFace D α σ) u = x := by
            apply Subtype.ext
            change deltaSetLift D d (iterFace D α σ) u = x.1
            rw [← deltaSetLift_faceMapEmb D α σ u, hfu, hxt]
          simpa [hEq] using hxS
        · rintro ⟨d, α, u, hu, rfl⟩
          exact ⟨skelLift D d.1 (Nat.le_of_lt_succ d.2) (iterFace D α σ) u, hu,
            (deltaSetLift_faceMapEmb D α σ u).symm⟩
      rw [heq]
      refine isClosed_iUnion_of_finite fun d => ?_
      haveI : Finite (Fin (d.1 + 1) ↪o Fin (q + 1)) :=
        Finite.of_injective (fun α => (α : Fin (d.1 + 1) → Fin (q + 1))) DFunLike.coe_injective
      refine isClosed_iUnion_of_finite fun α => ?_
      have hcomp : IsCompact (skelLift D d.1 (Nat.le_of_lt_succ d.2) (iterFace D α σ) ⁻¹' S) :=
        (isCompact_univ_stdSimplex d.1).of_isClosed_subset
          (h d.1 (Nat.le_of_lt_succ d.2) (iterFace D α σ)) (Set.subset_univ _)
      exact (hcomp.image (faceMapEmb α).continuous).isClosed
    have hpre : (Subtype.val : Skel D k → DeltaSetReal D) ⁻¹' (Subtype.val '' S) = S :=
      Set.preimage_image_eq S Subtype.val_injective
    rw [← hpre]
    exact hval.preimage continuous_subtype_val

lemma continuous_skel_iff {Y : Type*} [TopologicalSpace Y] (D : DeltaSet) (k : ℕ)
    (f : Skel D k → Y) :
    Continuous f ↔ ∀ (q : ℕ) (hq : q ≤ k) (σ : D.simplex q), Continuous (f ∘ skelLift D q hq σ) := by
  constructor
  · intro hf q hq σ; exact hf.comp (skelLift D q hq σ).continuous
  · intro h
    rw [continuous_iff_isClosed]
    intro C hC
    rw [isClosed_skel_iff]
    intro q hq σ
    exact hC.preimage (h q hq σ)

lemma isClosed_closed_subspace_skel_iff (D : DeltaSet) (k : ℕ) {K : Set (Skel D k)}
    (hK : IsClosed K) (S : Set K) :
    IsClosed S ↔
      ∀ (q : ℕ) (hq : q ≤ k) (σ : D.simplex q),
        IsClosed (skelLift D q hq σ ⁻¹' ((Subtype.val : K → Skel D k) '' S)) := by
  constructor
  · intro hS q hq σ
    exact (hK.isClosedMap_subtype_val S hS).preimage (skelLift D q hq σ).continuous
  · intro h
    have hval : IsClosed ((Subtype.val : K → Skel D k) '' S) := (isClosed_skel_iff D k _).mpr h
    have hpre : (Subtype.val : K → Skel D k) ⁻¹' (Subtype.val '' S) = S :=
      Set.preimage_image_eq S Subtype.val_injective
    rw [← hpre]
    exact hval.preimage continuous_subtype_val

/-! ### Global minimum-coordinate function on `Skel D (k + 1)` -/

/-- Minimum barycentric coordinate inside open `(k + 1)`-cells of `Skel D (k + 1)`, and `0` on
`skelSub D k`. -/
noncomputable def skelMinCoord (D : DeltaSet) (k : ℕ) (x : Skel D (k + 1)) : NNReal :=
  if h : (normalForm D x.1).1 = k + 1 then
    minCoord (h ▸ (normalForm D x.1).2.2.1)
  else 0

lemma skelMinCoord_eq_zero_of_mem_sub (D : DeltaSet) (k : ℕ) {x : Skel D (k + 1)}
    (hx : x ∈ skelSub D k) : skelMinCoord D k x = 0 := by
  have hlt : (normalForm D x.1).1 ≠ k + 1 := by
    have : dimOf D x.1 ≤ k := hx
    exact Nat.ne_of_lt (Nat.lt_succ_of_le this)
  simp [skelMinCoord, hlt]

lemma skelMinCoord_of_normalForm (D : DeltaSet) (k : ℕ) {x : Skel D (k + 1)}
    {σ : D.simplex (k + 1)} {u : IntSimplex (k + 1)}
    (hnf : normalForm D x.1 = ⟨k + 1, σ, u⟩) :
    skelMinCoord D k x = minCoord u.1 := by
  unfold skelMinCoord
  generalize normalForm D x.1 = p at hnf ⊢
  subst hnf
  simp

lemma skelMinCoord_lift_top (D : DeltaSet) (k : ℕ) (σ : D.simplex (k + 1))
    (t : StdSimplex (k + 1)) :
    skelMinCoord D k (skelLift D (k + 1) le_rfl σ t) = minCoord t := by
  by_cases hb : t ∈ bdrySimplex (k + 1)
  · have hm0 : minCoord t = 0 := (minCoord_eq_zero_iff t).mpr hb
    rcases hb with ⟨i, hi⟩
    have hsub : simplexSupport t ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => (Finset.mem_filter.mp hj).2 (hji ▸ hi), Finset.mem_univ j⟩
    have hcard : (simplexSupport t).card ≤ k + 1 := by
      calc (simplexSupport t).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = k + 1 := by simp [Finset.card_erase_of_mem]
    have hmem : skelLift D (k + 1) le_rfl σ t ∈ skelSub D k := by
      change dimOf D (deltaSetLift D (k + 1) σ t) ≤ k
      rw [dimOf_lift]; omega
    rw [skelMinCoord_eq_zero_of_mem_sub D k hmem, hm0]
  · have hpos : ∀ i : Fin (k + 2), 0 < t.1 i := fun i =>
      pos_iff_ne_zero.mpr (fun hi => hb ⟨i, hi⟩)
    exact skelMinCoord_of_normalForm D k (x := skelLift D (k + 1) le_rfl σ t)
      (normalForm_lift_int D (k + 1) σ ⟨t, hpos⟩)

lemma continuous_skelMinCoord (D : DeltaSet) (k : ℕ) : Continuous (skelMinCoord D k) := by
  rw [continuous_skel_iff]
  intro q hq σ
  by_cases hqk : q ≤ k
  · have heq : skelMinCoord D k ∘ skelLift D q hq σ = fun _ => 0 := by
      funext t
      exact skelMinCoord_eq_zero_of_mem_sub D k (deltaSetLift_mem_skel D hqk σ t)
    rw [heq]; exact continuous_const
  · have hqeq : q = k + 1 := by omega
    subst hqeq
    have heq : skelMinCoord D k ∘ skelLift D (k + 1) hq σ = minCoord := by
      funext t; exact skelMinCoord_lift_top D k σ t
    rw [heq]; exact continuous_minCoord (k + 1)

lemma skelMinCoord_pos_iff (D : DeltaSet) (k : ℕ) (x : Skel D (k + 1)) :
    0 < skelMinCoord D k x ↔ x ∉ skelSub D k := by
  constructor
  · intro hpos hx
    rw [skelMinCoord_eq_zero_of_mem_sub D k hx] at hpos
    exact lt_irrefl 0 hpos
  · intro hx
    have hdim : (normalForm D x.1).1 = k + 1 := by
      have hle : (normalForm D x.1).1 ≤ k + 1 := x.2
      have hnot : ¬ (normalForm D x.1).1 ≤ k := hx
      omega
    have hval : skelMinCoord D k x = minCoord (hdim ▸ (normalForm D x.1).2.2.1) := by
      simp [skelMinCoord, hdim]
    rw [hval]
    obtain ⟨i, hi⟩ := exists_eq_minCoord (hdim ▸ (normalForm D x.1).2.2.1)
    rw [← hi]; clear hi; revert i
    generalize normalForm D x.1 = p at hdim ⊢
    rcases p with ⟨d, σ, u⟩
    dsimp only at hdim ⊢
    subst hdim
    intro i; exact u.2 i

/-! ### Collar neighborhoods, excision, and cell homeomorphism -/

/-- Closed collar `{x ∈ Skel D (k + 1) | skelMinCoord D k x ≤ c}`. -/
def skelCollar (D : DeltaSet) (k : ℕ) (c : NNReal) : Set (Skel D (k + 1)) :=
  {x | skelMinCoord D k x ≤ c}

/-- Open collar `{x ∈ Skel D (k + 1) | skelMinCoord D k x < c}`. -/
def skelOpenCollar (D : DeltaSet) (k : ℕ) (c : NNReal) : Set (Skel D (k + 1)) :=
  {x | skelMinCoord D k x < c}

lemma isClosed_skelCollar (D : DeltaSet) (k : ℕ) (c : NNReal) :
    IsClosed (skelCollar D k c) :=
  isClosed_le (continuous_skelMinCoord D k) continuous_const

lemma isOpen_skelOpenCollar (D : DeltaSet) (k : ℕ) (c : NNReal) :
    IsOpen (skelOpenCollar D k c) :=
  isOpen_lt (continuous_skelMinCoord D k) continuous_const

lemma skelSub_subset_skelCollar (D : DeltaSet) (k : ℕ) (c : NNReal) :
    skelSub D k ⊆ skelCollar D k c := fun x hx => by
  change skelMinCoord D k x ≤ c
  rw [skelMinCoord_eq_zero_of_mem_sub D k hx]; exact zero_le c

lemma closure_skelOpenCollar_subset_interior_skelCollar (D : DeltaSet) (k : ℕ)
    {c₁ c₂ : NNReal} (h : c₁ < c₂) :
    closure (skelOpenCollar D k c₁) ⊆ interior (skelCollar D k c₂) := by
  have h1 : skelOpenCollar D k c₁ ⊆ skelCollar D k c₁ :=
    fun _ (hx : skelMinCoord D k _ < c₁) => (le_of_lt hx : skelMinCoord D k _ ≤ c₁)
  have h2 : skelCollar D k c₁ ⊆ skelOpenCollar D k c₂ :=
    fun _ (hx : skelMinCoord D k _ ≤ c₁) => (lt_of_le_of_lt hx h : skelMinCoord D k _ < c₂)
  have h3 : skelOpenCollar D k c₂ ⊆ skelCollar D k c₂ :=
    fun _ (hx : skelMinCoord D k _ < c₂) => (le_of_lt hx : skelMinCoord D k _ ≤ c₂)
  exact (closure_minimal h1 (isClosed_skelCollar D k c₁)).trans
    (h2.trans (interior_maximal h3 (isOpen_skelOpenCollar D k c₂)))

private noncomputable def skelCellInvAux (D : DeltaSet) (k : ℕ) (c : NNReal) :
    ∀ (p : Σ d : ℕ, D.simplex d × IntSimplex d), p.1 = k + 1 →
      (∀ (σ : D.simplex (k + 1)) (u : IntSimplex (k + 1)),
        p = ⟨k + 1, σ, u⟩ → c ≤ minCoord u.1) →
      DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c
  | ⟨d, σ, u⟩, hd, hu => by
      subst hd
      exact (⟨σ⟩, ⟨u.1, hu σ u rfl⟩)

private lemma skelCellInvAux_mk (D : DeltaSet) (k : ℕ) (c : NNReal)
    {p : Σ d : ℕ, D.simplex d × IntSimplex d} (hd : p.1 = k + 1)
    (hu : ∀ (σ : D.simplex (k + 1)) (u : IntSimplex (k + 1)),
      p = ⟨k + 1, σ, u⟩ → c ≤ minCoord u.1)
    {σ : D.simplex (k + 1)} {u : IntSimplex (k + 1)} (hp : p = ⟨k + 1, σ, u⟩) :
    skelCellInvAux D k c p hd hu = (⟨σ⟩, ⟨u.1, hu σ u hp⟩) := by
  subst hp; rfl

private noncomputable def skelCellInv (D : DeltaSet) (k : ℕ) {c : NNReal} (hc_pos : 0 < c)
    (x : ↑((skelOpenCollar D k c)ᶜ : Set (Skel D (k + 1)))) :
    DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c :=
  have hge : c ≤ skelMinCoord D k x.1 := not_lt.mp x.2
  have hpos : 0 < skelMinCoord D k x.1 := lt_of_lt_of_le hc_pos hge
  have hdim : (normalForm D x.1.1).1 = k + 1 := by
    have hnot : x.1 ∉ skelSub D k := (skelMinCoord_pos_iff D k x.1).mp hpos
    have hle : (normalForm D x.1.1).1 ≤ k + 1 := x.1.2
    have hnot' : ¬ (normalForm D x.1.1).1 ≤ k := hnot
    omega
  have hu : ∀ (σ : D.simplex (k + 1)) (u : IntSimplex (k + 1)),
      normalForm D x.1.1 = ⟨k + 1, σ, u⟩ → c ≤ minCoord u.1 := fun _ _ hnf => by
    rw [← skelMinCoord_of_normalForm D k hnf]; exact hge
  skelCellInvAux D k c (normalForm D x.1.1) hdim hu

private lemma skelCellInv_of_normalForm (D : DeltaSet) (k : ℕ) {c : NNReal} (hc_pos : 0 < c)
    (x : ↑((skelOpenCollar D k c)ᶜ : Set (Skel D (k + 1))))
    {σ : D.simplex (k + 1)} {u : IntSimplex (k + 1)}
    (hnf : normalForm D x.1.1 = ⟨k + 1, σ, u⟩) (hu : u.1 ∈ innerSimplex (k + 1) c) :
    skelCellInv D k hc_pos x = (⟨σ⟩, ⟨u.1, hu⟩) := by
  unfold skelCellInv
  exact skelCellInvAux_mk D k c _ _ hnf

/-- Homeomorphism identifying `(skelOpenCollar D k c)ᶜ` with
`DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c`. -/
noncomputable def skelCellInnerHomeo (D : DeltaSet) (k : ℕ) {c : NNReal} (hc_pos : 0 < c) :
    DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c ≃ₜ
      ↑((skelOpenCollar D k c)ᶜ : Set (Skel D (k + 1))) where
  toFun p :=
    ⟨skelLift D (k + 1) le_rfl p.1.val p.2.1, by
      change ¬ skelMinCoord D k _ < c
      rw [skelMinCoord_lift_top]
      exact not_lt.mpr p.2.2⟩
  invFun := skelCellInv D k hc_pos
  left_inv p := by
    rcases p with ⟨⟨σ⟩, v⟩
    have hv_pos : ∀ i : Fin (k + 2), 0 < v.1.1 i := fun i =>
      lt_of_lt_of_le hc_pos (le_trans v.2 (minCoord_le v.1 i))
    have hnf : normalForm D (deltaSetLift D (k + 1) σ v.1) = ⟨k + 1, σ, ⟨v.1, hv_pos⟩⟩ :=
      normalForm_lift_int D (k + 1) σ ⟨v.1, hv_pos⟩
    exact skelCellInv_of_normalForm D k hc_pos _ (u := ⟨v.1, hv_pos⟩) hnf v.2
  right_inv x := by
    have hge : c ≤ skelMinCoord D k x.1 := not_lt.mp x.2
    have hpos : 0 < skelMinCoord D k x.1 := lt_of_lt_of_le hc_pos hge
    have hdim : (normalForm D x.1.1).1 = k + 1 := by
      have hnot : x.1 ∉ skelSub D k := (skelMinCoord_pos_iff D k x.1).mp hpos
      have hle : (normalForm D x.1.1).1 ≤ k + 1 := x.1.2
      have hnot' : ¬ (normalForm D x.1.1).1 ≤ k := hnot
      omega
    have hlift := lift_normalForm D x.1.1
    rcases hnf : normalForm D x.1.1 with ⟨d, σ, u⟩
    rw [hnf] at hdim hlift
    dsimp only at hdim hlift
    subst hdim
    have hu : u.1 ∈ innerSimplex (k + 1) c := by
      change c ≤ minCoord u.1
      rw [← skelMinCoord_of_normalForm D k hnf]; exact hge
    apply Subtype.ext; apply Subtype.ext
    change deltaSetLift D (k + 1) (skelCellInv D k hc_pos x).1.val
      (skelCellInv D k hc_pos x).2.1 = x.1.1
    rw [skelCellInv_of_normalForm D k hc_pos x hnf hu]
    exact hlift
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ (fun p => by
      change ¬ skelMinCoord D k _ < c
      rw [skelMinCoord_lift_top]
      exact not_lt.mpr p.2.2)
    have h1 : Continuous (fun p : DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c =>
        deltaSetLift D (k + 1) p.1.val p.2.1) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨σ⟩, v⟩
      have heq : (fun p : DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c =>
          deltaSetLift D (k + 1) p.1.val p.2.1) =ᶠ[nhds (⟨σ⟩, v)]
          (fun p => deltaSetLift D (k + 1) σ p.2.1) := by
        filter_upwards [(isOpen_discrete ({DiscreteIdx.mk σ} : Set _)).prod isOpen_univ |>.mem_nhds
          ⟨Set.mem_singleton _, trivial⟩] with p hp
        have hσ : p.1 = ⟨σ⟩ := Set.mem_singleton_iff.mp hp.1
        rw [hσ]
      exact (Continuous.continuousAt ((deltaSetLift D (k + 1) σ).continuous.comp
        (continuous_subtype_val.comp continuous_snd))).congr heq.symm
    exact h1.subtype_mk (fun p => deltaSetLift_mem_skel D le_rfl p.1.val p.2.1)
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    rw [isClosed_closed_subspace_skel_iff D (k + 1) (isOpen_skelOpenCollar D k c).isClosed_compl]
    intro q hq σ
    by_cases hqk : q ≤ k
    · have hempty : skelLift D q hq σ ⁻¹'
          ((Subtype.val : ↑((skelOpenCollar D k c)ᶜ : Set _) → _) '' (skelCellInv D k hc_pos ⁻¹' C)) = ∅ := by
        ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x _ hx
        have h0 : skelMinCoord D k x.1 = 0 := by
          rw [hx]; exact skelMinCoord_eq_zero_of_mem_sub D k (deltaSetLift_mem_skel D hqk σ t)
        exact x.2 (by change skelMinCoord D k x.1 < c; rw [h0]; exact hc_pos)
      rw [hempty]; exact isClosed_empty
    · have hqeq : q = k + 1 := by omega
      subst hqeq
      let g : C(innerSimplex (k + 1) c, DiscreteIdx (D.simplex (k + 1)) × innerSimplex (k + 1) c) :=
        ⟨fun u => (⟨σ⟩, u), continuous_const.prod_mk continuous_id⟩
      have heq : skelLift D (k + 1) hq σ ⁻¹'
          ((Subtype.val : ↑((skelOpenCollar D k c)ᶜ : Set _) → _) '' (skelCellInv D k hc_pos ⁻¹' C)) =
          (Subtype.val : innerSimplex (k + 1) c → StdSimplex (k + 1)) '' (g ⁻¹' C) := by
        ext t; simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨x, hxC, hxt⟩
          have ht : c ≤ minCoord t := by
            have hge : c ≤ skelMinCoord D k x.1 := not_lt.mp x.2
            rw [hxt, skelMinCoord_lift_top] at hge; exact hge
          refine ⟨⟨t, ht⟩, ?_, rfl⟩
          have hv_pos : ∀ i : Fin (k + 2), 0 < t.1 i := fun i =>
            lt_of_lt_of_le hc_pos (le_trans ht (minCoord_le t i))
          have hnf : normalForm D x.1.1 = ⟨k + 1, σ, ⟨t, hv_pos⟩⟩ := by
            rw [congrArg Subtype.val hxt]; exact normalForm_lift_int D (k + 1) σ ⟨t, hv_pos⟩
          simpa [skelCellInv_of_normalForm D k hc_pos x hnf ht, g] using hxC
        · rintro ⟨u, huC, rfl⟩
          have hxmem : skelLift D (k + 1) hq σ u.1 ∈ (skelOpenCollar D k c)ᶜ := by
            change ¬ skelMinCoord D k _ < c
            rw [skelMinCoord_lift_top]; exact not_lt.mpr u.2
          refine ⟨⟨skelLift D (k + 1) hq σ u.1, hxmem⟩, ?_, rfl⟩
          have hv_pos : ∀ i : Fin (k + 2), 0 < u.1.1 i := fun i =>
            lt_of_lt_of_le hc_pos (le_trans u.2 (minCoord_le u.1 i))
          have hnf : normalForm D (deltaSetLift D (k + 1) σ u.1) = ⟨k + 1, σ, ⟨u.1, hv_pos⟩⟩ :=
            normalForm_lift_int D (k + 1) σ ⟨u.1, hv_pos⟩
          have hinv : skelCellInv D k hc_pos ⟨skelLift D (k + 1) hq σ u.1, hxmem⟩ = g u :=
            skelCellInv_of_normalForm D k hc_pos ⟨skelLift D (k + 1) hq σ u.1, hxmem⟩ hnf u.2
          simpa [hinv] using huC
      rw [heq]
      have hinner_closed : IsClosed (innerSimplex (k + 1) c) :=
        isClosed_le continuous_const (continuous_minCoord (k + 1))
      exact hinner_closed.isClosedMap_subtype_val _ (hC.preimage g.continuous)

/-- Homeomorphism identifying `(skelOpenCollar D k c)ᶜ` with
`DiscreteIdx (D.simplex (k + 1)) × StdSimplex (k + 1)`. -/
noncomputable def skelCellHomeo (D : DeltaSet) (k : ℕ) {c : NNReal} (hc_pos : 0 < c)
    (hc_lt : ((k + 2 : ℕ) : NNReal) * c < 1) :
    DiscreteIdx (D.simplex (k + 1)) × StdSimplex (k + 1) ≃ₜ
      ↑((skelOpenCollar D k c)ᶜ : Set (Skel D (k + 1))) :=
  ((Homeomorph.refl _).prodCongr (innerSimplexHomeomorph (k + 1) c hc_lt)).trans
    (skelCellInnerHomeo D k hc_pos)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

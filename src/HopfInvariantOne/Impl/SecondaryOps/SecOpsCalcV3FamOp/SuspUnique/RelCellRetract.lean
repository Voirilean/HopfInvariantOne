import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.RelCellGeom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexSphere

/-!
# Collar Deformation Retraction for `(Skel D (k + 1), skelSub D k)`

Constructs the strong deformation retraction of `skelCollar D k c` onto `skelSub D k`
for `((k + 2 : ℕ) : NNReal) * c < 1` via `collarDefRetract` and currying into
`C(unitInterval, skelCollar D k c)`, and deduces that
`H^q(Skel D (k + 1), skelCollar D k c; ℤ₂) → H^q(Skel D (k + 1), skelSub D k; ℤ₂)`
is bijective for all `q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.TwoCell
open scoped Classical

private lemma stdSimplexPath_self {d : ℕ} (t : StdSimplex d) (s : unitInterval) :
    stdSimplexPath t t s = t := by
  apply Subtype.ext; funext i
  change Real.toNNReal (1 - (s : ℝ)) * t.1 i + Real.toNNReal (s : ℝ) * t.1 i = t.1 i
  rw [← add_mul]
  have h1 : Real.toNNReal (1 - (s : ℝ)) + Real.toNNReal (s : ℝ) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr s.2.2), Real.coe_toNNReal _ s.2.1]
    simp
  rw [h1, one_mul]

private lemma collarDefRetract_bdry (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1)
    (s : unitInterval) (t : simplexCollar d c) (hb : t.1 ∈ bdrySimplex d) :
    (collarDefRetract d c hc (s, t)).1 = t.1 := by
  change stdSimplexPath t.1 (radialRetract t.1 (ne_barycenter_of_mem_collar hc t.2)) s = t.1
  rw [radialRetract_eq_self t.1 hb _, stdSimplexPath_self]

private lemma collarDefRetract_zero (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1)
    (t : simplexCollar d c) : (collarDefRetract d c hc (0, t)).1 = t.1 := by
  apply Subtype.ext; funext i
  change Real.toNNReal (1 - (0 : ℝ)) * t.1.1 i + Real.toNNReal (0 : ℝ) * _ = t.1.1 i
  simp

private lemma collarDefRetract_one_mem_bdry (d : ℕ) (c : NNReal)
    (hc : ((d + 1 : ℕ) : NNReal) * c < 1) (t : simplexCollar d c) :
    (collarDefRetract d c hc (1, t)).1 ∈ bdrySimplex d := by
  have heq : (collarDefRetract d c hc (1, t)).1 =
      radialRetract t.1 (ne_barycenter_of_mem_collar hc t.2) := by
    apply Subtype.ext; funext i
    change Real.toNNReal (1 - (1 : ℝ)) * t.1.1 i +
      Real.toNNReal (1 : ℝ) * (radialRetract t.1 (ne_barycenter_of_mem_collar hc t.2)).1 i =
      (radialRetract t.1 (ne_barycenter_of_mem_collar hc t.2)).1 i
    simp
  rw [heq]
  exact radialRetract_mem_bdry t.1 _

private lemma skelLift_bdry_mem_sub (D : DeltaSet) (k : ℕ) (σ : D.simplex (k + 1))
    {t : StdSimplex (k + 1)} (hb : t ∈ bdrySimplex (k + 1)) :
    skelLift D (k + 1) le_rfl σ t ∈ skelSub D k := by
  rcases hb with ⟨i, hi⟩
  have hsub : simplexSupport t ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨fun hji => (Finset.mem_filter.mp hj).2 (hji ▸ hi), Finset.mem_univ j⟩
  have hcard : (simplexSupport t).card ≤ k + 1 := by
    calc (simplexSupport t).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = k + 1 := by simp [Finset.card_erase_of_mem]
  change dimOf D (deltaSetLift D (k + 1) σ t) ≤ k
  rw [dimOf_lift]; omega

private noncomputable def skelCollarPathAux (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (x : skelCollar D k c) :
    ∀ (p : Σ d : ℕ, D.simplex d × IntSimplex d),
      (∀ (σ : D.simplex (k + 1)) (u : IntSimplex (k + 1)),
        p = ⟨k + 1, σ, u⟩ → minCoord u.1 ≤ c) →
      C(unitInterval, skelCollar D k c)
  | ⟨d, σ, u⟩, hu =>
      if hd : d = k + 1 then
        by
          subst hd
          exact
            { toFun := fun s =>
                ⟨skelLift D (k + 1) le_rfl σ (collarDefRetract (k + 1) c hc (s, ⟨u.1, hu σ u rfl⟩)).1, by
                  change skelMinCoord D k _ ≤ c
                  rw [skelMinCoord_lift_top]
                  exact (collarDefRetract (k + 1) c hc (s, ⟨u.1, hu σ u rfl⟩)).2⟩
              continuous_toFun :=
                ((skelLift D (k + 1) le_rfl σ).continuous.comp (continuous_subtype_val.comp
                  ((collarDefRetract (k + 1) c hc).continuous.comp
                    (continuous_id.prod_mk continuous_const)))).subtype_mk (fun s => by
                      change skelMinCoord D k _ ≤ c
                      dsimp only [Function.comp_apply, id_eq]
                      rw [skelMinCoord_lift_top]
                      exact (collarDefRetract (k + 1) c hc (s, ⟨u.1, hu σ u rfl⟩)).2) }
      else ContinuousMap.const unitInterval x

private lemma skelCollarPathAux_mk (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (x : skelCollar D k c)
    {p : Σ d : ℕ, D.simplex d × IntSimplex d} (hu)
    {σ : D.simplex (k + 1)} {u : IntSimplex (k + 1)} (hp : p = ⟨k + 1, σ, u⟩) (s : unitInterval) :
    (skelCollarPathAux D k hc x p hu s).1 =
      skelLift D (k + 1) le_rfl σ (collarDefRetract (k + 1) c hc (s, ⟨u.1, hu σ u hp⟩)).1 := by
  subst hp; simp [skelCollarPathAux]

private noncomputable def skelCollarPath (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (x : skelCollar D k c) :
    C(unitInterval, skelCollar D k c) :=
  skelCollarPathAux D k hc x (normalForm D x.1.1) fun _ _ hnf => by
    have hle : skelMinCoord D k x.1 ≤ c := x.2
    rw [skelMinCoord_of_normalForm D k hnf] at hle
    exact hle

private lemma skelCollarPath_of_mem_sub (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (x : skelCollar D k c) (hx : x.1 ∈ skelSub D k) :
    skelCollarPath D k hc x = ContinuousMap.const unitInterval x := by
  unfold skelCollarPath
  have hne : (normalForm D x.1.1).1 ≠ k + 1 := by
    have hle : (normalForm D x.1.1).1 ≤ k := hx
    omega
  generalize_proofs hu
  revert hu hne
  generalize normalForm D x.1.1 = p
  rcases p with ⟨d, σ, u⟩
  intro hne hu
  dsimp only at hne
  simp [skelCollarPathAux, hne]

private lemma skelCollarPath_lift_top (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (σ : D.simplex (k + 1)) (t : simplexCollar (k + 1) c)
    (hx : skelLift D (k + 1) le_rfl σ t.1 ∈ skelCollar D k c) (s : unitInterval) :
    (skelCollarPath D k hc ⟨skelLift D (k + 1) le_rfl σ t.1, hx⟩ s).1 =
      skelLift D (k + 1) le_rfl σ (collarDefRetract (k + 1) c hc (s, t)).1 := by
  by_cases hb : t.1 ∈ bdrySimplex (k + 1)
  · have hsub : skelLift D (k + 1) le_rfl σ t.1 ∈ skelSub D k := skelLift_bdry_mem_sub D k σ hb
    rw [skelCollarPath_of_mem_sub D k hc _ hsub, ContinuousMap.const_apply,
      collarDefRetract_bdry (k + 1) c hc s t hb]
  · have hpos : ∀ i : Fin (k + 2), 0 < t.1.1 i := fun i =>
      pos_iff_ne_zero.mpr (fun hi => hb ⟨i, hi⟩)
    have hnf : normalForm D (deltaSetLift D (k + 1) σ t.1) = ⟨k + 1, σ, ⟨t.1, hpos⟩⟩ :=
      normalForm_lift_int D (k + 1) σ ⟨t.1, hpos⟩
    unfold skelCollarPath
    exact skelCollarPathAux_mk D k hc _ _ hnf s

private lemma continuous_skelCollarPath (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) :
    Continuous (skelCollarPath D k hc) := by
  rw [continuous_iff_isClosed]
  intro C hC
  rw [isClosed_closed_subspace_skel_iff D (k + 1) (isClosed_skelCollar D k c)]
  intro q hq σ
  by_cases hqk : q ≤ k
  · let g : C(StdSimplex q, C(unitInterval, skelCollar D k c)) :=
      { toFun := fun t => ContinuousMap.const unitInterval
          ⟨skelLift D q hq σ t, skelSub_subset_skelCollar D k c (deltaSetLift_mem_skel D hqk σ t)⟩
        continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
          (((skelLift D q hq σ).continuous.comp continuous_fst).subtype_mk _) }
    have heq : skelLift D q hq σ ⁻¹'
        ((Subtype.val : skelCollar D k c → Skel D (k + 1)) '' (skelCollarPath D k hc ⁻¹' C)) =
        g ⁻¹' C := by
      ext t; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hxC, hxt⟩
        have hx_sub : x.1 ∈ skelSub D k := by rw [hxt]; exact deltaSetLift_mem_skel D hqk σ t
        have hpath := skelCollarPath_of_mem_sub D k hc x hx_sub
        have hx_eq : x = ⟨skelLift D q hq σ t, skelSub_subset_skelCollar D k c
            (deltaSetLift_mem_skel D hqk σ t)⟩ := Subtype.ext hxt
        rw [hpath, hx_eq] at hxC
        exact hxC
      · intro htC
        let x : skelCollar D k c :=
          ⟨skelLift D q hq σ t, skelSub_subset_skelCollar D k c (deltaSetLift_mem_skel D hqk σ t)⟩
        refine ⟨x, ?_, rfl⟩
        have hx_sub : x.1 ∈ skelSub D k := deltaSetLift_mem_skel D hqk σ t
        simpa [skelCollarPath_of_mem_sub D k hc x hx_sub, g] using htC
    rw [heq]; exact hC.preimage g.continuous
  · have hqeq : q = k + 1 := by omega
    subst hqeq
    let gFun : simplexCollar (k + 1) c → C(unitInterval, skelCollar D k c) := fun t =>
      { toFun := fun s =>
          ⟨skelLift D (k + 1) le_rfl σ (collarDefRetract (k + 1) c hc (s, t)).1, by
            change skelMinCoord D k _ ≤ c
            rw [skelMinCoord_lift_top]; exact (collarDefRetract (k + 1) c hc (s, t)).2⟩
        continuous_toFun :=
          ((skelLift D (k + 1) le_rfl σ).continuous.comp (continuous_subtype_val.comp
            ((collarDefRetract (k + 1) c hc).continuous.comp
              (continuous_id.prod_mk continuous_const)))).subtype_mk (fun s => by
                change skelMinCoord D k _ ≤ c
                dsimp only [Function.comp_apply, id_eq]
                rw [skelMinCoord_lift_top]; exact (collarDefRetract (k + 1) c hc (s, t)).2) }
    let g : C(simplexCollar (k + 1) c, C(unitInterval, skelCollar D k c)) :=
      ⟨gFun, ContinuousMap.continuous_of_continuous_uncurry gFun
        (((skelLift D (k + 1) le_rfl σ).continuous.comp (continuous_subtype_val.comp
          ((collarDefRetract (k + 1) c hc).continuous.comp
            (continuous_snd.prod_mk continuous_fst)))).subtype_mk (fun p => by
              change skelMinCoord D k _ ≤ c
              dsimp only [Function.comp_apply]
              rw [skelMinCoord_lift_top]; exact (collarDefRetract (k + 1) c hc (p.2, p.1)).2))⟩
    have heq : skelLift D (k + 1) hq σ ⁻¹'
        ((Subtype.val : skelCollar D k c → Skel D (k + 1)) '' (skelCollarPath D k hc ⁻¹' C)) =
        (Subtype.val : simplexCollar (k + 1) c → StdSimplex (k + 1)) '' (g ⁻¹' C) := by
      ext t; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hxC, hxt⟩
        have ht : t ∈ simplexCollar (k + 1) c := by
          change minCoord t ≤ c
          have hle : skelMinCoord D k x.1 ≤ c := x.2
          rwa [hxt, skelMinCoord_lift_top] at hle
        refine ⟨⟨t, ht⟩, ?_, rfl⟩
        have hpath : skelCollarPath D k hc x = g ⟨t, ht⟩ := by
          apply ContinuousMap.ext; intro s; apply Subtype.ext
          have hx_eq : x = ⟨skelLift D (k + 1) le_rfl σ t, by
            change skelMinCoord D k _ ≤ c; rw [skelMinCoord_lift_top]; exact ht⟩ := Subtype.ext hxt
          rw [hx_eq]
          exact skelCollarPath_lift_top D k hc σ ⟨t, ht⟩ _ s
        simpa [hpath] using hxC
      · rintro ⟨t, htC, rfl⟩
        have hx : skelLift D (k + 1) le_rfl σ t.1 ∈ skelCollar D k c := by
          change skelMinCoord D k _ ≤ c; rw [skelMinCoord_lift_top]; exact t.2
        refine ⟨⟨skelLift D (k + 1) le_rfl σ t.1, hx⟩, ?_, rfl⟩
        have hpath : skelCollarPath D k hc ⟨skelLift D (k + 1) le_rfl σ t.1, hx⟩ = g t := by
          apply ContinuousMap.ext; intro s; apply Subtype.ext
          exact skelCollarPath_lift_top D k hc σ t hx s
        simpa [hpath] using htC
    rw [heq]
    have hclosed : IsClosed (simplexCollar (k + 1) c) :=
      isClosed_le (continuous_minCoord (k + 1)) continuous_const
    exact hclosed.isClosedMap_subtype_val _ (hC.preimage g.continuous)

/-- Relative cohomology isomorphism `H^q(Skel D (k + 1), skelCollar D k c) → H^q(Skel D (k + 1), skelSub D k)`. -/
theorem relCohomology_skelCollar_bijective (D : DeltaSet) (k : ℕ) {c : NNReal}
    (hc : ((k + 2 : ℕ) : NNReal) * c < 1) (q : ℕ) :
    Function.Bijective
      (relCohomologyMap (A := skelSub D k) (B := skelCollar D k c)
        (ContinuousMap.id (Skel D (k + 1))) (skelSub_subset_skelCollar D k c) q) := by
  have hH_cont : Continuous (fun p : unitInterval × skelCollar D k c =>
      skelCollarPath D k hc p.2 p.1) :=
    continuous_eval.comp (((continuous_skelCollarPath D k hc).comp continuous_snd).prod_mk continuous_fst)
  have hH0 : ∀ x : skelCollar D k c, skelCollarPath D k hc x 0 = x := by
    intro x
    by_cases hx : x.1 ∈ skelSub D k
    · rw [skelCollarPath_of_mem_sub D k hc x hx]; rfl
    · have hdim : (normalForm D x.1.1).1 = k + 1 := by
        have hle : (normalForm D x.1.1).1 ≤ k + 1 := x.1.2
        have hnot : ¬ (normalForm D x.1.1).1 ≤ k := hx
        omega
      have hlift := lift_normalForm D x.1.1
      rcases hnf : normalForm D x.1.1 with ⟨d, σ, u⟩
      rw [hnf] at hdim hlift; dsimp only at hdim hlift; subst hdim
      have hu : u.1 ∈ simplexCollar (k + 1) c := by
        change minCoord u.1 ≤ c
        have hle : skelMinCoord D k x.1 ≤ c := x.2
        rwa [skelMinCoord_of_normalForm D k hnf] at hle
      have hx_eq : x = ⟨skelLift D (k + 1) le_rfl σ u.1, by
        change skelMinCoord D k _ ≤ c; rw [skelMinCoord_lift_top]; exact hu⟩ :=
        Subtype.ext (Subtype.ext hlift.symm)
      apply Subtype.ext
      rw [hx_eq, skelCollarPath_lift_top D k hc σ ⟨u.1, hu⟩ _ 0,
        collarDefRetract_zero (k + 1) c hc ⟨u.1, hu⟩]
  have hH1_mem : ∀ x : skelCollar D k c, (skelCollarPath D k hc x 1).1 ∈ skelSub D k := by
    intro x
    by_cases hx : x.1 ∈ skelSub D k
    · rw [skelCollarPath_of_mem_sub D k hc x hx]; exact hx
    · have hdim : (normalForm D x.1.1).1 = k + 1 := by
        have hle : (normalForm D x.1.1).1 ≤ k + 1 := x.1.2
        have hnot : ¬ (normalForm D x.1.1).1 ≤ k := hx
        omega
      have hlift := lift_normalForm D x.1.1
      rcases hnf : normalForm D x.1.1 with ⟨d, σ, u⟩
      rw [hnf] at hdim hlift; dsimp only at hdim hlift; subst hdim
      have hu : u.1 ∈ simplexCollar (k + 1) c := by
        change minCoord u.1 ≤ c
        have hle : skelMinCoord D k x.1 ≤ c := x.2
        rwa [skelMinCoord_of_normalForm D k hnf] at hle
      have hx_eq : x = ⟨skelLift D (k + 1) le_rfl σ u.1, by
        change skelMinCoord D k _ ≤ c; rw [skelMinCoord_lift_top]; exact hu⟩ :=
        Subtype.ext (Subtype.ext hlift.symm)
      rw [hx_eq, skelCollarPath_lift_top D k hc σ ⟨u.1, hu⟩ _ 1]
      exact skelLift_bdry_mem_sub D k σ (collarDefRetract_one_mem_bdry (k + 1) c hc ⟨u.1, hu⟩)
  let r : C(skelCollar D k c, skelSub D k) :=
    ⟨fun x => ⟨(skelCollarPath D k hc x 1).1, hH1_mem x⟩,
      (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prod_mk continuous_id))).subtype_mk _⟩
  let incl : C(skelSub D k, skelCollar D k c) :=
    restrictPairMap (ContinuousMap.id ↑(Skel D (k + 1))) (skelSub_subset_skelCollar D k c)
  have hret_eq : r.comp incl = ContinuousMap.id ↑(skelSub D k) := ContinuousMap.ext fun a => by
    apply Subtype.ext
    change (skelCollarPath D k hc (incl a) 1).1 = a.1
    rw [skelCollarPath_of_mem_sub D k hc (incl a) a.2]; rfl
  have hsec : ContinuousMap.Homotopy (ContinuousMap.id ↑(skelCollar D k c)) (incl.comp r) :=
    { toFun := fun p => skelCollarPath D k hc p.2 p.1
      continuous_toFun := hH_cont
      map_zero_left := hH0
      map_one_left := fun x => Subtype.ext rfl }
  let hhe : ContinuousMap.HomotopyEquiv ↑(skelSub D k) ↑(skelCollar D k c) :=
    { toFun := incl
      invFun := r
      left_inv := hret_eq ▸ ContinuousMap.Homotopic.refl _
      right_inv := ⟨hsec.symm⟩ }
  exact relCohomologyMap_bijective_of_subspace_equiv (skelSub_subset_skelCollar D k c)
    (fun m => bijective_cohomologyMap_of_homotopyEquiv
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle hhe m) q

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

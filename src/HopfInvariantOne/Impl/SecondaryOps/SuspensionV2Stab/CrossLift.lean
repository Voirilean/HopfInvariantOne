import HopfInvariantOne.Specs.SuspensionV2StabAux
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen

/-!
# Suspension–Cross-Product Lift Along `PinchedSusp X` (`M10K_B_LIFT`)

Proves `susp_cross_lift`: there exists a class `e ∈ H¹(PinchedCircle; ℤ₂)` such that for every
nonempty space `X`, `n ≥ 1`, and `x ∈ Hⁿ(X; ℤ₂)`, there is a class
`y ∈ H^{n+1}(PinchedSusp X; ℤ₂)` pulling back to `suspCohomMap n x` along `pinchedFromSusp X`
and to `(fst* x) ⌣ (snd* e)` along `pinchedFromProd X`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

open CategoryTheory
open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SuspensionV2StabAux
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SteenrodSquares.Adem

/-! ### Part 1: Basic cohomology & simplex connectedness helpers -/

private lemma exists_cocycle_rep {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    ∃ α : LinearMap.ker (coboundary X n), toCohomologyClass n α = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ α => exact ⟨α, rfl⟩

private lemma cohomologyMap_toCohomologyClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : LinearMap.ker (coboundary Y n)) :
    cohomologyMap f n (toCohomologyClass n φ) =
      toCohomologyClass n ⟨cochainPullback f n φ.1, by
        change coboundary X n (cochainPullback f n φ.1) = 0
        rw [coboundary_pullback, φ.2, map_zero]⟩ := by
  cases n <;> rfl

private lemma cupProduct_toCohomologyClass {X : Type} [TopologicalSpace X]
    (p q : ℕ) (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary X q)) :
    cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψ) =
      toCohomologyClass (p + q) ⟨cupCochain p q φ.1 ψ.1, by
        change coboundary X (p + q) (cupCochain p q φ.1 ψ.1) = 0
        rw [coboundary_cupCochain, φ.2, ψ.2]
        simp⟩ := by
  cases p <;> cases q <;> rfl

private lemma relToAbsMap_relCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (z : RelSingCohomology Y B k) :
    cohomologyMap f k (relToAbsMap Y B k z) =
      relToAbsMap X A k (relCohomologyMap f hf k z) := by
  cases k with
  | zero => rfl
  | succ k =>
    induction z using Submodule.Quotient.induction_on with
    | _ φ => rfl

private lemma relCohomologyMap_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (k : ℕ) (z : RelSingCohomology Z C k) :
    relCohomologyMap (g.comp f) (hg.comp hf) k z =
      relCohomologyMap f hf k (relCohomologyMap g hg k z) := by
  cases k with
  | zero => rfl
  | succ k =>
    induction z using Submodule.Quotient.induction_on with
    | _ φ => rfl

private lemma relCohomologyMap_id {X : Type} [TopologicalSpace X] {A : Set X}
    (k : ℕ) (z : RelSingCohomology X A k) :
    relCohomologyMap (ContinuousMap.id X) (fun _ hx => hx) k z = z := by
  cases k with
  | zero => rfl
  | succ k =>
    induction z using Submodule.Quotient.induction_on with
    | _ φ => rfl

private lemma relCohomologyMap_bijective_of_set_eq {Y : Type} [TopologicalSpace Y]
    {S₁ S₂ B : Set Y} (hS : S₁ = S₂) (k : ℕ)
    (hbij : Function.Bijective
      (relCohomologyMap (X := ↥S₁) (Y := Y)
        (A := { x : ↥S₁ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₁) (fun _ hx => hx) k)) :
    Function.Bijective
      (relCohomologyMap (X := ↥S₂) (Y := Y)
        (A := { x : ↥S₂ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₂) (fun _ hx => hx) k) := by
  subst hS; exact hbij

private lemma connectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (u : SingCohomology B k) :
    relCohomologyMap f hf (k + 1) (connectingMap Y B k u) =
      connectingMap X A k
        (cohomologyMap (⟨fun a => ⟨f a.1, hf a.2⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(A, B)) k u) := by
  rcases exists_cocycle_rep k u with ⟨ψ, rfl⟩
  let fA : C(A, B) := ⟨fun a => ⟨f a.1, hf a.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomm : f.comp (subtypeIncl A) = (subtypeIncl B).comp fA := by ext a; rfl
  have hmk : connectingMap Y B k (toCohomologyClass k ψ) =
      Submodule.Quotient.mk (connectingCocycle Y B k ψ) := by
    cases k <;> rfl
  rw [hmk, cohomologyMap_toCohomologyClass]
  let β : SingCochain X k := cochainPullback f k (extendCochain Y B k ψ.1)
  have hβ : cochainPullback (subtypeIncl A) k β = cochainPullback fA k ψ.1 := by
    ext σ
    change extendCochain Y B k ψ.1 ((f.comp (subtypeIncl A)).comp σ) = ψ.1 (fA.comp σ)
    rw [hcomm]
    have hpb := congrFun (pullback_extendCochain Y B k ψ.1) (fA.comp σ)
    simpa [cochainPullback, ContinuousMap.comp_assoc] using hpb
  have hrel : coboundary X k β ∈ RelSingCochain X A (k + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ,
      coboundary_pullback, ψ.2, map_zero]
  have hcocyc : relCoboundary X A (k + 1) ⟨coboundary X k β, hrel⟩ = 0 := by
    apply Subtype.ext
    change ((coboundary X (k + 1)).comp (coboundary X k)) β = 0
    rw [coboundary_comp_coboundary, LinearMap.zero_apply]
  rw [connectingMap_toCohomologyClass_eq_of_lift X A k _ β hβ hrel hcocyc]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1

private noncomputable def stdSimplexPt (m : ℕ) : StdSimplex m :=
  ⟨fun i : Fin (m + 1) => if i = 0 then 1 else 0, by
    change ∑ i : Fin (m + 1), (if i = (0 : Fin (m + 1)) then (1 : NNReal) else 0) = 1
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma stdSimplex_pathConnected (m : ℕ) : PathConnectedSpace (StdSimplex m) := by
  let v0 : StdSimplex m := stdSimplexPt m
  have hjoin : ∀ y : StdSimplex m, Joined v0 y := fun y => ⟨{
    toFun := fun t =>
      ⟨fun i => Real.toNNReal (1 - (t : ℝ)) * v0.1 i + Real.toNNReal (t : ℝ) * y.1 i, by
        have hv0 : ∑ i : Fin (m + 1), v0.1 i = 1 := v0.2
        have hy : ∑ i : Fin (m + 1), y.1 i = 1 := y.2
        change ∑ i : Fin (m + 1),
          (Real.toNNReal (1 - (t : ℝ)) * v0.1 i + Real.toNNReal (t : ℝ) * y.1 i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv0, hy, mul_one, mul_one]
        apply NNReal.eq
        push_cast
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr t.2.2), Real.coe_toNNReal _ t.2.1]
        ring⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have h1 : Continuous (fun t : unitInterval => Real.toNNReal (1 - (t : ℝ))) :=
        continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
      have h2 : Continuous (fun t : unitInterval => Real.toNNReal (t : ℝ)) :=
        continuous_real_toNNReal.comp continuous_subtype_val
      exact (h1.mul continuous_const).add (h2.mul continuous_const)
    source' := by
      apply Subtype.ext; ext i; simp
    target' := by
      apply Subtype.ext; ext i; simp
  }⟩
  exact ⟨⟨v0⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

private lemma stdSimplex_dichotomy {m : ℕ} (h : C(StdSimplex m, ℝ))
    (hsplit : ∀ s : StdSimplex m, h s < 2 / 3 ∨ 3 / 4 < h s) :
    (∀ s : StdSimplex m, h s < 2 / 3) ∨ (∀ s : StdSimplex m, 3 / 4 < h s) := by
  haveI : PathConnectedSpace (StdSimplex m) := stdSimplex_pathConnected m
  haveI : PreconnectedSpace (StdSimplex m) := inferInstance
  let S₁ : Set (StdSimplex m) := { s | h s < 2 / 3 }
  let S₂ : Set (StdSimplex m) := { s | 3 / 4 < h s }
  have hU₁ : IsOpen S₁ := isOpen_lt h.continuous continuous_const
  have hU₂ : IsOpen S₂ := isOpen_lt continuous_const h.continuous
  have hcov : (Set.univ : Set (StdSimplex m)) ⊆ S₁ ∪ S₂ := fun s _ => hsplit s
  have hdisj : (Set.univ ∩ (S₁ ∩ S₂)).Nonempty → False := by
    rintro ⟨s, _, h1, h2⟩; change h s < 2 / 3 at h1; change 3 / 4 < h s at h2; linarith
  by_cases h1 : (Set.univ ∩ S₁).Nonempty
  · left
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨s, hs⟩
    have h2 : (Set.univ ∩ S₂).Nonempty := ⟨s, trivial, (hsplit s).resolve_left (not_lt.mpr hs)⟩
    exact hdisj (isPreconnected_univ _ _ hU₁ hU₂ hcov h1 h2)
  · right
    intro s
    exact (hsplit s).resolve_left (fun hs => h1 ⟨s, trivial, hs⟩)

/-! ### Part 2: `PinchedSusp` open sets and open-cylinder homeomorphisms -/

private def OpenI : Set unitInterval :=
  { t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1 }

private lemma isOpen_openI : IsOpen OpenI :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private lemma mem_openI_iff (t : unitInterval) : t ∈ OpenI ↔ ¬(t = 0 ∨ t = 1) := by
  constructor
  · rintro ⟨h0, h1⟩ (rfl | rfl)
    · norm_num at h0
    · norm_num at h1
  · intro h
    push_neg at h
    rcases h with ⟨h0, h1⟩
    exact ⟨lt_of_le_of_ne t.2.1 (fun heq => h0 (Subtype.ext heq.symm)),
           lt_of_le_of_ne t.2.2 (fun heq => h1 (Subtype.ext heq))⟩

private def pinchedPoleSet (X : Type) [TopologicalSpace X] : Set (PinchedSusp X) :=
  { z | ∀ q : X × unitInterval, Quot.mk (PinchedRel X) q = z → q.2 = 0 ∨ q.2 = 1 }

private def pinchedOpen (X : Type) [TopologicalSpace X] : Set (PinchedSusp X) :=
  (pinchedPoleSet X)ᶜ

private def pinchedNearPole (X : Type) [TopologicalSpace X] : Set (PinchedSusp X) :=
  { z | ∀ q : X × unitInterval, Quot.mk (PinchedRel X) q = z →
    (q.2 : ℝ) < 2 / 3 ∨ 3 / 4 < (q.2 : ℝ) }

private lemma preimage_pinchedPoleSet (X : Type) [TopologicalSpace X] :
    (Quot.mk (PinchedRel X)) ⁻¹' pinchedPoleSet X =
      Set.univ ×ˢ ({0, 1} : Set unitInterval) := by
  ext ⟨x, t⟩
  simp only [Set.mem_preimage, pinchedPoleSet, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ,
    true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h; exact h (x, t) rfl
  · intro ht q hq
    exact (pinchedRel_pole_iff (Quot.eqvGen_exact hq)).mpr ht

private lemma isClosed_pinchedPoleSet (X : Type) [TopologicalSpace X] :
    IsClosed (pinchedPoleSet X) := by
  rw [← isOpen_compl_iff, isOpen_coinduced, Set.preimage_compl, preimage_pinchedPoleSet]
  exact (isClosed_univ.prod (isClosed_singleton.union isClosed_singleton)).isOpen_compl

private lemma isOpen_pinchedOpen (X : Type) [TopologicalSpace X] :
    IsOpen (pinchedOpen X) :=
  (isClosed_pinchedPoleSet X).isOpen_compl

private lemma preimage_pinchedNearPole (X : Type) [TopologicalSpace X] :
    (Quot.mk (PinchedRel X)) ⁻¹' pinchedNearPole X =
      Set.univ ×ˢ { t : unitInterval | (t : ℝ) < 2 / 3 ∨ 3 / 4 < (t : ℝ) } := by
  ext ⟨x, t⟩
  simp only [Set.mem_preimage, pinchedNearPole, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ,
    true_and]
  constructor
  · intro h; exact h (x, t) rfl
  · intro ht q hq
    by_cases h01 : q.2 = 0 ∨ q.2 = 1
    · rcases h01 with h0 | h1
      · left; rw [h0]; norm_num
      · right; rw [h1]; norm_num
    · have heq := pinched_mk_eq_of_open h01 hq
      rw [congrArg Prod.snd heq]; exact ht

private lemma isOpen_pinchedNearPole (X : Type) [TopologicalSpace X] :
    IsOpen (pinchedNearPole X) := by
  rw [isOpen_coinduced, preimage_pinchedNearPole]
  exact isOpen_univ.prod
    ((isOpen_lt continuous_subtype_val continuous_const).union
      (isOpen_lt continuous_const continuous_subtype_val))

private lemma pinchedPoleSet_subset_pinchedNearPole (X : Type) [TopologicalSpace X] :
    pinchedPoleSet X ⊆ pinchedNearPole X := by
  intro z hz q hq
  rcases hz q hq with h0 | h1
  · left; rw [h0]; norm_num
  · right; rw [h1]; norm_num

private lemma pinchedOpen_excision_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(pinchedOpen X)) (Y := PinchedSusp X)
        (A := { z : ↥(pinchedOpen X) | z.1 ∈ pinchedNearPole X })
        (B := pinchedNearPole X)
        (subtypeIncl (pinchedOpen X)) (fun _ hx => hx) k) := by
  have hcl : closure (pinchedPoleSet X) ⊆ interior (pinchedNearPole X) := by
    rw [(isClosed_pinchedPoleSet X).closure_eq, (isOpen_pinchedNearPole X).interior_eq]
    exact pinchedPoleSet_subset_pinchedNearPole X
  exact bundle.excision (pinchedPoleSet X) (pinchedNearPole X) hcl k

private noncomputable def pinchedOpenEquiv (X : Type) [TopologicalSpace X] :
    (X × ↥OpenI) ≃ₜ ↥(pinchedOpen X) := by
  let fwd : X × ↥OpenI → ↥(pinchedOpen X) := fun p =>
    ⟨Quot.mk (PinchedRel X) (p.1, p.2.1), by
      intro hpole
      exact (mem_openI_iff p.2.1).mp p.2.2 (hpole (p.1, p.2.1) rfl)⟩
  have hfwd_cont : Continuous fwd :=
    (continuous_quot_mk.comp (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h
      have hmk : Quot.mk (PinchedRel X) (x₁, t₁.1) = Quot.mk (PinchedRel X) (x₂, t₂.1) :=
        congrArg Subtype.val h
      have heq := pinched_mk_eq_of_open ((mem_openI_iff t₁.1).mp t₁.2) hmk
      have h1 : x₁ = x₂ := congrArg Prod.fst heq
      have h2 : t₁.1 = t₂.1 := congrArg Prod.snd heq
      exact Prod.ext h1 (Subtype.ext h2)
    · intro ⟨z, hz⟩
      rcases Quot.exists_rep z with ⟨⟨x, t⟩, rfl⟩
      have ht : t ∈ OpenI := (mem_openI_iff t).mpr (fun h01 =>
        hz (fun q hq => (pinchedRel_pole_iff (Quot.eqvGen_exact hq)).mpr h01))
      exact ⟨(x, ⟨t, ht⟩), rfl⟩
  have hfwd_open : IsOpenMap fwd := by
    intro W hW
    rw [(isOpen_pinchedOpen X).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    rw [isOpen_coinduced]
    have hpre : (Quot.mk (PinchedRel X)) ⁻¹' (Subtype.val '' (fwd '' W)) =
        (Prod.map id Subtype.val) '' W := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨_, ⟨⟨x', ⟨t', ht'⟩⟩, hmem, rfl⟩, hmk⟩
        have heq := pinched_mk_eq_of_open ((mem_openI_iff t').mp ht') hmk
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨(x', ⟨t', ht'⟩), hmem, rfl⟩
      · rintro ⟨⟨x', ⟨t', ht'⟩⟩, hmem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨fwd (x', ⟨t', ht'⟩), ⟨(x', ⟨t', ht'⟩), hmem, rfl⟩, rfl⟩
    rw [hpre]
    exact (IsOpenMap.prodMap IsOpenMap.id isOpen_openI.isOpenEmbedding_subtypeVal.isOpenMap) W hW
  exact (Equiv.ofBijective fwd hfwd_bij).toHomeomorphOfIsInducing
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hfwd_cont hfwd_bij.1 hfwd_open).isInducing

private def prodPoleSet (X : Type) [TopologicalSpace X] : Set (X × PinchedCircle) :=
  Set.univ ×ˢ pinchedPoleSet PUnit

private def prodOpen (X : Type) [TopologicalSpace X] : Set (X × PinchedCircle) :=
  (prodPoleSet X)ᶜ

private def prodNearPole (X : Type) [TopologicalSpace X] : Set (X × PinchedCircle) :=
  Set.univ ×ˢ pinchedNearPole PUnit

private lemma prodOpen_excision_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(prodOpen X)) (Y := X × PinchedCircle)
        (A := { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X })
        (B := prodNearPole X)
        (subtypeIncl (prodOpen X)) (fun _ hx => hx) k) := by
  have hcl : closure (prodPoleSet X) ⊆ interior (prodNearPole X) := by
    change closure (Set.univ ×ˢ pinchedPoleSet PUnit) ⊆ interior (Set.univ ×ˢ pinchedNearPole PUnit)
    rw [(isClosed_univ.prod (isClosed_pinchedPoleSet PUnit)).closure_eq,
      (isOpen_univ.prod (isOpen_pinchedNearPole PUnit)).interior_eq]
    exact Set.prod_mono Set.Subset.rfl (pinchedPoleSet_subset_pinchedNearPole PUnit)
  exact bundle.excision (prodPoleSet X) (prodNearPole X) hcl k

private lemma pinchedFromProd_mapsTo_nearPole (X : Type) [TopologicalSpace X] :
    Set.MapsTo (pinchedFromProd X) (prodNearPole X) (pinchedNearPole X) := by
  rintro ⟨x, c⟩ ⟨_, hc⟩
  refine Quot.inductionOn c (fun q hq => ?_) hc
  intro ⟨x', t'⟩ hmk
  have hqt : (q.2 : ℝ) < 2 / 3 ∨ 3 / 4 < (q.2 : ℝ) := hq q rfl
  by_cases h01 : t' = 0 ∨ t' = 1
  · rcases h01 with rfl | rfl
    · left; norm_num
    · right; norm_num
  · have heq := pinched_mk_eq_of_open h01 hmk
    rw [congrArg Prod.snd heq]; exact hqt

private noncomputable def prodOpenToPinchedOpen (X : Type) [TopologicalSpace X] :
    ↥(prodOpen X) ≃ₜ ↥(pinchedOpen X) :=
  let e1 : ↥(prodOpen X) ≃ₜ X × ↥(pinchedOpen PUnit) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, fun hc => p.2 ⟨trivial, hc⟩⟩⟩
      invFun := fun q => ⟨(q.1, q.2.1), fun h => q.2.2 h.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prod_mk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let e2 : X × ↥(pinchedOpen PUnit) ≃ₜ X × ↥OpenI :=
    { toFun := fun q => (q.1, ((pinchedOpenEquiv PUnit).symm q.2).2)
      invFun := fun r => (r.1, pinchedOpenEquiv PUnit (PUnit.unit, r.2))
      left_inv := fun ⟨x, c⟩ => by
        dsimp only
        congr 1
        have h : ((pinchedOpenEquiv PUnit).symm c) = (PUnit.unit, ((pinchedOpenEquiv PUnit).symm c).2) :=
          Prod.ext rfl rfl
        rw [← h, Homeomorph.apply_symm_apply]
      right_inv := fun ⟨x, t⟩ => by
        dsimp only
        congr 1
        simp [Homeomorph.symm_apply_apply]
      continuous_toFun :=
        continuous_fst.prod_mk (continuous_snd.comp ((pinchedOpenEquiv PUnit).symm.continuous.comp continuous_snd))
      continuous_invFun :=
        continuous_fst.prod_mk
          ((pinchedOpenEquiv PUnit).continuous.comp (continuous_const.prod_mk continuous_snd)) }
  (e1.trans e2).trans (pinchedOpenEquiv X)

private lemma prodOpenToPinchedOpen_eq (X : Type) [TopologicalSpace X] (p : ↥(prodOpen X)) :
    (prodOpenToPinchedOpen X p).1 = pinchedFromProd X p.1 := by
  rcases p with ⟨⟨x, c⟩, hp⟩
  have hc : c ∈ pinchedOpen PUnit := fun h => hp ⟨trivial, h⟩
  set r := (pinchedOpenEquiv PUnit).symm ⟨c, hc⟩
  have hr : pinchedOpenEquiv PUnit r = ⟨c, hc⟩ := Homeomorph.apply_symm_apply _ _
  have hc_eq : c = Quot.mk (PinchedRel PUnit) (PUnit.unit, r.2.1) := by
    have := congrArg Subtype.val hr
    exact this.symm
  change Quot.mk (PinchedRel X) (x, r.2.1) = pinchedFromProd X (x, c)
  rw [hc_eq]
  rfl

private lemma prodOpenToPinchedOpen_mapsTo (X : Type) [TopologicalSpace X] :
    Set.MapsTo (prodOpenToPinchedOpen X : C(↥(prodOpen X), ↥(pinchedOpen X)))
      { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X }
      { z : ↥(pinchedOpen X) | z.1 ∈ pinchedNearPole X } := by
  intro p hp
  change (prodOpenToPinchedOpen X p).1 ∈ pinchedNearPole X
  rw [prodOpenToPinchedOpen_eq]
  exact pinchedFromProd_mapsTo_nearPole X hp

private lemma prodOpenToPinchedOpen_symm_mapsTo (X : Type) [TopologicalSpace X] :
    Set.MapsTo ((prodOpenToPinchedOpen X).symm : C(↥(pinchedOpen X), ↥(prodOpen X)))
      { z : ↥(pinchedOpen X) | z.1 ∈ pinchedNearPole X }
      { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X } := by
  intro z hz
  set p := (prodOpenToPinchedOpen X).symm z
  have hval : z.1 = pinchedFromProd X p.1 := by
    have h1 := prodOpenToPinchedOpen_eq X p
    have h2 : prodOpenToPinchedOpen X p = z := Homeomorph.apply_symm_apply _ z
    rw [h2] at h1
    exact h1
  change p.1 ∈ prodNearPole X
  rcases hp : p.1 with ⟨x, c⟩
  rw [hp] at hval
  refine ⟨trivial, ?_⟩
  intro ⟨_, t⟩ hqt
  have hmk : Quot.mk (PinchedRel X) (x, t) = z.1 := by
    rw [hval]
    change pinchedFromProd X (x, Quot.mk (PinchedRel PUnit) (PUnit.unit, t)) = pinchedFromProd X (x, c)
    rw [hqt]
  exact hz (x, t) hmk

private lemma relCohomologyMap_pinchedFromProd_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) k) := by
  let excProd := prodOpen_excision_bijective X k
  let excPinched := pinchedOpen_excision_bijective X k
  let fH : C(↥(prodOpen X), ↥(pinchedOpen X)) := prodOpenToPinchedOpen X
  let gH : C(↥(pinchedOpen X), ↥(prodOpen X)) := (prodOpenToPinchedOpen X).symm
  have hfH_maps : Set.MapsTo fH
      { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X }
      { z : ↥(pinchedOpen X) | z.1 ∈ pinchedNearPole X } := prodOpenToPinchedOpen_mapsTo X
  have hgH_maps : Set.MapsTo gH
      { z : ↥(pinchedOpen X) | z.1 ∈ pinchedNearPole X }
      { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X } := prodOpenToPinchedOpen_symm_mapsTo X
  have hhomeo : Function.Bijective (relCohomologyMap fH hfH_maps k) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨relCohomologyMap gH hgH_maps k, ?_, ?_⟩
    · intro u
      rw [← relCohomologyMap_comp]
      have hid : fH.comp gH = ContinuousMap.id _ :=
        ContinuousMap.ext fun z => (prodOpenToPinchedOpen X).apply_symm_apply z
      rw [relCohomologyMap_congr hid _ (fun _ hx => hx) k, relCohomologyMap_id]
    · intro u
      rw [← relCohomologyMap_comp]
      have hid : gH.comp fH = ContinuousMap.id _ :=
        ContinuousMap.ext fun p => (prodOpenToPinchedOpen X).symm_apply_apply p
      rw [relCohomologyMap_congr hid _ (fun _ hx => hx) k, relCohomologyMap_id]
  have hcomm : ∀ u : RelSingCohomology (PinchedSusp X) (pinchedNearPole X) k,
      relCohomologyMap (subtypeIncl (prodOpen X)) (fun _ hx => hx) k
        (relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) k u) =
      relCohomologyMap fH hfH_maps k
        (relCohomologyMap (subtypeIncl (pinchedOpen X)) (fun _ hx => hx) k u) := by
    intro u
    have h1 := relCohomologyMap_comp (g := pinchedFromProd X) (hg := pinchedFromProd_mapsTo_nearPole X)
      (f := subtypeIncl (prodOpen X)) (hf := fun _ hx => hx) (k := k) (z := u)
    have h2 := relCohomologyMap_comp (g := subtypeIncl (pinchedOpen X)) (hg := fun _ hx => hx)
      (f := fH) (hf := hfH_maps) (k := k) (z := u)
    have hmap : (pinchedFromProd X).comp (subtypeIncl (prodOpen X)) =
        (subtypeIncl (pinchedOpen X)).comp fH :=
      ContinuousMap.ext fun p => (prodOpenToPinchedOpen_eq X p).symm
    have h3 := congrArg (fun φ => φ u) (relCohomologyMap_congr hmap
      (fun _ hp => pinchedFromProd_mapsTo_nearPole X hp)
      (fun _ hp => hfH_maps hp) k)
    exact h1.symm.trans (h3.trans h2)
  have hcomp_bij : Function.Bijective
      ((relCohomologyMap (subtypeIncl (prodOpen X)) (fun _ hx => hx) k).comp
        (relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) k)) := by
    have heq :
        ((relCohomologyMap (subtypeIncl (prodOpen X)) (fun _ hx => hx) k).comp
          (relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) k) :
          RelSingCohomology (PinchedSusp X) (pinchedNearPole X) k → _) =
        (relCohomologyMap fH hfH_maps k) ∘
        (relCohomologyMap (subtypeIncl (pinchedOpen X)) (fun _ hx => hx) k) := by
      ext u; exact hcomm u
    rw [heq]
    exact hhomeo.comp excPinched
  exact (Function.Bijective.of_comp_iff' excProd _).mp hcomp_bij

/-! ### Part 3: The generator `e ∈ H¹(PinchedCircle; ℤ₂)` -/

private noncomputable def circleOpenHeight : C(↥(pinchedOpen PUnit), ℝ) :=
  ⟨fun z => (((pinchedOpenEquiv PUnit).symm z).2.1 : ℝ),
   continuous_subtype_val.comp
     (continuous_subtype_val.comp
       (continuous_snd.comp (pinchedOpenEquiv PUnit).symm.continuous))⟩

private noncomputable def circleStepCochain : SingCochain ↥(pinchedOpen PUnit) 0 :=
  fun σ => if circleOpenHeight (σ (stdSimplexPt 0)) < 2 / 3 then (1 : ZMod 2) else 0

private lemma coboundary_circleStepCochain_rel :
    coboundary ↥(pinchedOpen PUnit) 0 circleStepCochain ∈
      RelSingCochain ↥(pinchedOpen PUnit)
        { z : ↥(pinchedOpen PUnit) | z.1 ∈ pinchedNearPole PUnit } 1 := by
  intro σ hσ
  have hsplit : ∀ s : StdSimplex 1,
      circleOpenHeight.comp σ s < 2 / 3 ∨ 3 / 4 < circleOpenHeight.comp σ s := by
    intro s
    have hmem : (σ s).1 ∈ pinchedNearPole PUnit := hσ ⟨s, rfl⟩
    set r := (pinchedOpenEquiv PUnit).symm (σ s)
    have hr : Quot.mk (PinchedRel PUnit) (PUnit.unit, r.2.1) = (σ s).1 :=
      congrArg Subtype.val (Homeomorph.apply_symm_apply (pinchedOpenEquiv PUnit) (σ s))
    exact hmem (PUnit.unit, r.2.1) hr
  change ∑ i : Fin 2, circleStepCochain (σ.comp (faceMap i)) = 0
  rw [Fin.sum_univ_two]
  rcases stdSimplex_dichotomy (circleOpenHeight.comp σ) hsplit with hlt | hgt
  · have h0 := hlt (faceMap (0 : Fin 2) (stdSimplexPt 0))
    have h1 := hlt (faceMap (1 : Fin 2) (stdSimplexPt 0))
    simp only [circleStepCochain, ContinuousMap.comp_apply] at h0 h1 ⊢
    rw [if_pos h0, if_pos h1]
    exact CharTwo.add_self_eq_zero 1
  · have h0 : ¬ (circleOpenHeight (σ (faceMap (0 : Fin 2) (stdSimplexPt 0))) < 2 / 3) := by
      have := hgt (faceMap (0 : Fin 2) (stdSimplexPt 0)); simp only [ContinuousMap.comp_apply] at this; linarith
    have h1 : ¬ (circleOpenHeight (σ (faceMap (1 : Fin 2) (stdSimplexPt 0))) < 2 / 3) := by
      have := hgt (faceMap (1 : Fin 2) (stdSimplexPt 0)); simp only [ContinuousMap.comp_apply] at this; linarith
    simp only [circleStepCochain, ContinuousMap.comp_apply]
    rw [if_neg h0, if_neg h1, add_zero]

private noncomputable def circleOpenGen :
    RelSingCohomology ↥(pinchedOpen PUnit)
      { z : ↥(pinchedOpen PUnit) | z.1 ∈ pinchedNearPole PUnit } 1 :=
  Submodule.Quotient.mk ⟨⟨coboundary ↥(pinchedOpen PUnit) 0 circleStepCochain,
      coboundary_circleStepCochain_rel⟩, by
    apply Subtype.ext
    change ((coboundary ↥(pinchedOpen PUnit) 1).comp (coboundary ↥(pinchedOpen PUnit) 0))
      circleStepCochain = 0
    rw [coboundary_comp_coboundary]; rfl⟩

private noncomputable def circleRelEquiv :
    RelSingCohomology PinchedCircle (pinchedNearPole PUnit) 1 ≃ₗ[ZMod 2]
      RelSingCohomology ↥(pinchedOpen PUnit)
        { z : ↥(pinchedOpen PUnit) | z.1 ∈ pinchedNearPole PUnit } 1 :=
  LinearEquiv.ofBijective
    (relCohomologyMap (subtypeIncl (pinchedOpen PUnit)) (fun _ hx => hx) 1)
    (pinchedOpen_excision_bijective PUnit 1)

private noncomputable def circleRelGen :
    RelSingCohomology PinchedCircle (pinchedNearPole PUnit) 1 :=
  circleRelEquiv.symm circleOpenGen

private noncomputable def circleGen : SingCohomology PinchedCircle 1 :=
  relToAbsMap PinchedCircle (pinchedNearPole PUnit) 1 circleRelGen

/-! ### Part 4: Identifying `suspCohomMap` locally -/

private lemma suspRel_snd_eq {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b) :
    a.2 = b.2 := by
  induction h with
  | rel _ _ hr => cases hr <;> rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma suspRel_eq_of_open {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b)
    (h0 : 0 < (a.2 : ℝ)) (h1 : (a.2 : ℝ) < 1) : a = b := by
  induction h with
  | rel x y hr =>
    cases hr with
    | zero _ _ => simp at h0
    | one _ _ => simp at h1
  | refl _ => rfl
  | symm x y hxy ih =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih1 h0 h1).trans (ih2 (ht ▸ h0) (ht ▸ h1))

private lemma quot_mk_eq_of_open {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) : x₁ = x₂ ∧ t₁ = t₂ := by
  have hp := suspRel_eq_of_open (Quot.eqvGen_exact h) h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private def suspBandLocal (X : Type*) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | (z : Suspension X) ∈ suspOpenLower X }

private lemma suspBandLocal_exists_rep {X : Type} [TopologicalSpace X]
    (z : ↥(suspBandLocal X)) :
    ∃ x : X, ∃ t : unitInterval,
      1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = z.1.1 := by
  rcases Quot.exists_rep z.1.1 with ⟨⟨x, t⟩, hxt⟩
  have h1 : (1 / 3 : ℝ) < (t : ℝ) := by
    have hz : (1 / 3 : ℝ) < suspHeight z.1.1 := z.1.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  have h2 : (t : ℝ) < (2 / 3 : ℝ) := by
    have hz : suspHeight z.1.1 < (2 / 3 : ℝ) := z.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  exact ⟨x, t, h1, h2, hxt⟩

private noncomputable def suspEqProjFunLocal (X : Type) [TopologicalSpace X]
    (z : ↥(suspBandLocal X)) : X :=
  (suspBandLocal_exists_rep z).choose

private lemma suspEqProjFunLocal_mk {X : Type} [TopologicalSpace X]
    (z : ↥(suspBandLocal X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFunLocal X z = x := by
  have hspec := (suspBandLocal_exists_rep z).choose_spec
  rcases hspec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFunLocal X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_open heq (by linarith) (by linarith)).1

private noncomputable def suspEqProjLocal (X : Type) [TopologicalSpace X] :
    C(↥(suspBandLocal X), X) where
  toFun := suspEqProjFunLocal X
  continuous_toFun := by
    rw [continuous_def]
    intro O hO
    let S_O : Set (Suspension X) :=
      { w | ∃ x ∈ O, ∃ t : unitInterval,
        1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = w }
    have hS_open : IsOpen S_O := by
      rw [isOpen_coinduced]
      have hpre : (Quot.mk (SuspRel (X := X))) ⁻¹' S_O =
          O ×ˢ { t : unitInterval | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · rintro ⟨x', hx', t', h1', h2', hmk⟩
          have hpair := quot_mk_eq_of_open hmk (by linarith) (by linarith)
          rw [← hpair.1, ← hpair.2]; exact ⟨hx', h1', h2'⟩
        · rintro ⟨hx, h1, h2⟩; exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      exact hO.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const))
    have hpre_eq : suspEqProjFunLocal X ⁻¹' O =
        (fun z : ↥(suspBandLocal X) => z.1.1) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hzO
        rcases suspBandLocal_exists_rep z with ⟨x, t, h1, h2, hmk⟩
        have hx : suspEqProjFunLocal X z = x := suspEqProjFunLocal_mk z x t h1 h2 hmk
        rw [hx] at hzO; exact ⟨x, hzO, t, h1, h2, hmk⟩
      · rintro ⟨x, hxO, t, h1, h2, hmk⟩
        rw [suspEqProjFunLocal_mk z x t h1 h2 hmk]; exact hxO
    rw [hpre_eq]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

private lemma suspOpenUpper_excision_bijective_local (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
        (A := suspBandLocal X) (B := suspOpenLower X)
        (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k) := by
  let U : Set (Suspension X) := (suspOpenUpper X)ᶜ
  have hcl : closure U ⊆ interior (suspOpenLower X) := by
    rw [(isOpen_suspOpenUpper X).isClosed_compl.closure_eq,
      (isOpen_suspOpenLower X).interior_eq]
    intro z hz
    change ¬ (1 / 3 < suspHeight z) at hz
    change suspHeight z < 2 / 3
    linarith
  exact relCohomologyMap_bijective_of_set_eq (compl_compl (suspOpenUpper X)) k
    (bundle.excision U (suspOpenLower X) hcl k)

private noncomputable def suspExcisionEquivLocal (X : Type) [TopologicalSpace X] (k : ℕ) :
    RelSingCohomology (Suspension X) (suspOpenLower X) k ≃ₗ[ZMod 2]
      RelSingCohomology ↥(suspOpenUpper X) (suspBandLocal X) k :=
  LinearEquiv.ofBijective
    (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
      (A := suspBandLocal X) (B := suspOpenLower X)
      (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k)
    (suspOpenUpper_excision_bijective_local X k)

private lemma suspCohomMap_eq_local {X : Type} [TopologicalSpace X] (k : ℕ) :
    suspCohomMap (X := X) k =
      (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)).comp
        ((suspExcisionEquivLocal X (k + 1)).symm.toLinearMap.comp
          ((connectingMap ↥(suspOpenUpper X) (suspBandLocal X) k).comp
            (cohomologyMap (suspEqProjLocal X) k))) := rfl

/-! ### Part 5: Main theorem `susp_cross_lift` -/

private lemma pinchedFromSusp_mapsTo_lower (X : Type) [TopologicalSpace X] :
    Set.MapsTo (pinchedFromSusp X) (suspOpenLower X) (pinchedNearPole X) := by
  intro z hz
  rcases Quot.exists_rep z with ⟨⟨x, t⟩, rfl⟩
  have ht : (t : ℝ) < 2 / 3 := hz
  intro q hq
  by_cases h01 : q.2 = 0 ∨ q.2 = 1
  · rcases h01 with h0 | h1
    · left; rw [h0]; norm_num
    · right; rw [h1]; norm_num
  · have heq := pinched_mk_eq_of_open h01 hq
    left; rw [congrArg Prod.snd heq]; exact ht

private def upperNearPole (X : Type) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | suspHeight z.1 < 2 / 3 ∨ 3 / 4 < suspHeight z.1 }

private def upperNoPole (X : Type) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | suspHeight z.1 < 1 }

private lemma upperNoPole_excision_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(upperNoPole X)) (Y := ↥(suspOpenUpper X))
        (A := { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X })
        (B := upperNearPole X)
        (subtypeIncl (upperNoPole X)) (fun _ hx => hx) k) := by
  let U : Set ↥(suspOpenUpper X) := (upperNoPole X)ᶜ
  have hU_closed : IsClosed U :=
    (isOpen_lt (suspHeight.continuous.comp continuous_subtype_val) continuous_const).isClosed_compl
  have hB_open : IsOpen (upperNearPole X) :=
    (isOpen_lt (suspHeight.continuous.comp continuous_subtype_val) continuous_const).union
      (isOpen_lt continuous_const (suspHeight.continuous.comp continuous_subtype_val))
  have hcl : closure U ⊆ interior (upperNearPole X) := by
    rw [hU_closed.closure_eq, hB_open.interior_eq]
    intro z hz
    change ¬ (suspHeight z.1 < 1) at hz
    right; linarith
  exact relCohomologyMap_bijective_of_set_eq (compl_compl (upperNoPole X)) k
    (bundle.excision U (upperNearPole X) hcl k)

private lemma pinchedFromSusp_upper_mapsTo (X : Type) [TopologicalSpace X] :
    Set.MapsTo ((pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)))
      (upperNearPole X) (pinchedNearPole X) := by
  intro z hz
  rcases Quot.exists_rep z.1 with ⟨⟨x, t⟩, hxt⟩
  have ht : (t : ℝ) < 2 / 3 ∨ 3 / 4 < (t : ℝ) := by
    change suspHeight z.1 < 2 / 3 ∨ 3 / 4 < suspHeight z.1 at hz
    rw [← hxt, suspHeight_mk] at hz; exact hz
  intro q hq
  change Quot.mk (PinchedRel X) q = pinchedFromSusp X z.1 at hq
  rw [← hxt] at hq
  by_cases h01 : q.2 = 0 ∨ q.2 = 1
  · rcases h01 with h0 | h1
    · left; rw [h0]; norm_num
    · right; rw [h1]; norm_num
  · have heq := pinched_mk_eq_of_open h01 hq
    rw [congrArg Prod.snd heq]; exact ht

set_option maxHeartbeats 800000 in
theorem susp_cross_lift :
    ∃ e : SingCohomology PinchedCircle 1,
      ∀ {X : Type} [TopologicalSpace X], Nonempty X →
        ∀ (n : ℕ), 1 ≤ n → ∀ (x : SingCohomology X n),
          ∃ y : SingCohomology (PinchedSusp X) (n + 1),
            cohomologyMap (pinchedFromSusp X) (n + 1) y = suspCohomMap (X := X) n x ∧
            cohomologyMap (pinchedFromProd X) (n + 1) y =
              cupProduct n 1 (cohomologyMap ContinuousMap.fst n x)
                (cohomologyMap ContinuousMap.snd 1 e) := by
  refine ⟨circleGen, ?_⟩
  intro X _ _ n _ x
  rcases exists_cocycle_rep n x with ⟨α, rfl⟩
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer PinchedCircle (pinchedNearPole PUnit) 0))
    circleRelGen
  have he_rep : circleGen = toCohomologyClass 1 ⟨η.1.1, congrArg Subtype.val η.2⟩ := by
    change relToAbsMap PinchedCircle (pinchedNearPole PUnit) 1 circleRelGen = _
    rw [← hη]; rfl
  -- Relative (n+1)-cocycle on (X × PinchedCircle, prodNearPole X)
  let αP : SingCochain (X × PinchedCircle) n := cochainPullback ContinuousMap.fst n α.1
  let ηP : SingCochain (X × PinchedCircle) 1 := cochainPullback ContinuousMap.snd 1 η.1.1
  let ω : SingCochain (X × PinchedCircle) (n + 1) := cupCochain n 1 αP ηP
  have hαP_cob : coboundary (X × PinchedCircle) n αP = 0 := by
    change coboundary _ n (cochainPullback ContinuousMap.fst n α.1) = 0
    rw [coboundary_pullback, α.2, map_zero]
  have hηP_cob : coboundary (X × PinchedCircle) 1 ηP = 0 := by
    change coboundary _ 1 (cochainPullback ContinuousMap.snd 1 η.1.1) = 0
    have hη_cob : coboundary PinchedCircle 1 η.1.1 = 0 := congrArg Subtype.val η.2
    rw [coboundary_pullback, hη_cob, map_zero]
  have hω_rel : ω ∈ RelSingCochain (X × PinchedCircle) (prodNearPole X) (n + 1) := by
    intro σ hσ
    change αP (σ.comp (frontFaceMap n 1)) * η.1.1 (ContinuousMap.snd.comp (σ.comp (backFaceMap n 1))) = 0
    have hvan : η.1.1 (ContinuousMap.snd.comp (σ.comp (backFaceMap n 1))) = 0 := by
      apply η.1.2
      rintro _ ⟨s, rfl⟩
      exact (hσ ⟨backFaceMap n 1 s, rfl⟩).2
    rw [hvan, mul_zero]
  have hω_cocyc : relCoboundary (X × PinchedCircle) (prodNearPole X) (n + 1) ⟨ω, hω_rel⟩ = 0 := by
    apply Subtype.ext
    change coboundary (X × PinchedCircle) (n + 1) (cupCochain n 1 αP ηP) = 0
    rw [coboundary_cupCochain, hαP_cob, hηP_cob]
    simp
  let w_prod : RelSingCohomology (X × PinchedCircle) (prodNearPole X) (n + 1) :=
    Submodule.Quotient.mk ⟨⟨ω, hω_rel⟩, hω_cocyc⟩
  -- Lift w_prod across the excision isomorphism pinchedFromProd X
  let prodEquiv : RelSingCohomology (PinchedSusp X) (pinchedNearPole X) (n + 1) ≃ₗ[ZMod 2]
      RelSingCohomology (X × PinchedCircle) (prodNearPole X) (n + 1) :=
    LinearEquiv.ofBijective
      (relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) (n + 1))
      (relCohomologyMap_pinchedFromProd_bijective X (n + 1))
  let y_rel : RelSingCohomology (PinchedSusp X) (pinchedNearPole X) (n + 1) :=
    prodEquiv.symm w_prod
  let y : SingCohomology (PinchedSusp X) (n + 1) :=
    relToAbsMap (PinchedSusp X) (pinchedNearPole X) (n + 1) y_rel
  refine ⟨y, ?_, ?_⟩
  · -- Part A: cohomologyMap (pinchedFromSusp X) (n + 1) y = suspCohomMap n x
    let w_low : RelSingCohomology (Suspension X) (suspOpenLower X) (n + 1) :=
      relCohomologyMap (pinchedFromSusp X) (pinchedFromSusp_mapsTo_lower X) (n + 1) y_rel
    have hy_low : cohomologyMap (pinchedFromSusp X) (n + 1) y =
        relToAbsMap (Suspension X) (suspOpenLower X) (n + 1) w_low :=
      relToAbsMap_relCohomologyMap (pinchedFromSusp X) (pinchedFromSusp_mapsTo_lower X) (n + 1) y_rel
    rw [hy_low, suspCohomMap_eq_local]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1
    apply (suspExcisionEquivLocal X (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    change relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) (n + 1)
        (relCohomologyMap (pinchedFromSusp X) (pinchedFromSusp_mapsTo_lower X) (n + 1) y_rel) =
      connectingMap ↥(suspOpenUpper X) (suspBandLocal X) n
        (cohomologyMap (suspEqProjLocal X) n (toCohomologyClass n α))
    -- Factor through (suspOpenUpper X, upperNearPole X)
    have hband_sub : suspBandLocal X ⊆ upperNearPole X := fun z hz => Or.inl hz
    let αB'Fun : SingCochain ↥(upperNearPole X) n := fun σ =>
      if h : ∀ s : StdSimplex n, suspHeight (σ s).1.1 < 2 / 3 then
        α.1 ((suspEqProjLocal X).comp ⟨fun s => ⟨(σ s).1, h s⟩,
          (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩)
      else 0
    have hαB'_cocyc : coboundary ↥(upperNearPole X) n αB'Fun = 0 := by
      ext τ
      change ∑ i : Fin (n + 2), αB'Fun (τ.comp (faceMap i)) = 0
      let hτ : C(StdSimplex (n + 1), ℝ) :=
        ⟨fun s => suspHeight (τ s).1.1,
         suspHeight.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp τ.continuous))⟩
      rcases stdSimplex_dichotomy hτ (fun s => (τ s).2) with hlt | hgt
      · let τB : SingSimplex ↥(suspBandLocal X) (n + 1) :=
          ⟨fun s => ⟨(τ s).1, hlt s⟩, (continuous_subtype_val.comp τ.continuous).subtype_mk _⟩
        have hterm : ∀ i : Fin (n + 2),
            αB'Fun (τ.comp (faceMap i)) =
              α.1 (((suspEqProjLocal X).comp τB).comp (faceMap i)) := by
          intro i
          have hi : ∀ s : StdSimplex n, suspHeight ((τ.comp (faceMap i)) s).1.1 < 2 / 3 :=
            fun s => hlt (faceMap i s)
          simp only [αB'Fun, dif_pos hi]
          rfl
        simp_rw [hterm]
        exact congrFun α.2 ((suspEqProjLocal X).comp τB)
      · apply Finset.sum_eq_zero
        intro i _
        have hnot : ¬ ∀ s : StdSimplex n, suspHeight ((τ.comp (faceMap i)) s).1.1 < 2 / 3 := by
          intro hall
          have h1 := hall (stdSimplexPt n)
          have h2 := hgt (faceMap i (stdSimplexPt n))
          change suspHeight (τ (faceMap i (stdSimplexPt n))).1.1 < 2 / 3 at h1
          change 3 / 4 < suspHeight (τ (faceMap i (stdSimplexPt n))).1.1 at h2
          linarith
        simp only [αB'Fun, dif_neg hnot]
    let αB' : LinearMap.ker (coboundary ↥(upperNearPole X) n) := ⟨αB'Fun, hαB'_cocyc⟩
    have hnat_band := connectingMap_natural (ContinuousMap.id ↥(suspOpenUpper X)) hband_sub n
      (toCohomologyClass n αB')
    have hpb_band :
        cohomologyMap (⟨fun a : ↥(suspBandLocal X) => ⟨(ContinuousMap.id ↥(suspOpenUpper X)) a.1, hband_sub a.2⟩,
            ((ContinuousMap.id ↥(suspOpenUpper X)).continuous.comp continuous_subtype_val).subtype_mk _⟩ :
            C(↥(suspBandLocal X), ↥(upperNearPole X))) n
          (toCohomologyClass n αB') =
        cohomologyMap (suspEqProjLocal X) n (toCohomologyClass n α) := by
      rw [cohomologyMap_toCohomologyClass, cohomologyMap_toCohomologyClass]
      congr 1; apply Subtype.ext; ext σ
      have hlt : ∀ s : StdSimplex n,
          suspHeight ((⟨fun a : ↥(suspBandLocal X) => ⟨(ContinuousMap.id ↥(suspOpenUpper X)) a.1, hband_sub a.2⟩,
            ((ContinuousMap.id ↥(suspOpenUpper X)).continuous.comp continuous_subtype_val).subtype_mk _⟩ :
            C(↥(suspBandLocal X), ↥(upperNearPole X))).comp σ s).1.1 < 2 / 3 := fun s => (σ s).2
      change αB'Fun _ = α.1 ((suspEqProjLocal X).comp σ)
      simp only [αB'Fun, dif_pos hlt]
      congr 2
    rw [hpb_band] at hnat_band
    rw [← hnat_band]
    have hlhs_factor :
        relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) (n + 1)
          (relCohomologyMap (pinchedFromSusp X) (pinchedFromSusp_mapsTo_lower X) (n + 1) y_rel) =
        relCohomologyMap (ContinuousMap.id ↥(suspOpenUpper X)) hband_sub (n + 1)
          (relCohomologyMap ((pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)))
            (pinchedFromSusp_upper_mapsTo X) (n + 1) y_rel) := by
      have h1 := relCohomologyMap_comp
        (g := pinchedFromSusp X) (hg := pinchedFromSusp_mapsTo_lower X)
        (f := subtypeIncl (suspOpenUpper X)) (hf := fun _ hx => hx) (k := n + 1) (z := y_rel)
      have h2 := relCohomologyMap_comp
        (g := (pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)))
        (hg := pinchedFromSusp_upper_mapsTo X)
        (f := ContinuousMap.id ↥(suspOpenUpper X)) (hf := hband_sub) (k := n + 1) (z := y_rel)
      have hcomp_eq :
          (pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)) =
          ((pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X))).comp
            (ContinuousMap.id ↥(suspOpenUpper X)) :=
        ContinuousMap.ext fun _ => rfl
      have h3 := congrArg (fun φ => φ y_rel) (relCohomologyMap_congr hcomp_eq
        ((pinchedFromSusp_mapsTo_lower X).comp (fun _ hx => hx))
        ((pinchedFromSusp_upper_mapsTo X).comp hband_sub) (n + 1))
      exact h1.symm.trans (h3.trans h2)
    rw [hlhs_factor]
    congr 1
    -- Prove equality in RelSingCohomology ↥(suspOpenUpper X) (upperNearPole X) (n + 1)
    -- by excision injectivity into upperNoPole X
    apply (upperNoPole_excision_bijective X (n + 1)).1
    rw [connectingMap_natural]
    have hj_W_mem : ∀ z : ↥(upperNoPole X), pinchedFromSusp X z.1.1 ∈ pinchedOpen X := by
      intro z
      rcases Quot.exists_rep z.1.1 with ⟨⟨x, t⟩, hxt⟩
      have h1 : 1 / 3 < (t : ℝ) := by
        have hz : Quot.mk SuspRel (x, t) ∈ suspOpenUpper X := hxt ▸ z.1.2
        change 1 / 3 < suspHeight (Quot.mk SuspRel (x, t)) at hz
        rw [suspHeight_mk] at hz; exact hz
      have h2 : (t : ℝ) < 1 := by
        have hz : suspHeight z.1.1 < 1 := z.2
        rw [← hxt, suspHeight_mk] at hz; exact hz
      intro hpole
      have h01 : t = 0 ∨ t = 1 := hpole (x, t) (by rw [← hxt]; rfl)
      rcases h01 with rfl | rfl <;> norm_num at h1 h2
    let j_W : C(↥(upperNoPole X), ↥(pinchedOpen X)) :=
      ⟨fun z => ⟨pinchedFromSusp X z.1.1, hj_W_mem z⟩,
       ((pinchedFromSusp X).continuous.comp
         (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hj_W_mem⟩
    let k_W : C(↥(upperNoPole X), ↥(prodOpen X)) :=
      ((prodOpenToPinchedOpen X).symm : C(↥(pinchedOpen X), ↥(prodOpen X))).comp j_W
    have hk_W_maps : Set.MapsTo k_W
        { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X }
        { p : ↥(prodOpen X) | p.1 ∈ prodNearPole X } := by
      intro z hz
      exact prodOpenToPinchedOpen_symm_mapsTo X (pinchedFromSusp_upper_mapsTo X hz)
    have hcomp_W : ((pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X))).comp
        (subtypeIncl (upperNoPole X)) =
        (pinchedFromProd X).comp ((subtypeIncl (prodOpen X)).comp k_W) := by
      ext z
      change pinchedFromSusp X z.1.1 = pinchedFromProd X (k_W z).1
      rw [← prodOpenToPinchedOpen_eq X (k_W z)]
      change (j_W z).1 = (prodOpenToPinchedOpen X ((prodOpenToPinchedOpen X).symm (j_W z))).1
      rw [Homeomorph.apply_symm_apply]
    have hLHS_W :
        relCohomologyMap (subtypeIncl (upperNoPole X)) (fun _ hx => hx) (n + 1)
          (relCohomologyMap ((pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)))
            (pinchedFromSusp_upper_mapsTo X) (n + 1) y_rel) =
        relCohomologyMap ((subtypeIncl (prodOpen X)).comp k_W)
          (fun _ hz => hk_W_maps hz) (n + 1) w_prod := by
      have h1 := relCohomologyMap_comp
        (g := (pinchedFromSusp X).comp (subtypeIncl (suspOpenUpper X)))
        (hg := pinchedFromSusp_upper_mapsTo X)
        (f := subtypeIncl (upperNoPole X))
        (hf := fun _ hx => hx) (k := n + 1) (z := y_rel)
      have h2 := relCohomologyMap_comp
        (g := pinchedFromProd X)
        (hg := pinchedFromProd_mapsTo_nearPole X)
        (f := (subtypeIncl (prodOpen X)).comp k_W)
        (hf := fun _ hz => hk_W_maps hz) (k := n + 1) (z := y_rel)
      have h3 := congrArg (fun φ => φ y_rel) (relCohomologyMap_congr hcomp_W
        ((pinchedFromSusp_upper_mapsTo X).comp (fun _ hx => hx))
        ((pinchedFromProd_mapsTo_nearPole X).comp (fun _ hz => hk_W_maps hz)) (n + 1))
      have hyw : relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) (n + 1)
          y_rel = w_prod := prodEquiv.apply_symm_apply w_prod
      exact h1.symm.trans (h3.trans (h2.trans (congrArg _ hyw)))
    refine hLHS_W.trans ?_
    have hη_open : relCohomologyMap (subtypeIncl (pinchedOpen PUnit)) (fun _ hx => hx) 1
        circleRelGen = circleOpenGen :=
      circleRelEquiv.apply_symm_apply circleOpenGen
    rw [← hη] at hη_open
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hη_open
    rw [Submodule.Quotient.eq] at hη_open
    rcases hη_open with ⟨γ, hγ⟩
    have hγ_eq : coboundary ↥(pinchedOpen PUnit) 0 γ.1 =
        cochainPullback (subtypeIncl (pinchedOpen PUnit)) 1 η.1.1 -
          coboundary ↥(pinchedOpen PUnit) 0 circleStepCochain :=
      congrArg (fun t => t.1.1) hγ
    let fst_W : C(↥(upperNoPole X), X) :=
      ContinuousMap.fst.comp ((subtypeIncl (prodOpen X)).comp k_W)
    let snd_W : C(↥(upperNoPole X), ↥(pinchedOpen PUnit)) :=
      ⟨fun z => ⟨(k_W z).1.2, fun hc => (k_W z).2 ⟨trivial, hc⟩⟩,
       (continuous_snd.comp (continuous_subtype_val.comp k_W.continuous)).subtype_mk _⟩
    have hsnd_W_val : (subtypeIncl (pinchedOpen PUnit)).comp snd_W =
        ContinuousMap.snd.comp ((subtypeIncl (prodOpen X)).comp k_W) := by ext z; rfl
    have hcoord_W : ∀ z : ↥(upperNoPole X),
        ∀ x' : X, ∀ t' : unitInterval, Quot.mk (SuspRel (X := X)) (x', t') = z.1.1 →
          fst_W z = x' ∧ circleOpenHeight (snd_W z) = (t' : ℝ) := by
      intro z x' t' hxt
      have hval : (prodOpenToPinchedOpen X (k_W z)).1 = Quot.mk (PinchedRel X) (x', t') := by
        change (prodOpenToPinchedOpen X ((prodOpenToPinchedOpen X).symm (j_W z))).1 = _
        rw [Homeomorph.apply_symm_apply]
        change pinchedFromSusp X z.1.1 = _
        rw [← hxt]; rfl
      have hprod_eq : pinchedFromProd X (k_W z).1 = Quot.mk (PinchedRel X) (x', t') := by
        rw [← prodOpenToPinchedOpen_eq, hval]
      set r := (pinchedOpenEquiv PUnit).symm (snd_W z)
      have hr : (snd_W z).1 = Quot.mk (PinchedRel PUnit) (PUnit.unit, r.2.1) :=
        (congrArg Subtype.val (Homeomorph.apply_symm_apply (pinchedOpenEquiv PUnit) (snd_W z))).symm
      have hmk' : Quot.mk (PinchedRel X) (fst_W z, r.2.1) = Quot.mk (PinchedRel X) (x', t') := by
        rw [← hprod_eq]
        change pinchedFromProd X (fst_W z, Quot.mk (PinchedRel PUnit) (PUnit.unit, r.2.1)) =
          pinchedFromProd X (k_W z).1
        rw [← hr]; rfl
      have heq := pinched_mk_eq_of_open ((mem_openI_iff r.2.1).mp r.2.2) hmk'
      exact ⟨congrArg Prod.fst heq, congrArg (fun p : X × unitInterval => (p.2 : ℝ)) heq⟩
    let α_W : SingCochain ↥(upperNoPole X) n := cochainPullback fst_W n α.1
    let g_W : SingCochain ↥(upperNoPole X) 0 := cochainPullback snd_W 0 circleStepCochain
    let β_W : SingCochain ↥(upperNoPole X) n := cupCochain n 0 α_W g_W
    have hα_W_cob : coboundary ↥(upperNoPole X) n α_W = 0 := by
      change coboundary _ n (cochainPullback fst_W n α.1) = 0
      rw [coboundary_pullback, α.2, map_zero]
    let inclW : C(↥{ z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X }, ↥(upperNearPole X)) :=
      ⟨fun a => ⟨(subtypeIncl (upperNoPole X)) a.1, a.2⟩,
       ((subtypeIncl (upperNoPole X)).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hβ_W_pb :
        cochainPullback (subtypeIncl { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X }) n β_W =
        cochainPullback inclW n αB'.1 := by
      ext σ
      change α.1 (fst_W.comp (((subtypeIncl _).comp σ).comp (frontFaceMap n 0))) *
        circleStepCochain (snd_W.comp (((subtypeIncl _).comp σ).comp (backFaceMap n 0))) =
        αB'Fun (inclW.comp σ)
      have hfront : frontFaceMap n 0 = ContinuousMap.id (StdSimplex n) := by
        change SimplexCategory.toTop.map (frontSimplexHom n 0) = _
        have hf : frontSimplexHom n 0 = 𝟙 (SimplexCategory.mk n) := by ext i; rfl
        rw [hf]
        exact SimplexCategory.toTop.map_id (SimplexCategory.mk n)
      rw [hfront, ContinuousMap.comp_id]
      let hσ : C(StdSimplex n, ℝ) :=
        ⟨fun s => suspHeight (σ s).1.1.1,
         suspHeight.continuous.comp
           (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp σ.continuous)))⟩
      rcases stdSimplex_dichotomy hσ (fun s => (σ s).2) with hlt | hgt
      · have hlt' : ∀ s : StdSimplex n, suspHeight ((inclW.comp σ) s).1.1 < 2 / 3 := hlt
        simp only [αB'Fun, dif_pos hlt']
        set p0 := (σ (backFaceMap n 0 (stdSimplexPt 0))).1
        rcases Quot.exists_rep p0.1.1 with ⟨⟨x0, t0⟩, hxt0⟩
        have hht0 : circleOpenHeight (snd_W p0) = (t0 : ℝ) := (hcoord_W p0 x0 t0 hxt0).2
        have ht0_lt : (t0 : ℝ) < 2 / 3 := by
          have := hlt (backFaceMap n 0 (stdSimplexPt 0))
          change suspHeight p0.1.1 < 2 / 3 at this
          rw [← hxt0, suspHeight_mk] at this; exact this
        have hg1 : circleStepCochain (snd_W.comp (((subtypeIncl _).comp σ).comp (backFaceMap n 0))) = 1 := by
          change (if circleOpenHeight (snd_W p0) < 2 / 3 then (1 : ZMod 2) else 0) = 1
          rw [hht0, if_pos ht0_lt]
        rw [hg1, mul_one]
        apply congrArg α.1; apply ContinuousMap.ext; intro s
        rcases Quot.exists_rep (σ s).1.1.1 with ⟨⟨xs, ts⟩, hxts⟩
        have h1 : 1 / 3 < (ts : ℝ) := by
          have hz : Quot.mk SuspRel (xs, ts) ∈ suspOpenUpper X := hxts ▸ (σ s).1.1.2
          change 1 / 3 < suspHeight (Quot.mk SuspRel (xs, ts)) at hz
          rw [suspHeight_mk] at hz; exact hz
        have h2 : (ts : ℝ) < 2 / 3 := by
          have := hlt s; change suspHeight (σ s).1.1.1 < 2 / 3 at this
          rw [← hxts, suspHeight_mk] at this; exact this
        have hfst_eq : fst_W (σ s).1 = xs := (hcoord_W (σ s).1 xs ts hxts).1
        have hproj_eq : suspEqProjLocal X ⟨(σ s).1.1, hlt' s⟩ = xs :=
          suspEqProjFunLocal_mk ⟨(σ s).1.1, hlt' s⟩ xs ts h1 h2 hxts
        change fst_W (σ s).1 = suspEqProjLocal X ⟨(σ s).1.1, hlt' s⟩
        rw [hfst_eq, hproj_eq]
      · have hnot : ¬ ∀ s : StdSimplex n, suspHeight ((inclW.comp σ) s).1.1 < 2 / 3 := by
          intro hall
          have h1 := hall (backFaceMap n 0 (stdSimplexPt 0))
          have h2 := hgt (backFaceMap n 0 (stdSimplexPt 0))
          change suspHeight (σ (backFaceMap n 0 (stdSimplexPt 0))).1.1.1 < 2 / 3 at h1
          change 3 / 4 < suspHeight (σ (backFaceMap n 0 (stdSimplexPt 0))).1.1.1 at h2
          linarith
        simp only [αB'Fun, dif_neg hnot]
        set p0 := (σ (backFaceMap n 0 (stdSimplexPt 0))).1
        rcases Quot.exists_rep p0.1.1 with ⟨⟨x0, t0⟩, hxt0⟩
        have hht0 : circleOpenHeight (snd_W p0) = (t0 : ℝ) := (hcoord_W p0 x0 t0 hxt0).2
        have ht0_gt : ¬ ((t0 : ℝ) < 2 / 3) := by
          have := hgt (backFaceMap n 0 (stdSimplexPt 0))
          change 3 / 4 < suspHeight p0.1.1 at this
          rw [← hxt0, suspHeight_mk] at this; linarith
        have hg0 : circleStepCochain (snd_W.comp (((subtypeIncl _).comp σ).comp (backFaceMap n 0))) = 0 := by
          change (if circleOpenHeight (snd_W p0) < 2 / 3 then (1 : ZMod 2) else 0) = 0
          rw [hht0, if_neg ht0_gt]
        rw [hg0, mul_zero]
    have hβ_W_rel : coboundary ↥(upperNoPole X) n β_W ∈
        RelSingCochain ↥(upperNoPole X) { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X } (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_W_pb,
        coboundary_pullback, αB'.2, map_zero]
    have hβ_W_cocyc : relCoboundary ↥(upperNoPole X)
        { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X } (n + 1)
        ⟨coboundary ↥(upperNoPole X) n β_W, hβ_W_rel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary ↥(upperNoPole X) (n + 1)).comp (coboundary ↥(upperNoPole X) n)) β_W = 0
      rw [coboundary_comp_coboundary, LinearMap.zero_apply]
    rw [cohomologyMap_toCohomologyClass]
    rw [connectingMap_toCohomologyClass_eq_of_lift _ _ n _ β_W hβ_W_pb hβ_W_rel hβ_W_cocyc]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    let γ_W : SingCochain ↥(upperNoPole X) 0 := cochainPullback snd_W 0 γ.1
    let diff : SingCochain ↥(upperNoPole X) n := cupCochain n 0 α_W γ_W
    have hdiff_rel : diff ∈ RelSingCochain ↥(upperNoPole X)
        { z : ↥(upperNoPole X) | z.1 ∈ upperNearPole X } n := by
      intro σ hσ
      change α_W (σ.comp (frontFaceMap n 0)) * γ.1 (snd_W.comp (σ.comp (backFaceMap n 0))) = 0
      have hvan : γ.1 (snd_W.comp (σ.comp (backFaceMap n 0))) = 0 := by
        apply γ.2
        rintro _ ⟨s, rfl⟩
        exact (hk_W_maps (hσ ⟨backFaceMap n 0 s, rfl⟩)).2
      rw [hvan, mul_zero]
    refine ⟨⟨diff, hdiff_rel⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change coboundary ↥(upperNoPole X) n (cupCochain n 0 α_W γ_W) =
      cochainPullback ((subtypeIncl (prodOpen X)).comp k_W) (n + 1) (cupCochain n 1 αP ηP) -
        coboundary ↥(upperNoPole X) n (cupCochain n 0 α_W g_W)
    have hcob_diff : coboundary ↥(upperNoPole X) n (cupCochain n 0 α_W γ_W) =
        cupCochain n 1 α_W (coboundary ↥(upperNoPole X) 0 γ_W) := by
      have h := coboundary_cupCochain n 0 α_W γ_W
      rw [hα_W_cob, map_zero, LinearMap.zero_apply, map_zero] at h
      simpa using h
    have hcob_β : coboundary ↥(upperNoPole X) n (cupCochain n 0 α_W g_W) =
        cupCochain n 1 α_W (coboundary ↥(upperNoPole X) 0 g_W) := by
      have h := coboundary_cupCochain n 0 α_W g_W
      rw [hα_W_cob, map_zero, LinearMap.zero_apply, map_zero] at h
      simpa using h
    have hpb_cup : cochainPullback ((subtypeIncl (prodOpen X)).comp k_W) (n + 1) (cupCochain n 1 αP ηP) =
        cupCochain n 1 α_W (cochainPullback snd_W 1 (cochainPullback (subtypeIncl (pinchedOpen PUnit)) 1 η.1.1)) := by
      ext σ
      change α.1 ((ContinuousMap.fst.comp (((subtypeIncl (prodOpen X)).comp k_W).comp σ)).comp (frontFaceMap n 1)) *
        η.1.1 ((ContinuousMap.snd.comp (((subtypeIncl (prodOpen X)).comp k_W).comp σ)).comp (backFaceMap n 1)) =
        α.1 ((fst_W.comp (σ.comp (frontFaceMap n 1)))) *
        η.1.1 (((subtypeIncl (pinchedOpen PUnit)).comp snd_W).comp (σ.comp (backFaceMap n 1)))
      rw [hsnd_W_val]
      rfl
    rw [hcob_diff, hcob_β, hpb_cup]
    have hdγ : coboundary ↥(upperNoPole X) 0 γ_W =
        cochainPullback snd_W 1 (cochainPullback (subtypeIncl (pinchedOpen PUnit)) 1 η.1.1) -
          coboundary ↥(upperNoPole X) 0 g_W := by
      change coboundary _ 0 (cochainPullback snd_W 0 γ.1) = _
      rw [coboundary_pullback, hγ_eq, map_sub, coboundary_pullback]
    rw [hdγ, map_sub]
  · -- Part B: cohomologyMap (pinchedFromProd X) (n + 1) y = cupProduct n 1 (fst* x) (snd* e)
    rw [relToAbsMap_relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) (n + 1) y_rel]
    have hyw : relCohomologyMap (pinchedFromProd X) (pinchedFromProd_mapsTo_nearPole X) (n + 1)
        y_rel = w_prod := prodEquiv.apply_symm_apply w_prod
    rw [hyw, he_rep, cohomologyMap_toCohomologyClass, cohomologyMap_toCohomologyClass,
      cupProduct_toCohomologyClass]
    rfl

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

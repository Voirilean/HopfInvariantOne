import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.RelCell
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SkelLimit

/-!
# Isomorphism `H^m(|D|; ℤ₂) ≃ₗ[ℤ₂] H^m_Δ(D; ℤ₂)` for All Δ-Sets `D` and `m ≥ 1`

Combines skeletal stabilization (`SkelLimit`), relative cellular cohomology (`RelCell`),
the pair long exact sequence (`PairLES`), and the discreteness of `Skel D 0` to prove
that the canonical restriction map `deltaSetRetractCohom D m : H^m(|D|; ℤ₂) → H^m_Δ(D; ℤ₂)`
is bijective for every Δ-set `D` and every `m ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter)
open scoped Classical

private lemma cohomologyMap_comp' {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    cohomologyMap (g.comp f) n = (cohomologyMap f n).comp (cohomologyMap g n) := by
  cases n with
  | zero => ext φ; apply Subtype.ext; rfl
  | succ m =>
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H φ => rfl

/-! ### Discreteness and cohomology of `Skel D 0` -/

private def vertexEmb {q : ℕ} (i : Fin (q + 1)) : Fin 1 ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => i) (fun a b h => by omega)

private lemma vertexEmb_trans_succAbove {q : ℕ} (j : Fin (q + 2)) (a : Fin (q + 1)) :
    (vertexEmb a).trans (Fin.succAboveOrderEmb j) = vertexEmb (j.succAbove a) := by
  ext x; rfl

private noncomputable def vertexWeight (D : DeltaSet) (v : D.simplex 0) :
    C(DeltaSetReal D, ℝ) where
  toFun := Quot.lift
    (fun p : DeltaSetPre D =>
      ∑ i : Fin (p.1 + 1), if iterFace D (vertexEmb i) p.2.1.val = v then (p.2.2.1 i : ℝ) else 0)
    (by
      intro a b h
      cases h with
      | face q σ j t =>
        dsimp only
        rw [Fin.sum_univ_succAbove _ j]
        have h0 : (if iterFace D (vertexEmb j) σ = v then ((faceMap j t).1 j : ℝ) else 0) = 0 := by
          rw [faceMap_apply_self j t]; simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [faceMap_apply_succAbove j t a, ← vertexEmb_trans_succAbove j a, iterFace_comp_succAbove])
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun q => ?_)
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨σ⟩, t⟩
    have hopen : IsOpen ({DiscreteIdx.mk σ} ×ˢ (Set.univ : Set (StdSimplex q))) :=
      (isOpen_discrete _).prod isOpen_univ
    have hcont : Continuous (fun p : DiscreteIdx (D.simplex q) × StdSimplex q =>
        ∑ i : Fin (q + 1), if iterFace D (vertexEmb i) σ = v then (p.2.1 i : ℝ) else 0) :=
      continuous_finset_sum _ fun i _ => by
        by_cases h : iterFace D (vertexEmb i) σ = v
        · simp only [h, ↓reduceIte]
          exact NNReal.continuous_coe.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        · simp only [h, ↓reduceIte]; exact continuous_const
    refine (hcont.continuousOn.congr ?_).continuousAt (hopen.mem_nhds ⟨Set.mem_singleton _, Set.mem_univ _⟩)
    rintro ⟨⟨σ'⟩, t'⟩ ⟨hσ', _⟩
    have hEq : σ' = σ := congrArg DiscreteIdx.val (Set.mem_singleton_iff.mp hσ')
    subst hEq; rfl

private lemma vertexWeight_lift_zero (D : DeltaSet) (v σ : D.simplex 0) (t : StdSimplex 0) :
    vertexWeight D v (deltaSetLift D 0 σ t) = if σ = v then 1 else 0 := by
  change (∑ i : Fin 1, if iterFace D (vertexEmb i) σ = v then (t.1 i : ℝ) else 0) = _
  rw [Fin.sum_univ_one]
  have hit : iterFace D (vertexEmb (0 : Fin 1)) σ = σ := rfl
  have ht1 : (t.1 (0 : Fin 1) : ℝ) = 1 := by
    have hsum : ∑ i : Fin 1, t.1 i = 1 := t.2
    rw [Fin.sum_univ_one] at hsum
    exact_mod_cast hsum
  rw [hit, ht1]

private lemma skelZero_exists_sigma (D : DeltaSet) (x : Skel D 0) :
    ∃ σ : D.simplex 0, x = skelLift D 0 le_rfl σ (barycenter 0) := by
  have hdim : (normalForm D x.1).1 = 0 := Nat.eq_zero_of_le_zero x.2
  rcases hnf : normalForm D x.1 with ⟨d, σ, u⟩
  rw [hnf] at hdim; subst hdim
  refine ⟨σ, Subtype.ext ?_⟩
  have hu : u.1 = barycenter 0 := by
    apply Subtype.ext; funext i
    rw [Fin.eq_zero i]
    have h1 : ∑ k : Fin 1, u.1.1 k = 1 := u.1.2
    have h2 : ∑ k : Fin 1, (barycenter 0).1 k = 1 := (barycenter 0).2
    rw [Fin.sum_univ_one] at h1 h2; rw [h1, h2]
  have hinv := lift_normalForm D x.1
  rw [hnf, hu] at hinv
  exact hinv.symm

private lemma skelZero_discrete (D : DeltaSet) : DiscreteTopology (Skel D 0) := by
  have hopen : ∀ x : Skel D 0, IsOpen ({x} : Set (Skel D 0)) := by
    intro x
    obtain ⟨v, rfl⟩ := skelZero_exists_sigma D x
    have hset : ({skelLift D 0 le_rfl v (barycenter 0)} : Set (Skel D 0)) =
        {y : Skel D 0 | (1 / 2 : ℝ) < vertexWeight D v y.1} := by
      ext y
      obtain ⟨σ, rfl⟩ := skelZero_exists_sigma D y
      simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
      change skelLift D 0 le_rfl σ (barycenter 0) = skelLift D 0 le_rfl v (barycenter 0) ↔
        (1 / 2 : ℝ) < vertexWeight D v (deltaSetLift D 0 σ (barycenter 0))
      rw [vertexWeight_lift_zero]
      constructor
      · intro h
        have hσ : σ = v := by
          have h1 : vertexWeight D v (deltaSetLift D 0 σ (barycenter 0)) =
              vertexWeight D v (deltaSetLift D 0 v (barycenter 0)) :=
            congrArg (fun z : Skel D 0 => vertexWeight D v z.1) h
          rw [vertexWeight_lift_zero, vertexWeight_lift_zero, if_pos rfl] at h1
          by_contra hne; rw [if_neg hne] at h1; norm_num at h1
        subst hσ; norm_num
      · intro h
        have hσ : σ = v := by by_contra hne; rw [if_neg hne] at h; norm_num at h
        subst hσ; rfl
    rw [hset]
    exact isOpen_lt continuous_const ((vertexWeight D v).continuous.comp continuous_subtype_val)
  exact ⟨eq_bot_iff.mpr fun s _ =>
    isOpen_iff_forall_mem_open.mpr fun x hx =>
      ⟨{x}, Set.singleton_subset_iff.mpr hx, hopen x, rfl⟩⟩

private lemma singSimplex_eq_const_of_discrete {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    {d : ℕ} (τ : SingSimplex S d) (t : StdSimplex d) :
    τ t = τ (barycenter d) := by
  let γ : C(unitInterval, S) := τ.comp (stdSimplexPath (barycenter d) t)
  have hcl : IsClopen (γ ⁻¹' {γ 0}) := (isClopen_discrete {γ 0}).preimage γ.continuous
  have hne : (γ ⁻¹' {γ 0}).Nonempty := ⟨0, Set.mem_singleton _⟩
  have huniv : γ ⁻¹' {γ 0} = Set.univ := hcl.eq_univ hne
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' {γ 0} := huniv ▸ Set.mem_univ 1
  have hγ0 : γ 0 = τ (barycenter d) := by
    change τ (stdSimplexPath (barycenter d) t 0) = _
    congr 1; apply Subtype.ext; funext i
    change Real.toNNReal (1 - (0 : ℝ)) * (barycenter d).1 i + Real.toNNReal (0 : ℝ) * t.1 i = _
    simp
  have hγ1 : γ 1 = τ t := by
    change τ (stdSimplexPath (barycenter d) t 1) = _
    congr 1; apply Subtype.ext; funext i
    change Real.toNNReal (1 - (1 : ℝ)) * (barycenter d).1 i + Real.toNNReal (1 : ℝ) * t.1 i = _
    simp
  rw [Set.mem_preimage, Set.mem_singleton_iff, hγ1, hγ0] at h1
  exact h1

private lemma cohomology_discrete_subsingleton {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    {q : ℕ} (hq : 1 ≤ q) : Subsingleton (SingCohomology S q) := by
  cases q with
  | zero => omega
  | succ m =>
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : SingCohomology S (m + 1), x = 0 by rw [h0 a, h0 b]
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H φ =>
      have hconst : ∀ (d : ℕ) (τ : SingSimplex S d),
          τ = ContinuousMap.const (StdSimplex d) (τ (barycenter d)) := fun d τ =>
        ContinuousMap.ext fun t => singSimplex_eq_const_of_discrete τ t
      change Submodule.Quotient.mk φ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      by_cases hodd : ((m + 2 : ℕ) : ZMod 2) = 1
      · refine ⟨fun τ => φ.1 (ContinuousMap.const (StdSimplex (m + 1)) (τ (barycenter m))), ?_⟩
        apply Subtype.ext; ext σ
        change ∑ i : Fin (m + 2), φ.1 (ContinuousMap.const (StdSimplex (m + 1))
          ((σ.comp (faceMap i)) (barycenter m))) = φ.1 σ
        have hpt : ∀ i : Fin (m + 2), (σ.comp (faceMap i)) (barycenter m) = σ (barycenter (m + 1)) :=
          fun i => singSimplex_eq_const_of_discrete σ (faceMap i (barycenter m))
        simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hodd, one_mul]
        rw [← hconst (m + 1) σ]
      · have hm3 : ((m + 3 : ℕ) : ZMod 2) = 1 := by
          have heq : ∀ k : ℕ, (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := fun k => by
            have hdiv := (Nat.div_add_mod k 2).symm
            calc (k : ZMod 2) = ((2 * (k / 2) + k % 2 : ℕ) : ZMod 2) := by rw [← hdiv]
              _ = 2 * ((k / 2 : ℕ) : ZMod 2) + ((k % 2 : ℕ) : ZMod 2) := by push_cast; ring
              _ = ((k % 2 : ℕ) : ZMod 2) := by simp [CharTwo.two_eq_zero]
          rcases Nat.mod_two_eq_zero_or_one (m + 2) with h0 | h1
          · have h2 : ((m + 2 : ℕ) : ZMod 2) = 0 := by rw [heq, h0]; rfl
            have h3 : ((m + 3 : ℕ) : ZMod 2) = ((m + 2 : ℕ) : ZMod 2) + 1 := by push_cast; ring
            rw [h3, h2, zero_add]
          · exfalso; apply hodd; rw [heq, h1]; rfl
        refine ⟨0, ?_⟩
        apply Subtype.ext; ext σ
        rw [map_zero]
        have hcoc := congrFun φ.2 (ContinuousMap.const (StdSimplex (m + 2)) (σ (barycenter (m + 1))))
        change ∑ i : Fin (m + 3), φ.1 ((ContinuousMap.const (StdSimplex (m + 2))
          (σ (barycenter (m + 1)))).comp (faceMap i)) = 0 at hcoc
        have hcomp : ∀ i : Fin (m + 3),
            (ContinuousMap.const (StdSimplex (m + 2)) (σ (barycenter (m + 1)))).comp (faceMap i) = σ :=
          fun i => ContinuousMap.ext fun t => (singSimplex_eq_const_of_discrete σ t).symm
        simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hm3, one_mul] at hcoc
        exact hcoc.symm

private noncomputable def evalSkelZero (D : DeltaSet) :
    SingCohomology (Skel D 0) 0 →ₗ[ZMod 2] DeltaCochain D 0 where
  toFun φ σ := φ.1 (skelLift D 0 le_rfl σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma evalSkelZero_bijective (D : DeltaSet) : Function.Bijective (evalSkelZero D) := by
  haveI : DiscreteTopology (Skel D 0) := skelZero_discrete D
  constructor
  · intro a b hab
    apply Subtype.ext; ext τ
    obtain ⟨σ, hσ⟩ := skelZero_exists_sigma D (τ (barycenter 0))
    have hτ : τ = skelLift D 0 le_rfl σ := ContinuousMap.ext fun t => by
      rw [singSimplex_eq_const_of_discrete τ t, hσ]; congr 1
      apply Subtype.ext; funext i; rw [Fin.eq_zero i]
      have h1 : ∑ k : Fin 1, (barycenter 0).1 k = 1 := (barycenter 0).2
      have h2 : ∑ k : Fin 1, t.1 k = 1 := t.2
      rw [Fin.sum_univ_one] at h1 h2; rw [h1, h2]
    rw [hτ]; exact congrFun hab σ
  · intro c
    let φ : SingCochain (Skel D 0) 0 := fun τ =>
      c (Classical.choose (skelZero_exists_sigma D (τ (barycenter 0))))
    have hφ : coboundary (Skel D 0) 0 φ = 0 := by
      ext σ
      change (∑ i : Fin 2, φ (σ.comp (faceMap i))) = 0
      rw [Fin.sum_univ_two]
      have h0 : (σ.comp (faceMap 0)) (barycenter 0) = σ (barycenter 1) :=
        singSimplex_eq_const_of_discrete σ _
      have h1 : (σ.comp (faceMap 1)) (barycenter 0) = σ (barycenter 1) :=
        singSimplex_eq_const_of_discrete σ _
      simp only [φ, h0, h1, CharTwo.add_self_eq_zero]
    refine ⟨⟨φ, hφ⟩, funext fun σ => ?_⟩
    change c (Classical.choose (skelZero_exists_sigma D (skelLift D 0 le_rfl σ (barycenter 0)))) = c σ
    congr 1
    have hspec := Classical.choose_spec (skelZero_exists_sigma D (skelLift D 0 le_rfl σ (barycenter 0)))
    have h1 : vertexWeight D σ (deltaSetLift D 0 σ (barycenter 0)) =
        vertexWeight D σ (deltaSetLift D 0
          (Classical.choose (skelZero_exists_sigma D (skelLift D 0 le_rfl σ (barycenter 0)))) (barycenter 0)) :=
      congrArg (fun z : Skel D 0 => vertexWeight D σ z.1) hspec
    rw [vertexWeight_lift_zero, vertexWeight_lift_zero, if_pos rfl] at h1
    by_contra hne; rw [if_neg hne] at h1; norm_num at h1

/-! ### Vanishing of `H^q(Skel D k)` for `q > k` -/

private lemma cohomology_skel_subsingleton_gt (D : DeltaSet) :
    ∀ (k q : ℕ), k < q → Subsingleton (SingCohomology (Skel D k) q)
  | 0, q, hq => by
      haveI := skelZero_discrete D
      exact cohomology_discrete_subsingleton hq
  | k + 1, q, hq => by
      haveI : Subsingleton (SingCohomology (Skel D k) q) :=
        cohomology_skel_subsingleton_gt D k q (by omega)
      haveI : Subsingleton (RelSingCohomology (Skel D (k + 1)) (skelSub D k) q) :=
        relCohomology_skel_subsingleton D k q (by omega)
      let eInv : C(skelSub D k, Skel D k) := (skelSubHomeomorph D k).symm
      let e : C(Skel D k, skelSub D k) := skelSubHomeomorph D k
      haveI : Subsingleton (SingCohomology (skelSub D k) q) := ⟨fun a b => by
        have ha : cohomologyMap eInv q (cohomologyMap e q a) = a := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp']
          have : e.comp eInv = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
          rw [this, cohomologyMap_id]; rfl
        have hb : cohomologyMap eInv q (cohomologyMap e q b) = b := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp']
          have : e.comp eInv = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
          rw [this, cohomologyMap_id]; rfl
        rw [← ha, ← hb, Subsingleton.elim (cohomologyMap e q a) (cohomologyMap e q b)]⟩
      refine ⟨fun a b => ?_⟩
      suffices h0 : ∀ x : SingCohomology (Skel D (k + 1)) q, x = 0 by rw [h0 a, h0 b]
      intro x
      have hker : x ∈ LinearMap.ker (cohomologyMap (subtypeIncl (skelSub D k)) q) :=
        Subsingleton.elim _ _
      rw [← range_relToAbsMap_eq_ker_pullback (Skel D (k + 1)) (skelSub D k) q] at hker
      rcases hker with ⟨r, rfl⟩
      rw [Subsingleton.elim r 0, map_zero]

/-! ### Cellular coboundary compatibility and main isomorphism -/

private noncomputable def skelDelta (D : DeltaSet) (k : ℕ) :
    SingCohomology (Skel D k) k →ₗ[ZMod 2]
      RelSingCohomology (Skel D (k + 1)) (skelSub D k) (k + 1) :=
  (connectingMap (Skel D (k + 1)) (skelSub D k) k).comp
    (cohomologyMap ((skelSubHomeomorph D k).symm : C(skelSub D k, Skel D k)) k)

private noncomputable def skelRetractCochain (D : DeltaSet) (k : ℕ) :
    SingCochain (Skel D k) k →ₗ[ZMod 2] DeltaCochain D k where
  toFun φ σ := φ (skelLift D k le_rfl σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma skelLift_comp_faceMap (D : DeltaSet) (k : ℕ) (σ : D.simplex (k + 1))
    (i : Fin (k + 2)) :
    (skelLift D (k + 1) le_rfl σ).comp (faceMap i) =
      (skelIncl D k).comp (skelLift D k le_rfl (D.face i σ)) := by
  ext t
  change deltaSetLift D (k + 1) σ (faceMap i t) = deltaSetLift D k (D.face i σ) t
  exact congrArg (fun f : SingSimplex (DeltaSetReal D) k => f t)
    (deltaSetLift_comp_faceMap D k σ i)

private lemma relSkelEval_skelDelta (D : DeltaSet) (k : ℕ)
    (φ : LinearMap.ker (coboundary (Skel D k) k)) :
    relSkelEval D k (skelDelta D k (toCohomologyClass k φ)) =
      deltaCoboundary D k (skelRetractCochain D k φ.1) := by
  let eInv : C(skelSub D k, Skel D k) := (skelSubHomeomorph D k).symm
  have hpull : cohomologyMap eInv k (toCohomologyClass k φ) =
      toCohomologyClass k ⟨cochainPullback eInv k φ.1, by
        change coboundary (skelSub D k) k (cochainPullback eInv k φ.1) = 0
        rw [coboundary_pullback, φ.2, map_zero]⟩ := by
    cases k <;> rfl
  have hconn : connectingMap (Skel D (k + 1)) (skelSub D k) k
      (cohomologyMap eInv k (toCohomologyClass k φ)) =
      Submodule.Quotient.mk (connectingCocycle (Skel D (k + 1)) (skelSub D k) k
        ⟨cochainPullback eInv k φ.1, by
          change coboundary (skelSub D k) k (cochainPullback eInv k φ.1) = 0
          rw [coboundary_pullback, φ.2, map_zero]⟩) := by
    rw [hpull]; cases k <;> rfl
  funext σ
  change relEvalSimplex (k + 1) (relCohomologyMap (skelLift D (k + 1) le_rfl σ)
    (fun _ hb => skelLift_bdry_mem_sub D k σ hb) (k + 1)
    (connectingMap (Skel D (k + 1)) (skelSub D k) k (cohomologyMap eInv k (toCohomologyClass k φ)))) = _
  rw [hconn, relCohomologyMap_succ_mk, relEvalSimplex_succ_mk]
  change ∑ i : Fin (k + 2), extendCochain (Skel D (k + 1)) (skelSub D k) k (cochainPullback eInv k φ.1)
      ((skelLift D (k + 1) le_rfl σ).comp (faceMap i)) =
    ∑ i : Fin (k + 2), φ.1 (skelLift D k le_rfl (D.face i σ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [skelLift_comp_faceMap]
  have hr : Set.range ((skelIncl D k).comp (skelLift D k le_rfl (D.face i σ))) ⊆ skelSub D k := by
    rintro _ ⟨t, rfl⟩; exact (skelLift D k le_rfl (D.face i σ) t).2
  change (if h : _ then φ.1 (eInv.comp (liftSimplex (skelSub D k) _ h)) else 0) = _
  rw [dif_pos hr]
  congr 1

private lemma deltaSetRetractCohom_of_rel (D : DeltaSet) (r : ℕ)
    (z : SingCohomology (DeltaSetReal D) (r + 1))
    (x : RelSingCohomology (Skel D (r + 1)) (skelSub D r) (r + 1))
    (hrel : relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1) x =
      cohomologyMap (subtypeIncl (Skel D (r + 1))) (r + 1) z) :
    ∃ hcoc : deltaCoboundary D (r + 1) (relSkelEval D r x) = 0,
      deltaSetRetractCohom D (r + 1) z =
        toDeltaCohomology D (r + 1) ⟨relSkelEval D r x, hcoc⟩ := by
  induction z using Submodule.Quotient.induction_on with
  | H Φ =>
    induction x using Submodule.Quotient.induction_on with
    | H φ =>
      have heval : relSkelEval D r (Submodule.Quotient.mk φ) = skelRetractCochain D (r + 1) φ.1.1 := by
        funext σ
        change relEvalSimplex (r + 1) (relCohomologyMap (skelLift D (r + 1) le_rfl σ)
          (fun _ hb => skelLift_bdry_mem_sub D r σ hb) (r + 1) (Submodule.Quotient.mk φ)) = _
        rw [relCohomologyMap_succ_mk, relEvalSimplex_succ_mk]
        rfl
      have hdiff : Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer (Skel D (r + 1)) r))
          (⟨φ.1.1, congrArg Subtype.val φ.2⟩ : LinearMap.ker (coboundary (Skel D (r + 1)) (r + 1))) =
          Submodule.Quotient.mk ⟨cochainPullback (subtypeIncl (Skel D (r + 1))) (r + 1) Φ.1, by
            change coboundary _ (r + 1) (cochainPullback (subtypeIncl _) (r + 1) Φ.1) = 0
            rw [coboundary_pullback, Φ.2, map_zero]⟩ := hrel
      rw [Submodule.Quotient.eq] at hdiff
      rcases hdiff with ⟨α, hα⟩
      have hα' : coboundary (Skel D (r + 1)) r α =
          φ.1.1 - cochainPullback (subtypeIncl (Skel D (r + 1))) (r + 1) Φ.1 :=
        congrArg Subtype.val hα
      let ψ : DeltaCochain D r := fun τ => α ((skelIncl D r).comp (skelLift D r le_rfl τ))
      have hcob : deltaCoboundary D r ψ =
          relSkelEval D r (Submodule.Quotient.mk φ) - deltaSetRetractCochain D (r + 1) Φ.1 := by
        funext σ
        rw [heval]
        have h1 := congrFun hα' (skelLift D (r + 1) le_rfl σ)
        change (∑ i : Fin (r + 2), α ((skelIncl D r).comp (skelLift D r le_rfl (D.face i σ)))) =
          φ.1.1 (skelLift D (r + 1) le_rfl σ) - Φ.1 (deltaSetLift D (r + 1) σ)
        have h2 : ∑ i : Fin (r + 2), α ((skelIncl D r).comp (skelLift D r le_rfl (D.face i σ))) =
            coboundary (Skel D (r + 1)) r α (skelLift D (r + 1) le_rfl σ) := by
          change _ = ∑ i : Fin (r + 2), α ((skelLift D (r + 1) le_rfl σ).comp (faceMap i))
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [skelLift_comp_faceMap]
        rw [h2, h1]; rfl
      have hΦ_coc : deltaCoboundary D (r + 1) (deltaSetRetractCochain D (r + 1) Φ.1) = 0 := by
        rw [deltaSetRetractCochain_coboundary, Φ.2, map_zero]
      have hcoc : deltaCoboundary D (r + 1) (relSkelEval D r (Submodule.Quotient.mk φ)) = 0 := by
        have hdd : deltaCoboundary D (r + 1) (deltaCoboundary D r ψ) = 0 := by
          change ((deltaCoboundary D (r + 1)).comp (deltaCoboundary D r)) ψ = 0
          rw [deltaCoboundary_comp]; rfl
        rw [hcob, map_sub, hΦ_coc, sub_zero] at hdd
        exact hdd
      refine ⟨hcoc, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      refine ⟨ψ, ?_⟩
      apply Subtype.ext; ext σ
      change deltaCoboundary D r ψ σ =
        deltaSetRetractCochain D (r + 1) Φ.1 σ - relSkelEval D r (Submodule.Quotient.mk φ) σ
      rw [hcob]
      simp [CharTwo.sub_eq_add, add_comm]

/-- Canonical restriction `deltaSetRetractCohom D m : H^m(|D|; ℤ₂) → H^m_Δ(D; ℤ₂)`
is bijective for every Δ-set `D` and every `m ≥ 1`. -/
theorem deltaSetRetractCohom_bijective (D : DeltaSet) {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (deltaSetRetractCohom D m) := by
  cases m with
  | zero => omega
  | succ r =>
    have hstab := cohomologyMap_skel_bijective D (r + 1) (relCohomology_skel_subsingleton D)
    have hj_surj : Function.Surjective
        (relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1)) := by
      intro y
      haveI := cohomology_skel_subsingleton_gt D r (r + 1) (by omega)
      let e : C(Skel D r, skelSub D r) := skelSubHomeomorph D r
      let eInv : C(skelSub D r, Skel D r) := (skelSubHomeomorph D r).symm
      haveI : Subsingleton (SingCohomology (skelSub D r) (r + 1)) := ⟨fun a b => by
        have ha : cohomologyMap eInv (r + 1) (cohomologyMap e (r + 1) a) = a := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp']
          have : e.comp eInv = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
          rw [this, cohomologyMap_id]; rfl
        have hb : cohomologyMap eInv (r + 1) (cohomologyMap e (r + 1) b) = b := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp']
          have : e.comp eInv = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
          rw [this, cohomologyMap_id]; rfl
        rw [← ha, ← hb, Subsingleton.elim (cohomologyMap e (r + 1) a) (cohomologyMap e (r + 1) b)]⟩
      have hker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (skelSub D r)) (r + 1)) :=
        Subsingleton.elim _ _
      rw [← range_relToAbsMap_eq_ker_pullback (Skel D (r + 1)) (skelSub D r) (r + 1)] at hker
      exact hker
    have hincl_inj : Function.Injective (cohomologyMap (skelIncl D (r + 1)) (r + 1)) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      let e : C(Skel D (r + 1), skelSub D (r + 1)) := skelSubHomeomorph D (r + 1)
      let eInv : C(skelSub D (r + 1), Skel D (r + 1)) := (skelSubHomeomorph D (r + 1)).symm
      have hsub : cohomologyMap (subtypeIncl (skelSub D (r + 1))) (r + 1) y = 0 := by
        have hcomp : (subtypeIncl (skelSub D (r + 1))).comp e = skelIncl D (r + 1) := rfl
        have h1 : cohomologyMap e (r + 1) (cohomologyMap (subtypeIncl (skelSub D (r + 1))) (r + 1) y) = 0 := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp', hcomp]; exact hy
        have h2 := congrArg (cohomologyMap eInv (r + 1)) h1
        rw [map_zero, ← LinearMap.comp_apply, ← cohomologyMap_comp'] at h2
        have hid : e.comp eInv = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
        rw [hid, cohomologyMap_id] at h2; exact h2
      have hker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (skelSub D (r + 1))) (r + 1)) := hsub
      rw [← range_relToAbsMap_eq_ker_pullback (Skel D (r + 2)) (skelSub D (r + 1)) (r + 1)] at hker
      rcases hker with ⟨w, rfl⟩
      haveI := relCohomology_skel_subsingleton D (r + 1) (r + 1) (by omega)
      rw [Subsingleton.elim w 0, map_zero]
    constructor
    · -- Injectivity
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨x, hx⟩ := hj_surj (cohomologyMap (subtypeIncl (Skel D (r + 1))) (r + 1) z)
      obtain ⟨hcoc, hrec⟩ := deltaSetRetractCohom_of_rel D r z x hx
      rw [hz] at hrec
      have hmk0 : (Submodule.Quotient.mk ⟨relSkelEval D r x, hcoc⟩ :
          DeltaCohomology D (r + 1)) = 0 := hrec.symm
      rw [Submodule.Quotient.mk_eq_zero] at hmk0
      rcases hmk0 with ⟨ψ, hψ⟩
      have hψ' : deltaCoboundary D r ψ = relSkelEval D r x := congrArg Subtype.val hψ
      have hu : ∃ u : SingCohomology (Skel D r) r, relSkelEval D r (skelDelta D r u) = deltaCoboundary D r ψ := by
        cases r with
        | zero =>
          obtain ⟨u, hu⟩ := (evalSkelZero_bijective D).2 ψ
          exact ⟨u, by
            change relSkelEval D 0 (skelDelta D 0 (toCohomologyClass 0 u)) = _
            rw [relSkelEval_skelDelta D 0 u]
            exact congrArg (deltaCoboundary D 0) hu⟩
        | succ s =>
          obtain ⟨w, hw⟩ := (relSkelEval_bijective D s).2 ψ
          refine ⟨relToAbsMap (Skel D (s + 1)) (skelSub D s) (s + 1) w, ?_⟩
          induction w using Submodule.Quotient.induction_on with
          | H φ =>
            have hmk : relToAbsMap (Skel D (s + 1)) (skelSub D s) (s + 1) (Submodule.Quotient.mk φ) =
                toCohomologyClass (s + 1) ⟨φ.1.1, congrArg Subtype.val φ.2⟩ := rfl
            have hev : relSkelEval D s (Submodule.Quotient.mk φ) = skelRetractCochain D (s + 1) φ.1.1 := by
              funext σ
              change relEvalSimplex (s + 1) (relCohomologyMap (skelLift D (s + 1) le_rfl σ)
                (fun _ hb => skelLift_bdry_mem_sub D s σ hb) (s + 1) (Submodule.Quotient.mk φ)) = _
              rw [relCohomologyMap_succ_mk, relEvalSimplex_succ_mk]
              rfl
            rw [hmk, relSkelEval_skelDelta D (s + 1) ⟨φ.1.1, congrArg Subtype.val φ.2⟩, ← hev, hw]
      rcases hu with ⟨u, hu⟩
      have hx_eq : x = skelDelta D r u := (relSkelEval_bijective D r).1 (by rw [hu, hψ'])
      have hy0 : cohomologyMap (subtypeIncl (Skel D (r + 1))) (r + 1) z = 0 := by
        rw [← hx, hx_eq]
        change relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1)
          (connectingMap (Skel D (r + 1)) (skelSub D r) r _) = 0
        have hmem : connectingMap (Skel D (r + 1)) (skelSub D r) r
            (cohomologyMap ((skelSubHomeomorph D r).symm : C(skelSub D r, Skel D r)) r u) ∈
            LinearMap.ker (relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1)) := by
          rw [← range_connectingMap_eq_ker_relToAbsMap]
          exact ⟨_, rfl⟩
        exact hmem
      have hcomp : (subtypeIncl (Skel D (r + 2))).comp (skelIncl D (r + 1)) =
          subtypeIncl (Skel D (r + 1)) := rfl
      have hy1 : cohomologyMap (skelIncl D (r + 1)) (r + 1)
          (cohomologyMap (subtypeIncl (Skel D (r + 2))) (r + 1) z) = 0 := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp', hcomp]; exact hy0
      exact hstab.1 ((hincl_inj (hy1.trans (map_zero _).symm)).trans (map_zero _).symm)
    · -- Surjectivity
      intro w
      induction w using Submodule.Quotient.induction_on with
      | H c =>
        obtain ⟨x, hx⟩ := (relSkelEval_bijective D r).2 c.1
        let y := relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1) x
        have hδy : skelDelta D (r + 1) y = 0 := by
          apply (relSkelEval_bijective D (r + 1)).1
          rw [map_zero]
          induction x using Submodule.Quotient.induction_on with
          | H φ =>
            have hmk : relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1) (Submodule.Quotient.mk φ) =
                toCohomologyClass (r + 1) ⟨φ.1.1, congrArg Subtype.val φ.2⟩ := rfl
            change relSkelEval D (r + 1) (skelDelta D (r + 1)
              (relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1) (Submodule.Quotient.mk φ))) = 0
            rw [hmk, relSkelEval_skelDelta D (r + 1) ⟨φ.1.1, congrArg Subtype.val φ.2⟩]
            have hev : relSkelEval D r (Submodule.Quotient.mk φ) = skelRetractCochain D (r + 1) φ.1.1 := by
              funext σ
              change relEvalSimplex (r + 1) (relCohomologyMap (skelLift D (r + 1) le_rfl σ)
                (fun _ hb => skelLift_bdry_mem_sub D r σ hb) (r + 1) (Submodule.Quotient.mk φ)) = _
              rw [relCohomologyMap_succ_mk, relEvalSimplex_succ_mk]
              rfl
            rw [← hev, hx]; exact c.2
        have hy_ker : cohomologyMap ((skelSubHomeomorph D (r + 1)).symm : C(skelSub D (r + 1), Skel D (r + 1))) (r + 1) y ∈
            LinearMap.ker (connectingMap (Skel D (r + 2)) (skelSub D (r + 1)) (r + 1)) := hδy
        rw [← range_pullback_eq_ker_connectingMap] at hy_ker
        rcases hy_ker with ⟨y₁, hy₁⟩
        obtain ⟨z, hz⟩ := hstab.2 y₁
        have hz_rel : relToAbsMap (Skel D (r + 1)) (skelSub D r) (r + 1) x =
            cohomologyMap (subtypeIncl (Skel D (r + 1))) (r + 1) z := by
          have h1 := congrArg (cohomologyMap (skelSubHomeomorph D (r + 1) : C(Skel D (r + 1), skelSub D (r + 1))) (r + 1)) hy₁
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp', ← LinearMap.comp_apply, ← cohomologyMap_comp'] at h1
          have hid : ((skelSubHomeomorph D (r + 1)).symm : C(skelSub D (r + 1), Skel D (r + 1))).comp
              (skelSubHomeomorph D (r + 1) : C(Skel D (r + 1), skelSub D (r + 1))) = ContinuousMap.id _ :=
            ContinuousMap.ext fun _ => rfl
          rw [hid, cohomologyMap_id, LinearMap.id_apply] at h1
          have hcomp : (subtypeIncl (Skel D (r + 2))).comp
              ((subtypeIncl (skelSub D (r + 1))).comp (skelSubHomeomorph D (r + 1) : C(Skel D (r + 1), skelSub D (r + 1)))) =
              subtypeIncl (Skel D (r + 1)) := rfl
          change y = _
          rw [← h1, ← hz, ← LinearMap.comp_apply, ← cohomologyMap_comp', hcomp]
        obtain ⟨hcoc, hrec⟩ := deltaSetRetractCohom_of_rel D r z x hz_rel
        refine ⟨z, ?_⟩
        rw [hrec]
        change Submodule.Quotient.mk ⟨relSkelEval D r x, hcoc⟩ = Submodule.Quotient.mk c
        congr 1; apply Subtype.ext; exact hx

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

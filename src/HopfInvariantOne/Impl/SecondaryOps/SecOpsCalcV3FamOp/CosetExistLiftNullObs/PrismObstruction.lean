import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-!
# Basepoint-Normalized Cocycles, Sphere Detection, and Pinched Fundamental Prisms

Supporting infrastructure for `M10M_SQFAM_COSET_EXIST_LIFT_NULL_OBS`:
1. Basepoint-normalized singular cocycle representative `c₀` of `ι_q` with
   `c₀ (const (emBasepoint q)) = 0` and `c₀ (emSimplexMap (oneEMSimplex q)) = 1`.
2. Sphere cohomology detection: for `g : S^q → emSpace q` sending `sphereSouth q ↦ emBasepoint q`,
   if `c₀ (g ∘ stdSimplexToSphere q) = 0`, then `cohomologyMap g q ι_q = 0`.
3. Prism homotopy coboundary identity for singular cocycles over `ℤ₂`.
4. Pinched fundamental prism map `θ_p : I × Δ^p → emSpace (p + 1)` vanishing on
   `{0, 1} × Δ^p ∪ I × ∂Δ^p` with prism evaluation sum `1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction

open CategoryTheory
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-! ### 1. Basepoint-normalized cocycle representative -/

private lemma nat_zmod2_odd (n : ℕ) (h : n % 2 = 1) : ((n : ℕ) : ZMod 2) = 1 := by
  have h1 : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod n 2).symm
  rw [h1, h]; simp

/-- Every singular `q`-cohomology class (`q ≥ 1`) on `Y` has a cocycle representative vanishing
on the constant `q`-simplex at `y₀`. -/
theorem exists_basepoint_normalized_cocycle {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    {q : ℕ} (hq : 1 ≤ q) (u : SingCohomology Y q) :
    ∃ c₀ : LinearMap.ker (coboundary Y q),
      toCohomologyClass q c₀ = u ∧
      c₀.1 (ContinuousMap.const (StdSimplex q) y₀) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  by_cases hpar : p % 2 = 0
  · refine ⟨c, rfl, ?_⟩
    have hcoc : coboundary Y (p + 1) c.1 (ContinuousMap.const (StdSimplex (p + 2)) y₀) = 0 :=
      congrFun c.2 (ContinuousMap.const (StdSimplex (p + 2)) y₀)
    have hsum : coboundary Y (p + 1) c.1 (ContinuousMap.const (StdSimplex (p + 2)) y₀) =
        ∑ _i : Fin (p + 3), c.1 (ContinuousMap.const (StdSimplex (p + 1)) y₀) := by
      change ∑ i : Fin (p + 3), c.1 ((ContinuousMap.const (StdSimplex (p + 2)) y₀).comp (faceMap i)) = _
      rfl
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nat_zmod2_odd (p + 3) (by omega), one_mul] at hcoc
    exact hcoc
  · classical
    let a : SingCochain Y p := fun σ =>
      if σ = ContinuousMap.const (StdSimplex p) y₀ then
        c.1 (ContinuousMap.const (StdSimplex (p + 1)) y₀)
      else 0
    let c₀ : LinearMap.ker (coboundary Y (p + 1)) := c + coboundaryToKer Y p a
    refine ⟨c₀, ?_, ?_⟩
    · change Submodule.Quotient.mk (c + coboundaryToKer Y p a) = Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq]
      have hsub : c + coboundaryToKer Y p a - c = coboundaryToKer Y p a := add_sub_cancel_left c _
      rw [hsub]
      exact ⟨a, rfl⟩
    · have hda : coboundary Y p a (ContinuousMap.const (StdSimplex (p + 1)) y₀) =
          c.1 (ContinuousMap.const (StdSimplex (p + 1)) y₀) := by
        change ∑ i : Fin (p + 2), a ((ContinuousMap.const (StdSimplex (p + 1)) y₀).comp (faceMap i)) = _
        have hcomp : ∀ i : Fin (p + 2),
            (ContinuousMap.const (StdSimplex (p + 1)) y₀).comp (faceMap i) =
              ContinuousMap.const (StdSimplex p) y₀ := fun _ => rfl
        simp_rw [hcomp]
        simp only [a, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          nat_zmod2_odd (p + 2) (by omega), one_mul]
      change c.1 (ContinuousMap.const (StdSimplex (p + 1)) y₀) +
        coboundary Y p a (ContinuousMap.const (StdSimplex (p + 1)) y₀) = 0
      rw [hda]
      exact CharTwo.add_self_eq_zero _

/-! ### 2. Evaluation of `c₀` on `oneEMSimplex q` -/

private lemma emCocycle_eq_zero_of_lt {q m : ℕ} (hm : m < q) (y : EMCocycle q m) :
    y = zeroEMCocycle q m := by
  apply Subtype.ext; funext α
  apply y.2.1 α
  intro hinj
  have hle := Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hle
  omega

private lemma emSimplexMap_eq_const_of_degenerate {q : ℕ} {x : (emSimpSet q).obj q}
    (hdeg : IsDegenerate (emSimpSet q) x) :
    emSimplexMap x = ContinuousMap.const (StdSimplex q) (emBasepoint q) := by
  rcases hdeg with ⟨m, α, y, hm, rfl⟩
  have hy : y = zeroEMCocycle q m := emCocycle_eq_zero_of_lt hm y
  subst hy
  have hnat : emSimplexMap ((emSimpSet q).map α (zeroEMCocycle q m)) =
      (emSimplexMap (zeroEMCocycle q m)).comp (SimplexCategory.toTop.map α) :=
    (geomRealUnit (emSimpSet q)).naturality α (zeroEMCocycle q m)
  rw [hnat]
  ext t
  exact geomRealUnit_zeroEMCocycle q m (SimplexCategory.toTop.map α t)

private lemma emFundSimpCocycle_mem_norm (q : ℕ) :
    (emFundSimpCocycle q).1 ∈ NormSimpCochain (emSimpSet q) q := by
  rintro x ⟨m, α, y, hm, rfl⟩
  have hy : y = zeroEMCocycle q m := emCocycle_eq_zero_of_lt hm y
  subst hy
  rfl

/-- Any basepoint-normalized cocycle representing `ι_q` evaluates to `1` on `oneEMSimplex q`. -/
theorem cocycle_eval_oneEMSimplex {q : ℕ} (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q)
    (c₀ : LinearMap.ker (coboundary (emSpace q) q))
    (hc₀_class : toCohomologyClass q c₀ = ι_q)
    (hc₀_base : c₀.1 (ContinuousMap.const (StdSimplex q) (emBasepoint q)) = 0) :
    c₀.1 (emSimplexMap (oneEMSimplex q)) = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  let zFun : SimpCochain (emSimpSet (p + 1)) (p + 1) :=
    simpCochainPullback (geomRealUnit (emSimpSet (p + 1))) (p + 1) c₀.1
  have hz_norm : zFun ∈ NormSimpCochain (emSimpSet (p + 1)) (p + 1) := by
    intro x hdeg
    change c₀.1 (emSimplexMap x) = 0
    rw [emSimplexMap_eq_const_of_degenerate hdeg]
    exact hc₀_base
  have hz_ker : normSimpCoboundary (emSimpSet (p + 1)) (p + 1) ⟨zFun, hz_norm⟩ = 0 := by
    apply Subtype.ext
    change simpCoboundary (emSimpSet (p + 1)) (p + 1) zFun = 0
    rw [simpCoboundary_pullback]
    have hc2 : simpCoboundary (singSimpSet (GeomReal (emSimpSet (p + 1)))) (p + 1) c₀.1 = 0 := c₀.2
    rw [hc2, map_zero]
  let zKer : LinearMap.ker (normSimpCoboundary (emSimpSet (p + 1)) (p + 1)) :=
    ⟨⟨zFun, hz_norm⟩, hz_ker⟩
  let fundKer : LinearMap.ker (normSimpCoboundary (emSimpSet (p + 1)) (p + 1)) :=
    ⟨⟨(emFundSimpCocycle (p + 1)).1, emFundSimpCocycle_mem_norm (p + 1)⟩,
      Subtype.ext (emFundSimpCocycle (p + 1)).2⟩
  have hnorm_eq :
      normToSimpCohom (emSimpSet (p + 1)) (p + 1) (Submodule.Quotient.mk zKer) =
      normToSimpCohom (emSimpSet (p + 1)) (p + 1) (Submodule.Quotient.mk fundKer) := by
    have h1 : normToSimpCohom (emSimpSet (p + 1)) (p + 1) (Submodule.Quotient.mk zKer) =
        geomRealUnitCohom (emSimpSet (p + 1)) (p + 1) ι_q := by
      rw [← hc₀_class]; rfl
    have h2 : normToSimpCohom (emSimpSet (p + 1)) (p + 1) (Submodule.Quotient.mk fundKer) =
        emFundSimpClass (p + 1) := rfl
    rw [h1, h2, hι]
  have hq_eq : (Submodule.Quotient.mk zKer : NormSimpCohomology (emSimpSet (p + 1)) (p + 1)) =
      Submodule.Quotient.mk fundKer :=
    (normSimpCohomIso (emSimpSet (p + 1)) (p + 1)).1 hnorm_eq
  rw [Submodule.Quotient.eq] at hq_eq
  rcases hq_eq with ⟨b, hb⟩
  have hdiff : zFun (oneEMSimplex (p + 1)) - (emFundSimpCocycle (p + 1)).1 (oneEMSimplex (p + 1)) =
      simpCoboundary (emSimpSet (p + 1)) p b.1 (oneEMSimplex (p + 1)) := by
    have hval := congrArg (fun k : LinearMap.ker (normSimpCoboundary (emSimpSet (p + 1)) (p + 1)) =>
      k.1.1 (oneEMSimplex (p + 1))) hb
    exact hval.symm
  have hcob_zero : simpCoboundary (emSimpSet (p + 1)) p b.1 (oneEMSimplex (p + 1)) = 0 := by
    change ∑ i : Fin (p + 2), b.1 ((emSimpSet (p + 1)).map (SimplexCategory.δ i) (oneEMSimplex (p + 1))) = 0
    simp_rw [oneEMSimplex_face_eq_zero p]
    cases p with
    | zero =>
      rw [Fin.sum_univ_two]
      exact CharTwo.add_self_eq_zero _
    | succ r =>
      have hdeg0 : IsDegenerate (emSimpSet (r + 2)) (zeroEMCocycle (r + 2) (r + 1)) := by
        let α0 : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk 0 :=
          SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
        refine ⟨0, α0, zeroEMCocycle (r + 2) 0, Nat.zero_lt_succ r, ?_⟩
        exact emCocycle_eq_zero_of_lt (by omega) _
      rw [b.2 _ hdeg0]
      simp
  rw [hcob_zero, sub_eq_zero] at hdiff
  have hfund1 : (emFundSimpCocycle (p + 1)).1 (oneEMSimplex (p + 1)) = 1 := by
    change (oneEMSimplex (p + 1)).1 (𝟙 _) = 1
    simp [oneEMSimplex]
  exact hdiff.trans hfund1

/-! ### 3. Sphere cohomology detection -/

private lemma singCohomology_subsingleton_of_unique {A : Type} [TopologicalSpace A]
    [Unique A] {k : ℕ} (hk : 1 ≤ k) : Subsingleton (SingCohomology A k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨p, rfl⟩
  refine ⟨fun u v => ?_⟩
  have hzero : ∀ w : SingCohomology A (p + 1), w = 0 := by
    intro w
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.Quotient.mk_eq_zero]
    have huniq_s : ∀ (m : ℕ) (σ : SingSimplex A m), σ = ContinuousMap.const (StdSimplex m) default :=
      fun _ σ => ContinuousMap.ext fun _ => Unique.eq_default _
    by_cases hpar : p % 2 = 0
    · refine ⟨0, ?_⟩
      apply Subtype.ext; ext σ
      rw [huniq_s (p + 1) σ, map_zero]
      have hcoc := congrFun c.2 (ContinuousMap.const (StdSimplex (p + 2)) default)
      have hsum : coboundary A (p + 1) c.1 (ContinuousMap.const (StdSimplex (p + 2)) default) =
          ∑ _i : Fin (p + 3), c.1 (ContinuousMap.const (StdSimplex (p + 1)) default) := rfl
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nat_zmod2_odd (p + 3) (by omega), one_mul] at hcoc
      exact hcoc.symm
    · refine ⟨fun _ => c.1 (ContinuousMap.const (StdSimplex (p + 1)) default), ?_⟩
      apply Subtype.ext; ext σ
      rw [huniq_s (p + 1) σ]
      change ∑ _i : Fin (p + 2), c.1 (ContinuousMap.const (StdSimplex (p + 1)) default) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nat_zmod2_odd (p + 2) (by omega), one_mul]
  rw [hzero u, hzero v]

private lemma relToAbsMap_sphere_bijective {q : ℕ} (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap (Sphere q) ({sphereSouth q} : Set (Sphere q)) q) := by
  let A : Set (Sphere q) := {sphereSouth q}
  haveI : Unique ↥A := ⟨⟨⟨sphereSouth q, rfl⟩⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
  obtain ⟨δ, hLES⟩ := long_exact_sequence_pair
  have hEx := (hLES (Sphere q) A).2
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
    have hmem : x ∈ LinearMap.range (δ (Sphere (p + 1)) A p) := by
      rw [(hEx p).2.2]; exact hx
    rcases hmem with ⟨y, rfl⟩
    cases p with
    | zero =>
      have hsurj0 : Function.Surjective (cohomologyMap (subtypeIncl A) 0) := by
        intro u
        let r : ZMod 2 := u.1 (ContinuousMap.const (StdSimplex 0) default)
        refine ⟨⟨fun _ => r, by
          ext σ; change ∑ _i : Fin 2, r = 0
          rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero r⟩, ?_⟩
        apply Subtype.ext; ext σ
        have hσ : σ = ContinuousMap.const (StdSimplex 0) default :=
          ContinuousMap.ext fun _ => Unique.eq_default _
        rw [hσ]; rfl
      obtain ⟨z, rfl⟩ := hsurj0 y
      have hz : cohomologyMap (subtypeIncl A) 0 z ∈ LinearMap.ker (δ (Sphere 1) A 0) := by
        rw [← (hEx 0).2.1]; exact ⟨z, rfl⟩
      exact hz
    | succ r =>
      haveI : Subsingleton (SingCohomology ↥A (r + 1)) :=
        singCohomology_subsingleton_of_unique (Nat.succ_pos r)
      rw [Subsingleton.elim y 0, map_zero]
  · intro u
    haveI : Subsingleton (SingCohomology ↥A q) := singCohomology_subsingleton_of_unique hq
    have hu : u ∈ LinearMap.range (relToAbsMap (Sphere q) A q) := by
      rw [(hEx q).1]
      exact Subsingleton.elim _ 0
    exact hu

private lemma emFundSphereMap_south (q : ℕ) (hq : 1 ≤ q) :
    emFundSphereMap q hq (sphereSouth q) = emBasepoint q := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  let t₀ : StdSimplex (p + 1) := faceMap (0 : Fin (p + 2))
    ⟨fun (i : Fin (p + 1)) => if i = 0 then (1 : NNReal) else 0, by
      change ∑ i : Fin (p + 1), (if i = 0 then (1 : NNReal) else 0) = 1; simp⟩
  have ht₀ : t₀ ∈ stdSimplexBoundary (p + 1) := faceMap_mem_boundary 0 _
  rw [← stdSimplexToSphere_boundary (p + 1) t₀ ht₀]
  have h1 := congrArg (fun m : C(StdSimplex (p + 1), emSpace (p + 1)) => m t₀)
    (emFundSphereMap_comp_stdSimplexToSphere (p + 1) hq)
  exact h1.trans (geomRealUnit_oneEMSimplex_boundary (p + 1) hq t₀ ht₀)

/-- If a basepoint-normalized cocycle `c₀` representing `ι_q` vanishes on `g ∘ stdSimplexToSphere q`
for a pointed sphere map `g : S^q → emSpace q`, then `g* ι_q = 0`. -/
theorem sphere_cohom_eq_zero_of_eval_zero {q : ℕ} (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q)
    (c₀ : LinearMap.ker (coboundary (emSpace q) q))
    (hc₀_class : toCohomologyClass q c₀ = ι_q)
    (hc₀_base : c₀.1 (ContinuousMap.const (StdSimplex q) (emBasepoint q)) = 0)
    (g : C(Sphere q, emSpace q))
    (hg_south : g (sphereSouth q) = emBasepoint q)
    (heval : c₀.1 (g.comp (stdSimplexToSphere q)) = 0) :
    cohomologyMap g q ι_q = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  let A : Set (Sphere (p + 1)) := {sphereSouth (p + 1)}
  let B : Set (emSpace (p + 1)) := {emBasepoint (p + 1)}
  let c₀Rel : LinearMap.ker (relCoboundary (emSpace (p + 1)) B (p + 1)) :=
    ⟨⟨c₀.1, fun σ hσ => by
      have hconst : σ = ContinuousMap.const (StdSimplex (p + 1)) (emBasepoint (p + 1)) :=
        ContinuousMap.ext fun t => hσ ⟨t, rfl⟩
      rw [hconst]; exact hc₀_base⟩,
      Subtype.ext c₀.2⟩
  let uRel : RelSingCohomology (emSpace (p + 1)) B (p + 1) :=
    Submodule.Quotient.mk c₀Rel
  have huRel_abs : relToAbsMap (emSpace (p + 1)) B (p + 1) uRel = ι_q := hc₀_class
  let hMaps : ∀ (f : C(Sphere (p + 1), emSpace (p + 1))),
      f (sphereSouth (p + 1)) = emBasepoint (p + 1) → Set.MapsTo f A B :=
    fun f hf _ hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hf]
  have hmaps_to_south : Set.MapsTo (stdSimplexToSphere (p + 1)) (stdSimplexBdry (p + 1)) A :=
    fun t ht => stdSimplexToSphere_boundary (p + 1) t ht
  let evalSphere : RelSingCohomology (Sphere (p + 1)) A (p + 1) →ₗ[ZMod 2] ZMod 2 :=
    (stdSimplexEval (p + 1)).comp (relCohomologyMap (stdSimplexToSphere (p + 1)) hmaps_to_south (p + 1))
  have heval_formula : ∀ (f : C(Sphere (p + 1), emSpace (p + 1)))
      (hf : f (sphereSouth (p + 1)) = emBasepoint (p + 1)),
      evalSphere (relCohomologyMap f (hMaps f hf) (p + 1) uRel) =
        c₀.1 (f.comp (stdSimplexToSphere (p + 1))) := fun f hf => by
    change c₀.1 (f.comp ((stdSimplexToSphere (p + 1)).comp (ContinuousMap.id _))) = _
    rfl
  have hrelToAbs_nat : ∀ (f : C(Sphere (p + 1), emSpace (p + 1)))
      (hf : f (sphereSouth (p + 1)) = emBasepoint (p + 1)),
      relToAbsMap (Sphere (p + 1)) A (p + 1) (relCohomologyMap f (hMaps f hf) (p + 1) uRel) =
        cohomologyMap f (p + 1) ι_q := fun f hf => by
    rw [← huRel_abs]; rfl
  let v_fund : RelSingCohomology (Sphere (p + 1)) A (p + 1) :=
    relCohomologyMap (emFundSphereMap (p + 1) hq) (hMaps _ (emFundSphereMap_south (p + 1) hq)) (p + 1) uRel
  have hv_fund_ne : evalSphere v_fund ≠ 0 := by
    rw [heval_formula (emFundSphereMap (p + 1) hq) (emFundSphereMap_south (p + 1) hq),
      emFundSphereMap_comp_stdSimplexToSphere,
      cocycle_eval_oneEMSimplex hq ι_q hι c₀ hc₀_class hc₀_base]
    decide
  let e : RelSingCohomology (Sphere (p + 1)) A (p + 1) ≃ₗ[ZMod 2] SingCohomology (Sphere (p + 1)) (p + 1) :=
    LinearEquiv.ofBijective (relToAbsMap (Sphere (p + 1)) A (p + 1))
      (relToAbsMap_sphere_bijective hq)
  have hfin : Module.finrank (ZMod 2) (RelSingCohomology (Sphere (p + 1)) A (p + 1)) = 1 := by
    rw [e.finrank_eq]
    exact (sphere_cohomology (p + 1) hq (p + 1)).1 (Or.inr rfl)
  haveI : FiniteDimensional (ZMod 2) (RelSingCohomology (Sphere (p + 1)) A (p + 1)) :=
    Module.finite_of_finrank_pos (by omega)
  have hker_bot : LinearMap.ker evalSphere = ⊥ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker evalSphere
    have hrange_pos : 0 < Module.finrank (ZMod 2) (LinearMap.range evalSphere) := by
      refine Module.finrank_pos_iff.mpr ⟨⟨⟨evalSphere v_fund, ⟨v_fund, rfl⟩⟩, 0, ?_⟩⟩
      intro h; exact hv_fund_ne (congrArg Subtype.val h)
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker evalSphere) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  let v_g : RelSingCohomology (Sphere (p + 1)) A (p + 1) :=
    relCohomologyMap g (hMaps g hg_south) (p + 1) uRel
  have hv_g_zero : v_g = 0 := by
    have hmem : v_g ∈ LinearMap.ker evalSphere := by
      change evalSphere v_g = 0
      rw [heval_formula g hg_south, heval]
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hnat_g := hrelToAbs_nat g hg_south
  change relToAbsMap (Sphere (p + 1)) A (p + 1) v_g = cohomologyMap g (p + 1) ι_q at hnat_g
  rw [← hnat_g, hv_g_zero, map_zero]

/-! ### 4. Prism operator and cocycle homotopy difference identity -/

/-- Degeneracy map `s_k : Δ^{n+1} → Δ^n`. -/
noncomputable def degenMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

/-- Time coordinate `∑_{j > k} t_j` of the `k`-th prism simplex `Δ^{n+1} → I × Δ^n`. -/
noncomputable def prismTime {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval) where
  toFun t := ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ), by
    constructor
    · exact Finset.sum_nonneg (fun j _ => NNReal.coe_nonneg (t.1 j))
    · have hle :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ)) ≤
          ∑ j : Fin (n + 2), (t.1 j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => NNReal.coe_nonneg (t.1 j))
      have hsum : (∑ j : Fin (n + 2), (t.1 j : ℝ)) = 1 := by exact_mod_cast t.2
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ (fun j _ => ?_)
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

/-- The `k`-th prism simplex `Δ^{n+1} → I × Δ^n`. -/
noncomputable def prismMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  ContinuousMap.prodMk (prismTime k) (degenMap k)

/-- Composition of a homotopy `H : I × X → Y` with `(id × σ) ∘ prismMap k`. -/
noncomputable def prismSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {n : ℕ} (σ : SingSimplex X n) (k : Fin (n + 1)) :
    SingSimplex Y (n + 1) :=
  H.comp (ContinuousMap.prodMk (prismTime k) (σ.comp (degenMap k)))

private lemma toTopMap_apply_val_real {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    ((SimplexCategory.toTop.map f t).1 j : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), (t.1 i : ℝ) := by
  have h : (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
    change (SimplexCategory.toTopMap f t).1 j = _
    simp [SimplexCategory.toTopMap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    convert rfl
  rw [h]; push_cast; rfl

private lemma faceMap_coord_sum' {n : ℕ} (i : Fin (n + 2)) (P : Fin (n + 2) → Prop) [DecidablePred P]
    (t : StdSimplex n) :
    (∑ j ∈ Finset.univ.filter P, ((faceMap i t).1 j : ℝ)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => P (i.succAbove a)), (t.1 a : ℝ) := by
  have h1 : ∀ j : Fin (n + 2),
      ((faceMap i t).1 j : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ) :=
    fun j => toTopMap_apply_val_real (SimplexCategory.δ i) t j
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1; ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hjP, h⟩ => h ▸ hjP, fun hPa => ⟨i.succAbove a, hPa, rfl⟩⟩
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

private lemma succAbove_val_eq' {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  by_cases h : a.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt i a h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc i a (Nat.le_of_not_lt h), if_neg h]; rfl

private lemma prismTime_comp_face_lt' {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hik : i.1 < k.1) :
    (prismTime k).comp (faceMap i) =
      prismTime (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq', Fin.coe_pred]
  split_ifs <;> omega

private lemma prismTime_comp_face_gt' {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hki : k.1 + 1 < i.1) :
    (prismTime k).comp (faceMap i) = prismTime ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq']
  split_ifs <;> omega

private lemma prismTime_comp_face_eq_succ' {n : ℕ} (k : Fin (n + 1)) :
    (prismTime k.castSucc).comp (faceMap k.succ.castSucc) =
      (prismTime k.succ).comp (faceMap k.succ.castSucc) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.castSucc.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.succ.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)
  rw [faceMap_coord_sum', faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq',
    Fin.coe_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma prismTime_comp_face_zero' (n : ℕ) :
    (prismTime (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      ContinuousMap.const (StdSimplex n) (1 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 0 < j.1), ((faceMap 0 t).1 j : ℝ)) = 1
  rw [faceMap_coord_sum']
  have hall : Finset.univ.filter (fun a : Fin (n + 1) => 0 < ((0 : Fin (n + 2)).succAbove a).1) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eq', Fin.val_zero]
    split_ifs <;> omega
  rw [hall]; exact_mod_cast t.2

private lemma prismTime_comp_face_last' (n : ℕ) :
    (prismTime (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      ContinuousMap.const (StdSimplex n) (0 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => n < j.1),
      ((faceMap (Fin.last (n + 1)) t).1 j : ℝ)) = 0
  rw [faceMap_coord_sum']
  have hempty :
      Finset.univ.filter (fun a : Fin (n + 1) => n < ((Fin.last (n + 1)).succAbove a).1) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false,
      succAbove_val_eq', Fin.val_last]
    have ha : a.1 < n + 1 := a.isLt
    split_ifs; omega
  rw [hempty, Finset.sum_empty]

private lemma degenMap_comp_face_lt' {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hik : i.1 < k.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap ⟨i.1, by omega⟩).comp
        (degenMap (k.pred (by intro h0; rw [h0] at hik; simp at hik))) := by
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hik; simp at hik
  let k' : Fin (n + 1) := k.pred hk0
  let i' : Fin (n + 2) := ⟨i.1, by omega⟩
  have hi_eq : i = i'.castSucc := by ext; rfl
  have hk_eq : k = k'.succ := (Fin.succ_pred k hk0).symm
  have hle : i' ≤ k'.castSucc := by show i'.1 ≤ k'.1; simp only [i', k', Fin.coe_pred]; omega
  have hrel := SimplexCategory.δ_comp_σ_of_le hle
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

private lemma degenMap_comp_face_gt' {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hki : k.1 + 1 < i.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap (i.pred (by intro h0; rw [h0] at hki; simp at hki))).comp
        (degenMap ⟨k.1, by omega⟩) := by
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hki; simp at hki
  let i' : Fin (n + 2) := i.pred hi0
  let k' : Fin (n + 1) := ⟨k.1, by omega⟩
  have hi_eq : i = i'.succ := (Fin.succ_pred i hi0).symm
  have hk_eq : k = k'.castSucc := by ext; rfl
  have hlt : k'.castSucc < i' := by show k'.1 < i'.1; simp only [i', k', Fin.coe_pred]; omega
  have hrel := SimplexCategory.δ_comp_σ_of_gt hlt
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

private lemma degenMap_comp_face_self' {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]
  exact SimplexCategory.toTop.map_id _

private lemma degenMap_comp_face_succ' {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]
  exact SimplexCategory.toTop.map_id _

/-- Mod-2 cocycle homotopy difference identity: for any continuous homotopy `H : I × X → Y`
with `H(0, -) = f` and `H(1, -) = g`, and any `(p+1)`-cocycle `c` on `Y`,
`c (g ∘ σ) + c (f ∘ σ) = ∑ i, ∑ k, c (prismSimplex H (σ ∘ faceMap i) k)`. -/
theorem cocycle_homotopy_diff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) (f g : C(X, Y))
    (hf : ∀ x, H (0, x) = f x) (hg : ∀ x, H (1, x) = g x)
    (p : ℕ) (c : LinearMap.ker (coboundary Y (p + 1))) (σ : SingSimplex X (p + 1)) :
    c.1 (g.comp σ) + c.1 (f.comp σ) =
      ∑ i : Fin (p + 2), ∑ k : Fin (p + 1), c.1 (prismSimplex H (σ.comp (faceMap i)) k) := by
  let F : Fin (p + 2) × Fin (p + 3) → ZMod 2 := fun q =>
    c.1 ((prismSimplex H σ q.1).comp (faceMap q.2))
  have hPδ : ∑ q : Fin (p + 2) × Fin (p + 3), F q = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro k _
    exact congrFun c.2 (prismSimplex H σ k)
  let Off : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter (fun q => q.2.1 < q.1.1 ∨ q.1.1 + 1 < q.2.1)
  let Diag : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter (fun q => ¬ (q.2.1 < q.1.1 ∨ q.1.1 + 1 < q.2.1))
  have hsplit : (∑ q : Fin (p + 2) × Fin (p + 3), F q) = (∑ q ∈ Off, F q) + (∑ q ∈ Diag, F q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (p + 2) × Fin (p + 3) => q.2.1 < q.1.1 ∨ q.1.1 + 1 < q.2.1)]
  have hOff_eq : (∑ q ∈ Off, F q) =
      ∑ q : Fin (p + 2) × Fin (p + 1), c.1 (prismSimplex H (σ.comp (faceMap q.1)) q.2) := by
    refine Finset.sum_bij
      (fun q hq =>
        if h : q.2.1 < q.1.1 then
          (⟨q.2.1, by omega⟩, q.1.pred (by intro h0; rw [h0] at h; simp at h))
        else
          (q.2.pred (by
            have hor := (Finset.mem_filter.mp hq).2
            have hgt : q.1.1 + 1 < q.2.1 := hor.resolve_left h
            intro h0; rw [h0] at hgt; simp at hgt),
           ⟨q.1.1, by
            have hor := (Finset.mem_filter.mp hq).2
            have hgt : q.1.1 + 1 < q.2.1 := hor.resolve_left h
            omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      have hor₁ := (Finset.mem_filter.mp hq₁).2
      have hor₂ := (Finset.mem_filter.mp hq₂).2
      by_cases h₁ : q₁.2.1 < q₁.1.1 <;> by_cases h₂ : q₂.2.1 < q₂.1.1
      · simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩; ext
        · have hb' : q₁.1.1 - 1 = q₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
          omega
        · simpa using congrArg Fin.val ha
      · have hgt₂ : q₂.1.1 + 1 < q₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_pos h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : q₁.2.1 = q₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : q₁.1.1 - 1 = q₂.1.1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : q₁.1.1 + 1 < q₁.2.1 := hor₁.resolve_left h₁
        simp only [dif_neg h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : q₁.2.1 - 1 = q₂.2.1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : q₁.1.1 = q₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : q₁.1.1 + 1 < q₁.2.1 := hor₁.resolve_left h₁
        have hgt₂ : q₂.1.1 + 1 < q₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_neg h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩; ext
        · simpa using congrArg Fin.val hb
        · have ha' : q₁.2.1 - 1 = q₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
          omega
    · intro q _
      by_cases hq : q.1.1 ≤ q.2.1
      · refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hlt : (q.1.castSucc : Fin (p + 3)).1 < q.2.succ.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_pos hlt]; ext <;> simp
      · refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hnot : ¬ (q.1.succ : Fin (p + 3)).1 < q.2.castSucc.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_neg hnot]; ext <;> simp
    · intro q hq
      have hor := (Finset.mem_filter.mp hq).2
      by_cases h : q.2.1 < q.1.1
      · simp only [dif_pos h]; dsimp only [F]; apply congrArg c.1; ext t
        have ht : prismTime q.1 (faceMap q.2 t) =
            prismTime (q.1.pred (by intro h0; rw [h0] at h; simp at h)) t :=
          ContinuousMap.congr_fun (prismTime_comp_face_lt' h) t
        have hd : degenMap q.1 (faceMap q.2 t) =
            faceMap ⟨q.2.1, by omega⟩ (degenMap (q.1.pred (by intro h0; rw [h0] at h; simp at h)) t) :=
          ContinuousMap.congr_fun (degenMap_comp_face_lt' h) t
        change H (prismTime q.1 (faceMap q.2 t), σ (degenMap q.1 (faceMap q.2 t))) =
          H (prismTime _ t, σ (faceMap ⟨q.2.1, by omega⟩ (degenMap _ t)))
        rw [ht, hd]
      · have hgt : q.1.1 + 1 < q.2.1 := hor.resolve_left h
        simp only [dif_neg h]; dsimp only [F]; apply congrArg c.1; ext t
        have ht : prismTime q.1 (faceMap q.2 t) = prismTime ⟨q.1.1, by omega⟩ t :=
          ContinuousMap.congr_fun (prismTime_comp_face_gt' hgt) t
        have hd : degenMap q.1 (faceMap q.2 t) =
            faceMap (q.2.pred (by intro h0; rw [h0] at hgt; simp at hgt)) (degenMap ⟨q.1.1, by omega⟩ t) :=
          ContinuousMap.congr_fun (degenMap_comp_face_gt' hgt) t
        change H (prismTime q.1 (faceMap q.2 t), σ (degenMap q.1 (faceMap q.2 t))) =
          H (prismTime ⟨q.1.1, by omega⟩ t, σ (faceMap (q.2.pred _) (degenMap ⟨q.1.1, by omega⟩ t)))
        rw [ht, hd]
  have hDiag_eq : (∑ q ∈ Diag, F q) = c.1 (g.comp σ) + c.1 (f.comp σ) := by
    have hDiag_split :
        (∑ q ∈ Diag, F q) =
        (∑ k : Fin (p + 2), F (k, k.castSucc)) + (∑ k : Fin (p + 2), F (k, k.succ)) := by
      let D₁ := Finset.univ.filter (fun q : Fin (p + 2) × Fin (p + 3) => q.2.1 = q.1.1)
      let D₂ := Finset.univ.filter (fun q : Fin (p + 2) × Fin (p + 3) => q.2.1 = q.1.1 + 1)
      have hU : Diag = D₁ ∪ D₂ := by
        ext q; simp only [Diag, D₁, D₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]; intro q h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      rw [hU, Finset.sum_union hdisj]; congr 1
      · refine Finset.sum_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro q₁ h1 q₂ h2 heq
          dsimp only at heq
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val heq
          ext
          · exact hv
          · omega
        · intro k _; exact ⟨(k, k.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro q hq; have hq' := (Finset.mem_filter.mp hq).2; congr 1; ext; rfl; exact hq'
      · refine Finset.sum_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro q₁ h1 q₂ h2 heq
          dsimp only at heq
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val heq
          ext
          · exact hv
          · omega
        · intro k _; exact ⟨(k, k.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro q hq; have hq' := (Finset.mem_filter.mp hq).2; congr 1; ext; rfl; exact hq'
    rw [hDiag_split, Fin.sum_univ_succ (f := fun k : Fin (p + 2) => F (k, k.castSucc)),
      Fin.sum_univ_castSucc (f := fun k : Fin (p + 2) => F (k, k.succ))]
    have h0 : F (0, (0 : Fin (p + 2)).castSucc) = c.1 (g.comp σ) := by
      dsimp only [F]; apply congrArg c.1; ext t
      have ht : prismTime (0 : Fin (p + 2)) (faceMap (0 : Fin (p + 3)) t) = 1 :=
        ContinuousMap.congr_fun (prismTime_comp_face_zero' (p + 1)) t
      have hd : degenMap (0 : Fin (p + 2)) (faceMap (0 : Fin (p + 3)) t) = t :=
        ContinuousMap.congr_fun (degenMap_comp_face_self' (0 : Fin (p + 2))) t
      change H (prismTime 0 (faceMap 0 t), σ (degenMap 0 (faceMap 0 t))) = g (σ t)
      rw [ht, hd]; exact hg (σ t)
    have hlast : F (Fin.last (p + 1), (Fin.last (p + 1)).succ) = c.1 (f.comp σ) := by
      dsimp only [F]; apply congrArg c.1; ext t
      have ht : prismTime (Fin.last (p + 1)) (faceMap (Fin.last (p + 2)) t) = 0 :=
        ContinuousMap.congr_fun (prismTime_comp_face_last' (p + 1)) t
      have hd : degenMap (Fin.last (p + 1)) (faceMap (Fin.last (p + 2)) t) = t := by
        simpa [Fin.succ_last] using ContinuousMap.congr_fun (degenMap_comp_face_succ' (Fin.last (p + 1))) t
      change H (prismTime (Fin.last (p + 1)) (faceMap (Fin.last (p + 2)) t),
          σ (degenMap (Fin.last (p + 1)) (faceMap (Fin.last (p + 2)) t))) = f (σ t)
      rw [ht, hd]; exact hf (σ t)
    have hpair : ∀ k : Fin (p + 1), F (k.succ, k.succ.castSucc) = F (k.castSucc, k.castSucc.succ) := by
      intro k; dsimp only [F]; apply congrArg c.1; ext t
      have hface_eq : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hface_eq]
      have ht : prismTime k.castSucc (faceMap k.succ.castSucc t) =
          prismTime k.succ (faceMap k.succ.castSucc t) :=
        ContinuousMap.congr_fun (prismTime_comp_face_eq_succ' k) t
      have hd1 : degenMap k.succ (faceMap k.succ.castSucc t) = t :=
        ContinuousMap.congr_fun (degenMap_comp_face_self' k.succ) t
      have hd2 : degenMap k.castSucc (faceMap k.succ.castSucc t) = t := by
        rw [← hface_eq]
        exact ContinuousMap.congr_fun (degenMap_comp_face_succ' k.castSucc) t
      change H (prismTime k.succ (faceMap k.succ.castSucc t),
          σ (degenMap k.succ (faceMap k.succ.castSucc t))) =
        H (prismTime k.castSucc (faceMap k.succ.castSucc t),
          σ (degenMap k.castSucc (faceMap k.succ.castSucc t)))
      rw [← ht, hd1, hd2]
    rw [h0, hlast]; simp_rw [hpair]
    set S_mid := ∑ k : Fin (p + 1), F (k.castSucc, k.castSucc.succ)
    calc (c.1 (g.comp σ) + S_mid) + (S_mid + c.1 (f.comp σ))
        = (c.1 (g.comp σ) + c.1 (f.comp σ)) + (S_mid + S_mid) := by abel
      _ = c.1 (g.comp σ) + c.1 (f.comp σ) := by rw [CharTwo.add_self_eq_zero S_mid, add_zero]
  rw [hsplit, hOff_eq, hDiag_eq] at hPδ
  have hsum_eq :
      ∑ i : Fin (p + 2), ∑ k : Fin (p + 1), c.1 (prismSimplex H (σ.comp (faceMap i)) k) =
      ∑ q : Fin (p + 2) × Fin (p + 1), c.1 (prismSimplex H (σ.comp (faceMap q.1)) q.2) :=
    (Fintype.sum_prod_type (f := fun q : Fin (p + 2) × Fin (p + 1) =>
      c.1 (prismSimplex H (σ.comp (faceMap q.1)) q.2))).symm
  rw [hsum_eq]
  have hadd := congrArg (fun z : ZMod 2 => z + (c.1 (g.comp σ) + c.1 (f.comp σ))) hPδ
  dsimp only at hadd
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd
  exact hadd.symm

/-! ### 5. Pinched fundamental prism map `θ_p : I × Δ^p → emSpace (p + 1)` -/

private noncomputable def pinchedCoord {p : ℕ} (r : unitInterval) (s : StdSimplex p)
    (h : 1 ≤ (s.1 (0 : Fin (p + 1)) : ℝ) + (r : ℝ)) : StdSimplex (p + 1) :=
  ⟨Fin.cases ⟨1 - (r : ℝ), sub_nonneg.mpr r.2.2⟩
    (fun i : Fin (p + 1) =>
      if i = 0 then ⟨(s.1 (0 : Fin (p + 1)) : ℝ) + (r : ℝ) - 1, sub_nonneg.mpr h⟩
      else s.1 i), by
    change ∑ j : Fin (p + 2), _ = 1
    apply NNReal.coe_injective
    push_cast
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    simp_rw [apply_ite NNReal.toReal, NNReal.coe_mk]
    have hsplit : (∑ i : Fin (p + 1),
        (if i = 0 then (s.1 (0 : Fin (p + 1)) : ℝ) + (r : ℝ) - 1
        else (s.1 i : ℝ))) =
        ((s.1 (0 : Fin (p + 1)) : ℝ) + (r : ℝ) - 1) +
        ∑ i ∈ Finset.univ.erase (0 : Fin (p + 1)), (s.1 i : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1)))]
      simp only [ite_true]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    have hs_sum : (s.1 (0 : Fin (p + 1)) : ℝ) + ∑ i ∈ Finset.univ.erase (0 : Fin (p + 1)), (s.1 i : ℝ) = 1 := by
      rw [Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin (p + 1) => (s.1 i : ℝ)) (Finset.mem_univ (0 : Fin (p + 1)))]
      exact_mod_cast s.2
    rw [hsplit]
    linarith⟩

/-- Pinched fundamental prism map `θ_p : I × Δ^p → emSpace (p + 1)` mapping
`{0, 1} × Δ^p ∪ I × ∂Δ^p` to `emBasepoint (p + 1)` and having prism evaluation sum `1`. -/
noncomputable def pinchedPrism (p : ℕ) : C(unitInterval × StdSimplex p, emSpace (p + 1)) := by
  let A : Set (unitInterval × StdSimplex p) := { q | 1 ≤ (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ) }
  let B : Set (unitInterval × StdSimplex p) := { q | (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ) ≤ 1 }
  have hsum_cont : Continuous (fun q : unitInterval × StdSimplex p => (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ)) :=
    (NNReal.continuous_coe.comp ((continuous_apply (0 : Fin (p + 1))).comp
      (continuous_subtype_val.comp continuous_snd))).add
      (continuous_subtype_val.comp continuous_fst)
  have hA_closed : IsClosed A := isClosed_le continuous_const hsum_cont
  have hB_closed : IsClosed B := isClosed_le hsum_cont continuous_const
  let coordA : C(A, StdSimplex (p + 1)) :=
    ⟨fun q => pinchedCoord q.1.1 q.1.2 q.2, by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun (j : Fin (p + 2)) => ?_
      refine Fin.cases ?_ ?_ j
      · refine Continuous.subtype_mk ?_ _
        exact continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      · intro (i : Fin (p + 1))
        by_cases hi : i = 0
        · subst hi
          simp only [Fin.cases_succ, ite_true]
          refine Continuous.subtype_mk ?_ _
          exact ((NNReal.continuous_coe.comp ((continuous_apply (0 : Fin (p + 1))).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).add
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub continuous_const
        · simp only [Fin.cases_succ, if_neg hi]
          exact (continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))⟩
  let fA : C(A, emSpace (p + 1)) := (emSimplexMap (oneEMSimplex (p + 1))).comp coordA
  let fB : C(B, emSpace (p + 1)) := ContinuousMap.const B (emBasepoint (p + 1))
  let θfun : unitInterval × StdSimplex p → emSpace (p + 1) := fun q =>
    if hq : q ∈ A then fA ⟨q, hq⟩ else emBasepoint (p + 1)
  have hagree : ∀ (q : unitInterval × StdSimplex p) (ha : q ∈ A) (hb : q ∈ B),
      fA ⟨q, ha⟩ = emBasepoint (p + 1) := by
    intro q ha hb
    have ha' : 1 ≤ (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ) := ha
    have hb' : (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ) ≤ 1 := hb
    apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
    refine ⟨(0 : Fin (p + 1)).succ, ?_⟩
    apply NNReal.coe_injective
    change (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ) - 1 = 0
    linarith
  have hθ_cont : Continuous θfun := by
    rw [continuous_iff_isClosed]
    intro K hK
    have hpre : θfun ⁻¹' K = (Subtype.val '' (fA ⁻¹' K)) ∪ (Subtype.val '' (fB ⁻¹' K)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
      constructor
      · intro hq
        by_cases ha : q ∈ A
        · left; refine ⟨q, ha, ?_, rfl⟩; simpa [θfun, dif_pos ha] using hq
        · right
          have hb : q ∈ B := le_of_not_ge (show ¬ (1 ≤ (q.2.1 (0 : Fin (p + 1)) : ℝ) + (q.1 : ℝ)) from ha)
          refine ⟨q, hb, ?_, rfl⟩; simpa [θfun, dif_neg ha, fB] using hq
      · rintro (⟨q', ha, hfa, rfl⟩ | ⟨q', hb, hfb, rfl⟩)
        · simpa [θfun, dif_pos ha] using hfa
        · by_cases ha : q' ∈ A
          · simpa [θfun, dif_pos ha, hagree q' ha hb] using hfb
          · simpa [θfun, dif_neg ha] using hfb
    rw [hpre]
    exact (hA_closed.isClosedMap_subtype_val _ (hK.preimage fA.continuous)).union
      (hB_closed.isClosedMap_subtype_val _ (hK.preimage fB.continuous))
  exact ⟨θfun, hθ_cont⟩

theorem pinchedPrism_zero (p : ℕ) (s : StdSimplex p) :
    pinchedPrism p (0, s) = emBasepoint (p + 1) := by
  change (if hq : 1 ≤ (s.1 (0 : Fin (p + 1)) : ℝ) + ((0 : unitInterval) : ℝ) then
    emSimplexMap (oneEMSimplex (p + 1)) (pinchedCoord 0 s hq) else emBasepoint (p + 1)) = _
  split_ifs with hq
  · apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
    refine ⟨(0 : Fin (p + 1)).succ, ?_⟩
    apply NNReal.coe_injective
    have hs0 : (s.1 (0 : Fin (p + 1)) : ℝ) ≤ 1 := by
      have hle : (s.1 (0 : Fin (p + 1)) : ℝ) ≤ ∑ i : Fin (p + 1), (s.1 i : ℝ) :=
        Finset.single_le_sum (fun i _ => NNReal.coe_nonneg (s.1 i)) (Finset.mem_univ (0 : Fin (p + 1)))
      have hsum : ∑ i : Fin (p + 1), (s.1 i : ℝ) = 1 := by exact_mod_cast s.2
      linarith
    change (s.1 (0 : Fin (p + 1)) : ℝ) + (0 : ℝ) - 1 = 0
    have hq' : 1 ≤ (s.1 (0 : Fin (p + 1)) : ℝ) + (0 : ℝ) := hq
    linarith
  · rfl

theorem pinchedPrism_one (p : ℕ) (s : StdSimplex p) :
    pinchedPrism p (1, s) = emBasepoint (p + 1) := by
  change (if hq : 1 ≤ (s.1 (0 : Fin (p + 1)) : ℝ) + ((1 : unitInterval) : ℝ) then
    emSimplexMap (oneEMSimplex (p + 1)) (pinchedCoord 1 s hq) else emBasepoint (p + 1)) = _
  split_ifs with hq
  · apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
    refine ⟨0, ?_⟩
    apply NNReal.coe_injective
    change 1 - (1 : ℝ) = 0; ring
  · rfl

theorem pinchedPrism_boundary (p : ℕ) (r : unitInterval) (s : StdSimplex p)
    (hs : s ∈ stdSimplexBoundary p) :
    pinchedPrism p (r, s) = emBasepoint (p + 1) := by
  rcases hs with ⟨i, hi⟩
  change (if hq : 1 ≤ (s.1 (0 : Fin (p + 1)) : ℝ) + (r : ℝ) then
    emSimplexMap (oneEMSimplex (p + 1)) (pinchedCoord r s hq) else emBasepoint (p + 1)) = _
  split_ifs with hq
  · by_cases hi0 : i = 0
    · subst hi0
      have hs0 : (s.1 (0 : Fin (p + 1)) : ℝ) = 0 := by exact_mod_cast hi
      have hr1 : (r : ℝ) = 1 := by linarith [r.2.2]
      apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
      refine ⟨0, ?_⟩
      apply NNReal.coe_injective
      change 1 - (r : ℝ) = 0; linarith
    · apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
      refine ⟨i.succ, ?_⟩
      change (if i = 0 then _ else s.1 i) = 0
      rw [if_neg hi0]; exact hi
  · rfl

private lemma degenMap_zero_val {p : ℕ} (t : StdSimplex (p + 1)) :
    ((degenMap (0 : Fin (p + 1)) t).1 (0 : Fin (p + 1)) : ℝ) =
      (t.1 (0 : Fin (p + 2)) : ℝ) + (t.1 (0 : Fin (p + 1)).succ : ℝ) ∧
    ∀ (i : Fin (p + 1)), i ≠ 0 → ((degenMap (0 : Fin (p + 1)) t).1 i : ℝ) = (t.1 i.succ : ℝ) := by
  constructor
  · change ((SimplexCategory.toTop.map (SimplexCategory.σ (0 : Fin (p + 1))) t).1 (0 : Fin (p + 1)) : ℝ) = _
    rw [toTopMap_apply_val_real (SimplexCategory.σ (0 : Fin (p + 1))) t (0 : Fin (p + 1))]
    have hfilt : Finset.univ.filter (fun a : Fin (p + 2) =>
        (SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom a = 0) =
        {0, (0 : Fin (p + 1)).succ} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      change Fin.predAbove (0 : Fin (p + 1)) a = 0 ↔ _
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hgt : (0 : Fin (p + 1)).castSucc < a := Fin.pos_of_ne_zero ha0
        rw [Fin.predAbove_of_castSucc_lt _ _ hgt]
        constructor
        · intro h
          right; apply Fin.ext
          have hv := congrArg Fin.val h
          simp only [Fin.coe_pred, Fin.val_zero] at hv
          have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
          simp; omega
        · rintro (rfl | rfl)
          · exact absurd rfl ha0
          · apply Fin.ext; simp
    rw [hfilt, Finset.sum_pair (Fin.succ_ne_zero _).symm]
  · intro i hi
    change ((SimplexCategory.toTop.map (SimplexCategory.σ (0 : Fin (p + 1))) t).1 i : ℝ) = _
    rw [toTopMap_apply_val_real (SimplexCategory.σ (0 : Fin (p + 1))) t i]
    have hfilt : Finset.univ.filter (fun a : Fin (p + 2) =>
        (SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom a = i) = {i.succ} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change Fin.predAbove (0 : Fin (p + 1)) a = i ↔ a = i.succ
      by_cases ha0 : a = 0
      · subst ha0; simp [hi.symm, (Fin.succ_ne_zero i).symm]
      · have hgt : (0 : Fin (p + 1)).castSucc < a := Fin.pos_of_ne_zero ha0
        rw [Fin.predAbove_of_castSucc_lt _ _ hgt]
        constructor
        · intro h
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp only [Fin.coe_pred] at hv
          have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
          simp; omega
        · rintro rfl; apply Fin.ext; simp
    rw [hfilt, Finset.sum_singleton]

private lemma degenMap_ne_zero_val0 {p : ℕ} {k : Fin (p + 1)} (hk : k ≠ 0)
    (t : StdSimplex (p + 1)) :
    ((degenMap k t).1 (0 : Fin (p + 1)) : ℝ) = (t.1 (0 : Fin (p + 2)) : ℝ) := by
  change ((SimplexCategory.toTop.map (SimplexCategory.σ k) t).1 (0 : Fin (p + 1)) : ℝ) = _
  rw [toTopMap_apply_val_real (SimplexCategory.σ k) t (0 : Fin (p + 1))]
  have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h0 => hk (Fin.ext h0))
  have hfilt : Finset.univ.filter (fun a : Fin (p + 2) =>
      (SimplexCategory.σ k).toOrderHom a = 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change Fin.predAbove k a = 0 ↔ a = 0
    by_cases hle : a ≤ k.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ hle]
      constructor
      · intro h; apply Fin.ext; simpa using congrArg Fin.val h
      · rintro rfl; apply Fin.ext; simp
    · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hle)]
      have hlt : k.1 < a.1 := lt_of_not_ge hle
      constructor
      · intro h
        have hv := congrArg Fin.val h
        simp only [Fin.coe_pred, Fin.val_zero] at hv
        omega
      · rintro rfl; exact absurd hlt (Nat.not_lt_zero _)
  rw [hfilt, Finset.sum_singleton]

theorem pinchedPrism_comp_prismMap_zero (p : ℕ) :
    (pinchedPrism p).comp (prismMap (0 : Fin (p + 1))) =
      emSimplexMap (oneEMSimplex (p + 1)) := by
  ext t
  have htime : (prismTime (0 : Fin (p + 1)) t : ℝ) = 1 - (t.1 (0 : Fin (p + 2)) : ℝ) := by
    change ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 2) => 0 < j.1), (t.1 j : ℝ) =
      1 - (t.1 (0 : Fin (p + 2)) : ℝ)
    have hfilt : Finset.univ.filter (fun j : Fin (p + 2) => 0 < j.1) =
        Finset.univ.erase (0 : Fin (p + 2)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.ext_iff,
        Fin.val_zero, ne_eq, and_true]
      omega
    rw [hfilt]
    have hsum : (t.1 (0 : Fin (p + 2)) : ℝ) + ∑ j ∈ Finset.univ.erase (0 : Fin (p + 2)), (t.1 j : ℝ) = 1 := by
      rw [Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin (p + 2) => (t.1 j : ℝ)) (Finset.mem_univ (0 : Fin (p + 2)))]
      exact_mod_cast t.2
    linarith
  have hd0 := degenMap_zero_val t
  have hge : 1 ≤ ((degenMap (0 : Fin (p + 1)) t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime (0 : Fin (p + 1)) t : ℝ) := by
    rw [hd0.1, htime]; linarith [NNReal.coe_nonneg (t.1 (0 : Fin (p + 1)).succ)]
  change (if hq : 1 ≤ ((degenMap (0 : Fin (p + 1)) t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime (0 : Fin (p + 1)) t : ℝ) then
    emSimplexMap (oneEMSimplex (p + 1)) (pinchedCoord (prismTime 0 t) (degenMap 0 t) hq)
    else emBasepoint (p + 1)) = emSimplexMap (oneEMSimplex (p + 1)) t
  rw [dif_pos hge]
  congr 1
  apply Subtype.ext; funext (j : Fin (p + 2))
  apply NNReal.coe_injective
  refine Fin.cases ?_ ?_ j
  · change 1 - (prismTime (0 : Fin (p + 1)) t : ℝ) = (t.1 (0 : Fin (p + 2)) : ℝ)
    rw [htime]; ring
  · intro i
    by_cases hi : i = 0
    · subst hi
      change ((degenMap (0 : Fin (p + 1)) t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime (0 : Fin (p + 1)) t : ℝ) - 1 =
        (t.1 (0 : Fin (p + 1)).succ : ℝ)
      rw [hd0.1, htime]; ring
    · unfold pinchedCoord
      simp only [Fin.cases_succ, if_neg hi]
      exact hd0.2 i hi

theorem pinchedPrism_comp_prismMap_ne_zero (p : ℕ) (k : Fin (p + 1)) (hk : k ≠ 0) :
    (pinchedPrism p).comp (prismMap k) =
      ContinuousMap.const (StdSimplex (p + 1)) (emBasepoint (p + 1)) := by
  ext t
  have hd0 := degenMap_ne_zero_val0 hk t
  have hle1 : ((degenMap k t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime k t : ℝ) ≤ 1 := by
    rw [hd0]
    change (t.1 (0 : Fin (p + 2)) : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 2) => k.1 < j.1), (t.1 j : ℝ) ≤ 1
    have h0not : (0 : Fin (p + 2)) ∉ Finset.univ.filter (fun j : Fin (p + 2) => k.1 < j.1) := by
      simp
    have hsub : insert (0 : Fin (p + 2)) (Finset.univ.filter (fun j : Fin (p + 2) => k.1 < j.1)) ⊆
        Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => NNReal.coe_nonneg (t.1 j))
    rw [Finset.sum_insert h0not] at hle
    have hsum : ∑ j : Fin (p + 2), (t.1 j : ℝ) = 1 := by exact_mod_cast t.2
    linarith
  change (if hq : 1 ≤ ((degenMap k t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime k t : ℝ) then
    emSimplexMap (oneEMSimplex (p + 1)) (pinchedCoord (prismTime k t) (degenMap k t) hq)
    else emBasepoint (p + 1)) = emBasepoint (p + 1)
  split_ifs with hq
  · apply geomRealUnit_oneEMSimplex_boundary (p + 1) (Nat.succ_pos p)
    refine ⟨(0 : Fin (p + 1)).succ, ?_⟩
    apply NNReal.coe_injective
    change ((degenMap k t).1 (0 : Fin (p + 1)) : ℝ) + (prismTime k t : ℝ) - 1 = 0
    linarith
  · rfl

theorem pinchedPrism_prism_sum (p : ℕ) (c₀ : SingCochain (emSpace (p + 1)) (p + 1))
    (hc₀_base : c₀ (ContinuousMap.const (StdSimplex (p + 1)) (emBasepoint (p + 1))) = 0)
    (hc₀_one : c₀ (emSimplexMap (oneEMSimplex (p + 1))) = 1) :
    ∑ k : Fin (p + 1), c₀ ((pinchedPrism p).comp (prismMap k)) = 1 := by
  rw [Finset.sum_eq_single (0 : Fin (p + 1))]
  · rw [pinchedPrism_comp_prismMap_zero, hc₀_one]
  · intro k _ hk
    rw [pinchedPrism_comp_prismMap_ne_zero p k hk, hc₀_base]
  · intro h; exact absurd (Finset.mem_univ _) h

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction

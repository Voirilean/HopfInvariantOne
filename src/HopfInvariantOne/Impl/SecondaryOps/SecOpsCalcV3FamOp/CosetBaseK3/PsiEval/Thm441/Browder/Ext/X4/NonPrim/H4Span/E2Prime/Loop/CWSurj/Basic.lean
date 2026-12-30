import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.CWRelSurj5

/-!
# Degree-5 Relative Path-Space Surjectivity (`M10M_BROWDER_X4_E2P_LOOP_CW_SURJ`)

Proves `pathPullbackRelSurj5 : PathPullbackRelSurj5`:
for any 2-connected space `B` with `H^3(B; ℤ₂) = ℤ₂{u₃}`, `u₃ ∪ u₃ ≠ 0`, and `HasCWKillH3 b₀ u₃`,
the path-space projection `homotopyFiberProj (ContinuousMap.id B) b₀` induces a surjection
`H^5(B, {b₀}; ℤ₂) → H^5(P_{b₀} B, ΩB; ℤ₂)`.

Combines:
1. Skeleton approximation (`buildSkeletonState`) including a 6-cycle witnessing `u₃ ∪ u₃ ≠ 0`.
2. `HasCWKillH3` to factor `W → B` through `W'` with `H^3(W') = ⟨f'^* u₃⟩` and `(f'^* u₃)^2 ≠ 0`.
3. `cw_pullback_relSurj5` (via `ConeCohom` + slant injectivity on `CW` complexes) on `W'`.
4. Relative cochain extension (`LinearMap.exists_extend`) to lift relative cocycles from `P_{b₀} B`
   back to `(B, {b₀})`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.Basic

open Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

private noncomputable def unionFaceClosedFamily'' {B : Type} [TopologicalSpace B]
    (F₁ F₂ : FaceClosedFamily B) : FaceClosedFamily B where
  simplices j := F₁.simplices j ∪ F₂.simplices j
  face_closed j s hs i := by
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact Finset.mem_union_left _ (F₁.face_closed j s h1 i)
    · exact Finset.mem_union_right _ (F₂.face_closed j s h2 i)

private noncomputable def pushRelChain'' {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (k : ℕ) :
    FreeRelChain E (p ⁻¹' A) k →ₗ[ZMod 2] FreeRelChain B A k :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight
      (Finsupp.single
        ⟨p.comp σ.1, fun hsub => σ.2 (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hsub ⟨t, rfl⟩)⟩
        (1 : ZMod 2))

private lemma evalRelCochain_pullback'' {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (k : ℕ)
    (ψ : RelSingCochain B A k) (c : FreeRelChain E (p ⁻¹' A) k) :
    evalRelCochain
      (⟨cochainPullback p k ψ.1, fun σ hσ => ψ.2 (p.comp σ) (fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hσ ⟨t, rfl⟩)⟩ : RelSingCochain E (p ⁻¹' A) k) c =
      evalRelCochain ψ (pushRelChain'' p A k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r => simp [evalRelCochain, pushRelChain'', cochainPullback]

private lemma isRelMod2Cycle_of_freeRelBoundary_eq_zero'' {E : Type} [TopologicalSpace E]
    (F : Set E) {r : ℕ} (c : FreeRelChain E F (r + 1))
    (hc : freeRelBoundary F r c = 0) :
    IsRelMod2Cycle F (c.support.image Subtype.val) := by
  have hval_one : ∀ x ∈ c.support, c x = 1 := fun x hx => by
    have hne : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
    generalize hr : c x = v at hne ⊢
    fin_cases v
    · exact absurd rfl hne
    · rfl
  have hinj : Set.InjOn (Subtype.val : NonRelSimplex E F (r + 1) → SingSimplex E (r + 1))
      c.support := fun _ _ _ _ h => Subtype.ext h
  intro τ hτ
  let ψ_τ : RelSingCochain E F r :=
    ⟨fun τ' => if τ' = τ then 1 else 0, fun τ' hτ' => by
      dsimp only; split_ifs with heq
      · subst heq; exact absurd hτ' hτ
      · rfl⟩
  have hzero : evalRelCochain (relCoboundary E F r ψ_τ) c = 0 := by
    rw [evalRelCochain_coboundary, hc, map_zero]
  rw [Finset.sum_image hinj]
  have heq : evalRelCochain (relCoboundary E F r ψ_τ) c =
      ∑ x ∈ c.support, ∑ i : Fin (r + 2), if x.1.comp (faceMap i) = τ then (1 : ZMod 2) else 0 := by
    change ∑ x ∈ c.support, c x * (∑ i : Fin (r + 2), ψ_τ.1 (x.1.comp (faceMap i))) = _
    exact Finset.sum_congr rfl fun x hx => by rw [hval_one x hx, one_mul]
  rw [← heq]; exact hzero

private lemma evalRelCochain_eq_sum_support_image'' {E : Type} [TopologicalSpace E]
    {F : Set E} {k : ℕ} (φ : RelSingCochain E F k) (c : FreeRelChain E F k) :
    evalRelCochain φ c = ∑ σ ∈ c.support.image Subtype.val, φ.1 σ := by
  have hval_one : ∀ x ∈ c.support, c x = 1 := fun x hx => by
    have hne : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
    generalize hr : c x = v at hne ⊢
    fin_cases v
    · exact absurd rfl hne
    · rfl
  have hinj : Set.InjOn (Subtype.val : NonRelSimplex E F k → SingSimplex E k)
      c.support := fun _ _ _ _ h => Subtype.ext h
  rw [Finset.sum_image hinj]
  change ∑ x ∈ c.support, c x * φ.1 x.1 = _
  exact Finset.sum_congr rfl fun x hx => by rw [hval_one x hx, one_mul]

private lemma evalRelCochain_sub'' {X : Type} [TopologicalSpace X] (A : Set X) (q : ℕ)
    (α β : RelSingCochain X A q) (c : FreeRelChain X A q) :
    evalRelCochain (α - β) c = evalRelCochain α c - evalRelCochain β c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]; ring
  | hsingle σ a =>
    simp only [evalRelCochain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, zero_mul]
    change a * (α.1 σ.1 - β.1 σ.1) = a * α.1 σ.1 - a * β.1 σ.1; ring

private lemma exists_freeRelChain_of_relMod2Cycle'' {X : Type} [TopologicalSpace X]
    (A : Set X) (r : ℕ) (S : Finset (SingSimplex X (r + 1))) (hS : IsRelMod2Cycle A S) :
    ∃ c : FreeRelChain X A (r + 1),
      freeRelBoundary A r c = 0 ∧
      ∀ α : RelSingCochain X A (r + 1), evalRelCochain α c = ∑ σ ∈ S, α.1 σ := by
  refine ⟨∑ σ ∈ S, if h : Set.range σ ⊆ A then 0 else Finsupp.single ⟨σ, h⟩ (1 : ZMod 2), ?_, ?_⟩
  · ext τ
    simp only [map_sum, Finsupp.finset_sum_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hterm : ∀ σ ∈ S,
        (freeRelBoundary A r (if h : Set.range σ ⊆ A then 0 else Finsupp.single ⟨σ, h⟩ 1)) τ =
        ∑ i : Fin (r + 2), if σ.comp (faceMap i) = τ.1 then (1 : ZMod 2) else 0 := by
      intro σ _
      by_cases hσ : Set.range σ ⊆ A
      · rw [dif_pos hσ, map_zero, Finsupp.zero_apply]
        symm; apply Finset.sum_eq_zero; intro i _
        split_ifs with heq
        · exfalso; apply τ.2; rw [← heq]; rintro _ ⟨t, rfl⟩; exact hσ ⟨faceMap i t, rfl⟩
        · rfl
      · rw [dif_neg hσ]
        simp only [freeRelBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply,
          LinearMap.id_apply, one_smul, Finsupp.finset_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hface : Set.range (σ.comp (faceMap i)) ⊆ A
        · rw [dif_pos hface, Finsupp.zero_apply]
          split_ifs with heq
          · exfalso; apply τ.2; rw [← heq]; exact hface
          · rfl
        · rw [dif_neg hface, Finsupp.single_apply]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (congrArg Subtype.val h1) h2
          · exact absurd (Subtype.ext h2) h1
          · rfl
    rw [Finset.sum_congr rfl hterm]; exact hS τ.1 τ.2
  · intro α
    simp only [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : Set.range σ ⊆ A
    · rw [dif_pos hσ, map_zero, α.2 σ hσ]
    · rw [dif_neg hσ]; simp [evalRelCochain]

private lemma cohomologyMap_cupProduct_33 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (a b : SingCohomology Y 3) :
    cohomologyMap g 6 (cupProduct 3 3 a b) =
      cupProduct 3 3 (cohomologyMap g 3 a) (cohomologyMap g 3 b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rfl

private lemma evalRelCochain_eq_zero_of_push_boundary_loop5
    {B : Type} [TopologicalSpace B] (b₀ : B) (u₃ : SingCohomology B 3)
    (hB : IsNConnected 2 B)
    (hspan3 : ∀ x : SingCohomology B 3, ∃ a : ZMod 2, x = a • u₃)
    (hcup : cupProduct 3 3 u₃ u₃ ≠ 0)
    (hkill : HasCWKillH3 b₀ u₃)
    (φ : LinearMap.ker (relCoboundary (HomotopyFiber (ContinuousMap.id B) b₀)
      ((homotopyFiberProj (ContinuousMap.id B) b₀) ⁻¹' {b₀}) 5))
    (c : FreeRelChain (HomotopyFiber (ContinuousMap.id B) b₀)
      ((homotopyFiberProj (ContinuousMap.id B) b₀) ⁻¹' {b₀}) 5)
    (hc : freeRelBoundary ((homotopyFiberProj (ContinuousMap.id B) b₀) ⁻¹' {b₀}) 4 c = 0)
    (d : FreeRelChain B {b₀} 6)
    (hd : freeRelBoundary {b₀} 5 d = pushRelChain'' (homotopyFiberProj (ContinuousMap.id B) b₀) {b₀} 5 c) :
    evalRelCochain φ.1 c = 0 := by
  let k : C(B, B) := ContinuousMap.id B
  let E : Type := HomotopyFiber k b₀
  let p : C(E, B) := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' {b₀}
  let S_E : Finset (SingSimplex E 5) := c.support.image Subtype.val
  let T_B : Finset (SingSimplex B 6) := d.support.image Subtype.val
  let S_B : Finset (SingSimplex B 5) := S_E.image (fun σ => p.comp σ)
  have hS_E_cyc : IsRelMod2Cycle F S_E := isRelMod2Cycle_of_freeRelBoundary_eq_zero'' F c hc
  -- Witness `z₆` for `u₃ ∪ u₃ ≠ 0` included in `famB` so `f^* (u₃ ∪ u₃) ≠ 0`
  obtain ⟨z₆, hz₆⟩ := exists_cycle_of_ne_zero B 5 (cupProduct 3 3 u₃ u₃) hcup
  let Z_B : Finset (SingSimplex B 6) := z₆.1.support
  let famB : FaceClosedFamily B :=
    unionFaceClosedFamily''
      (unionFaceClosedFamily'' (mkFaceClosedFamily T_B) (mkFaceClosedFamily S_B))
      (mkFaceClosedFamily Z_B)
  have hTB_mem : ∀ τ ∈ T_B, τ ∈ famB.simplices 6 := fun τ hτ =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [mkFaceClosedFamily_top T_B]; exact hτ))
  have hSB_mem : ∀ σ ∈ S_E, p.comp σ ∈ famB.simplices 5 := fun σ hσ =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (by rw [mkFaceClosedFamily_top S_B]; exact Finset.mem_image.mpr ⟨σ, hσ, rfl⟩))
  have hZB_mem : ∀ τ ∈ Z_B, τ ∈ famB.simplices 6 := fun τ hτ =>
    Finset.mem_union_right _ (by rw [mkFaceClosedFamily_top Z_B]; exact hτ)
  let st := buildSkeletonState 2 hB b₀ famB 6
  let W : PointedSpace := st.X
  let f : C(W.space, B) := st.f
  -- Prove `cupProduct 3 3 (f^* u₃) (f^* u₃) ≠ 0` using `z₆` and `prism_cycle_eval_eq`
  have hW_cup : cupProduct 3 3 (cohomologyMap f 3 u₃) (cohomologyMap f 3 u₃) ≠ 0 := by
    rw [← cohomologyMap_cupProduct_33 f u₃ u₃]
    intro h0
    obtain ⟨ω₆, hω₆⟩ := Submodule.Quotient.mk_surjective _ (cupProduct 3 3 u₃ u₃)
    rw [← hω₆] at hz₆ h0
    have hZ_val : ∀ σ ∈ Z_B, z₆.1 σ = 1 := fun σ hσ => by
      have hne : z₆.1 σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
      generalize hr : z₆.1 σ = v at hne ⊢
      fin_cases v
      · exact absurd rfl hne
      · rfl
    have hZ_cyc : IsRelMod2Cycle (∅ : Set B) Z_B := by
      intro τ _
      have hbd := congrFun (congrArg DFunLike.coe z₆.2) τ
      change (boundary B 5 z₆.1) τ = 0 at hbd
      have hexp : z₆.1 = ∑ σ ∈ Z_B, Finsupp.single σ (1 : ZMod 2) := by
        ext σ; simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
        by_cases hσ : σ ∈ Z_B
        · rw [Finset.sum_eq_single σ (fun _ _ hne => if_neg hne) (fun h => absurd hσ h),
            if_pos rfl, hZ_val σ hσ]
        · rw [Finset.sum_eq_zero (fun _ hs => by rw [if_neg]; rintro rfl; exact hσ hs),
            Finsupp.not_mem_support_iff.mp hσ]
      rw [hexp, map_sum, Finsupp.finset_sum_apply] at hbd
      have hterm : ∀ σ ∈ Z_B, (boundary B 5 (Finsupp.single σ 1)) τ =
          ∑ i : Fin 7, if σ.comp (faceMap i) = τ then (1 : ZMod 2) else 0 := fun σ _ => by
        rw [boundary_single, Finsupp.finset_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm] at hbd
      exact hbd
    have hne_empty : ∀ {m : ℕ} (σ : SingSimplex B m), ¬ Set.range σ ⊆ (∅ : Set B) := fun {m} σ h => by
      have : σ (stdVertex m 0) ∈ (∅ : Set B) := h ⟨stdVertex m 0, rfl⟩
      exact this
    let ω₆_rel : LinearMap.ker (relCoboundary B (∅ : Set B) 6) :=
      ⟨⟨ω₆.1, fun σ h => absurd h (hne_empty σ)⟩, Subtype.ext ω₆.2⟩
    have hprismZ : (∑ σ ∈ Z_B, ω₆.1 (f.comp (st.α 6 σ))) = ∑ σ ∈ Z_B, ω₆.1 σ :=
      prism_cycle_eval_eq (∅ : Set B) f 5 Z_B hZ_cyc (st.α 6) (st.H 6) (st.H 5)
        (fun σ hσ t => st.H0 6 le_rfl σ (hZB_mem σ hσ) t)
        (fun σ hσ t => st.H1 6 le_rfl σ (hZB_mem σ hσ) t)
        (fun σ hσ j s t => st.H_compat 5 (by omega) σ (hZB_mem σ hσ) j s t)
        (fun τ hτ => absurd hτ (hne_empty τ)) ω₆_rel
    have hsumZ_one : (∑ σ ∈ Z_B, ω₆.1 σ) = 1 := by
      have heval : evalClass B 5 z₆ (Submodule.Quotient.mk ω₆) = ∑ σ ∈ Z_B, ω₆.1 σ := by
        change evalCochain B 6 ω₆.1 z₆.1 = _
        change ∑ σ ∈ Z_B, z₆.1 σ * ω₆.1 σ = _
        exact Finset.sum_congr rfl fun σ hσ => by rw [hZ_val σ hσ, one_mul]
      rw [← heval]; exact hz₆
    -- On `W`, `f^* [ω₆] = 0` so `f^* ω₆ = δ β`
    have h0' := (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases h0' with ⟨β, hβ⟩
    have hfω : ∀ σ : SingSimplex W.space 6, ω₆.1 (f.comp σ) = ∑ j : Fin 7, β (σ.comp (faceMap j)) :=
      fun σ => (congrFun (congrArg Subtype.val hβ) σ).symm
    have hsumW_zero : (∑ σ ∈ Z_B, ω₆.1 (f.comp (st.α 6 σ))) = 0 := by
      have h1 : (∑ σ ∈ Z_B, ω₆.1 (f.comp (st.α 6 σ))) =
          ∑ σ ∈ Z_B, ∑ j : Fin 7, β (st.α 5 (σ.comp (faceMap j))) :=
        Finset.sum_congr rfl fun σ hσ => by
          rw [hfω (st.α 6 σ)]
          exact Finset.sum_congr rfl fun j _ => by rw [st.α_compat 5 le_rfl σ (hZB_mem σ hσ) j]
      rw [h1]
      exact sum_faces_eq_zero_of_isRelMod2Cycle (∅ : Set B) Z_B hZ_cyc
        (fun τ => β (st.α 5 τ)) (fun τ hτ => absurd hτ (hne_empty τ))
    rw [hprismZ, hsumZ_one] at hsumW_zero
    exact one_ne_zero hsumW_zero
  -- Apply `HasCWKillH3` to factor `f : W → B` through `W'` with `H^3(W') = ⟨f'^* u₃⟩`
  obtain ⟨W', j, f', hW', hj, hf', hcomp, hW'span3⟩ := hkill W st.hCW f st.hf
  have hW'_cup : cupProduct 3 3 (cohomologyMap f' 3 u₃) (cohomologyMap f' 3 u₃) ≠ 0 := by
    intro h0
    apply hW_cup
    rw [← cohomologyMap_cupProduct_33 f u₃ u₃, ← hcomp,
      show cohomologyMap (f'.comp j) 6 (cupProduct 3 3 u₃ u₃) =
        cohomologyMap j 6 (cohomologyMap f' 6 (cupProduct 3 3 u₃ u₃)) by
        change cohomologyMap (f'.comp j) 6 _ = ((cohomologyMap j 6).comp (cohomologyMap f' 6)) _
        rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp],
      cohomologyMap_cupProduct_33 f' u₃ u₃, h0, map_zero]
  have hsurj_W' := cw_pullback_relSurj5 b₀ u₃ hB hspan3 hcup W' hW' f' hf' hW'span3 hW'_cup
  -- Lift `φ` to `W'` via `cw_pullback_relSurj5`, then pull back along `j` to `W`
  let E_W : Type := HomotopyFiber f b₀
  let p_W : C(E_W, W.space) := homotopyFiberProj f b₀
  let F_W : Set E_W := p_W ⁻¹' {W.base}
  let E_W' : Type := HomotopyFiber f' b₀
  let p_W' : C(E_W', W'.space) := homotopyFiberProj f' b₀
  let F_W' : Set E_W' := p_W' ⁻¹' {W'.base}
  let fLift : C(E_W, E) := liftFiberMap k f b₀
  have hfLift_mapsTo : Set.MapsTo fLift F_W F := fun e he => by
    change f e.1.1 = b₀; have hbase : e.1.1 = W.base := he; rw [hbase, st.hf]
  let fLift' : C(E_W', E) := liftFiberMap k f' b₀
  have hfLift'_mapsTo : Set.MapsTo fLift' F_W' F := fun e he => by
    change f' e.1.1 = b₀; have hbase : e.1.1 = W'.base := he; rw [hbase, hf']
  let jLift : C(E_W, E_W') :=
    ⟨fun e => ⟨(j e.1.1, e.1.2), ⟨e.2.1, by
      change e.1.2 1 = f' (j e.1.1)
      have hfj : f' (j e.1.1) = f e.1.1 := ContinuousMap.congr_fun hcomp e.1.1
      rw [hfj]; exact e.2.2⟩⟩, by
      apply continuous_induced_rng.mpr
      exact (j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)⟩
  have hjLift_mapsTo : Set.MapsTo jLift F_W F_W' := fun e he => by
    change j e.1.1 = W'.base; have hbase : e.1.1 = W.base := he; rw [hbase, hj]
  have hj_mapsTo : Set.MapsTo j {W.base} {W'.base} := by rintro _ rfl; exact hj
  obtain ⟨v_W', hv_W'⟩ := hsurj_W' (relCohomologyMap fLift' hfLift'_mapsTo 5 (Submodule.Quotient.mk φ))
  let v_W : RelSingCohomology W.space {W.base} 5 := relCohomologyMap j hj_mapsTo 5 v_W'
  have hv_W : relCohomologyMap p_W (Set.mapsTo_preimage p_W {W.base}) 5 v_W =
      relCohomologyMap fLift hfLift_mapsTo 5 (Submodule.Quotient.mk φ) := by
    have h1 : (relCohomologyMap p_W (Set.mapsTo_preimage p_W {W.base}) 5).comp
        (relCohomologyMap j hj_mapsTo 5) =
        (relCohomologyMap jLift hjLift_mapsTo 5).comp
          (relCohomologyMap p_W' (Set.mapsTo_preimage p_W' {W'.base}) 5) := by
      ext x
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    have h2 : (relCohomologyMap jLift hjLift_mapsTo 5).comp (relCohomologyMap fLift' hfLift'_mapsTo 5) =
        relCohomologyMap fLift hfLift_mapsTo 5 := by
      ext x
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; apply Subtype.ext; funext σ
      exact congrArg α.1.1 (ContinuousMap.ext fun t =>
        Subtype.ext (Prod.ext (ContinuousMap.congr_fun hcomp (σ t).1.1) rfl))
    calc relCohomologyMap p_W (Set.mapsTo_preimage p_W {W.base}) 5 v_W
        = relCohomologyMap jLift hjLift_mapsTo 5
            (relCohomologyMap p_W' (Set.mapsTo_preimage p_W' {W'.base}) 5 v_W') :=
          LinearMap.congr_fun h1 v_W'
      _ = relCohomologyMap jLift hjLift_mapsTo 5
            (relCohomologyMap fLift' hfLift'_mapsTo 5 (Submodule.Quotient.mk φ)) := by rw [hv_W']
      _ = relCohomologyMap fLift hfLift_mapsTo 5 (Submodule.Quotient.mk φ) :=
          LinearMap.congr_fun h2 (Submodule.Quotient.mk φ)
  -- Prism argument on `W` (identical to `AsymSerreSurj`)
  let e₀ : E := ⟨(b₀, ContinuousMap.const unitInterval b₀), ⟨rfl, rfl⟩⟩
  let ew₀ : E_W := ⟨(W.base, ContinuousMap.const unitInterval b₀), ⟨rfl, by
    change b₀ = f W.base; rw [st.hf]⟩⟩
  let HLift : SingSimplex E 5 → C(unitInterval × StdSimplex 5, E) := fun σ =>
    if h : ∀ t, st.H 5 (p.comp σ) (0, t) = (σ t).1.1 then
      liftHomotopy k b₀ σ (st.H 5 (p.comp σ)) h
    else ContinuousMap.const _ e₀
  let HLift_face : SingSimplex E 4 → C(unitInterval × StdSimplex 4, E) := fun τ =>
    if h : ∀ t, st.H 4 (p.comp τ) (0, t) = (τ t).1.1 then
      liftHomotopy k b₀ τ (st.H 4 (p.comp τ)) h
    else ContinuousMap.const _ e₀
  let αLift : SingSimplex E 5 → SingSimplex E_W 5 := fun σ =>
    if h : (∀ t, st.H 5 (p.comp σ) (0, t) = (σ t).1.1) ∧
           (∀ t, st.H 5 (p.comp σ) (1, t) = f (st.α 5 (p.comp σ) t)) then
      liftTopSimplex k f b₀ σ (st.α 5 (p.comp σ)) (st.H 5 (p.comp σ)) h.1 h.2
    else ContinuousMap.const _ ew₀
  let αLift_face : SingSimplex E 4 → SingSimplex E_W 4 := fun τ =>
    if h : (∀ t, st.H 4 (p.comp τ) (0, t) = (τ t).1.1) ∧
           (∀ t, st.H 4 (p.comp τ) (1, t) = f (st.α 4 (p.comp τ) t)) then
      liftTopSimplex k f b₀ τ (st.α 4 (p.comp τ)) (st.H 4 (p.comp τ)) h.1 h.2
    else ContinuousMap.const _ ew₀
  have hS_cond : ∀ σ ∈ S_E,
      (∀ t, st.H 5 (p.comp σ) (0, t) = (σ t).1.1) ∧
      (∀ t, st.H 5 (p.comp σ) (1, t) = f (st.α 5 (p.comp σ) t)) := fun σ hσ =>
    ⟨fun t => st.H0 5 (by omega) (p.comp σ) (hSB_mem σ hσ) t,
     fun t => st.H1 5 (by omega) (p.comp σ) (hSB_mem σ hσ) t⟩
  have hface_mem : ∀ σ ∈ S_E, ∀ i : Fin 6, p.comp (σ.comp (faceMap i)) ∈ famB.simplices 4 :=
    fun σ hσ i => famB.face_closed 4 (p.comp σ) (hSB_mem σ hσ) i
  have hface_cond : ∀ σ ∈ S_E, ∀ i : Fin 6,
      (∀ t, st.H 4 (p.comp (σ.comp (faceMap i))) (0, t) = ((σ.comp (faceMap i)) t).1.1) ∧
      (∀ t, st.H 4 (p.comp (σ.comp (faceMap i))) (1, t) =
        f (st.α 4 (p.comp (σ.comp (faceMap i))) t)) := fun σ hσ i =>
    ⟨fun t => st.H0 4 (by omega) (p.comp (σ.comp (faceMap i))) (hface_mem σ hσ i) t,
     fun t => st.H1 4 (by omega) (p.comp (σ.comp (faceMap i))) (hface_mem σ hσ i) t⟩
  have hprism : (∑ σ ∈ S_E, φ.1.1 (fLift.comp (αLift σ))) = ∑ σ ∈ S_E, φ.1.1 σ :=
    prism_cycle_eval_eq F fLift 4 S_E hS_E_cyc αLift HLift HLift_face
      (fun σ hσ t => by dsimp only [HLift]; rw [dif_pos (hS_cond σ hσ).1]; exact liftHomotopy_zero k b₀ σ _ _ t)
      (fun σ hσ t => by
        dsimp only [HLift, αLift]; rw [dif_pos (hS_cond σ hσ).1, dif_pos (hS_cond σ hσ)]
        exact liftHomotopy_one k f b₀ σ _ _ _ _ t)
      (fun σ hσ i s t => by
        dsimp only [HLift, HLift_face]; rw [dif_pos (hS_cond σ hσ).1, dif_pos (hface_cond σ hσ i).1]
        exact liftHomotopy_face k b₀ σ _ _ i _ _
          (fun s' t' => st.H_compat 4 (by omega) (p.comp σ) (hSB_mem σ hσ) i s' t') s t)
      (fun τ hτ s t => by
        have hpτ : Set.range (p.comp τ) ⊆ {b₀} := by rintro _ ⟨u, rfl⟩; exact hτ ⟨u, rfl⟩
        have h0 : ∀ u, st.H 4 (p.comp τ) (0, u) = (τ u).1.1 := fun u => by
          rw [st.H_rel 4 (by omega) (p.comp τ) hpτ 0 u]; exact (hτ ⟨u, rfl⟩).symm
        dsimp only [HLift_face]; rw [dif_pos h0]
        exact st.H_rel 4 (by omega) (p.comp τ) hpτ s t) φ
  obtain ⟨ψ_W, hψ_W⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer W.space {W.base} 4)) v_W
  rw [← hψ_W] at hv_W
  obtain ⟨η, hη⟩ := (Submodule.Quotient.eq (LinearMap.range (relCoboundaryToKer E_W F_W 4))).mp hv_W
  have hcochain_eq : ∀ σ : SingSimplex E_W 5,
      φ.1.1 (fLift.comp σ) = ψ_W.1.1 (p_W.comp σ) + ∑ i : Fin 6, η.1 (σ.comp (faceMap i)) := by
    intro σ
    have h := congrFun (congrArg (fun z => z.1.1) hη) σ
    change (∑ i : Fin 6, η.1 (σ.comp (faceMap i))) = ψ_W.1.1 (p_W.comp σ) - φ.1.1 (fLift.comp σ) at h
    have h2 : φ.1.1 (fLift.comp σ) = ψ_W.1.1 (p_W.comp σ) - ∑ i : Fin 6, η.1 (σ.comp (faceMap i)) := by
      rw [h]; abel
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [h2, sub_eq_add_neg, hneg]
  have hsum_cob_zero :
      (∑ σ ∈ S_E, ∑ i : Fin 6, η.1 ((αLift σ).comp (faceMap i))) = 0 := by
    have hrew : (∑ σ ∈ S_E, ∑ i : Fin 6, η.1 ((αLift σ).comp (faceMap i))) =
        ∑ σ ∈ S_E, ∑ i : Fin 6, η.1 (αLift_face (σ.comp (faceMap i))) := by
      refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun i _ => ?_
      apply congrArg η.1; dsimp only [αLift, αLift_face]
      rw [dif_pos (hS_cond σ hσ), dif_pos (hface_cond σ hσ i)]
      exact liftTopSimplex_face k f b₀ σ _ _ _ _ i
        (hS_cond σ hσ).1 (hS_cond σ hσ).2 (hface_cond σ hσ i).1 (hface_cond σ hσ i).2
        (st.α_compat 4 (by omega) (p.comp σ) (hSB_mem σ hσ) i)
        (fun s' t' => st.H_compat 4 (by omega) (p.comp σ) (hSB_mem σ hσ) i s' t')
    rw [hrew]
    refine sum_faces_eq_zero_of_isRelMod2Cycle F S_E hS_E_cyc (fun τ => η.1 (αLift_face τ)) fun τ hτ => ?_
    apply η.2; rintro _ ⟨t, rfl⟩; dsimp only [αLift_face]; split_ifs with hcond
    · change st.α 4 (p.comp τ) t = W.base
      have hpτ : Set.range (p.comp τ) ⊆ {b₀} := fun _ ⟨u, hu⟩ => by rw [← hu]; exact hτ ⟨u, rfl⟩
      rw [st.α_rel 4 (by omega) (p.comp τ) hpτ]; rfl
    · rfl
  let ψ_B : RelSingCochain B {b₀} 5 :=
    ⟨fun τ => ψ_W.1.1 (st.α 5 τ), fun τ hτ => by
      dsimp only; rw [st.α_rel 5 (by omega) τ hτ]
      exact ψ_W.1.2 _ (fun _ ⟨_, ht⟩ => by rw [← ht]; exact Set.mem_singleton W.base)⟩
  have hsum_ψ_eq : (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) =
      evalRelCochain ψ_B (pushRelChain'' p {b₀} 5 c) := by
    have h1 : (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) = ∑ σ ∈ S_E, ψ_B.1 (p.comp σ) :=
      Finset.sum_congr rfl fun σ hσ => by dsimp only [αLift, ψ_B]; rw [dif_pos (hS_cond σ hσ)]; rfl
    rw [h1, ← evalRelCochain_pullback'' p {b₀} 5 ψ_B c, evalRelCochain_eq_sum_support_image'']; rfl
  have hψB_bdry_zero : evalRelCochain ψ_B (pushRelChain'' p {b₀} 5 c) = 0 := by
    rw [← hd, ← evalRelCochain_coboundary, evalRelCochain_eq_sum_support_image'']
    apply Finset.sum_eq_zero; intro τ hτ
    change ∑ i : Fin 7, ψ_W.1.1 (st.α 5 (τ.comp (faceMap i))) = 0
    have hrew : (∑ i : Fin 7, ψ_W.1.1 (st.α 5 (τ.comp (faceMap i)))) =
        ∑ i : Fin 7, ψ_W.1.1 ((st.α 6 τ).comp (faceMap i)) :=
      Finset.sum_congr rfl fun i _ => by rw [st.α_compat 5 le_rfl τ (hTB_mem τ hτ) i]
    rw [hrew]; exact congrFun (congrArg Subtype.val ψ_W.2) (st.α 6 τ)
  rw [evalRelCochain_eq_sum_support_image'', ← hprism]
  have hsplit : (∑ σ ∈ S_E, φ.1.1 (fLift.comp (αLift σ))) =
      (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) +
      (∑ σ ∈ S_E, ∑ i : Fin 6, η.1 ((αLift σ).comp (faceMap i))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => hcochain_eq (αLift σ)
  rw [hsplit, hsum_ψ_eq, hψB_bdry_zero, hsum_cob_zero, add_zero]

/-- Main target theorem for `M10M_BROWDER_X4_E2P_LOOP_CW_SURJ`. -/
theorem pathPullbackRelSurj5 : PathPullbackRelSurj5 := by
  intro B _ b₀ u₃ hB hspan3 hcup hkill
  let E : Type := HomotopyFiber (ContinuousMap.id B) b₀
  let p : C(E, B) := homotopyFiberProj (ContinuousMap.id B) b₀
  let F : Set E := p ⁻¹' {b₀}
  intro u
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer E F 4)) u
  let pChain : FreeRelChain E F 5 →ₗ[ZMod 2] FreeRelChain B {b₀} 5 := pushRelChain'' p {b₀} 5
  let Z_E : Submodule (ZMod 2) (FreeRelChain E F 5) := LinearMap.ker (freeRelBoundary F 4)
  let B_B : Submodule (ZMod 2) (FreeRelChain B {b₀} 5) := LinearMap.range (freeRelBoundary {b₀} 5)
  let M : Submodule (ZMod 2) (FreeRelChain B {b₀} 5) := Z_E.map pChain ⊔ B_B
  have hwell : ∀ (c : FreeRelChain E F 5), c ∈ Z_E →
      ∀ (b : FreeRelChain B {b₀} 5), b ∈ B_B →
      pChain c + b = 0 → evalRelCochain φ.1 c = 0 := by
    intro c hc b hb hsum
    obtain ⟨d, hd⟩ := hb
    have hp_eq : freeRelBoundary {b₀} 5 (-d) = pChain c := by
      rw [map_neg, hd]; exact (eq_neg_of_add_eq_zero_left hsum).symm
    exact evalRelCochain_eq_zero_of_push_boundary_loop5 b₀ u₃ hB hspan3 hcup hkill φ c hc (-d) hp_eq
  have hmem_decomp : ∀ y : M, ∃ c : FreeRelChain E F 5, c ∈ Z_E ∧
      ∃ b : FreeRelChain B {b₀} 5, b ∈ B_B ∧ pChain c + b = y.1 := by
    intro y
    rcases Submodule.mem_sup.mp y.2 with ⟨x, hx, b, hb, hxb⟩
    rcases Submodule.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact ⟨c, hc, b, hb, hxb⟩
  let L₀ : M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => evalRelCochain φ.1 (Classical.choose (hmem_decomp y))
      map_add' := fun y₁ y₂ => by
        let c₁ := Classical.choose (hmem_decomp y₁); let hc₁ := (Classical.choose_spec (hmem_decomp y₁)).1
        let b₁ := Classical.choose (Classical.choose_spec (hmem_decomp y₁)).2
        let hb₁ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y₁)).2).1
        let heq₁ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y₁)).2).2
        let c₂ := Classical.choose (hmem_decomp y₂); let hc₂ := (Classical.choose_spec (hmem_decomp y₂)).1
        let b₂ := Classical.choose (Classical.choose_spec (hmem_decomp y₂)).2
        let hb₂ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y₂)).2).1
        let heq₂ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y₂)).2).2
        let c₁₂ := Classical.choose (hmem_decomp (y₁ + y₂)); let hc₁₂ := (Classical.choose_spec (hmem_decomp (y₁ + y₂))).1
        let b₁₂ := Classical.choose (Classical.choose_spec (hmem_decomp (y₁ + y₂))).2
        let hb₁₂ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp (y₁ + y₂))).2).1
        let heq₁₂ := (Classical.choose_spec (Classical.choose_spec (hmem_decomp (y₁ + y₂))).2).2
        have hzero : evalRelCochain φ.1 (c₁₂ - (c₁ + c₂)) = 0 := by
          refine hwell (c₁₂ - (c₁ + c₂)) (Z_E.sub_mem hc₁₂ (Z_E.add_mem hc₁ hc₂))
            (b₁₂ - (b₁ + b₂)) (B_B.sub_mem hb₁₂ (B_B.add_mem hb₁ hb₂)) ?_
          rw [map_sub, map_add]
          have h1 : pChain c₁₂ + b₁₂ = (pChain c₁ + b₁) + (pChain c₂ + b₂) := by rw [heq₁, heq₂, heq₁₂]; rfl
          have h2 : pChain c₁₂ - (pChain c₁ + pChain c₂) + (b₁₂ - (b₁ + b₂)) =
              (pChain c₁₂ + b₁₂) - ((pChain c₁ + b₁) + (pChain c₂ + b₂)) := by abel
          rw [h2, h1, sub_self]
        rw [map_sub, map_add, sub_eq_zero] at hzero; exact hzero
      map_smul' := fun a y => by
        let c := Classical.choose (hmem_decomp y); let hc := (Classical.choose_spec (hmem_decomp y)).1
        let b := Classical.choose (Classical.choose_spec (hmem_decomp y)).2
        let hb := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).1
        let heq := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).2
        let ca := Classical.choose (hmem_decomp (a • y)); let hca := (Classical.choose_spec (hmem_decomp (a • y))).1
        let ba := Classical.choose (Classical.choose_spec (hmem_decomp (a • y))).2
        let hba := (Classical.choose_spec (Classical.choose_spec (hmem_decomp (a • y))).2).1
        let heqa := (Classical.choose_spec (Classical.choose_spec (hmem_decomp (a • y))).2).2
        have hzero : evalRelCochain φ.1 (ca - a • c) = 0 := by
          refine hwell (ca - a • c) (Z_E.sub_mem hca (Z_E.smul_mem a hc))
            (ba - a • b) (B_B.sub_mem hba (B_B.smul_mem a hb)) ?_
          rw [map_sub, map_smul]
          have h1 : pChain ca + ba = a • (pChain c + b) := by rw [heq, heqa]; rfl
          rw [smul_add] at h1
          have h2 : pChain ca - a • pChain c + (ba - a • b) =
              (pChain ca + ba) - (a • pChain c + a • b) := by abel
          rw [h2, h1, sub_self]
        rw [map_sub, map_smul, sub_eq_zero] at hzero; exact hzero }
  have hL₀_p : ∀ (c : FreeRelChain E F 5) (hc : c ∈ Z_E),
      L₀ ⟨pChain c, Submodule.mem_sup_left (Submodule.mem_map_of_mem hc)⟩ = evalRelCochain φ.1 c := by
    intro c hc
    let y : M := ⟨pChain c, Submodule.mem_sup_left (Submodule.mem_map_of_mem hc)⟩
    let c' := Classical.choose (hmem_decomp y); let hc' := (Classical.choose_spec (hmem_decomp y)).1
    let b' := Classical.choose (Classical.choose_spec (hmem_decomp y)).2
    let hb' := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).1
    let heq' := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).2
    have hzero : evalRelCochain φ.1 (c' - c) = 0 := by
      refine hwell (c' - c) (Z_E.sub_mem hc' hc) b' hb' ?_
      rw [map_sub]
      have h2 : pChain c' - pChain c + b' = (pChain c' + b') - pChain c := by abel
      rw [h2, heq', sub_self]
    rw [map_sub, sub_eq_zero] at hzero; exact hzero
  have hL₀_b : ∀ (b : FreeRelChain B {b₀} 5) (hb : b ∈ B_B),
      L₀ ⟨b, Submodule.mem_sup_right hb⟩ = 0 := by
    intro b hb
    let y : M := ⟨b, Submodule.mem_sup_right hb⟩
    let c' := Classical.choose (hmem_decomp y); let hc' := (Classical.choose_spec (hmem_decomp y)).1
    let b' := Classical.choose (Classical.choose_spec (hmem_decomp y)).2
    let hb' := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).1
    let heq' := (Classical.choose_spec (Classical.choose_spec (hmem_decomp y)).2).2
    exact hwell c' hc' (b' - b) (B_B.sub_mem hb' hb) (by
      have h2 : pChain c' + (b' - b) = (pChain c' + b') - b := by abel
      rw [h2, heq', sub_self])
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  let ψ : RelSingCochain B {b₀} 5 :=
    ⟨fun τ => if h : Set.range τ ⊆ {b₀} then 0 else L (Finsupp.single ⟨τ, h⟩ 1),
     fun τ hτ => by simp [hτ]⟩
  have hψ_eval : ∀ w : FreeRelChain B {b₀} 5, evalRelCochain ψ w = L w := by
    intro w
    induction w using Finsupp.induction_linear with
    | h0 => simp
    | hadd w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hsingle τ a =>
      simp only [evalRelCochain, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.sum_single_index, zero_mul, ψ, τ.2, ↓reduceDIte]
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hψ_cocycle : relCoboundary B {b₀} 5 ψ = 0 := by
    apply Subtype.ext; ext τ
    change (relCoboundary B {b₀} 5 ψ).1 τ = 0
    by_cases hτ : Set.range τ ⊆ {b₀}
    · exact (relCoboundary B {b₀} 5 ψ).2 τ hτ
    · have h1 : (relCoboundary B {b₀} 5 ψ).1 τ =
          evalRelCochain (relCoboundary B {b₀} 5 ψ) (Finsupp.single ⟨τ, hτ⟩ 1) := by
        simp [evalRelCochain]
      rw [h1, evalRelCochain_coboundary, hψ_eval]
      let b : FreeRelChain B {b₀} 5 := freeRelBoundary {b₀} 5 (Finsupp.single ⟨τ, hτ⟩ 1)
      have hb : b ∈ B_B := ⟨Finsupp.single ⟨τ, hτ⟩ 1, rfl⟩
      have hL_eq : L b = L₀ ⟨b, Submodule.mem_sup_right hb⟩ :=
        LinearMap.congr_fun hL ⟨b, Submodule.mem_sup_right hb⟩
      rw [hL_eq, hL₀_b b hb]
  refine ⟨Submodule.Quotient.mk ⟨ψ, hψ_cocycle⟩, ?_⟩
  let ψ_pull : LinearMap.ker (relCoboundary E F 5) :=
    ⟨⟨cochainPullback p 5 ψ.1, fun σ hσ =>
      ψ.2 (p.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hσ ⟨t, rfl⟩)⟩,
     by apply Subtype.ext; funext σ; exact congrFun (congrArg Subtype.val hψ_cocycle) (p.comp σ)⟩
  apply (Submodule.Quotient.eq (LinearMap.range (relCoboundaryToKer E F 4))).mpr
  by_contra hnot
  obtain ⟨S, hS_cyc, hS_ne⟩ := exists_relMod2Cycle_eval_ne_zero F 4 (ψ_pull - φ) hnot
  obtain ⟨cS, hcS_bdry, hcS_eval⟩ := exists_freeRelChain_of_relMod2Cycle'' F 4 S hS_cyc
  have hcS_zero : evalRelCochain (ψ_pull - φ).1 cS = 0 := by
    have hL_eq : L (pChain cS) =
        L₀ ⟨pChain cS, Submodule.mem_sup_left (Submodule.mem_map_of_mem hcS_bdry)⟩ :=
      LinearMap.congr_fun hL ⟨pChain cS, Submodule.mem_sup_left (Submodule.mem_map_of_mem hcS_bdry)⟩
    rw [show (ψ_pull - φ).1 = ψ_pull.1 - φ.1 from rfl,
        evalRelCochain_sub'' F 5 ψ_pull.1 φ.1 cS,
        evalRelCochain_pullback'' p {b₀} 5 ψ cS, hψ_eval,
        hL_eq, hL₀_p cS hcS_bdry, sub_self]
  rw [hcS_eval (ψ_pull - φ).1] at hcS_zero
  exact hS_ne hcS_zero

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.Basic

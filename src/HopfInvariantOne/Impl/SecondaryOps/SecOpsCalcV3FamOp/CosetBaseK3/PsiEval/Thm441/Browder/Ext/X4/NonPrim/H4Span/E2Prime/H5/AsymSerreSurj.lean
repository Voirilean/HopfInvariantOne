import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreCW

/-!
# Asymmetric Serre Relative Cohomology Surjectivity

Proves `homotopyFiberProj_relCohomologyMap_surjective_asym`: for `n`-connected `B` (`n ≥ 1`)
and `(m + 1)`-connected `K`, `homotopyFiberProj k (k x₀)` induces a surjection
`H^{r+1}(B, {x₀}; ℤ₂) → H^{r+1}(HomotopyFiber k (k x₀), p⁻¹{x₀}; ℤ₂)` for `r + 1 ≤ n + m + 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

open Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact

private noncomputable def unionFaceClosedFamily' {B : Type} [TopologicalSpace B]
    (F₁ F₂ : FaceClosedFamily B) : FaceClosedFamily B where
  simplices j := F₁.simplices j ∪ F₂.simplices j
  face_closed j s hs i := by
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact Finset.mem_union_left _ (F₁.face_closed j s h1 i)
    · exact Finset.mem_union_right _ (F₂.face_closed j s h2 i)

private noncomputable def pushRelChain' {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (k : ℕ) :
    FreeRelChain E (p ⁻¹' A) k →ₗ[ZMod 2] FreeRelChain B A k :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight
      (Finsupp.single
        ⟨p.comp σ.1, fun hsub => σ.2 (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hsub ⟨t, rfl⟩)⟩
        (1 : ZMod 2))

private lemma evalRelCochain_pullback' {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (k : ℕ)
    (ψ : RelSingCochain B A k) (c : FreeRelChain E (p ⁻¹' A) k) :
    evalRelCochain
      (⟨cochainPullback p k ψ.1, fun σ hσ => ψ.2 (p.comp σ) (fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hσ ⟨t, rfl⟩)⟩ : RelSingCochain E (p ⁻¹' A) k) c =
      evalRelCochain ψ (pushRelChain' p A k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r => simp [evalRelCochain, pushRelChain', cochainPullback]

private lemma isRelMod2Cycle_of_freeRelBoundary_eq_zero' {E : Type} [TopologicalSpace E]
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

private lemma evalRelCochain_eq_sum_support_image' {E : Type} [TopologicalSpace E]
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

private lemma evalRelCochain_sub' {X : Type} [TopologicalSpace X] (A : Set X) (q : ℕ)
    (α β : RelSingCochain X A q) (c : FreeRelChain X A q) :
    evalRelCochain (α - β) c = evalRelCochain α c - evalRelCochain β c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]; ring
  | hsingle σ a =>
    simp only [evalRelCochain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, zero_mul]
    change a * (α.1 σ.1 - β.1 σ.1) = a * α.1 σ.1 - a * β.1 σ.1; ring

private lemma exists_freeRelChain_of_relMod2Cycle' {X : Type} [TopologicalSpace X]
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

private lemma evalRelCochain_eq_zero_of_push_boundary_asym
    (n m : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected (m + 1) K)
    (k : C(B, K)) (x₀ : B) {r : ℕ} (hr : r + 1 ≤ n + m + 1)
    (φ : LinearMap.ker (relCoboundary (HomotopyFiber k (k x₀))
      ((homotopyFiberProj k (k x₀)) ⁻¹' {x₀}) (r + 1)))
    (c : FreeRelChain (HomotopyFiber k (k x₀)) ((homotopyFiberProj k (k x₀)) ⁻¹' {x₀}) (r + 1))
    (hc : freeRelBoundary ((homotopyFiberProj k (k x₀)) ⁻¹' {x₀}) r c = 0)
    (d : FreeRelChain B {x₀} (r + 2))
    (hd : freeRelBoundary {x₀} (r + 1) d = pushRelChain' (homotopyFiberProj k (k x₀)) {x₀} (r + 1) c) :
    evalRelCochain φ.1 c = 0 := by
  let b₀ : K := k x₀
  let E : Type := HomotopyFiber k b₀
  let p : C(E, B) := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' {x₀}
  let S_E : Finset (SingSimplex E (r + 1)) := c.support.image Subtype.val
  let T_B : Finset (SingSimplex B (r + 2)) := d.support.image Subtype.val
  let S_B : Finset (SingSimplex B (r + 1)) := S_E.image (fun σ => p.comp σ)
  have hS_E_cyc : IsRelMod2Cycle F S_E := isRelMod2Cycle_of_freeRelBoundary_eq_zero' F c hc
  let famB : FaceClosedFamily B :=
    unionFaceClosedFamily' (mkFaceClosedFamily T_B) (mkFaceClosedFamily S_B)
  have hTB_mem : ∀ τ ∈ T_B, τ ∈ famB.simplices (r + 2) := fun τ hτ =>
    Finset.mem_union_left _ (by rw [mkFaceClosedFamily_top T_B]; exact hτ)
  have hSB_mem : ∀ σ ∈ S_E, p.comp σ ∈ famB.simplices (r + 1) := fun σ hσ =>
    Finset.mem_union_right _ (by rw [mkFaceClosedFamily_top S_B]; exact Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)
  let st := buildSkeletonState n hB x₀ famB (r + 2)
  let W : PointedSpace := st.X
  let f : C(W.space, B) := st.f
  let E_W : Type := HomotopyFiber (k.comp f) b₀
  let p_W : C(E_W, W.space) := homotopyFiberProj (k.comp f) b₀
  let F_W : Set E_W := p_W ⁻¹' {W.base}
  let fLift : C(E_W, E) := liftFiberMap k f b₀
  have hfLift_mapsTo : Set.MapsTo fLift F_W F := fun e he => by
    change f e.1.1 = x₀; have hbase : e.1.1 = W.base := he; rw [hbase, st.hf]
  let e₀ : E := ⟨(x₀, ContinuousMap.const unitInterval b₀), ⟨rfl, rfl⟩⟩
  let ew₀ : E_W := ⟨(W.base, ContinuousMap.const unitInterval b₀), ⟨rfl, by
    change b₀ = k (f W.base); rw [st.hf]⟩⟩
  let HLift : SingSimplex E (r + 1) → C(unitInterval × StdSimplex (r + 1), E) := fun σ =>
    if h : ∀ t, st.H (r + 1) (p.comp σ) (0, t) = (σ t).1.1 then
      liftHomotopy k b₀ σ (st.H (r + 1) (p.comp σ)) h
    else ContinuousMap.const _ e₀
  let HLift_face : SingSimplex E r → C(unitInterval × StdSimplex r, E) := fun τ =>
    if h : ∀ t, st.H r (p.comp τ) (0, t) = (τ t).1.1 then
      liftHomotopy k b₀ τ (st.H r (p.comp τ)) h
    else ContinuousMap.const _ e₀
  let αLift : SingSimplex E (r + 1) → SingSimplex E_W (r + 1) := fun σ =>
    if h : (∀ t, st.H (r + 1) (p.comp σ) (0, t) = (σ t).1.1) ∧
           (∀ t, st.H (r + 1) (p.comp σ) (1, t) = f (st.α (r + 1) (p.comp σ) t)) then
      liftTopSimplex k f b₀ σ (st.α (r + 1) (p.comp σ)) (st.H (r + 1) (p.comp σ)) h.1 h.2
    else ContinuousMap.const _ ew₀
  let αLift_face : SingSimplex E r → SingSimplex E_W r := fun τ =>
    if h : (∀ t, st.H r (p.comp τ) (0, t) = (τ t).1.1) ∧
           (∀ t, st.H r (p.comp τ) (1, t) = f (st.α r (p.comp τ) t)) then
      liftTopSimplex k f b₀ τ (st.α r (p.comp τ)) (st.H r (p.comp τ)) h.1 h.2
    else ContinuousMap.const _ ew₀
  have hS_cond : ∀ σ ∈ S_E,
      (∀ t, st.H (r + 1) (p.comp σ) (0, t) = (σ t).1.1) ∧
      (∀ t, st.H (r + 1) (p.comp σ) (1, t) = f (st.α (r + 1) (p.comp σ) t)) := fun σ hσ =>
    ⟨fun t => st.H0 (r + 1) (by omega) (p.comp σ) (hSB_mem σ hσ) t,
     fun t => st.H1 (r + 1) (by omega) (p.comp σ) (hSB_mem σ hσ) t⟩
  have hface_mem : ∀ σ ∈ S_E, ∀ j : Fin (r + 2), p.comp (σ.comp (faceMap j)) ∈ famB.simplices r :=
    fun σ hσ j => famB.face_closed r (p.comp σ) (hSB_mem σ hσ) j
  have hface_cond : ∀ σ ∈ S_E, ∀ j : Fin (r + 2),
      (∀ t, st.H r (p.comp (σ.comp (faceMap j))) (0, t) = ((σ.comp (faceMap j)) t).1.1) ∧
      (∀ t, st.H r (p.comp (σ.comp (faceMap j))) (1, t) =
        f (st.α r (p.comp (σ.comp (faceMap j))) t)) := fun σ hσ j =>
    ⟨fun t => st.H0 r (by omega) (p.comp (σ.comp (faceMap j))) (hface_mem σ hσ j) t,
     fun t => st.H1 r (by omega) (p.comp (σ.comp (faceMap j))) (hface_mem σ hσ j) t⟩
  have hHLift0 : ∀ σ ∈ S_E, ∀ t, HLift σ (0, t) = σ t := fun σ hσ t => by
    dsimp only [HLift]; rw [dif_pos (hS_cond σ hσ).1]
    exact liftHomotopy_zero k b₀ σ (st.H (r + 1) (p.comp σ)) (hS_cond σ hσ).1 t
  have hHLift1 : ∀ σ ∈ S_E, ∀ t, HLift σ (1, t) = fLift (αLift σ t) := fun σ hσ t => by
    dsimp only [HLift, αLift]; rw [dif_pos (hS_cond σ hσ).1, dif_pos (hS_cond σ hσ)]
    exact liftHomotopy_one k f b₀ σ (st.α (r + 1) (p.comp σ)) (st.H (r + 1) (p.comp σ))
      (hS_cond σ hσ).1 (hS_cond σ hσ).2 t
  have hHLift_compat : ∀ σ ∈ S_E, ∀ (j : Fin (r + 2)) (s : unitInterval) (t : StdSimplex r),
      HLift σ (s, faceMap j t) = HLift_face (σ.comp (faceMap j)) (s, t) := fun σ hσ j s t => by
    dsimp only [HLift, HLift_face]; rw [dif_pos (hS_cond σ hσ).1, dif_pos (hface_cond σ hσ j).1]
    exact liftHomotopy_face k b₀ σ (st.H (r + 1) (p.comp σ))
      (st.H r (p.comp (σ.comp (faceMap j)))) j (hS_cond σ hσ).1 (hface_cond σ hσ j).1
      (fun s' t' => st.H_compat r (by omega) (p.comp σ) (hSB_mem σ hσ) j s' t') s t
  have hHLift_rel : ∀ τ : SingSimplex E r, Set.range τ ⊆ F → ∀ s t, HLift_face τ (s, t) ∈ F := by
    intro τ hτ s t
    have hpτ : Set.range (p.comp τ) ⊆ {x₀} := by rintro _ ⟨u, rfl⟩; exact hτ ⟨u, rfl⟩
    have h0 : ∀ u, st.H r (p.comp τ) (0, u) = (τ u).1.1 := fun u => by
      rw [st.H_rel r (by omega) (p.comp τ) hpτ 0 u]; exact (hτ ⟨u, rfl⟩).symm
    dsimp only [HLift_face]; rw [dif_pos h0]
    exact st.H_rel r (by omega) (p.comp τ) hpτ s t
  have hprism : (∑ σ ∈ S_E, φ.1.1 (fLift.comp (αLift σ))) = ∑ σ ∈ S_E, φ.1.1 σ :=
    prism_cycle_eval_eq F fLift r S_E hS_E_cyc αLift HLift HLift_face hHLift0 hHLift1
      hHLift_compat hHLift_rel φ
  have hPathF : ∀ b : K, IsNConnected m (PathFiber K b₀ b) :=
    fun b => SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected (m + 1) (by omega) hK b₀ b
  have hsurj_W := homotopyFiberCW_relCohomologyMap_surjective_asym n m hn b₀ hPathF W st.hCW (k.comp f) hr
  obtain ⟨v_W, hv_W⟩ := hsurj_W (relCohomologyMap fLift hfLift_mapsTo (r + 1) (Submodule.Quotient.mk φ))
  obtain ⟨ψ_W, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer W.space {W.base} r)) v_W
  let φ_pull : LinearMap.ker (relCoboundary E_W F_W (r + 1)) :=
    ⟨⟨cochainPullback fLift (r + 1) φ.1.1, fun σ hσ =>
      φ.1.2 (fLift.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hfLift_mapsTo (hσ ⟨t, rfl⟩))⟩,
     by apply Subtype.ext; funext σ; exact congrFun (congrArg Subtype.val φ.2) (fLift.comp σ)⟩
  let ψ_pull : LinearMap.ker (relCoboundary E_W F_W (r + 1)) :=
    ⟨⟨cochainPullback p_W (r + 1) ψ_W.1.1, fun σ hσ =>
      ψ_W.1.2 (p_W.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hσ ⟨t, rfl⟩)⟩,
     by apply Subtype.ext; funext σ; exact congrFun (congrArg Subtype.val ψ_W.2) (p_W.comp σ)⟩
  obtain ⟨η, hη⟩ := (Submodule.Quotient.eq (LinearMap.range (relCoboundaryToKer E_W F_W r))).mp hv_W
  have hcochain_eq : ∀ σ : SingSimplex E_W (r + 1),
      φ.1.1 (fLift.comp σ) = ψ_W.1.1 (p_W.comp σ) + ∑ j : Fin (r + 2), η.1 (σ.comp (faceMap j)) := by
    intro σ
    have h := congrFun (congrArg (fun z => z.1.1) hη) σ
    change (∑ j : Fin (r + 2), η.1 (σ.comp (faceMap j))) =
      ψ_W.1.1 (p_W.comp σ) - φ.1.1 (fLift.comp σ) at h
    have h2 : φ.1.1 (fLift.comp σ) = ψ_W.1.1 (p_W.comp σ) - ∑ j : Fin (r + 2), η.1 (σ.comp (faceMap j)) := by
      rw [h]; abel
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [h2, sub_eq_add_neg, hneg]
  have hsum_cob_zero :
      (∑ σ ∈ S_E, ∑ j : Fin (r + 2), η.1 ((αLift σ).comp (faceMap j))) = 0 := by
    have hrew : (∑ σ ∈ S_E, ∑ j : Fin (r + 2), η.1 ((αLift σ).comp (faceMap j))) =
        ∑ σ ∈ S_E, ∑ j : Fin (r + 2), η.1 (αLift_face (σ.comp (faceMap j))) := by
      refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun j _ => ?_
      apply congrArg η.1; dsimp only [αLift, αLift_face]
      rw [dif_pos (hS_cond σ hσ), dif_pos (hface_cond σ hσ j)]
      exact liftTopSimplex_face k f b₀ σ (st.α (r + 1) (p.comp σ))
        (st.α r (p.comp (σ.comp (faceMap j)))) (st.H (r + 1) (p.comp σ))
        (st.H r (p.comp (σ.comp (faceMap j)))) j
        (hS_cond σ hσ).1 (hS_cond σ hσ).2 (hface_cond σ hσ j).1 (hface_cond σ hσ j).2
        (st.α_compat r (by omega) (p.comp σ) (hSB_mem σ hσ) j)
        (fun s' t' => st.H_compat r (by omega) (p.comp σ) (hSB_mem σ hσ) j s' t')
    rw [hrew]
    refine sum_faces_eq_zero_of_isRelMod2Cycle F S_E hS_E_cyc (fun τ => η.1 (αLift_face τ)) fun τ hτ => ?_
    apply η.2; rintro _ ⟨t, rfl⟩; dsimp only [αLift_face]; split_ifs with hcond
    · change st.α r (p.comp τ) t = W.base
      have hpτ : Set.range (p.comp τ) ⊆ {x₀} := fun _ ⟨u, hu⟩ => by rw [← hu]; exact hτ ⟨u, rfl⟩
      rw [st.α_rel r (by omega) (p.comp τ) hpτ]; rfl
    · rfl
  let ψ_B : RelSingCochain B {x₀} (r + 1) :=
    ⟨fun τ => ψ_W.1.1 (st.α (r + 1) τ), fun τ hτ => by
      dsimp only; rw [st.α_rel (r + 1) (by omega) τ hτ]
      exact ψ_W.1.2 _ (fun _ ⟨_, ht⟩ => by rw [← ht]; exact Set.mem_singleton W.base)⟩
  have hsum_ψ_eq : (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) =
      evalRelCochain ψ_B (pushRelChain' p {x₀} (r + 1) c) := by
    have h1 : (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) = ∑ σ ∈ S_E, ψ_B.1 (p.comp σ) :=
      Finset.sum_congr rfl fun σ hσ => by dsimp only [αLift, ψ_B]; rw [dif_pos (hS_cond σ hσ)]; rfl
    rw [h1, ← evalRelCochain_pullback' p {x₀} (r + 1) ψ_B c, evalRelCochain_eq_sum_support_image']; rfl
  have hψB_bdry_zero : evalRelCochain ψ_B (pushRelChain' p {x₀} (r + 1) c) = 0 := by
    rw [← hd, ← evalRelCochain_coboundary, evalRelCochain_eq_sum_support_image']
    apply Finset.sum_eq_zero; intro τ hτ
    change ∑ i : Fin (r + 3), ψ_W.1.1 (st.α (r + 1) (τ.comp (faceMap i))) = 0
    have hrew : (∑ i : Fin (r + 3), ψ_W.1.1 (st.α (r + 1) (τ.comp (faceMap i)))) =
        ∑ i : Fin (r + 3), ψ_W.1.1 ((st.α (r + 2) τ).comp (faceMap i)) :=
      Finset.sum_congr rfl fun i _ => by rw [st.α_compat (r + 1) le_rfl τ (hTB_mem τ hτ) i]
    rw [hrew]; exact congrFun (congrArg Subtype.val ψ_W.2) (st.α (r + 2) τ)
  rw [evalRelCochain_eq_sum_support_image', ← hprism]
  have hsplit : (∑ σ ∈ S_E, φ.1.1 (fLift.comp (αLift σ))) =
      (∑ σ ∈ S_E, ψ_W.1.1 (p_W.comp (αLift σ))) +
      (∑ σ ∈ S_E, ∑ j : Fin (r + 2), η.1 ((αLift σ).comp (faceMap j))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => hcochain_eq (αLift σ)
  rw [hsplit, hsum_ψ_eq, hψB_bdry_zero, hsum_cob_zero, add_zero]

theorem homotopyFiberProj_relCohomologyMap_surjective_asym
    (n m : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected (m + 1) K)
    (k : C(B, K)) (x₀ : B) {r : ℕ} (hr : r + 1 ≤ n + m + 1) :
    Function.Surjective
      (relCohomologyMap (homotopyFiberProj k (k x₀))
        (Set.mapsTo_preimage (homotopyFiberProj k (k x₀)) {x₀}) (r + 1)) := by
  let b₀ : K := k x₀
  let E : Type := HomotopyFiber k b₀
  let p : C(E, B) := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' {x₀}
  intro u
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer E F r)) u
  let pChain : FreeRelChain E F (r + 1) →ₗ[ZMod 2] FreeRelChain B {x₀} (r + 1) :=
    pushRelChain' p {x₀} (r + 1)
  let Z_E : Submodule (ZMod 2) (FreeRelChain E F (r + 1)) := LinearMap.ker (freeRelBoundary F r)
  let B_B : Submodule (ZMod 2) (FreeRelChain B {x₀} (r + 1)) :=
    LinearMap.range (freeRelBoundary {x₀} (r + 1))
  let M : Submodule (ZMod 2) (FreeRelChain B {x₀} (r + 1)) := Z_E.map pChain ⊔ B_B
  have hwell : ∀ (c : FreeRelChain E F (r + 1)), c ∈ Z_E →
      ∀ (b : FreeRelChain B {x₀} (r + 1)), b ∈ B_B →
      pChain c + b = 0 → evalRelCochain φ.1 c = 0 := by
    intro c hc b hb hsum
    obtain ⟨d, hd⟩ := hb
    have hp_eq : freeRelBoundary {x₀} (r + 1) (-d) = pChain c := by
      rw [map_neg, hd]; exact (eq_neg_of_add_eq_zero_left hsum).symm
    exact evalRelCochain_eq_zero_of_push_boundary_asym n m hn hB hK k x₀ hr φ c hc (-d) hp_eq
  have hmem_decomp : ∀ y : M, ∃ c : FreeRelChain E F (r + 1), c ∈ Z_E ∧
      ∃ b : FreeRelChain B {x₀} (r + 1), b ∈ B_B ∧ pChain c + b = y.1 := by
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
  have hL₀_p : ∀ (c : FreeRelChain E F (r + 1)) (hc : c ∈ Z_E),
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
  have hL₀_b : ∀ (b : FreeRelChain B {x₀} (r + 1)) (hb : b ∈ B_B),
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
  let ψ : RelSingCochain B {x₀} (r + 1) :=
    ⟨fun τ => if h : Set.range τ ⊆ {x₀} then 0 else L (Finsupp.single ⟨τ, h⟩ 1),
     fun τ hτ => by simp [hτ]⟩
  have hψ_eval : ∀ w : FreeRelChain B {x₀} (r + 1), evalRelCochain ψ w = L w := by
    intro w
    induction w using Finsupp.induction_linear with
    | h0 => simp
    | hadd w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hsingle τ a =>
      simp only [evalRelCochain, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.sum_single_index, zero_mul, ψ, τ.2, ↓reduceDIte]
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hψ_cocycle : relCoboundary B {x₀} (r + 1) ψ = 0 := by
    apply Subtype.ext; ext τ
    change (relCoboundary B {x₀} (r + 1) ψ).1 τ = 0
    by_cases hτ : Set.range τ ⊆ {x₀}
    · exact (relCoboundary B {x₀} (r + 1) ψ).2 τ hτ
    · have h1 : (relCoboundary B {x₀} (r + 1) ψ).1 τ =
          evalRelCochain (relCoboundary B {x₀} (r + 1) ψ) (Finsupp.single ⟨τ, hτ⟩ 1) := by
        simp [evalRelCochain]
      rw [h1, evalRelCochain_coboundary, hψ_eval]
      let b : FreeRelChain B {x₀} (r + 1) := freeRelBoundary {x₀} (r + 1) (Finsupp.single ⟨τ, hτ⟩ 1)
      have hb : b ∈ B_B := ⟨Finsupp.single ⟨τ, hτ⟩ 1, rfl⟩
      have hL_eq : L b = L₀ ⟨b, Submodule.mem_sup_right hb⟩ :=
        LinearMap.congr_fun hL ⟨b, Submodule.mem_sup_right hb⟩
      rw [hL_eq, hL₀_b b hb]
  refine ⟨Submodule.Quotient.mk ⟨ψ, hψ_cocycle⟩, ?_⟩
  let ψ_pull : LinearMap.ker (relCoboundary E F (r + 1)) :=
    ⟨⟨cochainPullback p (r + 1) ψ.1, fun σ hσ =>
      ψ.2 (p.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hσ ⟨t, rfl⟩)⟩,
     by apply Subtype.ext; funext σ; exact congrFun (congrArg Subtype.val hψ_cocycle) (p.comp σ)⟩
  apply (Submodule.Quotient.eq (LinearMap.range (relCoboundaryToKer E F r))).mpr
  by_contra hnot
  obtain ⟨S, hS_cyc, hS_ne⟩ := exists_relMod2Cycle_eval_ne_zero F r (ψ_pull - φ) hnot
  obtain ⟨cS, hcS_bdry, hcS_eval⟩ := exists_freeRelChain_of_relMod2Cycle' F r S hS_cyc
  have hcS_zero : evalRelCochain (ψ_pull - φ).1 cS = 0 := by
    have hL_eq : L (pChain cS) =
        L₀ ⟨pChain cS, Submodule.mem_sup_left (Submodule.mem_map_of_mem hcS_bdry)⟩ :=
      LinearMap.congr_fun hL ⟨pChain cS, Submodule.mem_sup_left (Submodule.mem_map_of_mem hcS_bdry)⟩
    rw [show (ψ_pull - φ).1 = ψ_pull.1 - φ.1 from rfl,
        evalRelCochain_sub' F (r + 1) ψ_pull.1 φ.1 cS,
        evalRelCochain_pullback' p {x₀} (r + 1) ψ cS, hψ_eval,
        hL_eq, hL₀_p cS hcS_bdry, sub_self]
  rw [hcS_eval (ψ_pull - φ).1] at hcS_zero
  exact hS_ne hcS_zero

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

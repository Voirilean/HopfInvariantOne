import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

/-!
# Stable-Range Serre Relative Cohomology Injectivity and Bijectivity

Extends `StablePhi.Exact.Basic.homotopyFiberProj_relCohomologyMap_surjective` to injectivity
(for `q = r + 1 ≤ 2n + 1`) and hence bijectivity (for `q = r + 1 ≤ 2n`) of
`relCohomologyMap (homotopyFiberProj k (k x₀))` on `H^q(B, {x₀}; ℤ₂) → H^q(HomotopyFiber k b₀, F; ℤ₂)`
whenever `B` and `K` are `n`-connected (`n ≥ 1`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

open Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic

private lemma relCohomologyMap_eq_of_eq
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (k : ℕ) :
    relCohomologyMap f hf k = relCohomologyMap g hg k := by
  subst h; rfl

private lemma relCohomologyMap_injective_of_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y)
    (hfwd : Set.MapsTo (e : C(X, Y)) A B)
    (hbwd : Set.MapsTo (e.symm : C(Y, X)) B A) (k : ℕ) :
    Function.Injective (relCohomologyMap (e : C(X, Y)) hfwd k) := by
  have hleft :
      (relCohomologyMap (e.symm : C(Y, X)) hbwd k).comp
        (relCohomologyMap (e : C(X, Y)) hfwd k) = LinearMap.id := by
    rw [← relCohomologyMap_comp]
    have hcomp : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [relCohomologyMap_eq_of_eq hcomp _ (Set.mapsTo_id B) k]
    exact relCohomologyMap_id Y B k
  intro x y hxy
  have hx := LinearMap.congr_fun hleft x
  have hy := LinearMap.congr_fun hleft y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- Over any finite reduced CW complex `W` with cells in dimensions `≥ n + 1`, if every path fiber
`PathFiber K b₀ b` is `(n - 1)`-connected, then `homotopyFiberProj g b₀` induces an injection on
relative cohomology `H^q(W, {w₀}; ℤ₂) → H^q(HomotopyFiber g b₀, p⁻¹{w₀}; ℤ₂)` for `q ≤ 2n + 1`. -/
theorem homotopyFiberCW_relCohomologyMap_injective
    (n : ℕ) (hn : 1 ≤ n)
    {K : Type} [TopologicalSpace K] (b₀ : K)
    (hF : ∀ b : K, IsNConnected (n - 1) (PathFiber K b₀ b))
    (W : PointedSpace) (hW : IsFinReducedCW n W)
    (g : C(W.space, K)) {q : ℕ} (hq : q ≤ 2 * n + 1) :
    Function.Injective
      (relCohomologyMap (homotopyFiberProj g b₀)
        (Set.mapsTo_preimage (homotopyFiberProj g b₀) {W.base}) q) := by
  let e : HomotopyFiber g b₀ ≃ₜ PullbackPath b₀ g := homotopyFiberHomeoPullbackPath g b₀
  let FW : Set (HomotopyFiber g b₀) := (homotopyFiberProj g b₀) ⁻¹' {W.base}
  have he_fwd : Set.MapsTo (e : C(HomotopyFiber g b₀, PullbackPath b₀ g))
      FW (PullbackFiber b₀ g W.base) := fun _ hp => hp
  have he_bwd : Set.MapsTo (e.symm : C(PullbackPath b₀ g, HomotopyFiber g b₀))
      (PullbackFiber b₀ g W.base) FW := fun _ hp => hp
  have hinj_e := relCohomologyMap_injective_of_homeomorph e he_fwd he_bwd q
  have hinj_pb : Function.Injective
      (relCohomologyMap (pullbackProj b₀ g) (pullbackProj_mapsTo b₀ g W.base) q) := by
    have hpb := pullbackCWBijectiveInj n hn b₀ hF W hW g
    by_cases hle : q ≤ 2 * n
    · exact (hpb.1 q hle).1
    · have heq : q = 2 * n + 1 := by omega
      subst heq
      exact hpb.2
  have hcomp : (pullbackProj b₀ g).comp (e : C(HomotopyFiber g b₀, PullbackPath b₀ g)) =
      homotopyFiberProj g b₀ := by
    ext p; rfl
  rw [← relCohomologyMap_eq_of_eq hcomp
    ((pullbackProj_mapsTo b₀ g W.base).comp he_fwd)
    (Set.mapsTo_preimage (homotopyFiberProj g b₀) {W.base}) q,
    relCohomologyMap_comp]
  exact hinj_e.comp hinj_pb

/-- General stable-range Serre relative injectivity: for `n`-connected `B` and `K` (`n ≥ 1`),
`k : C(B, K)`, `x₀ : B`, and `r + 1 ≤ 2n + 1`, the projection `homotopyFiberProj k (k x₀)` induces
an injection `H^{r+1}(B, {x₀}; ℤ₂) → H^{r+1}(HomotopyFiber k (k x₀), p⁻¹{x₀}; ℤ₂)`. -/
theorem homotopyFiberProj_relCohomologyMap_injective
    (n : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected n K)
    (k : C(B, K)) (x₀ : B) {r : ℕ} (hr : r + 1 ≤ 2 * n + 1) :
    Function.Injective
      (relCohomologyMap (homotopyFiberProj k (k x₀))
        (Set.mapsTo_preimage (homotopyFiberProj k (k x₀)) {x₀}) (r + 1)) := by
  let b₀ : K := k x₀
  let E : Type := HomotopyFiber k b₀
  let p : C(E, B) := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' {x₀}
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) u
  change Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  by_contra hnot
  obtain ⟨S_B, hS_B_cyc, hS_B_ne⟩ := exists_relMod2Cycle_eval_ne_zero {x₀} r φ hnot
  -- Build a finite reduced CW complex `W` and skeleton homotopies in `B` up to dimension `r + 1`.
  let famB : FaceClosedFamily B := mkFaceClosedFamily S_B
  have hSB_mem : ∀ σ ∈ S_B, σ ∈ famB.simplices (r + 1) := fun σ hσ => by
    rw [mkFaceClosedFamily_top S_B]; exact hσ
  let st := buildSkeletonState n hB x₀ famB (r + 1)
  let W : PointedSpace := st.X
  let f : C(W.space, B) := st.f
  have hf_mapsTo : Set.MapsTo f {W.base} {x₀} := fun _ hw => by
    have : _ = W.base := hw
    rw [this, st.hf]; rfl
  let E_W : Type := HomotopyFiber (k.comp f) b₀
  let p_W : C(E_W, W.space) := homotopyFiberProj (k.comp f) b₀
  let F_W : Set E_W := p_W ⁻¹' {W.base}
  let fLift : C(E_W, E) := liftFiberMap k f b₀
  have hfLift_mapsTo : Set.MapsTo fLift F_W F := fun e he => by
    change f e.1.1 = x₀
    have hbase : e.1.1 = W.base := he
    rw [hbase, st.hf]
  -- `p_W^* (f^* [φ]) = fLift^* (p^* [φ]) = 0`, so `f^* [φ] = 0` by CW injectivity.
  have hcomm : p.comp fLift = f.comp p_W := by
    ext e; rfl
  have hpW_zero :
      relCohomologyMap p_W (Set.mapsTo_preimage p_W {W.base}) (r + 1)
        (relCohomologyMap f hf_mapsTo (r + 1)
          (Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ)) = 0 := by
    have h1 := LinearMap.congr_fun
      (relCohomologyMap_comp p_W f (Set.mapsTo_preimage p_W {W.base}) hf_mapsTo (r + 1))
      (Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ)
    have h2 := LinearMap.congr_fun
      (relCohomologyMap_comp fLift p hfLift_mapsTo (Set.mapsTo_preimage p {x₀}) (r + 1))
      (Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← relCohomologyMap_eq_of_eq hcomm
      ((Set.mapsTo_preimage p {x₀}).comp hfLift_mapsTo)
      (hf_mapsTo.comp (Set.mapsTo_preimage p_W {W.base})) (r + 1),
      h2, hu, map_zero]
  have hPathF : ∀ b : K, IsNConnected (n - 1) (PathFiber K b₀ b) :=
    fun b => SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected n hn hK b₀ b
  have hinj_W := homotopyFiberCW_relCohomologyMap_injective n hn b₀ hPathF W st.hCW (k.comp f) hr
  have hf_zero :
      relCohomologyMap f hf_mapsTo (r + 1)
        (Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ) = 0 := by
    apply hinj_W
    rw [hpW_zero, map_zero]
  -- Unpack `f^* [φ] = 0` as a coboundary `η` on `(W, {w₀})`.
  let φ_pull : LinearMap.ker (relCoboundary W.space {W.base} (r + 1)) :=
    ⟨⟨cochainPullback f (r + 1) φ.1.1, fun σ hσ =>
      φ.1.2 (f.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hf_mapsTo (hσ ⟨t, rfl⟩))⟩,
     by
      apply Subtype.ext; funext σ
      change ∑ j : Fin (r + 3), φ.1.1 (f.comp (σ.comp (faceMap j))) = 0
      exact congrFun (congrArg Subtype.val φ.2) (f.comp σ)⟩
  have hmem : φ_pull ∈ LinearMap.range (relCoboundaryToKer W.space {W.base} r) :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (relCoboundaryToKer W.space {W.base} r))).mp hf_zero
  obtain ⟨η, hη⟩ := hmem
  have hcochain_eq : ∀ σ : SingSimplex W.space (r + 1),
      φ.1.1 (f.comp σ) = ∑ j : Fin (r + 2), η.1 (σ.comp (faceMap j)) := fun σ =>
    (congrFun (congrArg (fun z => z.1.1) hη) σ).symm
  -- Prism homotopy invariance in `B` transfers `∑ σ ∈ S_B, φ σ` to `∑ σ ∈ S_B, φ (f ∘ α σ) = 0`.
  have hprism : (∑ σ ∈ S_B, φ.1.1 (f.comp (st.α (r + 1) σ))) = ∑ σ ∈ S_B, φ.1.1 σ :=
    prism_cycle_eval_eq {x₀} f r S_B hS_B_cyc (st.α (r + 1)) (st.H (r + 1)) (st.H r)
      (fun σ hσ t => st.H0 (r + 1) le_rfl σ (hSB_mem σ hσ) t)
      (fun σ hσ t => st.H1 (r + 1) le_rfl σ (hSB_mem σ hσ) t)
      (fun σ hσ j s t => st.H_compat r le_rfl σ (hSB_mem σ hσ) j s t)
      (fun τ hτ s t => st.H_rel r (by omega) τ hτ s t)
      φ
  have hsum_zero : (∑ σ ∈ S_B, φ.1.1 (f.comp (st.α (r + 1) σ))) = 0 := by
    have hrew : (∑ σ ∈ S_B, φ.1.1 (f.comp (st.α (r + 1) σ))) =
        ∑ σ ∈ S_B, ∑ j : Fin (r + 2), η.1 (st.α r (σ.comp (faceMap j))) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [hcochain_eq (st.α (r + 1) σ)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [st.α_compat r le_rfl σ (hSB_mem σ hσ) j]
    rw [hrew]
    refine sum_faces_eq_zero_of_isRelMod2Cycle {x₀} S_B hS_B_cyc
      (fun τ => η.1 (st.α r τ)) (fun τ hτ => ?_)
    apply η.2
    rw [st.α_rel r (by omega) τ hτ]
    rintro _ ⟨_, rfl⟩
    exact Set.mem_singleton W.base
  exact hS_B_ne (hprism.symm.trans hsum_zero)

/-- General stable-range Serre relative bijectivity: for `n`-connected `B` and `K` (`n ≥ 1`),
`k : C(B, K)`, `x₀ : B`, and `r + 1 ≤ 2n`, `homotopyFiberProj k (k x₀)` induces a bijection
`H^{r+1}(B, {x₀}; ℤ₂) → H^{r+1}(HomotopyFiber k (k x₀), p⁻¹{x₀}; ℤ₂)`. -/
theorem homotopyFiberProj_relCohomologyMap_bijective
    (n : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected n K)
    (k : C(B, K)) (x₀ : B) {r : ℕ} (hr : r + 1 ≤ 2 * n) :
    Function.Bijective
      (relCohomologyMap (homotopyFiberProj k (k x₀))
        (Set.mapsTo_preimage (homotopyFiberProj k (k x₀)) {x₀}) (r + 1)) :=
  ⟨homotopyFiberProj_relCohomologyMap_injective n hn hB hK k x₀ (by omega),
   homotopyFiberProj_relCohomologyMap_surjective n hn hB hK k x₀ hr⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

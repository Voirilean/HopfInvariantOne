import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreCW

/-!
# Asymmetric Serre Relative Cohomology Injectivity

Proves `homotopyFiberProj_relCohomologyMap_injective_asym`: for `n`-connected `B` (`n ≥ 1`)
and `(m + 1)`-connected `K`, `homotopyFiberProj k (k x₀)` induces an injection
`H^{r+1}(B, {x₀}; ℤ₂) → H^{r+1}(HomotopyFiber k (k x₀), p⁻¹{x₀}; ℤ₂)` for `r + 1 ≤ n + m + 2`.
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

private lemma relCohomologyMap_eq_of_eq'
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (k : ℕ) :
    relCohomologyMap f hf k = relCohomologyMap g hg k := by
  subst h; rfl

theorem homotopyFiberProj_relCohomologyMap_injective_asym
    (n m : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected (m + 1) K)
    (k : C(B, K)) (x₀ : B) {r : ℕ} (hr : r + 1 ≤ n + m + 2) :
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
  have hcomm : p.comp fLift = f.comp p_W := by ext e; rfl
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
    rw [← h1, ← relCohomologyMap_eq_of_eq' hcomm
      ((Set.mapsTo_preimage p {x₀}).comp hfLift_mapsTo)
      (hf_mapsTo.comp (Set.mapsTo_preimage p_W {W.base})) (r + 1),
      h2, hu, map_zero]
  have hPathF : ∀ b : K, IsNConnected m (PathFiber K b₀ b) :=
    fun b => SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected (m + 1) (by omega) hK b₀ b
  have hinj_W := homotopyFiberCW_relCohomologyMap_injective_asym n m hn b₀ hPathF W st.hCW (k.comp f) hr
  have hf_zero :
      relCohomologyMap f hf_mapsTo (r + 1)
        (Submodule.Quotient.mk (p := LinearMap.range (relCoboundaryToKer B {x₀} r)) φ) = 0 :=
    hinj_W (by rw [hpW_zero, map_zero])
  let φ_pull : LinearMap.ker (relCoboundary W.space {W.base} (r + 1)) :=
    ⟨⟨cochainPullback f (r + 1) φ.1.1, fun σ hσ =>
      φ.1.2 (f.comp σ) (fun _ ⟨t, ht⟩ => by rw [← ht]; exact hf_mapsTo (hσ ⟨t, rfl⟩))⟩,
     by
      apply Subtype.ext; funext σ
      change ∑ j : Fin (r + 3), φ.1.1 (f.comp (σ.comp (faceMap j))) = 0
      exact congrFun (congrArg Subtype.val φ.2) (f.comp σ)⟩
  obtain ⟨η, hη⟩ :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (relCoboundaryToKer W.space {W.base} r))).mp hf_zero
  have hcochain_eq : ∀ σ : SingSimplex W.space (r + 1),
      φ.1.1 (f.comp σ) = ∑ j : Fin (r + 2), η.1 (σ.comp (faceMap j)) := fun σ =>
    (congrFun (congrArg (fun z => z.1.1) hη) σ).symm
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

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

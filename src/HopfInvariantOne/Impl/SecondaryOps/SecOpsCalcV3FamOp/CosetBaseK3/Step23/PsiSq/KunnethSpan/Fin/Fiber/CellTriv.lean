import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.SimplexProd

/-!
# Path Cancellation and Cellwise Radial Trivialization of `HomotopyFiber`

Provides:
1. `pathCancel_homotopic`: parameterized 3-step homotopy in `C(unitInterval, K)` cancelling
   `(γ * α) * α⁻¹ ≃ γ` while preserving both endpoints `(γ z 0)` and `(γ z 1)`.
2. `cellTriv_relCohomology_equiv`: for any continuous map `f : StdSimplex k → K` into a
   path-connected space `K` with basepoint `b₀`, any `V : Set (StdSimplex k)`, and any `m : ℕ`,
   `RelSingCohomology (HomotopyFiber f b₀) (homotopyFiberProj f b₀ ⁻¹' V) m ≃ₗ[ZMod 2]
    RelSingCohomology (StdSimplex k × LoopSpace K b₀) (V ×ˢ Set.univ) m`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

/-- Parameterized 3-step homotopy `((γ z) * (α z)) * (α z)⁻¹ ≃ γ z` preserving endpoints
and lifted to any target space `Y` via `mkMap`. -/
lemma pathCancel_homotopic
    {Z K Y : Type} [TopologicalSpace Z] [TopologicalSpace K] [TopologicalSpace Y]
    (γ α : Z → C(unitInterval, K))
    (hγ : Continuous γ) (hα : Continuous α)
    (hjoin : ∀ z, γ z 1 = α z 0)
    (mkMap : ∀ (ψ : Z → C(unitInterval, K)), Continuous ψ →
      (∀ z, ψ z 0 = γ z 0) → (∀ z, ψ z 1 = γ z 1) → C(Z, Y))
    (mkHom : ∀ (H : unitInterval × Z → C(unitInterval, K)) (hH : Continuous H)
      (hs : ∀ t z, H (t, z) 0 = γ z 0) (he : ∀ t z, H (t, z) 1 = γ z 1),
      ContinuousMap.Homotopic
        (mkMap (fun z => H (0, z)) (hH.comp (continuous_const.prod_mk continuous_id)) (hs 0) (he 0))
        (mkMap (fun z => H (1, z)) (hH.comp (continuous_const.prod_mk continuous_id)) (hs 1) (he 1)))
    (hmkMap_congr : ∀ (ψ₁ ψ₂ : Z → C(unitInterval, K)) (h₁ h₂) (hs₁ hs₂) (he₁ he₂),
      ψ₁ = ψ₂ → mkMap ψ₁ h₁ hs₁ he₁ = mkMap ψ₂ h₂ hs₂ he₂) :
    let ψ0 : Z → C(unitInterval, K) := fun z =>
      pathConcatFun (pathConcatFun (γ z) (α z) (hjoin z)) (pathRev (α z))
        (by rw [pathConcatFun_one, pathRev_zero])
    have hψ0_cont : Continuous ψ0 :=
      continuous_pathConcatFun _ _
        (continuous_pathConcatFun _ _ hγ hα hjoin)
        (continuous_pathRev _ hα)
        (fun z => by rw [pathConcatFun_one, pathRev_zero])
    have hψ0_start : ∀ z, ψ0 z 0 = γ z 0 := fun z => by
      dsimp only [ψ0]; rw [pathConcatFun_zero, pathConcatFun_zero]
    have hψ0_end : ∀ z, ψ0 z 1 = γ z 1 := fun z => by
      dsimp only [ψ0]; rw [pathConcatFun_one, pathRev_one]; exact (hjoin z).symm
    ContinuousMap.Homotopic (mkMap ψ0 hψ0_cont hψ0_start hψ0_end)
      (mkMap γ hγ (fun _ => rfl) (fun _ => rfl)) := by
  intro ψ0 hψ0_cont hψ0_start hψ0_end
  -- Step 1: shrink α to const (α 0) inside (γ * α_t) * (α_t)⁻¹
  let H₁ : unitInterval × Z → C(unitInterval, K) := fun tz =>
    let αt := pathTrunc (unitInterval.symm tz.1) (α tz.2)
    pathConcatFun (pathConcatFun (γ tz.2) αt (by rw [pathTrunc_zero_val]; exact hjoin tz.2))
      (pathRev αt) (by rw [pathConcatFun_one, pathRev_zero])
  have hαt_cont : Continuous (fun tz : unitInterval × Z =>
      pathTrunc (unitInterval.symm tz.1) (α tz.2)) :=
    continuous_pathTrunc _ _ (unitInterval.continuous_symm.comp continuous_fst)
      (hα.comp continuous_snd)
  have hH₁_cont : Continuous H₁ :=
    continuous_pathConcatFun _ _
      (continuous_pathConcatFun _ _ (hγ.comp continuous_snd) hαt_cont
        (fun tz => by rw [pathTrunc_zero_val]; exact hjoin tz.2))
      (continuous_pathRev _ hαt_cont)
      (fun tz => by rw [pathConcatFun_one, pathRev_zero])
  have hH₁_start : ∀ t z, H₁ (t, z) 0 = γ z 0 := fun t z => by
    dsimp only [H₁]; rw [pathConcatFun_zero, pathConcatFun_zero]
  have hH₁_end : ∀ t z, H₁ (t, z) 1 = γ z 1 := fun t z => by
    dsimp only [H₁]; rw [pathConcatFun_one, pathRev_one, pathTrunc_zero_val]
    exact (hjoin z).symm
  -- Step 2: reparametrize (γ * const) * const ≃ γ * const
  let γ1 : Z → C(unitInterval, K) := fun z =>
    pathConcatFun (γ z) (ContinuousMap.const unitInterval (γ z 1)) rfl
  have hγ1_cont : Continuous γ1 :=
    continuous_pathConcatFun _ _ hγ
      (ContinuousMap.continuous_of_continuous_uncurry (fun z => ContinuousMap.const unitInterval (γ z 1))
        (continuous_eval.comp ((hγ.comp continuous_fst).prod_mk (continuous_const (y := (1 : unitInterval))))))
      (fun _ => rfl)
  let H₂ : unitInterval × Z → C(unitInterval, K) := fun tz =>
    pathReparam (unitInterval.symm tz.1) (γ1 tz.2)
  have hH₂_cont : Continuous H₂ :=
    continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
      (hγ1_cont.comp continuous_snd)
  have hH₂_start : ∀ t z, H₂ (t, z) 0 = γ z 0 := fun t z => by
    dsimp only [H₂, γ1]; rw [pathReparam_zero_val, pathConcatFun_zero]
  have hH₂_end : ∀ t z, H₂ (t, z) 1 = γ z 1 := fun t z => by
    dsimp only [H₂, γ1]; rw [pathReparam_one_val, pathConcatFun_one]; rfl
  -- Step 3: reparametrize γ * const ≃ γ
  let H₃ : unitInterval × Z → C(unitInterval, K) := fun tz =>
    pathReparam (unitInterval.symm tz.1) (γ tz.2)
  have hH₃_cont : Continuous H₃ :=
    continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
      (hγ.comp continuous_snd)
  have hH₃_start : ∀ t z, H₃ (t, z) 0 = γ z 0 := fun t z => by
    dsimp only [H₃]; rw [pathReparam_zero_val]
  have hH₃_end : ∀ t z, H₃ (t, z) 1 = γ z 1 := fun t z => by
    dsimp only [H₃]; rw [pathReparam_one_val]
  have h0_eq : (fun z => H₁ (0, z)) = ψ0 := by
    funext z; ext u; dsimp only [H₁, ψ0]
    simp only [unitInterval.symm_zero, pathTrunc_at_one]
  have h12_eq : (fun z => H₁ (1, z)) = (fun z => H₂ (0, z)) := by
    funext z; ext u; dsimp only [H₁, H₂, γ1]
    simp only [unitInterval.symm_one, unitInterval.symm_zero, pathTrunc_at_zero, pathReparam_at_one]
    change (if (u : ℝ) ≤ 1 / 2 then
        pathConcatFun (γ z) (ContinuousMap.const unitInterval (α z 0)) _ (leftHalfCoord u)
      else pathRev (ContinuousMap.const unitInterval (α z 0)) (rightHalfCoord u)) =
      (if (u : ℝ) ≤ 1 / 2 then
        pathConcatFun (γ z) (ContinuousMap.const unitInterval (γ z 1)) rfl (leftHalfCoord u)
      else pathConcatFun (γ z) (ContinuousMap.const unitInterval (γ z 1)) rfl 1)
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [if_pos hu, if_pos hu]
      change (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else α z 0) =
        (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else γ z 1)
      rw [hjoin z]
    · rw [if_neg hu, if_neg hu, pathConcatFun_one]
      exact (hjoin z).symm
  have h23_eq : (fun z => H₂ (1, z)) = (fun z => H₃ (0, z)) := by
    funext z; ext u; dsimp only [H₂, H₃, γ1]
    simp only [unitInterval.symm_one, unitInterval.symm_zero, pathReparam_at_zero, pathReparam_at_one]
  have h3_eq : (fun z => H₃ (1, z)) = γ := by
    funext z; ext u; dsimp only [H₃]
    simp only [unitInterval.symm_one, pathReparam_at_zero]
  have s1 := mkHom H₁ hH₁_cont hH₁_start hH₁_end
  have s2 := mkHom H₂ hH₂_cont hH₂_start hH₂_end
  have s3 := mkHom H₃ hH₃_cont hH₃_start hH₃_end
  have hs0 := hmkMap_congr (fun z => H₁ (0, z)) ψ0
    (hH₁_cont.comp (continuous_const.prod_mk continuous_id)) hψ0_cont
    (hH₁_start 0) hψ0_start (hH₁_end 0) hψ0_end h0_eq
  have hs12 := hmkMap_congr (fun z => H₁ (1, z)) (fun z => H₂ (0, z))
    (hH₁_cont.comp (continuous_const.prod_mk continuous_id))
    (hH₂_cont.comp (continuous_const.prod_mk continuous_id))
    (hH₁_start 1) (hH₂_start 0) (hH₁_end 1) (hH₂_end 0) h12_eq
  have hs23 := hmkMap_congr (fun z => H₂ (1, z)) (fun z => H₃ (0, z))
    (hH₂_cont.comp (continuous_const.prod_mk continuous_id))
    (hH₃_cont.comp (continuous_const.prod_mk continuous_id))
    (hH₂_start 1) (hH₃_start 0) (hH₂_end 1) (hH₃_end 0) h23_eq
  have hs3 := hmkMap_congr (fun z => H₃ (1, z)) γ
    (hH₃_cont.comp (continuous_const.prod_mk continuous_id)) hγ
    (hH₃_start 1) (fun _ => rfl) (hH₃_end 1) (fun _ => rfl) h3_eq
  rw [hs0, hs12] at s1
  rw [hs23] at s2
  rw [hs3] at s3
  exact (s1.trans s2).trans s3

private lemma continuous_const_left {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A × B → C} (hf : Continuous f) (a : A) :
    Continuous (fun b => f (a, b)) :=
  hf.comp (continuous_const.prod_mk continuous_id)

/-- Radial path in `K` from `f (stdSimplexVertex0 k)` to `f x` along `StdSimplex k`. -/
private noncomputable def simplexRadPath {K : Type} [TopologicalSpace K] {k : ℕ}
    (f : C(StdSimplex k, K)) (x : StdSimplex k) : C(unitInterval, K) where
  toFun s := f (simplexLerp s (stdSimplexVertex0 k) x)
  continuous_toFun :=
    f.continuous.comp ((continuous_simplexLerp continuous_const continuous_id).comp
      (continuous_id.prod_mk continuous_const))

private lemma continuous_simplexRadPath {K : Type} [TopologicalSpace K] {k : ℕ}
    (f : C(StdSimplex k, K)) : Continuous (simplexRadPath f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp ((continuous_simplexLerp continuous_const continuous_id).comp
      (continuous_snd.prod_mk continuous_fst)))

private lemma simplexRadPath_zero {K : Type} [TopologicalSpace K] {k : ℕ}
    (f : C(StdSimplex k, K)) (x : StdSimplex k) :
    simplexRadPath f x 0 = f (stdSimplexVertex0 k) := by
  change f (simplexLerp 0 (stdSimplexVertex0 k) x) = f (stdSimplexVertex0 k)
  rw [simplexLerp_zero]

private lemma simplexRadPath_one {K : Type} [TopologicalSpace K] {k : ℕ}
    (f : C(StdSimplex k, K)) (x : StdSimplex k) :
    simplexRadPath f x 1 = f x := by
  change f (simplexLerp 1 (stdSimplexVertex0 k) x) = f x
  rw [simplexLerp_one]

/-- Cellwise trivialization over `StdSimplex k`:
`RelSingCohomology (HomotopyFiber f b₀) (homotopyFiberProj f b₀ ⁻¹' V) m ≃ₗ[ZMod 2]
 RelSingCohomology (StdSimplex k × LoopSpace K b₀) (V ×ˢ Set.univ) m`. -/
theorem cellTriv_relCohomology_equiv
    {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    (b₀ : K) {k : ℕ} (f : C(StdSimplex k, K)) (V : Set (StdSimplex k)) (m : ℕ) :
    Nonempty
      (RelSingCohomology (HomotopyFiber f b₀) (homotopyFiberProj f b₀ ⁻¹' V) m ≃ₗ[ZMod 2]
       RelSingCohomology (StdSimplex k × LoopSpace K b₀) (V ×ˢ Set.univ) m) := by
  let p0 : Path b₀ (f (stdSimplexVertex0 k)) :=
    (PathConnectedSpace.joined b₀ (f (stdSimplexVertex0 k))).somePath
  let α0 : C(unitInterval, K) := p0.toContinuousMap
  have hα0_0 : α0 0 = b₀ := p0.source
  have hα0_1 : α0 1 = f (stdSimplexVertex0 k) := p0.target
  let basePath : StdSimplex k → C(unitInterval, K) := fun x =>
    pathConcatFun α0 (simplexRadPath f x) (hα0_1.trans (simplexRadPath_zero f x).symm)
  have hbase_cont : Continuous basePath :=
    continuous_pathConcatFun _ _ continuous_const (continuous_simplexRadPath f)
      (fun x => hα0_1.trans (simplexRadPath_zero f x).symm)
  have hbase_0 : ∀ x, basePath x 0 = b₀ := fun x => by
    dsimp only [basePath]; rw [pathConcatFun_zero, hα0_0]
  have hbase_1 : ∀ x, basePath x 1 = f x := fun x => by
    dsimp only [basePath]; rw [pathConcatFun_one, simplexRadPath_one]
  let F := LoopSpace K b₀
  let Φ : C(StdSimplex k × F, HomotopyFiber f b₀) :=
    ⟨fun xf =>
      ⟨(xf.1, pathConcatFun xf.2.1 (basePath xf.1) (xf.2.2.2.trans (hbase_0 xf.1).symm)),
       ⟨by rw [pathConcatFun_zero]; exact xf.2.2.1,
        by rw [pathConcatFun_one]; exact hbase_1 xf.1⟩⟩,
     Continuous.subtype_mk
       (continuous_fst.prod_mk
         (continuous_pathConcatFun _ _ (continuous_subtype_val.comp continuous_snd)
           (hbase_cont.comp continuous_fst)
           (fun xf => xf.2.2.2.trans (hbase_0 xf.1).symm))) _⟩
  let Ψ : C(HomotopyFiber f b₀, StdSimplex k × F) :=
    ⟨fun e =>
      (e.1.1,
       ⟨pathConcatFun e.1.2 (pathRev (basePath e.1.1))
          (by rw [pathRev_zero, hbase_1]; exact e.2.2),
        ⟨by rw [pathConcatFun_zero]; exact e.2.1,
         by rw [pathConcatFun_one, pathRev_one]; exact hbase_0 e.1.1⟩⟩),
     (continuous_fst.comp continuous_subtype_val).prod_mk
       (Continuous.subtype_mk
         (continuous_pathConcatFun _ _ (continuous_snd.comp continuous_subtype_val)
           (continuous_pathRev _ (hbase_cont.comp (continuous_fst.comp continuous_subtype_val)))
           (fun e => by rw [pathRev_zero]; dsimp only [Function.comp_apply]; rw [hbase_1]; exact e.2.2)) _)⟩
  have hΦ : Set.MapsTo Φ (V ×ˢ Set.univ) (homotopyFiberProj f b₀ ⁻¹' V) := fun _ hx => hx.1
  have hΨ : Set.MapsTo Ψ (homotopyFiberProj f b₀ ⁻¹' V) (V ×ˢ Set.univ) := fun _ he => ⟨he, trivial⟩
  -- Helper: homotopy equivalence on any pair (StdSimplex k × F, W ×ˢ univ) ↔ (HomotopyFiber, p⁻¹ W)
  have hleft : ∀ (Z : Type) [TopologicalSpace Z] (proj : Z → StdSimplex k × F)
      (hproj : Continuous proj) (lift : ∀ (g : Z → StdSimplex k × F), Continuous g →
        (∀ z, (g z).1 = (proj z).1) → C(Z, Z))
      (hlift_eq : ∀ g₁ g₂ h₁ h₂ e₁ e₂, g₁ = g₂ → lift g₁ h₁ e₁ = lift g₂ h₂ e₂)
      (hlift_hom : ∀ (H : unitInterval × Z → StdSimplex k × F) (hH : Continuous H)
        (hH1 : ∀ t z, (H (t, z)).1 = (proj z).1),
        ContinuousMap.Homotopic
          (lift (fun z => H (0, z)) (continuous_const_left hH 0) (fun z => hH1 0 z))
          (lift (fun z => H (1, z)) (continuous_const_left hH 1) (fun z => hH1 1 z))),
      ContinuousMap.Homotopic
        (lift (fun z => Ψ (Φ (proj z))) ((Ψ.comp Φ).continuous.comp hproj) (fun _ => rfl))
        (lift proj hproj (fun _ => rfl)) := by
    intro Z _ proj hproj lift hlift_eq hlift_hom
    let mkMap : ∀ (ψ : Z → C(unitInterval, K)), Continuous ψ →
        (∀ z, ψ z 0 = (proj z).2.1 0) → (∀ z, ψ z 1 = (proj z).2.1 1) → C(Z, Z) :=
      fun ψ hψ hs he =>
        lift (fun z => ((proj z).1, ⟨ψ z, ⟨(hs z).trans (proj z).2.2.1, (he z).trans (proj z).2.2.2⟩⟩))
          ((continuous_fst.comp hproj).prod_mk (Continuous.subtype_mk hψ _))
          (fun _ => rfl)
    have h := pathCancel_homotopic
      (fun z => (proj z).2.1) (fun z => basePath (proj z).1)
      (continuous_subtype_val.comp (continuous_snd.comp hproj))
      (hbase_cont.comp (continuous_fst.comp hproj))
      (fun z => (proj z).2.2.2.trans (hbase_0 (proj z).1).symm)
      mkMap
      (fun H hH hs he =>
        hlift_hom
          (fun tz => ((proj tz.2).1, ⟨H tz, ⟨(hs tz.1 tz.2).trans (proj tz.2).2.2.1,
            (he tz.1 tz.2).trans (proj tz.2).2.2.2⟩⟩))
          ((continuous_fst.comp (hproj.comp continuous_snd)).prod_mk (Continuous.subtype_mk hH _))
          (fun _ _ => rfl))
      (fun _ _ _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
  have hright : ∀ (Z : Type) [TopologicalSpace Z] (proj : Z → HomotopyFiber f b₀)
      (hproj : Continuous proj) (lift : ∀ (g : Z → HomotopyFiber f b₀), Continuous g →
        (∀ z, (g z).1.1 = (proj z).1.1) → C(Z, Z))
      (hlift_eq : ∀ g₁ g₂ h₁ h₂ e₁ e₂, g₁ = g₂ → lift g₁ h₁ e₁ = lift g₂ h₂ e₂)
      (hlift_hom : ∀ (H : unitInterval × Z → HomotopyFiber f b₀) (hH : Continuous H)
        (hH1 : ∀ t z, (H (t, z)).1.1 = (proj z).1.1),
        ContinuousMap.Homotopic
          (lift (fun z => H (0, z)) (continuous_const_left hH 0) (fun z => hH1 0 z))
          (lift (fun z => H (1, z)) (continuous_const_left hH 1) (fun z => hH1 1 z))),
      ContinuousMap.Homotopic
        (lift (fun z => Φ (Ψ (proj z))) ((Φ.comp Ψ).continuous.comp hproj) (fun _ => rfl))
        (lift proj hproj (fun _ => rfl)) := by
    intro Z _ proj hproj lift hlift_eq hlift_hom
    let mkMap : ∀ (ψ : Z → C(unitInterval, K)), Continuous ψ →
        (∀ z, ψ z 0 = (proj z).1.2 0) → (∀ z, ψ z 1 = (proj z).1.2 1) → C(Z, Z) :=
      fun ψ hψ hs he =>
        lift (fun z => ⟨((proj z).1.1, ψ z), ⟨(hs z).trans (proj z).2.1, (he z).trans (proj z).2.2⟩⟩)
          (Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp hproj)).prod_mk hψ) _)
          (fun _ => rfl)
    have h := pathCancel_homotopic
      (fun z => (proj z).1.2) (fun z => pathRev (basePath (proj z).1.1))
      (continuous_snd.comp (continuous_subtype_val.comp hproj))
      (continuous_pathRev _ (hbase_cont.comp (continuous_fst.comp (continuous_subtype_val.comp hproj))))
      (fun z => by rw [pathRev_zero, hbase_1]; exact (proj z).2.2)
      mkMap
      (fun H hH hs he =>
        hlift_hom
          (fun tz => ⟨((proj tz.2).1.1, H tz), ⟨(hs tz.1 tz.2).trans (proj tz.2).2.1,
            (he tz.1 tz.2).trans (proj tz.2).2.2⟩⟩)
          (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp (hproj.comp continuous_snd))).prod_mk hH) _)
          (fun _ _ => rfl))
      (fun _ _ _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply hlift_eq
    funext z; apply Subtype.ext; apply Prod.ext
    · rfl
    · ext u
      change (if (u : ℝ) ≤ 1 / 2 then _ else basePath (proj z).1.1 (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (basePath (proj z).1.1)) (rightHalfCoord u))
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · rw [if_pos hu, if_pos hu]; rfl
      · rw [if_neg hu, if_neg hu]
        change basePath (proj z).1.1 (rightHalfCoord u) =
          basePath (proj z).1.1 (unitInterval.symm (unitInterval.symm (rightHalfCoord u)))
        rw [unitInterval.symm_symm]
  have hXY : ∀ n, Function.Bijective (cohomologyMap Φ n) := by
    intro n
    have h1 : ContinuousMap.Homotopic (Ψ.comp Φ) (ContinuousMap.id _) :=
      hleft (StdSimplex k × F) id continuous_id (fun g hg _ => ⟨g, hg⟩)
        (fun _ _ _ _ _ _ h => by subst h; rfl)
        (fun H hH _ => ⟨{
          toContinuousMap := ⟨H, hH⟩
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }⟩)
    have h2 : ContinuousMap.Homotopic (Φ.comp Ψ) (ContinuousMap.id _) :=
      hright (HomotopyFiber f b₀) id continuous_id (fun g hg _ => ⟨g, hg⟩)
        (fun _ _ _ _ _ _ h => by subst h; rfl)
        (fun H hH _ => ⟨{
          toContinuousMap := ⟨H, hH⟩
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }⟩)
    rcases h1 with ⟨H1⟩; rcases h2 with ⟨H2⟩
    exact cohomologyMap_bijective_of_homotopyEquiv Φ Ψ H2 H1 n
  have hAB : ∀ n, Function.Bijective (cohomologyMap (restrictSub Φ hΦ) n) := by
    intro n
    have h1 : ContinuousMap.Homotopic ((restrictSub Ψ hΨ).comp (restrictSub Φ hΦ)) (ContinuousMap.id _) :=
      hleft ↥(V ×ˢ (Set.univ : Set F)) Subtype.val continuous_subtype_val
        (fun g hg he => ⟨fun z => ⟨g z, ⟨(he z).symm ▸ z.2.1, trivial⟩⟩, hg.subtype_mk _⟩)
        (fun _ _ _ _ _ _ h => by subst h; rfl)
        (fun H hH he => ⟨{
          toContinuousMap := ⟨fun tz => ⟨H tz, ⟨(he tz.1 tz.2).symm ▸ tz.2.2.1, trivial⟩⟩, hH.subtype_mk _⟩
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }⟩)
    have h2 : ContinuousMap.Homotopic ((restrictSub Φ hΦ).comp (restrictSub Ψ hΨ)) (ContinuousMap.id _) :=
      hright ↥(homotopyFiberProj f b₀ ⁻¹' V) Subtype.val continuous_subtype_val
        (fun g hg he => ⟨fun z => ⟨g z, show (g z).1.1 ∈ V from (he z).symm ▸ z.2⟩, hg.subtype_mk _⟩)
        (fun _ _ _ _ _ _ h => by subst h; rfl)
        (fun H hH he => ⟨{
          toContinuousMap := ⟨fun tz => ⟨H tz, show (H tz).1.1 ∈ V from (he tz.1 tz.2).symm ▸ tz.2.2⟩, hH.subtype_mk _⟩
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }⟩)
    rcases h1 with ⟨H1⟩; rcases h2 with ⟨H2⟩
    exact cohomologyMap_bijective_of_homotopyEquiv (restrictSub Φ hΦ) (restrictSub Ψ hΨ) H2 H1 n
  exact ⟨LinearEquiv.ofBijective _ (relCohomologyMap_bijective_of_abs_bijective Φ hΦ hXY hAB m)⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

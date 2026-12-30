import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.CellTriv

/-!
# Skeletal Relative Excision for `HomotopyFiber`

Lifts the skeletal collar deformation retraction and excision isomorphism of `SkelExc`
to the homotopy fiber `E_{k+1} = HomotopyFiber (kMap ∘ subtypeIncl (skel S (k+1))) b₀`,
proving that `RelSingCohomology E_{k+1} (p⁻¹(skelSub S k)) m` is linearly equivalent to
`∀ x : NonDeg S k, RelSingCohomology (HomotopyFiber (kMap ∘ charMapInSkel S k x) b₀) (p_x⁻¹(∂Δ^k)) m`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

/-- If `A` is a deformation retract of `B` in `X`, then `p⁻¹(A) ↪ p⁻¹(B)` induces bijections
on mod 2 singular cohomology in all degrees, where `p = homotopyFiberProj g b₀`. -/
private lemma cohoInclBijective_homotopyFiber_of_deformRetract
    {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (g : C(X, K)) (b₀ : K) {A B : Set X} (hDR : IsDeformRetract A B) :
    CohoInclBijective (homotopyFiberProj g b₀ ⁻¹' A) (homotopyFiberProj g b₀ ⁻¹' B) := by
  rcases hDR with ⟨hAB, r, hr, ⟨H⟩⟩
  let p := homotopyFiberProj g b₀
  have hpre : p ⁻¹' A ⊆ p ⁻¹' B := Set.preimage_mono hAB
  refine ⟨hpre, fun n => ?_⟩
  let incl : C(↥(p ⁻¹' A), ↥(p ⁻¹' B)) := subIncl hpre
  let hPath : ↥B → C(unitInterval, K) := fun b =>
    ⟨fun s => g (H (s, b)).1,
     g.continuous.comp (continuous_subtype_val.comp (H.continuous.comp
       (continuous_id.prod_mk continuous_const)))⟩
  have hhPath_cont : Continuous hPath :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (g.continuous.comp (continuous_subtype_val.comp (H.continuous.comp
        (continuous_snd.prod_mk continuous_fst))))
  have hhPath_0 : ∀ b : ↥B, hPath b 0 = g (r b).1 := fun b => by
    change g (H.toFun (0, b)).1 = g (r b).1
    rw [H.map_zero_left]; rfl
  have hhPath_1 : ∀ b : ↥B, hPath b 1 = g b.1 := fun b => by
    change g (H.toFun (1, b)).1 = g b.1
    rw [H.map_one_left]; rfl
  let R : C(↥(p ⁻¹' B), ↥(p ⁻¹' A)) :=
    ⟨fun e =>
      ⟨⟨((r ⟨e.1.1.1, e.2⟩).1,
         pathConcatFun e.1.1.2 (pathRev (hPath ⟨e.1.1.1, e.2⟩))
           (by rw [pathRev_zero, hhPath_1]; exact e.1.2.2)),
        ⟨by rw [pathConcatFun_zero]; exact e.1.2.1,
         by rw [pathConcatFun_one, pathRev_one]; exact hhPath_0 ⟨e.1.1.1, e.2⟩⟩⟩,
       (r ⟨e.1.1.1, e.2⟩).2⟩,
     Continuous.subtype_mk
       (Continuous.subtype_mk
         ((continuous_subtype_val.comp (r.continuous.comp
             ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))).prod_mk
           (continuous_pathConcatFun _ _
             (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
             (continuous_pathRev _ (hhPath_cont.comp
               ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)))
             (fun e => by dsimp only [Function.comp_apply]; rw [pathRev_zero, hhPath_1]; exact e.1.2.2))) _) _⟩
  -- Part 1: incl.comp R ≃ id on p⁻¹(B)
  have hinclR : ContinuousMap.Homotopic (incl.comp R) (ContinuousMap.id ↥(p ⁻¹' B)) := by
    let K1 : unitInterval × ↥(p ⁻¹' B) → ↥(p ⁻¹' B) := fun te =>
      let b : ↥B := ⟨te.2.1.1.1, te.2.2⟩
      let α := pathTrunc (unitInterval.symm te.1) (pathRev (hPath b))
      ⟨⟨((H (te.1, b)).1,
         pathConcatFun te.2.1.1.2 α
           (by rw [pathTrunc_zero_val, pathRev_zero, hhPath_1]; exact te.2.1.2.2)),
        ⟨by rw [pathConcatFun_zero]; exact te.2.1.2.1,
         by
           rw [pathConcatFun_one, pathTrunc_one_val]
           change hPath b (unitInterval.symm (unitInterval.symm te.1)) = g (H (te.1, b)).1
           rw [unitInterval.symm_symm]; rfl⟩⟩,
       (H (te.1, b)).2⟩
    have hK1_cont : Continuous K1 := by
      have hb : Continuous (fun te : unitInterval × ↥(p ⁻¹' B) => (⟨te.2.1.1.1, te.2.2⟩ : ↥B)) :=
        (continuous_fst.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      have hα : Continuous (fun te : unitInterval × ↥(p ⁻¹' B) =>
          pathTrunc (unitInterval.symm te.1) (pathRev (hPath ⟨te.2.1.1.1, te.2.2⟩))) :=
        continuous_pathTrunc _ _ (unitInterval.continuous_symm.comp continuous_fst)
          (continuous_pathRev _ (hhPath_cont.comp hb))
      exact Continuous.subtype_mk
        (Continuous.subtype_mk
          ((continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prod_mk hb))).prod_mk
            (continuous_pathConcatFun _ _
              (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd)))
              hα
              (fun te => by rw [pathTrunc_zero_val, pathRev_zero, hhPath_1]; exact te.2.1.2.2))) _) _
    let mid : C(↥(p ⁻¹' B), ↥(p ⁻¹' B)) :=
      ⟨fun e => K1 (1, e), hK1_cont.comp (continuous_const.prod_mk continuous_id)⟩
    have h1 : ContinuousMap.Homotopic (incl.comp R) mid :=
      ⟨{ toContinuousMap := ⟨K1, hK1_cont⟩
         map_zero_left := fun e => by
           apply Subtype.ext; apply Subtype.ext; apply Prod.ext
           · change (H.toFun (0, ⟨e.1.1.1, e.2⟩)).1 = (r ⟨e.1.1.1, e.2⟩).1
             rw [H.map_zero_left]; rfl
           · ext u; dsimp only [K1, incl, R, subIncl]
             simp only [unitInterval.symm_zero, pathTrunc_at_one]; rfl
         map_one_left := fun _ => rfl }⟩
    let K2 : unitInterval × ↥(p ⁻¹' B) → ↥(p ⁻¹' B) := fun te =>
      ⟨⟨(te.2.1.1.1, pathReparam (unitInterval.symm te.1) te.2.1.1.2),
        ⟨by rw [pathReparam_zero_val]; exact te.2.1.2.1,
         by rw [pathReparam_one_val]; exact te.2.1.2.2⟩⟩,
       te.2.2⟩
    have hK2_cont : Continuous K2 :=
      Continuous.subtype_mk
        (Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))).prod_mk
            (continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
              (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd))))) _) _
    have h2 : ContinuousMap.Homotopic mid (ContinuousMap.id ↥(p ⁻¹' B)) :=
      ⟨{ toContinuousMap := ⟨K2, hK2_cont⟩
         map_zero_left := fun e => by
           apply Subtype.ext; apply Subtype.ext; apply Prod.ext
           · change e.1.1.1 = (H.toFun (1, ⟨e.1.1.1, e.2⟩)).1
             rw [H.map_one_left]; rfl
           · ext u; dsimp only [K2, mid, K1]
             simp only [unitInterval.symm_zero, unitInterval.symm_one,
               pathReparam_at_one, pathTrunc_at_zero]
             change (if (u : ℝ) ≤ 1 / 2 then e.1.1.2 (leftHalfCoord u) else e.1.1.2 1) =
               (if (u : ℝ) ≤ 1 / 2 then e.1.1.2 (leftHalfCoord u) else pathRev (hPath ⟨e.1.1.1, e.2⟩) 0)
             rw [pathRev_zero, hhPath_1, e.1.2.2]
         map_one_left := fun e => by
           apply Subtype.ext; apply Subtype.ext; apply Prod.ext
           · rfl
           · ext u; dsimp only [K2]; simp only [unitInterval.symm_one, pathReparam_at_zero]; rfl }⟩
    exact h1.trans h2
  -- Part 2: R.comp incl has homotopy inverse S on p⁻¹(A)
  let hLoop : ↥(p ⁻¹' A) → C(unitInterval, K) := fun e => hPath ⟨e.1.1.1, hAB e.2⟩
  have hhLoop_cont : Continuous hLoop :=
    hhPath_cont.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hhLoop_0 : ∀ e : ↥(p ⁻¹' A), hLoop e 0 = e.1.1.2 1 := fun e => by
    dsimp only [hLoop]; rw [hhPath_0]
    have hr' := hr ⟨e.1.1.1, e.2⟩
    change r ⟨e.1.1.1, hAB e.2⟩ = ⟨e.1.1.1, e.2⟩ at hr'
    rw [hr']; exact e.1.2.2.symm
  have hhLoop_1 : ∀ e : ↥(p ⁻¹' A), hLoop e 1 = g e.1.1.1 := fun e => hhPath_1 ⟨e.1.1.1, hAB e.2⟩
  let S : C(↥(p ⁻¹' A), ↥(p ⁻¹' A)) :=
    ⟨fun e =>
      ⟨⟨(e.1.1.1, pathConcatFun e.1.1.2 (hLoop e) (hhLoop_0 e).symm),
        ⟨by rw [pathConcatFun_zero]; exact e.1.2.1,
         by rw [pathConcatFun_one]; exact hhLoop_1 e⟩⟩, e.2⟩,
     Continuous.subtype_mk
       (Continuous.subtype_mk
         ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk
           (continuous_pathConcatFun _ _
             (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
             hhLoop_cont (fun e => (hhLoop_0 e).symm))) _) _⟩
  let mkA : ∀ (ψ : ↥(p ⁻¹' A) → C(unitInterval, K)), Continuous ψ →
      (∀ e, ψ e 0 = e.1.1.2 0) → (∀ e, ψ e 1 = e.1.1.2 1) → C(↥(p ⁻¹' A), ↥(p ⁻¹' A)) :=
    fun ψ hψ hs he =>
      ⟨fun e => ⟨⟨(e.1.1.1, ψ e), ⟨(hs e).trans e.1.2.1, (he e).trans e.1.2.2⟩⟩, e.2⟩,
       Continuous.subtype_mk (Continuous.subtype_mk
         ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk hψ) _) _⟩
  have hSR : ContinuousMap.Homotopic (S.comp (R.comp incl)) (ContinuousMap.id ↥(p ⁻¹' A)) := by
    have h := pathCancel_homotopic
      (fun e : ↥(p ⁻¹' A) => e.1.1.2)
      (fun e : ↥(p ⁻¹' A) => pathRev (hLoop e))
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      (continuous_pathRev _ hhLoop_cont)
      (fun e => by rw [pathRev_zero, hhLoop_1]; exact e.1.2.2)
      mkA
      (fun H hH hs he => ⟨{
        toContinuousMap := ⟨fun te =>
          ⟨⟨(te.2.1.1.1, H te), ⟨(hs te.1 te.2).trans te.2.1.2.1, (he te.1 te.2).trans te.2.1.2.2⟩⟩,
           te.2.2⟩,
          Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))).prod_mk hH) _) _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (hr ⟨e.1.1.1, e.2⟩)
    · ext u
      dsimp only [ContinuousMap.comp_apply, S, R, incl, subIncl, mkA]
      have hr_eq : (r ⟨e.1.1.1, hAB e.2⟩).1 = e.1.1.1 := congrArg Subtype.val (hr ⟨e.1.1.1, e.2⟩)
      have hloop_eq : hLoop (R (incl e)) = hLoop e := by
        dsimp only [hLoop, R, incl, subIncl]; congr 1; exact Subtype.ext hr_eq
      change (if (u : ℝ) ≤ 1 / 2 then _ else hLoop (R (incl e)) (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (hLoop e)) (rightHalfCoord u))
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · rw [if_pos hu, if_pos hu]; rfl
      · rw [if_neg hu, if_neg hu, hloop_eq]
        change hLoop e (rightHalfCoord u) =
          hLoop e (unitInterval.symm (unitInterval.symm (rightHalfCoord u)))
        rw [unitInterval.symm_symm]
  have hRS : ContinuousMap.Homotopic ((R.comp incl).comp S) (ContinuousMap.id ↥(p ⁻¹' A)) := by
    have h := pathCancel_homotopic
      (fun e : ↥(p ⁻¹' A) => e.1.1.2)
      hLoop
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      hhLoop_cont
      (fun e => (hhLoop_0 e).symm)
      mkA
      (fun H hH hs he => ⟨{
        toContinuousMap := ⟨fun te =>
          ⟨⟨(te.2.1.1.1, H te), ⟨(hs te.1 te.2).trans te.2.1.2.1, (he te.1 te.2).trans te.2.1.2.2⟩⟩,
           te.2.2⟩,
          Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))).prod_mk hH) _) _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (hr ⟨e.1.1.1, e.2⟩)
    · rfl
  -- Deduce cohomologyMap incl n is bijective
  rcases hinclR with ⟨H_iR⟩
  rcases hSR with ⟨H_SR⟩
  rcases hRS with ⟨H_RS⟩
  have hRi_bij : Function.Bijective (cohomologyMap (R.comp incl) n) :=
    cohomologyMap_bijective_of_homotopyEquiv (R.comp incl) S H_RS H_SR n
  have hcomp_iR : (cohomologyMap R n).comp (cohomologyMap incl n) = LinearMap.id := by
    rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp incl R n,
      HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H_iR n,
      HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]
  have hcomp_Ri : (cohomologyMap incl n).comp (cohomologyMap R n) = cohomologyMap (R.comp incl) n :=
    (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp R incl n).symm
  refine ⟨Function.LeftInverse.injective (fun y => LinearMap.congr_fun hcomp_iR y), ?_⟩
  intro x
  rcases hRi_bij.2 x with ⟨y, hy⟩
  exact ⟨cohomologyMap R n y, by rw [← LinearMap.comp_apply, hcomp_Ri, hy]⟩

private lemma thickenMap_homotopyFiber_bijective
    {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (g : C(X, K)) (b₀ : K) {A B : Set X} (hDR : IsDeformRetract A B) (hAB : A ⊆ B) (m : ℕ) :
    Function.Bijective
      (thickenMap (X := HomotopyFiber g b₀) (Set.preimage_mono (f := homotopyFiberProj g b₀) hAB) m) := by
  have hCB := cohoInclBijective_homotopyFiber_of_deformRetract g b₀ hDR
  have hsub0 := relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle 0
  have hsubS := fun k => relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle (k + 1)
  exact ⟨thickenMap_injective (Set.preimage_mono hAB) hsub0 hsubS m,
    thickenMap_surjective (Set.preimage_mono hAB) hsub0 hsubS m⟩

private lemma closure_preimage_subset_interior_preimage
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) {U A : Set Y} (hUA : closure U ⊆ interior A) :
    closure (p ⁻¹' U) ⊆ interior (p ⁻¹' A) :=
  (p.continuous.closure_preimage_subset U).trans
    ((Set.preimage_mono hUA).trans (preimage_interior_subset_interior_preimage p.continuous))

/-- Skeletal relative cohomology of `HomotopyFiber` over `(skel S (k+1), skelSub S k)` splits
as the product over `x : NonDeg S k` of the cellwise homotopy-fiber relative cohomologies. -/
theorem skelFiberRel_equiv (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (k m : ℕ) :
    let g := kMap.comp (subtypeIncl (skel S (k + 1)))
    let E := HomotopyFiber g b₀
    let p := homotopyFiberProj g b₀
    Nonempty
      (RelSingCohomology E (p ⁻¹' skelSub S k) m ≃ₗ[ZMod 2]
       ∀ x : NonDeg S k,
         RelSingCohomology
           (HomotopyFiber (g.comp (charMapInSkel S k x.1)) b₀)
           (homotopyFiberProj (g.comp (charMapInSkel S k x.1)) b₀ ⁻¹' stdSimplexBdry k) m) := by
  intro g E p
  have hsub_skel : skelSub S k ⊆ skelCollar S k :=
    (isDeformRetract_skelCollar S k).choose
  -- Step 1: thicken p⁻¹(skelSub) to p⁻¹(skelCollar)
  have h1 := thickenMap_homotopyFiber_bijective g b₀ (isDeformRetract_skelCollar S k) hsub_skel m
  -- Step 2: excise p⁻¹(skelSub) from (E, p⁻¹(skelCollar))
  have h2 := HopfInvariantOne.Impl.Cohomology.Main.excision
    (p ⁻¹' skelSub S k) (p ⁻¹' skelCollar S k)
    (closure_preimage_subset_interior_preimage p (closure_skelSub_subset_interior_skelCollar S k)) m
  -- Step 3: homeomorphism Σ x, (p_x⁻¹(∂Δ^k))ᶜ ≃ₜ (p⁻¹(skelSub S k))ᶜ
  let fx : NonDeg S k → C(StdSimplex k, K) := fun x => g.comp (charMapInSkel S k x.1)
  let Ex : NonDeg S k → Type := fun x => HomotopyFiber (fx x) b₀
  let px : ∀ x : NonDeg S k, C(Ex x, StdSimplex k) := fun x => homotopyFiberProj (fx x) b₀
  let Ux : ∀ x : NonDeg S k, Type := fun x => ↥((px x ⁻¹' stdSimplexBdry k)ᶜ : Set (Ex x))
  let hSkel := skelExcisedHomeo S k
  have hsigma_eq : ∀ (x₁ x₂ : NonDeg S k) (t₁ t₂ : StdSimplex k) (γ : C(unitInterval, K))
      (hγ₁ hγ₂ ht₁ ht₂), x₁ = x₂ → t₁ = t₂ →
      (⟨x₁, ⟨⟨(t₁, γ), hγ₁⟩, ht₁⟩⟩ : Σ x : NonDeg S k, Ux x) =
      ⟨x₂, ⟨⟨(t₂, γ), hγ₂⟩, ht₂⟩⟩ := by
    rintro x₁ _ t₁ _ γ hγ₁ hγ₂ ht₁ ht₂ rfl rfl; rfl
  let eFib : (Σ x : NonDeg S k, Ux x) ≃ₜ ↥((p ⁻¹' skelSub S k)ᶜ : Set E) :=
    { toFun := fun q =>
        let y := hSkel ⟨q.1, ⟨q.2.1.1.1, q.2.2⟩⟩
        ⟨⟨(y.1, q.2.1.1.2), q.2.1.2⟩, y.2⟩
      invFun := fun e =>
        let z := hSkel.symm ⟨e.1.1.1, e.2⟩
        have heq : charMapInSkel S k z.1.1 z.2.1 = e.1.1.1 := by
          have := hSkel.apply_symm_apply ⟨e.1.1.1, e.2⟩
          exact congrArg Subtype.val this
        ⟨z.1, ⟨⟨(z.2.1, e.1.1.2), ⟨e.1.2.1, e.1.2.2.trans (congrArg g heq.symm)⟩⟩, z.2.2⟩⟩
      left_inv := fun q => by
        rcases q with ⟨x, ⟨⟨⟨t, γ⟩, hγ⟩, ht⟩⟩
        have hsymm : hSkel.symm (hSkel ⟨x, ⟨t, ht⟩⟩) = ⟨x, ⟨t, ht⟩⟩ :=
          hSkel.symm_apply_apply ⟨x, ⟨t, ht⟩⟩
        exact hsigma_eq _ _ _ _ _ _ _ _ _
          (congrArg Sigma.fst hsymm) (congrArg (fun w => w.2.1) hsymm)
      right_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (hSkel.apply_symm_apply ⟨e.1.1.1, e.2⟩)
        · rfl
      continuous_toFun := by
        rw [continuous_sigma_iff]
        intro x
        have hy : Continuous (fun q : Ux x => hSkel ⟨x, ⟨q.1.1.1, q.2⟩⟩) :=
          hSkel.continuous.comp (continuous_sigmaMk.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_subtype_val.comp hy).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _) _
      continuous_invFun := by
        have hz : Continuous (fun e : ↥((p ⁻¹' skelSub S k)ᶜ : Set E) =>
            hSkel.symm ⟨e.1.1.1, e.2⟩) :=
          hSkel.symm.continuous.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        rw [continuous_def]
        intro W hW
        rw [isOpen_iff_forall_mem_open]
        intro e he
        let x0 := (hSkel.symm ⟨e.1.1.1, e.2⟩).1
        let O : Set ↥((p ⁻¹' skelSub S k)ᶜ : Set E) :=
          { e' | (hSkel.symm ⟨e'.1.1.1, e'.2⟩).1 = x0 }
        have hO_open : IsOpen O := by
          have : IsOpen { q : Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) | q.1 = x0 } := by
            rw [isOpen_sigma_iff]; intro y
            by_cases hy : y = x0
            · subst hy; simp
            · have : (Sigma.mk y ⁻¹' { q : Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) | q.1 = x0 }) = ∅ := by
                ext _; simp [hy]
              rw [this]; exact isOpen_empty
          exact this.preimage hz
        have hO_cont : Continuous (fun e' : ↥O =>
            (⟨(hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2.1, e'.1.1.1.2⟩ : StdSimplex k × C(unitInterval, K))) := by
          have hcoord : Continuous (fun e' : ↥O =>
              (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2) := by
            let mkX0 : ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) →
                (Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) :=
              fun u => ⟨x0, u⟩
            have hcomp : Continuous (mkX0 ∘ fun e' : ↥O =>
                (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2) := by
              have hEq : (mkX0 ∘ fun e' : ↥O => (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2) =
                  fun e' : ↥O => hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩ := by
                funext e'; exact Sigma.ext e'.2.symm HEq.rfl
              rw [hEq]; exact hz.comp continuous_subtype_val
            exact (Topology.IsEmbedding.sigmaMk (i := x0)).continuous_iff.mpr hcomp
          exact (continuous_subtype_val.comp hcoord).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val)))
        let slice : ↥O → Σ x : NonDeg S k, Ux x := fun e' =>
          ⟨x0, ⟨⟨((hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2.1, e'.1.1.1.2),
            ⟨e'.1.1.2.1, e'.1.1.2.2.trans (congrArg g (by
              have h' : (⟨x0, (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2⟩ :
                  Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) =
                  hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩ := Sigma.ext e'.2.symm HEq.rfl
              have hEq : hSkel ⟨x0, (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2⟩ = ⟨e'.1.1.1.1, e'.1.2⟩ := by
                rw [h', hSkel.apply_symm_apply]
              exact (congrArg Subtype.val hEq).symm))⟩⟩,
            (hSkel.symm ⟨e'.1.1.1.1, e'.1.2⟩).2.2⟩⟩
        have hslice_cont : Continuous slice :=
          continuous_sigmaMk.comp (Continuous.subtype_mk (Continuous.subtype_mk hO_cont _) _)
        refine ⟨Subtype.val '' (slice ⁻¹' W), ?_, ?_, ?_⟩
        · rintro _ ⟨e', he', rfl⟩
          show _ ∈ W
          change slice e' ∈ W at he'
          convert he' using 1
          exact hsigma_eq _ _ _ _ _ _ _ _ _ e'.2 rfl
        · exact hO_open.isOpenMap_subtype_val _ (hW.preimage hslice_cont)
        · refine ⟨⟨e, rfl⟩, ?_, rfl⟩
          show slice ⟨e, rfl⟩ ∈ W
          convert he using 1 }
  have heFib_collar : ∀ q : Σ x : NonDeg S k, Ux x,
      eFib q ∈ (Subtype.val ⁻¹' (p ⁻¹' skelCollar S k) : Set ↥((p ⁻¹' skelSub S k)ᶜ : Set E)) ↔
      q ∈ ({ q : Σ x : NonDeg S k, Ux x | q.2 ∈ (Subtype.val ⁻¹' (px q.1 ⁻¹' cellCollar k) : Set (Ux q.1)) } :
        Set (Σ x : NonDeg S k, Ux x)) := fun q =>
    skelExcisedHomeo_mem_collar_iff S k ⟨q.1, ⟨q.2.1.1.1, q.2.2⟩⟩
  have h3 := relCohomologyMap_bijective_of_homeomorph eFib heFib_collar m
  -- Step 4: sigma additivity
  have h4 := relCohomologySigma_bijective (fun x : NonDeg S k =>
    { e : Ux x | e.1 ∈ px x ⁻¹' cellCollar k }) m
  -- Step 5: cellwise excision + thickening
  have h5_cell : ∀ x : NonDeg S k,
      Nonempty
        (RelSingCohomology (Ux x) { e : Ux x | e.1 ∈ px x ⁻¹' cellCollar k } m ≃ₗ[ZMod 2]
         RelSingCohomology (Ex x) (px x ⁻¹' stdSimplexBdry k) m) := by
    intro x
    have hcell_exc := HopfInvariantOne.Impl.Cohomology.Main.excision
      (px x ⁻¹' stdSimplexBdry k) (px x ⁻¹' cellCollar k)
      (closure_preimage_subset_interior_preimage (px x)
        (closure_stdSimplexBdry_subset_interior_cellCollar k)) m
    have hcell_thk := thickenMap_homotopyFiber_bijective (fx x) b₀
      (isDeformRetract_cellCollar k) (stdSimplexBdry_subset_cellCollar k) m
    exact ⟨(LinearEquiv.ofBijective _ hcell_exc).symm.trans (LinearEquiv.ofBijective _ hcell_thk)⟩
  let e1 := (LinearEquiv.ofBijective _ h1).symm
  let e2 := LinearEquiv.ofBijective _ h2
  let e3 := LinearEquiv.ofBijective _ h3
  let e4 := LinearEquiv.ofBijective _ h4
  let e5 : (∀ x : NonDeg S k, RelSingCohomology (Ux x) { e : Ux x | e.1 ∈ px x ⁻¹' cellCollar k } m) ≃ₗ[ZMod 2]
      (∀ x : NonDeg S k, RelSingCohomology (Ex x) (px x ⁻¹' stdSimplexBdry k) m) :=
    LinearEquiv.piCongrRight (fun x => Classical.choice (h5_cell x))
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans e5)))⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

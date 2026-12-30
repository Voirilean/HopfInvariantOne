import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell.DiagramChase
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellStep.Basic
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main

/-!
# Stable-Range Relative Cohomology Surjectivity on Finite Reduced CW Pullbacks

Exposes the cell-induction bijectivity of `pullbackProj b₀ f` on `H^q(-; ℤ₂)` for `q ≤ 2n`
over any finite reduced CW complex `W` with cells in dimensions `≥ n + 1`, and transfers it
along the canonical homeomorphism `HomotopyFiber g b₀ ≃ₜ PullbackPath b₀ g`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell

private lemma relSingCohomology_eq_zero_of_eq_univ
    {Y : Type} [TopologicalSpace Y] {A : Set Y} (hA : A = Set.univ) (q : ℕ)
    (z : RelSingCohomology Y A q) : z = 0 := by
  have hcochain : ∀ (k : ℕ) (φ : RelSingCochain Y A k), φ = 0 := by
    intro k φ
    apply Subtype.ext
    ext σ
    exact φ.2 σ (by rw [hA]; exact Set.subset_univ _)
  cases q with
  | zero =>
      apply Subtype.ext
      exact hcochain 0 z.1
  | succ q =>
      induction z using Submodule.Quotient.induction_on with
      | _ c =>
        have hc : c = 0 := Subtype.ext (hcochain (q + 1) c.1)
        rw [hc]
        rfl

private lemma relCohomologyMap_eq_of_eq
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (k : ℕ) :
    relCohomologyMap f hf k = relCohomologyMap g hg k := by
  subst h; rfl

private lemma relCohomologyMap_bijective_of_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y)
    (hfwd : Set.MapsTo (e : C(X, Y)) A B)
    (hbwd : Set.MapsTo (e.symm : C(Y, X)) B A) (k : ℕ) :
    Function.Bijective (relCohomologyMap (e : C(X, Y)) hfwd k) := by
  have hleft :
      (relCohomologyMap (e.symm : C(Y, X)) hbwd k).comp
        (relCohomologyMap (e : C(X, Y)) hfwd k) = LinearMap.id := by
    rw [← relCohomologyMap_comp]
    have hcomp : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [relCohomologyMap_eq_of_eq hcomp _ (Set.mapsTo_id B) k]
    exact relCohomologyMap_id B k
  have hright :
      (relCohomologyMap (e : C(X, Y)) hfwd k).comp
        (relCohomologyMap (e.symm : C(Y, X)) hbwd k) = LinearMap.id := by
    rw [← relCohomologyMap_comp]
    have hcomp : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [relCohomologyMap_eq_of_eq hcomp _ (Set.mapsTo_id A) k]
    exact relCohomologyMap_id A k
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx := LinearMap.congr_fun hleft x
    have hy := LinearMap.congr_fun hleft y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  · intro y
    refine ⟨relCohomologyMap (e.symm : C(Y, X)) hbwd k y, ?_⟩
    have hy := LinearMap.congr_fun hright y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hy

private noncomputable def mappingConeInrHomeoRange
    {p : ℕ} {X : Type} [TopologicalSpace X] (g : C(Sphere p, X)) :
    X ≃ₜ Set.range (mappingConeInr g) where
  toEquiv := Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)
  continuous_toFun := (mappingConeInr g).continuous.subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hclosed : IsClosed ((mappingConeInr g) '' s) := mappingConeInr_isClosedMap g s hs
    have hpre :
        (Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm ⁻¹' s =
          Subtype.val ⁻¹' ((mappingConeInr g) '' s) := by
      ext ⟨y, x, rfl⟩
      constructor
      · intro hx
        refine ⟨x, ?_, rfl⟩
        simpa [Equiv.ofInjective_symm_apply] using hx
      · rintro ⟨x', hx', hxx'⟩
        have heq : x' = x := mappingConeInr_injective g hxx'
        subst heq
        simpa [Equiv.ofInjective_symm_apply] using hx'
    change IsClosed ((Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm ⁻¹' s)
    rw [hpre]
    exact hclosed.preimage continuous_subtype_val

/-- Over any finite reduced CW complex `X` with cells in dimensions `≥ n + 1`,
`pullbackProj b₀ f` induces a bijection on `H^q(-; ℤ₂)` for `q ≤ 2n` and an injection on
`H^{2n+1}(-; ℤ₂)`. -/
theorem pullbackCWBijectiveInj
    (n : ℕ) (hn : 1 ≤ n)
    {B : Type} [TopologicalSpace B] (b₀ : B)
    (hF : ∀ b : B, IsNConnected (n - 1) (PathFiber B b₀ b))
    (X : PointedSpace) (hX : IsFinReducedCW n X) :
    ∀ (f : C(X.space, B)),
      (∀ q ≤ 2 * n,
        Function.Bijective
          (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q)) ∧
      Function.Injective
        (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) (2 * n + 1)) := by
  rcases SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES with ⟨δ, hexact, hnat⟩
  have hStep := SqUniqueSuspInjSerreCWCellStep.Basic.pullbackCellStep
  induction hX with
  | @pt X hU =>
      intro f
      have hXuniv : ({X.base} : Set X.space) = Set.univ := by
        ext x; simp [Subsingleton.elim x X.base]
      have hEuniv : PullbackFiber b₀ f X.base = Set.univ := by
        ext p; simp [PullbackFiber, Subsingleton.elim p.1.1 X.base]
      have hbij : ∀ q : ℕ,
          Function.Bijective
            (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q) := by
        intro q
        refine ⟨?_, ?_⟩
        · intro x y _
          rw [relSingCohomology_eq_zero_of_eq_univ hXuniv q x,
            relSingCohomology_eq_zero_of_eq_univ hXuniv q y]
        · intro y
          refine ⟨0, ?_⟩
          rw [map_zero, relSingCohomology_eq_zero_of_eq_univ hEuniv q y]
      exact ⟨fun q _ => hbij q, (hbij (2 * n + 1)).1⟩
  | @attach X hX p hp g ih =>
      intro f'
      let X' : PointedSpace := attachCell X p g
      let f : C(X.space, B) := f'.comp (mappingConeInr g)
      let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
      let CX : Set (MappingCone g) := {X'.base}
      have hCA_X : CX ⊆ AX := by
        rintro _ rfl; exact ⟨X.base, rfl⟩
      let E' : Type := PullbackPath b₀ f'
      let AE : Set E' := (pullbackProj b₀ f') ⁻¹' AX
      let CE : Set E' := PullbackFiber b₀ f' X'.base
      have hCA_E : CE ⊆ AE := by
        intro q hq
        change (pullbackProj b₀ f') q ∈ AX
        exact hCA_X hq
      let π : C(E', MappingCone g) := pullbackProj b₀ f'
      have hπA : Set.MapsTo π AE AX := Set.mapsTo_preimage π AX
      have hπC : Set.MapsTo π CE CX := pullbackProj_mapsTo b₀ f' X'.base
      let πA : C(↥AE, ↥AX) :=
        ⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hπAC : Set.MapsTo πA (tripleSubSet AE CE) (tripleSubSet AX CX) :=
        fun _ ha => hπC ha
      let eX : X.space ≃ₜ ↥AX := mappingConeInrHomeoRange g
      have heX_fwd : Set.MapsTo (eX : C(X.space, ↥AX)) {X.base} (tripleSubSet AX CX) := by
        rintro _ rfl; rfl
      have heX_bwd : Set.MapsTo (eX.symm : C(↥AX, X.space)) (tripleSubSet AX CX) {X.base} := by
        rintro ⟨_, x, rfl⟩ hx
        change mappingConeInr g x = mappingConeInr g X.base at hx
        have hx' : x = X.base := mappingConeInr_injective g hx
        subst hx'
        change (Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm
          ⟨mappingConeInr g X.base, X.base, rfl⟩ = X.base
        exact Equiv.ofInjective_symm_apply _ _
      let eE : PullbackPath b₀ f ≃ₜ ↥AE :=
        { toFun := fun q =>
            ⟨⟨(mappingConeInr g q.1.1, q.1.2), q.2⟩, ⟨q.1.1, rfl⟩⟩
          invFun := fun a =>
            ⟨(eX.symm ⟨a.1.1.1, a.2⟩, a.1.1.2), by
              change f' (mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩)) = pathEval B b₀ a.1.1.2
              have hval : mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩) = a.1.1.1 :=
                congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)
              rw [hval]
              exact a.1.2⟩
          left_inv := fun q => by
            apply Subtype.ext
            apply Prod.ext
            · exact eX.symm_apply_apply q.1.1
            · rfl
          right_inv := fun a => by
            apply Subtype.ext; apply Subtype.ext
            apply Prod.ext
            · exact congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)
            · rfl
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            refine Continuous.subtype_mk ?_ _
            exact ((mappingConeInr g).continuous.comp
              (continuous_fst.comp continuous_subtype_val)).prod_mk
              (continuous_snd.comp continuous_subtype_val)
          continuous_invFun := by
            refine Continuous.subtype_mk ?_ _
            have hfst : Continuous (fun a : ↥AE => (⟨a.1.1.1, a.2⟩ : ↥AX)) :=
              (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
            exact (eX.continuous_invFun.comp hfst).prod_mk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) }
      have heE_fwd :
          Set.MapsTo (eE : C(PullbackPath b₀ f, ↥AE))
            (PullbackFiber b₀ f X.base) (tripleSubSet AE CE) := by
        intro q hq
        change mappingConeInr g q.1.1 = mappingConeInr g X.base
        exact congrArg (mappingConeInr g) hq
      have heE_bwd :
          Set.MapsTo (eE.symm : C(↥AE, PullbackPath b₀ f))
            (tripleSubSet AE CE) (PullbackFiber b₀ f X.base) := by
        intro a ha
        have hval : mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩) = a.1.1.1 :=
          congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)
        change eX.symm ⟨a.1.1.1, a.2⟩ = X.base
        apply mappingConeInr_injective g
        rw [hval]
        exact ha
      have hsq_top : (eX : C(X.space, ↥AX)).comp (pullbackProj b₀ f) =
          πA.comp (eE : C(PullbackPath b₀ f, ↥AE)) := by
        ext q; rfl
      have hα_transfer : ∀ k : ℕ,
          (Function.Bijective (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) k) →
            Function.Bijective (relCohomologyMap πA hπAC k)) ∧
          (Function.Injective (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) k) →
            Function.Injective (relCohomologyMap πA hπAC k)) := by
        intro k
        have hbijX := relCohomologyMap_bijective_of_homeomorph eX heX_fwd heX_bwd k
        have hbijE := relCohomologyMap_bijective_of_homeomorph eE heE_fwd heE_bwd k
        have hcomp_eq :
            (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) k).comp
              (relCohomologyMap (eX : C(X.space, ↥AX)) heX_fwd k) =
            (relCohomologyMap (eE : C(PullbackPath b₀ f, ↥AE)) heE_fwd k).comp
              (relCohomologyMap πA hπAC k) := by
          rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]
          exact relCohomologyMap_eq_of_eq hsq_top _ _ k
        have h_inj :
            Function.Injective (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) k) →
            Function.Injective (relCohomologyMap πA hπAC k) := by
          intro hIH x y hxy
          have h1 : (relCohomologyMap (eE : C(PullbackPath b₀ f, ↥AE)) heE_fwd k)
              ((relCohomologyMap πA hπAC k) x) =
            (relCohomologyMap (eE : C(PullbackPath b₀ f, ↥AE)) heE_fwd k)
              ((relCohomologyMap πA hπAC k) y) := congrArg _ hxy
          have hx := LinearMap.congr_fun hcomp_eq x
          have hy := LinearMap.congr_fun hcomp_eq y
          simp only [LinearMap.comp_apply] at hx hy
          rw [← hx, ← hy] at h1
          exact hbijX.1 (hIH h1)
        refine ⟨fun hIH => ⟨h_inj hIH.1, fun y => ?_⟩, h_inj⟩
        rcases hIH.2 (relCohomologyMap (eE : C(PullbackPath b₀ f, ↥AE)) heE_fwd k y) with ⟨u, hu⟩
        rcases hbijX.2 u with ⟨x, rfl⟩
        refine ⟨x, hbijE.1 ?_⟩
        have hx := LinearMap.congr_fun hcomp_eq x
        simp only [LinearMap.comp_apply] at hx
        rw [← hx, hu]
      have hIH := ih f
      have hα_bij : ∀ q ≤ 2 * n, Function.Bijective (relCohomologyMap πA hπAC q) :=
        fun q hq => (hα_transfer q).1 (hIH.1 q hq)
      have hα_inj2n1 : Function.Injective (relCohomologyMap πA hπAC (2 * n + 1)) :=
        (hα_transfer (2 * n + 1)).2 hIH.2
      have hF0 : IsNConnected (n - 1)
          (PathFiber B b₀ (f' (mappingConeInl g (closedBallCenter (p + 1))))) :=
        hF _
      have hStepRes := hStep n hn b₀ X p hp g f' hF0
      have hβ_bij : ∀ q ≤ 2 * n, Function.Bijective (relCohomologyMap π hπA q) := hStepRes.1
      have hβ_inj2n1 : Function.Injective (relCohomologyMap π hπA (2 * n + 1)) := hStepRes.2
      have hexX := hexact (MappingCone g) AX CX hCA_X
      have hexE := hexact E' AE CE hCA_E
      have hcomm_j : ∀ (k : ℕ) (b : RelSingCohomology (MappingCone g) AX k),
          relCohomologyMap π hπC k (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X k b) =
          relCohomologyMap (ContinuousMap.id E') hCA_E k (relCohomologyMap π hπA k b) := by
        intro k b
        have h1 := LinearMap.congr_fun
          (relCohomologyMap_comp (ContinuousMap.id (MappingCone g)) hCA_X π hπC k) b
        have h2 := LinearMap.congr_fun
          (relCohomologyMap_comp π hπA (ContinuousMap.id E') hCA_E k) b
        simp only [LinearMap.comp_apply] at h1 h2
        calc
          relCohomologyMap π hπC k (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X k b)
            = relCohomologyMap ((ContinuousMap.id (MappingCone g)).comp π) _ k b := h1.symm
          _ = relCohomologyMap (π.comp (ContinuousMap.id E')) _ k b :=
              LinearMap.congr_fun (relCohomologyMap_eq_of_eq (by ext q; rfl) _ _ k) b
          _ = relCohomologyMap (ContinuousMap.id E') hCA_E k (relCohomologyMap π hπA k b) := h2
      have hcomm_i : ∀ (k : ℕ) (c : RelSingCohomology (MappingCone g) CX k),
          relCohomologyMap πA hπAC k
            (relCohomologyMap (subtypeIncl AX)
              (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) k c) =
          relCohomologyMap (subtypeIncl AE)
            (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k
            (relCohomologyMap π hπC k c) := by
        intro k c
        have h1 := LinearMap.congr_fun
          (relCohomologyMap_comp (subtypeIncl AX)
            (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) πA hπAC k) c
        have h2 := LinearMap.congr_fun
          (relCohomologyMap_comp π hπC (subtypeIncl AE)
            (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k) c
        simp only [LinearMap.comp_apply] at h1 h2
        calc
          relCohomologyMap πA hπAC k
              (relCohomologyMap (subtypeIncl AX)
                (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) k c)
            = relCohomologyMap ((subtypeIncl AX).comp πA) _ k c := h1.symm
          _ = relCohomologyMap (π.comp (subtypeIncl AE)) _ k c :=
              LinearMap.congr_fun (relCohomologyMap_eq_of_eq (by ext q; rfl) _ _ k) c
          _ = relCohomologyMap (subtypeIncl AE)
                (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k
                (relCohomologyMap π hπC k c) := h2
      have hcomm_δ : ∀ k a,
          relCohomologyMap π hπA (k + 1) (δ (MappingCone g) AX CX hCA_X k a) =
          δ E' AE CE hCA_E k (relCohomologyMap πA hπAC k a) :=
        fun k a => hnat E' (MappingCone g) AE CE hCA_E AX CX hCA_X π hπA hπC k a
      have hβ_inj_all : ∀ q ≤ 2 * n + 1, Function.Injective (relCohomologyMap π hπA q) := by
        intro q hq
        by_cases hle : q ≤ 2 * n
        · exact (hβ_bij q hle).1
        · have heq : q = 2 * n + 1 := by omega
          subst heq; exact hβ_inj2n1
      have hα_inj_all : ∀ q ≤ 2 * n + 1, Function.Injective (relCohomologyMap πA hπAC q) := by
        intro q hq
        by_cases hle : q ≤ 2 * n
        · exact (hα_bij q hle).1
        · have heq : q = 2 * n + 1 := by omega
          subst heq; exact hα_inj2n1
      have hγ_inj : ∀ q ≤ 2 * n + 1, Function.Injective (relCohomologyMap π hπC q) := by
        intro q hq
        cases q with
        | zero =>
            exact chase_zero_inj
              (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X 0)
              (relCohomologyMap (subtypeIncl AX) (fun _ h => h) 0)
              (relCohomologyMap (ContinuousMap.id E') hCA_E 0)
              (relCohomologyMap (subtypeIncl AE) (fun _ h => h) 0)
              (relCohomologyMap π hπA 0) (relCohomologyMap π hπC 0) (relCohomologyMap πA hπAC 0)
              hexE.1 (hexX.2 0).1 (hcomm_j 0) (hcomm_i 0)
              (hβ_inj_all 0 (by omega)) (hα_inj_all 0 (by omega))
        | succ m =>
            exact chase_four_inj
              (δ (MappingCone g) AX CX hCA_X m)
              (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X (m + 1))
              (relCohomologyMap (subtypeIncl AX) (fun _ h => h) (m + 1))
              (δ E' AE CE hCA_E m)
              (relCohomologyMap (ContinuousMap.id E') hCA_E (m + 1))
              (relCohomologyMap (subtypeIncl AE) (fun _ h => h) (m + 1))
              (relCohomologyMap πA hπAC m) (relCohomologyMap π hπA (m + 1))
              (relCohomologyMap π hπC (m + 1)) (relCohomologyMap πA hπAC (m + 1))
              (hexX.2 (m + 1)).1 (hexX.2 m).2.2 (hexE.2 m).2.2
              (hcomm_δ m) (hcomm_j (m + 1)) (hcomm_i (m + 1))
              (hα_bij m (by omega)).2 (hβ_inj_all (m + 1) hq) (hα_inj_all (m + 1) hq)
      have hγ_surj : ∀ q ≤ 2 * n, Function.Surjective (relCohomologyMap π hπC q) := by
        intro q hq
        exact chase_four_surj
          (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X q)
          (relCohomologyMap (subtypeIncl AX) (fun _ h => h) q)
          (δ (MappingCone g) AX CX hCA_X q)
          (relCohomologyMap (ContinuousMap.id E') hCA_E q)
          (relCohomologyMap (subtypeIncl AE) (fun _ h => h) q)
          (δ E' AE CE hCA_E q)
          (relCohomologyMap π hπA q) (relCohomologyMap π hπC q)
          (relCohomologyMap πA hπAC q) (relCohomologyMap π hπA (q + 1))
          (hexX.2 q).2.1 (hexE.2 q).1 (hexE.2 q).2.1
          (hcomm_j q) (hcomm_i q) (hcomm_δ q)
          (hβ_bij q hq).2 (hα_bij q hq).2 (hβ_inj_all (q + 1) (by omega))
      exact ⟨fun q hq => ⟨hγ_inj q (by omega), hγ_surj q hq⟩, hγ_inj (2 * n + 1) le_rfl⟩

/-- Canonical homeomorphism between `HomotopyFiber g b₀` and `PullbackPath b₀ g`. -/
def homotopyFiberHomeoPullbackPath
    {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (g : C(X, K)) (b₀ : K) : HomotopyFiber g b₀ ≃ₜ PullbackPath b₀ g where
  toFun p := ⟨(p.1.1, ⟨p.1.2, p.2.1⟩), p.2.2.symm⟩
  invFun p := ⟨(p.1.1, p.1.2.1), ⟨p.1.2.2, p.2.symm⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtype_val).prod_mk ?_
    exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prod_mk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

/-- Over any finite reduced CW complex `W` with cells in dimensions `≥ n + 1`, if every path fiber
`PathFiber K b₀ b` is `(n - 1)`-connected, then `homotopyFiberProj g b₀` induces a surjection on
relative cohomology `H^q(W, {w₀}; ℤ₂) → H^q(HomotopyFiber g b₀, p⁻¹{w₀}; ℤ₂)` for all `q ≤ 2n`. -/
theorem homotopyFiberCW_relCohomologyMap_surjective
    (n : ℕ) (hn : 1 ≤ n)
    {K : Type} [TopologicalSpace K] (b₀ : K)
    (hF : ∀ b : K, IsNConnected (n - 1) (PathFiber K b₀ b))
    (W : PointedSpace) (hW : IsFinReducedCW n W)
    (g : C(W.space, K)) {q : ℕ} (hq : q ≤ 2 * n) :
    Function.Surjective
      (relCohomologyMap (homotopyFiberProj g b₀)
        (Set.mapsTo_preimage (homotopyFiberProj g b₀) {W.base}) q) := by
  let e : HomotopyFiber g b₀ ≃ₜ PullbackPath b₀ g := homotopyFiberHomeoPullbackPath g b₀
  let FW : Set (HomotopyFiber g b₀) := (homotopyFiberProj g b₀) ⁻¹' {W.base}
  have he_fwd : Set.MapsTo (e : C(HomotopyFiber g b₀, PullbackPath b₀ g))
      FW (PullbackFiber b₀ g W.base) := fun _ hp => hp
  have he_bwd : Set.MapsTo (e.symm : C(PullbackPath b₀ g, HomotopyFiber g b₀))
      (PullbackFiber b₀ g W.base) FW := fun _ hp => hp
  have hbij_e := relCohomologyMap_bijective_of_homeomorph e he_fwd he_bwd q
  have hsurj_pb : Function.Surjective
      (relCohomologyMap (pullbackProj b₀ g) (pullbackProj_mapsTo b₀ g W.base) q) :=
    ((pullbackCWBijectiveInj n hn b₀ hF W hW g).1 q hq).2
  have hcomp : (pullbackProj b₀ g).comp (e : C(HomotopyFiber g b₀, PullbackPath b₀ g)) =
      homotopyFiberProj g b₀ := by
    ext p; rfl
  intro y
  obtain ⟨y', hy'⟩ := hbij_e.2 y
  obtain ⟨x, hx⟩ := hsurj_pb y'
  refine ⟨x, ?_⟩
  have h1 := LinearMap.congr_fun
    (relCohomologyMap_comp (pullbackProj b₀ g) (pullbackProj_mapsTo b₀ g W.base)
      (e : C(HomotopyFiber g b₀, PullbackPath b₀ g)) he_fwd q) x
  simp only [LinearMap.comp_apply] at h1
  rw [← relCohomologyMap_eq_of_eq hcomp _ (Set.mapsTo_preimage (homotopyFiberProj g b₀) {W.base}) q,
    h1, hx, hy']

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact

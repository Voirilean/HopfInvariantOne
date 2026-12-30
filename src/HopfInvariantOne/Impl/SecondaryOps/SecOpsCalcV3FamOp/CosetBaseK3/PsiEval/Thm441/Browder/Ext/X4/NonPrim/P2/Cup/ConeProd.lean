import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HomotopyFive

/-!
# Cone Coordinates, Unwrapping, and Relative Product Projections

Provides radial coordinates, open-collar unwrapping (`coneUnwrap`), radial contraction,
and relative five-lemma bijections for the projections
`(Cone X × Cone X, coneBase X ×ˢ Set.univ) → (Cone X, coneBase X)` and
`(Cone X × Cone X, Set.univ ×ˢ coneBase X) → (Cone X, coneBase X)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

noncomputable section

/-- Quotient projection `X × I → Cone X`. -/
def coneMk (X : Type) [TopologicalSpace X] : C(X × unitInterval, Cone X) where
  toFun := Quot.mk (ConeRel X)
  continuous_toFun := continuous_quot_mk

/-- Apex point `[x₀, 0]` of `Cone X`. -/
def coneApex {X : Type} [TopologicalSpace X] (x₀ : X) : Cone X :=
  Quot.mk (ConeRel X) (x₀, 0)

lemma coneApex_eq {X : Type} [TopologicalSpace X] (x₁ x₂ : X) :
    coneApex x₁ = coneApex x₂ :=
  Quot.sound (ConeRel.zero x₁ x₂)

/-- Continuous radial coordinate `Cone X → I`, `[x, r] ↦ r`. -/
def coneRadius (X : Type) [TopologicalSpace X] : C(Cone X, unitInterval) where
  toFun := Quot.lift (fun p : X × unitInterval => p.2) (by
    intro a b h; cases h with | zero _ _ => rfl)
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- Open set `{c ∈ Cone X | ε < coneRadius c}`. -/
def coneOpenPos (X : Type) [TopologicalSpace X] (ε : ℝ) : Set (Cone X) :=
  { c | ε < (coneRadius X c : ℝ) }

lemma isOpen_coneOpenPos (X : Type) [TopologicalSpace X] (ε : ℝ) :
    IsOpen (coneOpenPos X ε) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (coneRadius X).continuous)

/-- On `{r > ε}` (`ε > 0`), `ConeRel` is trivial, so `c ↦ (x, r)` is well-defined. -/
def coneUnwrapFun {X : Type} [TopologicalSpace X] (x₀ : X) :
    Cone X → X × unitInterval :=
  Quot.lift
    (fun p : X × unitInterval => if p.2 = 0 then (x₀, 0) else p)
    (by
      intro a b h
      cases h with
      | zero x x' => simp)

lemma coneUnwrapFun_mk_of_pos {X : Type} [TopologicalSpace X] (x₀ : X)
    {x : X} {r : unitInterval} (hr : (0 : ℝ) < (r : ℝ)) :
    coneUnwrapFun x₀ (Quot.mk (ConeRel X) (x, r)) = (x, r) := by
  have hne : r ≠ 0 := by intro h; rw [h] at hr; exact lt_irrefl _ hr
  simp [coneUnwrapFun, hne]

lemma coneMk_coneUnwrapFun {X : Type} [TopologicalSpace X] (x₀ : X) (c : Cone X) :
    coneMk X (coneUnwrapFun x₀ c) = c := by
  induction c using Quot.ind with
  | _ p =>
      rcases p with ⟨x, r⟩
      change coneMk X (if r = 0 then (x₀, 0) else (x, r)) = Quot.mk (ConeRel X) (x, r)
      split_ifs with h
      · subst h; exact Quot.sound (ConeRel.zero x₀ x)
      · rfl

lemma continuous_coneUnwrap_on {X : Type} [TopologicalSpace X] (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun z : ↥(coneOpenPos X ε) => coneUnwrapFun x₀ z.1) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_induced_iff]
  refine ⟨coneMk X '' (U ∩ { p : X × unitInterval | ε < (p.2 : ℝ) }), ?_, ?_⟩
  · change IsOpen ((coneMk X) ⁻¹' (coneMk X '' (U ∩ { p | ε < (p.2 : ℝ) })))
    have heq : (coneMk X) ⁻¹' (coneMk X '' (U ∩ { p : X × unitInterval | ε < (p.2 : ℝ) })) =
        U ∩ { p : X × unitInterval | ε < (p.2 : ℝ) } := by
      ext ⟨x, r⟩
      constructor
      · rintro ⟨⟨x', r'⟩, ⟨hU', hr'⟩, heq⟩
        have hr_eq : r' = r := congrArg (coneRadius X) heq
        subst hr_eq
        have hpos : (0 : ℝ) < (r' : ℝ) := lt_trans hε hr'
        have hx_eq : (x', r') = (x, r') := by
          have := congrArg (coneUnwrapFun x₀) heq
          dsimp only [coneMk, ContinuousMap.coe_mk] at this
          rw [coneUnwrapFun_mk_of_pos x₀ hpos, coneUnwrapFun_mk_of_pos x₀ hpos] at this
          exact this
        rcases Prod.mk.inj hx_eq with ⟨rfl, _⟩
        exact ⟨hU', hr'⟩
      · intro h; exact ⟨⟨x, r⟩, h, rfl⟩
    rw [heq]
    exact hU.inter (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  · ext ⟨c, hc⟩
    simp only [Set.mem_preimage]
    induction c using Quot.ind with
    | _ p =>
        rcases p with ⟨x, r⟩
        have hr : ε < (r : ℝ) := hc
        have hpos : (0 : ℝ) < (r : ℝ) := lt_trans hε hr
        constructor
        · rintro ⟨⟨x', r'⟩, ⟨hU', hr'⟩, heq⟩
          have hr_eq : r' = r := congrArg (coneRadius X) heq
          subst hr_eq
          have hx_eq : (x', r') = (x, r') := by
            have := congrArg (coneUnwrapFun x₀) heq
            dsimp only [coneMk, ContinuousMap.coe_mk] at this
            rw [coneUnwrapFun_mk_of_pos x₀ hpos, coneUnwrapFun_mk_of_pos x₀ hpos] at this
            exact this
          rcases Prod.mk.inj hx_eq with ⟨rfl, _⟩
          rw [coneUnwrapFun_mk_of_pos x₀ hpos]
          exact hU'
        · intro h
          rw [coneUnwrapFun_mk_of_pos x₀ hpos] at h
          exact ⟨(x, r), ⟨h, hr⟩, rfl⟩

/-- Continuous unwrapping `coneOpenPos X ε → X × I` for any `ε > 0`. -/
def coneUnwrap {X : Type} [TopologicalSpace X] (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    C(↥(coneOpenPos X ε), X × unitInterval) where
  toFun z := coneUnwrapFun x₀ z.1
  continuous_toFun := continuous_coneUnwrap_on x₀ hε

private lemma continuous_unitInterval_mul {Y : Type*} [TopologicalSpace Y]
    {f g : Y → unitInterval} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => f y * g y) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)) _

/-- Continuous radial scaling `I × Cone X → Cone X`, `(t, [x, r]) ↦ [x, t * r]`. -/
def coneContractHtpy {X : Type} [TopologicalSpace X] (x₀ : X) :
    ContinuousMap.Homotopy (ContinuousMap.const (Cone X) (coneApex x₀))
      (ContinuousMap.id (Cone X)) :=
  let F : C((X × unitInterval) × unitInterval, Cone X) :=
    ⟨fun q => Quot.mk (ConeRel X) (q.1.1, q.2 * q.1.2),
      continuous_quot_mk.comp
        ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_unitInterval_mul continuous_snd (continuous_snd.comp continuous_fst)))⟩
  let G : C(Cone X, C(unitInterval, Cone X)) :=
    ⟨Quot.lift (ContinuousMap.curry F) (fun _ _ h => by
        cases h with
        | zero x x' =>
            ext t
            change Quot.mk (ConeRel X) (x, t * 0) = Quot.mk (ConeRel X) (x', t * 0)
            rw [mul_zero]
            exact Quot.sound (ConeRel.zero x x')),
      continuous_quot_lift _ (ContinuousMap.curry F).continuous⟩
  { toFun := fun p => G p.2 p.1
    continuous_toFun :=
      continuous_eval.comp ((G.continuous.comp continuous_snd).prod_mk continuous_fst)
    map_zero_left := fun c => by
      induction c using Quot.ind with
      | _ p =>
          simp only [G, F, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
            ContinuousMap.const_apply, zero_mul]
          exact Quot.sound (ConeRel.zero p.1 x₀)
    map_one_left := fun c => by
      induction c using Quot.ind with
      | _ p =>
          simp only [G, F, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
            ContinuousMap.id_apply, one_mul] }

/-- Left axial slice `c ↦ (c, apex)` into `Cone X × Cone X`. -/
def coneAxialL {X : Type} [TopologicalSpace X] (x₀ : X) : C(Cone X, Cone X × Cone X) :=
  (ContinuousMap.id (Cone X)).prodMk (ContinuousMap.const (Cone X) (coneApex x₀))

/-- Right axial slice `c ↦ (apex, c)` into `Cone X × Cone X`. -/
def coneAxialR {X : Type} [TopologicalSpace X] (x₀ : X) : C(Cone X, Cone X × Cone X) :=
  (ContinuousMap.const (Cone X) (coneApex x₀)).prodMk (ContinuousMap.id (Cone X))

lemma coneFst_mapsTo {X : Type} [TopologicalSpace X] :
    Set.MapsTo (ContinuousMap.fst : C(Cone X × Cone X, Cone X))
      (coneBase X ×ˢ Set.univ) (coneBase X) :=
  fun _ h => h.1

lemma coneSnd_mapsTo {X : Type} [TopologicalSpace X] :
    Set.MapsTo (ContinuousMap.snd : C(Cone X × Cone X, Cone X))
      (Set.univ ×ˢ coneBase X) (coneBase X) :=
  fun _ h => h.2

lemma coneAxialL_mapsTo {X : Type} [TopologicalSpace X] (x₀ : X) :
    Set.MapsTo (coneAxialL x₀) (coneBase X) (coneBase X ×ˢ Set.univ) :=
  fun _ h => ⟨h, trivial⟩

lemma coneAxialR_mapsTo {X : Type} [TopologicalSpace X] (x₀ : X) :
    Set.MapsTo (coneAxialR x₀) (coneBase X) (Set.univ ×ˢ coneBase X) :=
  fun _ h => ⟨trivial, h⟩

/-- Homotopy `(c₁, c₂) ↦ (c₁, H(t, c₂))` from `coneAxialL ∘ fst` to `id`. -/
def prodContractSndHtpy {X : Type} [TopologicalSpace X] (x₀ : X) :
    ContinuousMap.Homotopy
      ((coneAxialL x₀).comp (ContinuousMap.fst : C(Cone X × Cone X, Cone X)))
      (ContinuousMap.id (Cone X × Cone X)) where
  toFun p := (p.2.1, coneContractHtpy x₀ (p.1, p.2.2))
  continuous_toFun :=
    (continuous_fst.comp continuous_snd).prod_mk
      ((coneContractHtpy x₀).continuous.comp
        (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)))
  map_zero_left p := Prod.ext rfl ((coneContractHtpy x₀).map_zero_left p.2)
  map_one_left p := Prod.ext rfl ((coneContractHtpy x₀).map_one_left p.2)

/-- Homotopy `(c₁, c₂) ↦ (H(t, c₁), c₂)` from `coneAxialR ∘ snd` to `id`. -/
def prodContractFstHtpy {X : Type} [TopologicalSpace X] (x₀ : X) :
    ContinuousMap.Homotopy
      ((coneAxialR x₀).comp (ContinuousMap.snd : C(Cone X × Cone X, Cone X)))
      (ContinuousMap.id (Cone X × Cone X)) where
  toFun p := (coneContractHtpy x₀ (p.1, p.2.1), p.2.2)
  continuous_toFun :=
    ((coneContractHtpy x₀).continuous.comp
      (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).prod_mk
      (continuous_snd.comp continuous_snd)
  map_zero_left p := Prod.ext ((coneContractHtpy x₀).map_zero_left p.1) rfl
  map_one_left p := Prod.ext ((coneContractHtpy x₀).map_one_left p.1) rfl

private lemma cohomologyMap_bijective_of_htpy_retract {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) (i : C(B, A))
    (hp : p.comp i = ContinuousMap.id B)
    (H : ContinuousMap.Homotopy (i.comp p) (ContinuousMap.id A)) (k : ℕ) :
    Function.Bijective (cohomologyMap p k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cohomologyMap i k, ?_, ?_⟩
  · intro y
    change (cohomologyMap i k).comp (cohomologyMap p k) y = y
    rw [← cohomologyMap_comp, hp, cohomologyMap_id]; rfl
  · intro y
    change (cohomologyMap p k).comp (cohomologyMap i k) y = y
    rw [← cohomologyMap_comp,
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H k,
      cohomologyMap_id]; rfl

/-- `fst^*` on `(Cone X × Cone X, coneBase × Cone X)` is bijective with inverse `(coneAxialL x₀)^*`. -/
theorem relCohomologyMap_coneFst_bijective {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    Function.Bijective
      (relCohomologyMap (ContinuousMap.fst : C(Cone X × Cone X, Cone X)) coneFst_mapsTo n) := by
  apply relCohomologyMap_bijective_of_abs_bijective
  · intro k
    exact cohomologyMap_bijective_of_htpy_retract ContinuousMap.fst (coneAxialL x₀)
      (by ext c; rfl) (prodContractSndHtpy x₀) k
  · intro k
    let pA := restrictSub (ContinuousMap.fst : C(Cone X × Cone X, Cone X)) coneFst_mapsTo
    let iA : C(↥(coneBase X), ↥(coneBase X ×ˢ (Set.univ : Set (Cone X)))) :=
      ⟨fun z => ⟨(z.1, coneApex x₀), ⟨z.2, trivial⟩⟩,
        Continuous.subtype_mk (continuous_subtype_val.prod_mk continuous_const) _⟩
    let Hsub : ContinuousMap.Homotopy (iA.comp pA) (ContinuousMap.id _) :=
      { toFun := fun q => ⟨(q.2.1.1, coneContractHtpy x₀ (q.1, q.2.1.2)), ⟨q.2.2.1, trivial⟩⟩
        continuous_toFun := Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
            ((coneContractHtpy x₀).continuous.comp
              (continuous_fst.prod_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _
        map_zero_left := fun z => Subtype.ext (Prod.ext rfl ((coneContractHtpy x₀).map_zero_left z.1.2))
        map_one_left := fun z => Subtype.ext (Prod.ext rfl ((coneContractHtpy x₀).map_one_left z.1.2)) }
    exact cohomologyMap_bijective_of_htpy_retract pA iA (by ext z; rfl) Hsub k

/-- `snd^*` on `(Cone X × Cone X, Cone X × coneBase)` is bijective with inverse `(coneAxialR x₀)^*`. -/
theorem relCohomologyMap_coneSnd_bijective {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    Function.Bijective
      (relCohomologyMap (ContinuousMap.snd : C(Cone X × Cone X, Cone X)) coneSnd_mapsTo n) := by
  apply relCohomologyMap_bijective_of_abs_bijective
  · intro k
    exact cohomologyMap_bijective_of_htpy_retract ContinuousMap.snd (coneAxialR x₀)
      (by ext c; rfl) (prodContractFstHtpy x₀) k
  · intro k
    let pA := restrictSub (ContinuousMap.snd : C(Cone X × Cone X, Cone X)) coneSnd_mapsTo
    let iA : C(↥(coneBase X), ↥((Set.univ : Set (Cone X)) ×ˢ coneBase X)) :=
      ⟨fun z => ⟨(coneApex x₀, z.1), ⟨trivial, z.2⟩⟩,
        Continuous.subtype_mk (continuous_const.prod_mk continuous_subtype_val) _⟩
    let Hsub : ContinuousMap.Homotopy (iA.comp pA) (ContinuousMap.id _) :=
      { toFun := fun q => ⟨(coneContractHtpy x₀ (q.1, q.2.1.1), q.2.1.2), ⟨trivial, q.2.2.2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (((coneContractHtpy x₀).continuous.comp
            (continuous_fst.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun z => Subtype.ext (Prod.ext ((coneContractHtpy x₀).map_zero_left z.1.1) rfl)
        map_one_left := fun z => Subtype.ext (Prod.ext ((coneContractHtpy x₀).map_one_left z.1.1) rfl) }
    exact cohomologyMap_bijective_of_htpy_retract pA iA (by ext z; rfl) Hsub k

/-- Left basepoint slice `c ↦ (c, [x₀, 1])` into `Cone X × Cone X`. -/
def coneSliceL {X : Type} [TopologicalSpace X] (x₀ : X) : C(Cone X, Cone X × Cone X) :=
  (ContinuousMap.id (Cone X)).prodMk (ContinuousMap.const (Cone X) (Quot.mk (ConeRel X) (x₀, 1)))

/-- Right basepoint slice `c ↦ ([x₀, 1], c)` into `Cone X × Cone X`. -/
def coneSliceR {X : Type} [TopologicalSpace X] (x₀ : X) : C(Cone X, Cone X × Cone X) :=
  (ContinuousMap.const (Cone X) (Quot.mk (ConeRel X) (x₀, 1))).prodMk (ContinuousMap.id (Cone X))

lemma coneSliceL_mapsTo {X : Type} [TopologicalSpace X] (x₀ : X) :
    Set.MapsTo (coneSliceL x₀) (coneBase X) (coneBase X ×ˢ Set.univ) :=
  fun _ h => ⟨h, trivial⟩

lemma coneSliceR_mapsTo {X : Type} [TopologicalSpace X] (x₀ : X) :
    Set.MapsTo (coneSliceR x₀) (coneBase X) (Set.univ ×ˢ coneBase X) :=
  fun _ h => ⟨trivial, h⟩

lemma relCohomologyMap_congr_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst h; rfl

/-- Any class `u ∈ H^n(Cone X × Cone X, coneBase × Cone X)` equals `fst^*((coneSliceL x₀)^* u)`. -/
lemma relCohomologyMap_coneFst_slice_eq {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ)
    (u : RelSingCohomology (Cone X × Cone X) (coneBase X ×ˢ Set.univ) n) :
    u = relCohomologyMap (ContinuousMap.fst : C(Cone X × Cone X, Cone X)) coneFst_mapsTo n
      (relCohomologyMap (coneSliceL x₀) (coneSliceL_mapsTo x₀) n u) := by
  obtain ⟨v, rfl⟩ := (relCohomologyMap_coneFst_bijective x₀ n).2 u
  congr 1
  rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
  have hcomp : (ContinuousMap.fst : C(Cone X × Cone X, Cone X)).comp (coneSliceL x₀) =
      ContinuousMap.id (Cone X) := by ext c; rfl
  rw [relCohomologyMap_congr_eq hcomp _ (fun _ h => h) n, relCohomologyMap_id, LinearMap.id_apply]

/-- Any class `u ∈ H^n(Cone X × Cone X, Cone X × coneBase)` equals `snd^*((coneSliceR x₀)^* u)`. -/
lemma relCohomologyMap_coneSnd_slice_eq {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ)
    (u : RelSingCohomology (Cone X × Cone X) (Set.univ ×ˢ coneBase X) n) :
    u = relCohomologyMap (ContinuousMap.snd : C(Cone X × Cone X, Cone X)) coneSnd_mapsTo n
      (relCohomologyMap (coneSliceR x₀) (coneSliceR_mapsTo x₀) n u) := by
  obtain ⟨v, rfl⟩ := (relCohomologyMap_coneSnd_bijective x₀ n).2 u
  congr 1
  rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
  have hcomp : (ContinuousMap.snd : C(Cone X × Cone X, Cone X)).comp (coneSliceR x₀) =
      ContinuousMap.id (Cone X) := by ext c; rfl
  rw [relCohomologyMap_congr_eq hcomp _ (fun _ h => h) n, relCohomologyMap_id, LinearMap.id_apply]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd

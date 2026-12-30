import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Kunneth

open scoped Classical TensorProduct
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1

/-- Bilinear map `NormSimpCochain S p →ₗ V →ₗ NormSimpCochainV S V p`. -/
def normCochainSmulVBilin (S : SimpSet) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (p : ℕ) :
    NormSimpCochain S p →ₗ[ZMod 2] V →ₗ[ZMod 2] NormSimpCochainV S V p where
  toFun b :=
    { toFun := fun v => normCochainSmulV b v
      map_add' := fun v₁ v₂ => by apply Subtype.ext; funext x; exact smul_add _ _ _
      map_smul' := fun r v => by
        apply Subtype.ext; funext x; dsimp [normCochainSmulV]; rw [smul_comm] }
  map_add' b₁ b₂ := by
    ext v x; exact add_smul _ _ _
  map_smul' r b := by
    ext v x; exact mul_smul _ _ _

/-- For finite `S.obj p`, `NormSimpCochain S p ⊗[ZMod 2] V ≃ₗ[ZMod 2] NormSimpCochainV S V p`. -/
noncomputable def normCochainVEquivTensor (S : SimpSet) (V : Type)
    [AddCommGroup V] [Module (ZMod 2) V] (p : ℕ) [Finite (S.obj p)] :
    NormSimpCochain S p ⊗[ZMod 2] V ≃ₗ[ZMod 2] NormSimpCochainV S V p :=
  letI : Fintype (S.obj p) := Fintype.ofFinite (S.obj p)
  let ind (x : S.obj p) (hx : ¬ IsDegenerate S x) : NormSimpCochain S p :=
    ⟨fun y => if y = x then 1 else 0, fun y hy => if_neg (fun heq : y = x => hx (heq ▸ hy))⟩
  let inv : NormSimpCochainV S V p →ₗ[ZMod 2] NormSimpCochain S p ⊗[ZMod 2] V :=
    { toFun := fun c => ∑ x : S.obj p, if hx : IsDegenerate S x then 0 else ind x hx ⊗ₜ[ZMod 2] c.1 x
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp [TensorProduct.tmul_add]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp [TensorProduct.tmul_smul] }
  LinearEquiv.ofLinear (TensorProduct.lift (normCochainSmulVBilin S V p)) inv
    (by
      ext c y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      by_cases hy : IsDegenerate S y
      · rw [c.2 y hy]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · simp
        · simp [normCochainSmulVBilin, normCochainSmulV, ind, if_neg (fun h : y = x => hx (h ▸ hy))]
      · rw [Finset.sum_eq_single y]
        · rw [dif_neg hy]
          simp [normCochainSmulVBilin, normCochainSmulV, ind]
        · intro x _ hxy
          split_ifs with hx
          · simp
          · simp [normCochainSmulVBilin, normCochainSmulV, ind, if_neg (Ne.symm hxy)]
        · intro h; exact absurd (Finset.mem_univ y) h)
    (by
      apply TensorProduct.ext'
      intro b v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul]
      change ∑ x : S.obj p, (if hx : IsDegenerate S x then 0 else
        ind x hx ⊗ₜ[ZMod 2] (b.1 x • v)) = b ⊗ₜ[ZMod 2] v
      have h1 : ∀ x : S.obj p,
          (if hx : IsDegenerate S x then (0 : NormSimpCochain S p ⊗[ZMod 2] V)
            else ind x hx ⊗ₜ[ZMod 2] (b.1 x • v)) =
          (if hx : IsDegenerate S x then (0 : NormSimpCochain S p) else b.1 x • ind x hx) ⊗ₜ[ZMod 2] v := by
        intro x; split_ifs
        · simp
        · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [h1, ← TensorProduct.sum_tmul]
      congr 1
      apply Subtype.ext; funext y
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      by_cases hy : IsDegenerate S y
      · rw [b.2 y hy]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · rfl
        · simp [ind, if_neg (fun h : y = x => hx (h ▸ hy))]
      · rw [Finset.sum_eq_single y]
        · rw [dif_neg hy]; simp [ind]
        · intro x _ hxy
          split_ifs with hx
          · rfl
          · simp [ind, if_neg (Ne.symm hxy)]
        · intro h; exact absurd (Finset.mem_univ y) h)

lemma normCochainVEquivTensor_coboundary (S : SimpSet) (V : Type)
    [AddCommGroup V] [Module (ZMod 2) V] (p : ℕ) [Finite (S.obj p)] [Finite (S.obj (p + 1))]
    (u : NormSimpCochain S p ⊗[ZMod 2] V) :
    (normCochainVEquivTensor S V (p + 1) ((normSimpCoboundary S p).rTensor V u)).1 =
      normCoboundaryV S V p (normCochainVEquivTensor S V p u) := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]; rfl
  | tmul b v =>
    ext x
    change (∑ i : Fin (p + 2), b.1 (S.map (SimplexCategory.δ i) x)) • v =
      ∑ i : Fin (p + 2), b.1 (S.map (SimplexCategory.δ i) x) • v
    rw [Finset.sum_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [LinearMap.map_add, LinearEquiv.map_add, Submodule.coe_add,
        LinearEquiv.map_add, LinearMap.map_add, ih₁, ih₂]

/-- Coordinate extraction `M ⊗[ZMod 2] V →ₗ M` along a vector space basis `bV` of `V`. -/
noncomputable def tensorCoord {M V ι : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup V] [Module (ZMod 2) V] (bV : Basis ι (ZMod 2) V) (i : ι) :
    M ⊗[ZMod 2] V →ₗ[ZMod 2] M :=
  TensorProduct.lift
    { toFun := fun m => (bV.coord i).smulRight m
      map_add' := fun m₁ m₂ => by ext v; exact smul_add _ _ _
      map_smul' := fun r m => by
        ext v; dsimp only [LinearMap.smulRight_apply, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }

lemma tensorCoord_rTensor {X Y V ι : Type} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [AddCommGroup V] [Module (ZMod 2) V]
    (bV : Basis ι (ZMod 2) V) (f : X →ₗ[ZMod 2] Y) (i : ι) (u : X ⊗[ZMod 2] V) :
    tensorCoord bV i (f.rTensor V u) = f (tensorCoord bV i u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp [tensorCoord, map_smul]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

lemma tensor_eq_sum_coord {M V ι : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup V] [Module (ZMod 2) V] (bV : Basis ι (ZMod 2) V) (u : M ⊗[ZMod 2] V) :
    ∃ s : Finset ι, u = ∑ i ∈ s, tensorCoord bV i u ⊗ₜ[ZMod 2] bV i := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | tmul m v =>
    refine ⟨(bV.repr v).support, ?_⟩
    have hv : v = ∑ i ∈ (bV.repr v).support, (bV.repr v i) • bV i := by
      have h1 : bV.repr v = ∑ i ∈ (bV.repr v).support, (bV.repr v i) • Finsupp.single i (1 : ZMod 2) := by
        conv_lhs => rw [← Finsupp.sum_single (bV.repr v)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      calc v = bV.repr.symm (bV.repr v) := (bV.repr.symm_apply_apply v).symm
        _ = bV.repr.symm (∑ i ∈ (bV.repr v).support, (bV.repr v i) • Finsupp.single i (1 : ZMod 2)) :=
            congrArg bV.repr.symm h1
        _ = ∑ i ∈ (bV.repr v).support, (bV.repr v i) • bV i := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
              rw [map_smul, bV.repr_symm_single_one]
    conv_lhs => rw [hv]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [tensorCoord, TensorProduct.smul_tmul]
  | add u₁ u₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, h₁⟩
    rcases ih₂ with ⟨s₂, h₂⟩
    refine ⟨s₁ ∪ s₂, ?_⟩
    have h1' : u₁ = ∑ i ∈ s₁ ∪ s₂, tensorCoord bV i u₁ ⊗ₜ[ZMod 2] bV i := by
      conv_lhs => rw [h₁]
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
      have h0 : tensorCoord bV i u₁ = 0 := by
        rw [h₁, map_sum]; refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [tensorCoord, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji]
      rw [h0, TensorProduct.zero_tmul]
    have h2' : u₂ = ∑ i ∈ s₁ ∪ s₂, tensorCoord bV i u₂ ⊗ₜ[ZMod 2] bV i := by
      conv_lhs => rw [h₂]
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
      have h0 : tensorCoord bV i u₂ = 0 := by
        rw [h₂, map_sum]; refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [tensorCoord, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji]
      rw [h0, TensorProduct.zero_tmul]
    conv_lhs => rw [h1', h2']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, TensorProduct.add_tmul]

/-- Canonical Künneth map `H(f, g) ⊗ V → H(f ⊗ id, g ⊗ id)`. -/
noncomputable def kunnethHomMap {X Y Z V : Type}
    [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y]
    [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : X →ₗ[ZMod 2] Y) (g : Y →ₗ[ZMod 2] Z) :
    (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ⊗[ZMod 2] V →ₗ[ZMod 2]
      (LinearMap.ker (g.rTensor V) ⧸
        (LinearMap.range (f.rTensor V)).comap (LinearMap.ker (g.rTensor V)).subtype) :=
  TensorProduct.lift
    (Submodule.liftQ ((LinearMap.range f).comap (LinearMap.ker g).subtype)
      { toFun := fun y =>
          { toFun := fun v =>
              Submodule.Quotient.mk ⟨y.1 ⊗ₜ[ZMod 2] v, LinearMap.mem_ker.mpr (by
                simp [LinearMap.mem_ker.mp y.2])⟩
            map_add' := fun v₁ v₂ => by
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
              congr 1; apply Subtype.ext; exact TensorProduct.tmul_add _ _ _
            map_smul' := fun r v => by
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk (r • _)
              congr 1; apply Subtype.ext; exact TensorProduct.tmul_smul _ _ _ }
        map_add' := fun y₁ y₂ => by
          ext v; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1; apply Subtype.ext; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun r y => by
          ext v; change Submodule.Quotient.mk _ = Submodule.Quotient.mk (r • _)
          congr 1 }
      (by
        intro y hy
        ext v
        change Submodule.Quotient.mk _ = (0 : _)
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        rcases hy with ⟨x, hx⟩
        exact ⟨x ⊗ₜ[ZMod 2] v, by simp [hx]⟩))

/-- Exactness of `(- ⊗[ZMod 2] V)` on homology over the field `ℤ₂`. -/
theorem kunneth_hom_bijective {X Y Z V : Type}
    [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y]
    [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : X →ₗ[ZMod 2] Y) (g : Y →ₗ[ZMod 2] Z) :
    Function.Bijective (kunnethHomMap (V := V) f g) := by
  let bV := Basis.ofVectorSpace (ZMod 2) V
  let Q := (LinearMap.range (f.rTensor V)).comap (LinearMap.ker (g.rTensor V)).subtype
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨s, hs⟩ := tensor_eq_sum_coord bV u
    rw [hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hci : tensorCoord bV i u = 0 := by
      have hlift : ∀ j ∈ s, ∃ y : LinearMap.ker g, Submodule.Quotient.mk y = tensorCoord bV j u :=
        fun j _ => Submodule.Quotient.mk_surjective _ _
      choose y hy using hlift
      let uY : Y ⊗[ZMod 2] V := ∑ j ∈ s, (if hj : j ∈ s then (y j hj).1 else 0) ⊗ₜ[ZMod 2] bV j
      have huY_ker : g.rTensor V uY = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun j hj => ?_
        rw [dif_pos hj]; simp [LinearMap.mem_ker.mp (y j hj).2]
      have huY_eq : kunnethHomMap (V := V) f g u = Submodule.mkQ Q ⟨uY, huY_ker⟩ := by
        rw [hs, map_sum]
        have hterm : ∀ j ∈ s, kunnethHomMap (V := V) f g (tensorCoord bV j u ⊗ₜ[ZMod 2] bV j) =
            Submodule.mkQ Q ⟨(if hj : j ∈ s then (y j hj).1 else 0) ⊗ₜ[ZMod 2] bV j,
              LinearMap.mem_ker.mpr (by
                split_ifs with hj
                · simp [LinearMap.mem_ker.mp (y j hj).2]
                · rw [TensorProduct.zero_tmul, map_zero])⟩ := by
          intro j hj
          rw [← hy j hj]
          change Submodule.mkQ Q _ = Submodule.mkQ Q _
          congr 1; apply Subtype.ext; simp [hj]
        rw [Finset.sum_congr rfl hterm, ← map_sum]
        congr 1; apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
      rw [huY_eq] at hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hu
      rcases hu with ⟨w, hw⟩
      by_cases hi : i ∈ s
      · rw [← hy i hi]
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        refine ⟨tensorCoord bV i w, ?_⟩
        rw [← tensorCoord_rTensor bV f i w, hw]
        change tensorCoord bV i uY = (y i hi).1
        rw [map_sum, Finset.sum_eq_single i]
        · rw [dif_pos hi]; simp [tensorCoord]
        · intro j hj hji
          rw [dif_pos hj]; simp [tensorCoord, Basis.coord_apply, Basis.repr_self,
            Finsupp.single_eq_of_ne hji]
        · intro h; exact absurd hi h
      · rw [hs, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [tensorCoord, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji]
    rw [hci, TensorProduct.zero_tmul]
  · intro z
    refine Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ => ?_
    obtain ⟨s, hs⟩ := tensor_eq_sum_coord bV y
    have hyi : ∀ i, g (tensorCoord bV i y) = 0 := fun i => by
      rw [← tensorCoord_rTensor bV g i y, LinearMap.mem_ker.mp hy, map_zero]
    let u := ∑ i ∈ s,
      (Submodule.Quotient.mk (p := (LinearMap.range f).comap (LinearMap.ker g).subtype)
        ⟨tensorCoord bV i y, hyi i⟩) ⊗ₜ[ZMod 2] bV i
    refine ⟨u, ?_⟩
    rw [map_sum]
    have hterm : ∀ i ∈ s, kunnethHomMap (V := V) f g
        ((Submodule.Quotient.mk (p := (LinearMap.range f).comap (LinearMap.ker g).subtype)
          ⟨tensorCoord bV i y, hyi i⟩) ⊗ₜ[ZMod 2] bV i) =
        Submodule.mkQ Q ⟨tensorCoord bV i y ⊗ₜ[ZMod 2] bV i,
          LinearMap.mem_ker.mpr (by simp [hyi i])⟩ :=
      fun _ _ => rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    change Submodule.mkQ Q _ = Submodule.mkQ Q ⟨y, hy⟩
    congr 1; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hs.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Kunneth

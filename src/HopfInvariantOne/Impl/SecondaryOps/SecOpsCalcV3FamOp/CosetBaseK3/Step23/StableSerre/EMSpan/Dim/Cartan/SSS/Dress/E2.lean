import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.E2Edges

/-!
# `E_2` Tensor Product Bijection and Commutativity

Proves that the tensor product of `edgeBaseSimp` and `edgeFiberSimp` gives a bijection
`SimpCohomology (emSimpSet (n + 1)) p ⊗[ZMod 2] SimpCohomology (emSimpSet n) q ≃ E_2^{p,q}`,
and deduces commutativity of `(dressDGA n).E 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open scoped DirectSum Classical TensorProduct
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

private lemma instFinite_emSimpSet (k m : ℕ) : Finite ((emSimpSet k).obj m) := by
  have hhom : Finite (SimplexCategory.mk k ⟶ SimplexCategory.mk m) :=
    Finite.of_injective (fun f : SimplexCategory.mk k ⟶ SimplexCategory.mk m => f.toOrderHom.toFun)
      (fun f g h => by ext i; exact congrArg Fin.val (congrFun h i))
  exact Finite.of_injective (fun c : (emSimpSet k).obj m => c.1) (fun _ _ h => Subtype.ext h)

/-- Tensor-product map `H^p(B) ⊗ H^q(F) → E_2^{p,q}` on simplicial cohomology. -/
noncomputable def e2TensorMapSimp (n p q : ℕ) (hn : 1 ≤ n) :
    (SimpCohomology (emSimpSet (n + 1)) p ⊗[ZMod 2] SimpCohomology (emSimpSet n) q) →ₗ[ZMod 2]
      (dressDGA n).E_piece 2 p q :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun b f =>
        (⟨(dressDGA n).mulE 2 (edgeBaseSimp n p b) (edgeFiberSimp n q hn f), by
          simpa only [add_zero, zero_add] using
            (dressDGA n).mulE_mem 2 (edgeBaseSimp_mem n p b) (edgeFiberSimp_mem n q hn f)⟩ :
          (dressDGA n).E_piece 2 p q))
      (fun b₁ b₂ f => by ext; simp [map_add])
      (fun r b f => by ext; simp [map_smul])
      (fun b f₁ f₂ => by ext; simp [map_add])
      (fun r b f => by ext; simp [map_smul]))

private lemma dE1_sum_base_mul_fiber {ι : Type*} (n p q : ℕ) (hn : 1 ≤ n)
    (φ : ι → LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) p))
    (e : ι → SimpCohomology (emSimpSet n) q) (s : Finset ι) :
    (dressDGA n).dE 1 (∑ i ∈ s, (dressDGA n).mulE 1
      (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(dressDGA n).dE_leibniz, baseCocycle_dE_zero n p (φ i), fiberLift_E1_dE_zero n q hn (e i),
    map_zero, LinearMap.zero_apply, map_zero, add_zero]

private lemma nextE_sum_base_mul_fiber {ι : Type*} (n p q : ℕ) (hn : 1 ≤ n)
    (φ : ι → LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) p))
    (e : ι → SimpCohomology (emSimpSet n) q) (s : Finset ι)
    (hs : (dressDGA n).dE 1 (∑ i ∈ s, (dressDGA n).mulE 1
      (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) = 0) :
    (dressDGA n).nextE 1 ⟨∑ i ∈ s, (dressDGA n).mulE 1
        (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i)), hs⟩ =
      ∑ i ∈ s, (dressDGA n).mulE 2
        (edgeBaseSimp n p (simpToCohomologyClass (emSimpSet (n + 1)) p (φ i)))
        (edgeFiberSimp n q hn (e i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⟨∑ i ∈ ∅, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1)
        (fiberLift_E1 n q (e i)), hs⟩ : { x : (dressDGA n).E 1 // (dressDGA n).dE 1 x = 0 }) =
        ⟨0, map_zero _⟩ := Subtype.ext (by simp)
    rw [h0, (dressDGA n).nextE_zero]; simp
  | @insert a s ha ih =>
    have hda : (dressDGA n).dE 1 ((dressDGA n).mulE 1 (baseCochainToE1 n p (φ a).1)
        (fiberLift_E1 n q (e a))) = 0 := by
      rw [(dressDGA n).dE_leibniz, baseCocycle_dE_zero, fiberLift_E1_dE_zero n q hn,
        map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hds : (dressDGA n).dE 1 (∑ i ∈ s, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1)
        (fiberLift_E1 n q (e i))) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [(dressDGA n).dE_leibniz, baseCocycle_dE_zero, fiberLift_E1_dE_zero n q hn,
        map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hsub : (⟨∑ i ∈ insert a s, _, hs⟩ : { x : (dressDGA n).E 1 // (dressDGA n).dE 1 x = 0 }) =
        ⟨(dressDGA n).mulE 1 (baseCochainToE1 n p (φ a).1) (fiberLift_E1 n q (e a)) +
          ∑ i ∈ s, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i)),
          by rw [map_add, hda, hds, add_zero]⟩ :=
      Subtype.ext (Finset.sum_insert ha)
    rw [hsub,
      (dressDGA n).nextE_add 1
        ⟨(dressDGA n).mulE 1 (baseCochainToE1 n p (φ a).1) (fiberLift_E1 n q (e a)), hda⟩
        ⟨∑ i ∈ s, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i)), hds⟩,
      ih hds, Finset.sum_insert ha]
    congr 1
    rw [edgeBaseSimp_toCohomologyClass]
    exact (dressDGA n).nextE_mul 1 ⟨baseCochainToE1 n p (φ a).1, baseCocycle_dE_zero n p (φ a)⟩
      ⟨fiberLift_E1 n q (e a), fiberLift_E1_dE_zero n q hn (e a)⟩

private lemma e2TensorMapSimp_injective (n p q : ℕ) (hn : 1 ≤ n) :
    Function.Injective (e2TensorMapSimp n p q hn) := by
  let B := emSimpSet (n + 1)
  let F := emSimpSet n
  let e := Basis.ofVectorSpace (ZMod 2) (SimpCohomology F q)
  haveI : Finite (B.obj p) := instFinite_emSimpSet (n + 1) p
  haveI : Fintype (B.obj p) := Fintype.ofFinite (B.obj p)
  · intro t₁ t₂ ht
    rw [← sub_eq_zero]
    set t := t₁ - t₂
    have ht0 : (e2TensorMapSimp n p q hn t : (dressDGA n).E 2) = 0 := by
      have : e2TensorMapSimp n p q hn t = 0 := by rw [map_sub, ht, sub_self]
      exact congrArg Subtype.val this
    let iso : (SimpCohomology B p ⊗[ZMod 2] SimpCohomology F q) →ₗ[ZMod 2]
        (Basis.ofVectorSpaceIndex (ZMod 2) (SimpCohomology F q) →₀ SimpCohomology B p) :=
      TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
        (fun b f => (e.repr f).mapRange (fun r => r • b) (zero_smul _ _))
        (fun b₁ b₂ f => by ext j; simp only [Finsupp.mapRange_apply, Finsupp.add_apply, smul_add])
        (fun r b f => by ext j; simp only [Finsupp.mapRange_apply, Finsupp.smul_apply]; rw [smul_comm])
        (fun b f₁ f₂ => by ext j; simp only [Finsupp.mapRange_apply, map_add, Finsupp.add_apply, add_smul])
        (fun r b f => by ext j; simp only [Finsupp.mapRange_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]))
    let isoInv : (Basis.ofVectorSpaceIndex (ZMod 2) (SimpCohomology F q) →₀ SimpCohomology B p) →ₗ[ZMod 2]
        (SimpCohomology B p ⊗[ZMod 2] SimpCohomology F q) :=
      Finsupp.lsum (ZMod 2) (fun i => (TensorProduct.mk (ZMod 2) (SimpCohomology B p) (SimpCohomology F q)).flip (e i))
    have hisoInv : ∀ z, isoInv (iso z) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul b f =>
        have h1 : isoInv (iso (b ⊗ₜ[ZMod 2] f)) =
            ∑ i ∈ (e.repr f).support, ((e.repr f) i • b) ⊗ₜ[ZMod 2] e i := by
          change Finsupp.sum ((e.repr f).mapRange (fun r => r • b) (zero_smul _ _))
            (fun i v => v ⊗ₜ[ZMod 2] e i) = _
          rw [Finsupp.sum_mapRange_index (fun i => TensorProduct.zero_tmul (SimpCohomology B p) (e i))]
          rfl
        rw [h1]
        have h2 : (∑ i ∈ (e.repr f).support, ((e.repr f) i • b) ⊗ₜ[ZMod 2] e i) =
            b ⊗ₜ[ZMod 2] (∑ i ∈ (e.repr f).support, (e.repr f) i • e i) := by
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.smul_tmul]
        rw [h2]
        congr 1
        have hrepr := e.linearCombination_repr f
        rw [Finsupp.linearCombination_apply] at hrepr
        exact hrepr
    set c := iso t
    have ht_eq : t = ∑ i ∈ c.support, c i ⊗ₜ[ZMod 2] e i := by
      rw [← hisoInv t]
      rfl
    have hφ : ∀ i, ∃ φ : LinearMap.ker (simpCoboundary B p),
        simpToCohomologyClass B p φ = c i := by
      intro i
      cases p with
      | zero => exact ⟨c i, rfl⟩
      | succ p' => exact Submodule.Quotient.mk_surjective _ (c i)
    choose φ hφ using hφ
    let u : (dressDGA n).E 1 :=
      ∑ i ∈ c.support, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))
    have hu_dE : (dressDGA n).dE 1 u = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(dressDGA n).dE_leibniz, baseCocycle_dE_zero n p (φ i), fiberLift_E1_dE_zero n q hn (e i),
        map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hu_next : (dressDGA n).nextE 1 ⟨u, hu_dE⟩ = 0 := by
      rw [nextE_sum_base_mul_fiber]
      have hsum_eq : (∑ i ∈ c.support, (dressDGA n).mulE 2
            (edgeBaseSimp n p (simpToCohomologyClass B p (φ i))) (edgeFiberSimp n q hn (e i))) =
          ∑ i ∈ c.support, (dressDGA n).mulE 2 (edgeBaseSimp n p (c i)) (edgeFiberSimp n q hn (e i)) :=
        Finset.sum_congr rfl fun i _ => by rw [hφ i]
      rw [hsum_eq]
      have ht_img : (e2TensorMapSimp n p q hn t : (dressDGA n).E 2) =
          ∑ i ∈ c.support,
            (dressDGA n).mulE 2 (edgeBaseSimp n p (c i)) (edgeFiberSimp n q hn (e i)) := by
        conv_lhs => rw [ht_eq, map_sum, Submodule.coe_sum]
        rfl
      rw [← ht_img, ht0]
    obtain ⟨z, hz⟩ := ((dressDGA n).nextE_ker 1 ⟨u, hu_dE⟩).mp hu_next
    dsimp only at hz
    have hu_e1 : ∀ σ : B.obj p, e1Equiv n p q hn (u (p, q)) σ = ∑ i ∈ c.support, (φ i).1 σ • e i := by
      intro σ
      have hcoord : u (p, q) =
          ∑ i ∈ c.support, ((dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) (p, q) :=
        DFinsupp.finset_sum_apply _ _ _
      change (e1Equiv n p q hn).toLinearMap (u (p, q)) σ = _
      rw [hcoord, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => e1Equiv_base_mul_fiber n p q hn (φ i).1 (e i) σ
    have hc_zero : ∀ i ∈ c.support, c i = 0 := by
      intro i hi
      cases p with
      | zero =>
        rw [← hφ i]
        apply Subtype.ext; ext σ
        have hu0 : u (0, q) = 0 := by
          rw [← hz]
          exact (dressDGA n).dE_apply_eq_zero_of_out_of_range 1 z (0, q) (Or.inl (by omega))
        have h1 := congrArg (fun v => e.repr v i) (hu_e1 σ)
        dsimp only at h1
        rw [hu0, LinearEquiv.map_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply,
          map_sum, Finsupp.finset_sum_apply] at h1
        have hterm : ∀ j ∈ c.support, e.repr ((φ j).1 σ • e j) i = if j = i then (φ j).1 σ else 0 := by
          intro j _
          rw [map_smul, e.repr_self, Finsupp.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp [Finsupp.single_eq_same]
          · simp [hji, Finsupp.single_eq_of_ne hji]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hi] at h1
        exact h1.symm
      | succ p' =>
        rw [← hφ i]
        change Submodule.Quotient.mk (φ i) = (0 : SimpCohomology B (p' + 1))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨fun σ => e.repr (e1Equiv n p' q hn (z (p', q)) σ) i, Subtype.ext ?_⟩
        ext τ
        have hraw : u (p' + 1, q) = (dressDGA n).dEpqRaw 1 p' q (by omega) (z (p', q)) := by
          have h := (dressDGA n).dE_apply_coord 1 p' q z (by omega)
          rw [hz] at h
          exact h
        have h1 : e1Equiv n (p' + 1) q hn (u (p' + 1, q)) τ =
            ∑ k : Fin (p' + 2), e1Equiv n p' q hn (z (p', q)) (B.map (SimplexCategory.δ k) τ) := by
          rw [hraw]
          exact e1Equiv_dEpqRaw n p' q hn (z (p', q)) τ
        rw [hu_e1 τ] at h1
        have h2 := congrArg (fun v => e.repr v i) h1
        dsimp only at h2
        rw [map_sum, map_sum, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply] at h2
        have hterm : ∀ j ∈ c.support, e.repr ((φ j).1 τ • e j) i = if j = i then (φ j).1 τ else 0 := by
          intro j _
          rw [map_smul, e.repr_self, Finsupp.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp [Finsupp.single_eq_same]
          · simp [hji, Finsupp.single_eq_of_ne hji]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hi] at h2
        exact h2.symm
    rw [ht_eq]
    exact Finset.sum_eq_zero fun i hi => by rw [hc_zero i hi, TensorProduct.zero_tmul]

private lemma e2TensorMapSimp_surjective (n p q : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (e2TensorMapSimp n p q hn) := by
  let B := emSimpSet (n + 1)
  let F := emSimpSet n
  let e := Basis.ofVectorSpace (ZMod 2) (SimpCohomology F q)
  haveI : Finite (B.obj p) := instFinite_emSimpSet (n + 1) p
  haveI : Fintype (B.obj p) := Fintype.ofFinite (B.obj p)
  · intro y
    obtain ⟨x, hx_piece, hx_next⟩ := nextE_surj_piece (dressDGA n) 1 p q y.1 y.2
    let g : B.obj p → SimpCohomology F q := e1Equiv n p q hn (x.1 (p, q))
    have hg_cocycle : ∀ τ : B.obj (p + 1),
        ∑ k : Fin (p + 2), g (B.map (SimplexCategory.δ k) τ) = 0 := by
      intro τ
      have hd0 : (dressDGA n).dEpqRaw 1 p q (by omega) (x.1 (p, q)) = 0 := by
        have h := (dressDGA n).dEpq_eq_zero_of_dE_eq_zero x.2 p q
        dsimp only [BigradedDGA.dEpq] at h
        rw [dif_pos (by omega), LinearMap.comp_apply] at h
        have h1 := congrArg (fun u : (dressDGA n).E 1 => u (p + 1, q + 1 - 1)) h
        dsimp only at h1
        rwa [(dressDGA n).ofEpq_apply_same] at h1
      have h1 := e1Equiv_dEpqRaw n p q hn (x.1 (p, q)) τ
      rw [hd0, LinearEquiv.map_zero, Pi.zero_apply] at h1
      exact h1.symm
    let S : Finset (Basis.ofVectorSpaceIndex (ZMod 2) (SimpCohomology F q)) :=
      Finset.univ.biUnion fun σ : B.obj p => (e.repr (g σ)).support
    let φ : Basis.ofVectorSpaceIndex (ZMod 2) (SimpCohomology F q) →
        LinearMap.ker (simpCoboundary B p) := fun i =>
      ⟨fun σ => e.repr (g σ) i, by
        ext τ
        change ∑ k : Fin (p + 2), e.repr (g (B.map (SimplexCategory.δ k) τ)) i = 0
        rw [← Finsupp.finset_sum_apply, ← map_sum, hg_cocycle τ, map_zero, Finsupp.zero_apply]⟩
    let t : SimpCohomology B p ⊗[ZMod 2] SimpCohomology F q :=
      ∑ i ∈ S, simpToCohomologyClass B p (φ i) ⊗ₜ[ZMod 2] e i
    refine ⟨t, Subtype.ext ?_⟩
    let u : (dressDGA n).E 1 :=
      ∑ i ∈ S, (dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))
    have hu_dE : (dressDGA n).dE 1 u = 0 := dE1_sum_base_mul_fiber n p q hn φ e S
    have hu_piece : u ∈ (dressDGA n).E_piece 1 p q := by
      refine Submodule.sum_mem _ fun i _ => ?_
      simpa only [add_zero, zero_add] using
        (dressDGA n).mulE_mem 1 (p₁ := p) (q₁ := 0) (p₂ := 0) (q₂ := q) ⟨_, rfl⟩ ⟨_, rfl⟩
    have hu_eq_x : u = x.1 := by
      rcases hu_piece with ⟨vu, hvu⟩
      rcases hx_piece with ⟨vx, hvx⟩
      rw [← hvu, ← hvx]
      congr 1
      apply (e1Equiv n p q hn).injective
      funext σ
      have hvu' : u (p, q) = vu := by rw [← hvu, (dressDGA n).ofEpq_apply_same]
      have hvx' : x.1 (p, q) = vx := by rw [← hvx, (dressDGA n).ofEpq_apply_same]
      rw [← hvu', ← hvx']
      have hcoord : u (p, q) =
          ∑ i ∈ S, ((dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) (p, q) :=
        DFinsupp.finset_sum_apply _ _ _
      change (e1Equiv n p q hn).toLinearMap (u (p, q)) σ = _
      rw [hcoord, map_sum, Finset.sum_apply]
      have hsum_eq : (∑ i ∈ S, e1Equiv n p q hn
            (((dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) (p, q)) σ) =
          ∑ i ∈ S, (e.repr (g σ) i) • e i :=
        Finset.sum_congr rfl fun i _ => e1Equiv_base_mul_fiber n p q hn (φ i).1 (e i) σ
      change (∑ i ∈ S, e1Equiv n p q hn
            (((dressDGA n).mulE 1 (baseCochainToE1 n p (φ i).1) (fiberLift_E1 n q (e i))) (p, q)) σ) = _
      rw [hsum_eq]
      have hsub : (e.repr (g σ)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun τ : B.obj p => (e.repr (g τ)).support) (Finset.mem_univ σ)
      rw [← Finset.sum_subset hsub (fun i _ hi => by
        rw [Finsupp.not_mem_support_iff.mp hi, zero_smul])]
      have hrepr := e.linearCombination_repr (g σ)
      rw [Finsupp.linearCombination_apply] at hrepr
      exact hrepr
    have ht_img : (e2TensorMapSimp n p q hn t : (dressDGA n).E 2) = (dressDGA n).nextE 1 ⟨u, hu_dE⟩ := by
      have h1 : (e2TensorMapSimp n p q hn t : (dressDGA n).E 2) =
          ∑ i ∈ S, (dressDGA n).mulE 2 (edgeBaseSimp n p (simpToCohomologyClass B p (φ i)))
            (edgeFiberSimp n q hn (e i)) := by
        dsimp only [t]; rw [map_sum, Submodule.coe_sum]; rfl
      rw [h1, ← nextE_sum_base_mul_fiber n p q hn φ e S hu_dE]
    rw [ht_img]
    have hsub : (⟨u, hu_dE⟩ : { w : (dressDGA n).E 1 // (dressDGA n).dE 1 w = 0 }) = x :=
      Subtype.ext hu_eq_x
    rw [hsub, hx_next]

/-- `e2TensorMapSimp` is bijective for `n ≥ 1`. -/
theorem e2TensorMapSimp_bijective (n p q : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (e2TensorMapSimp n p q hn) :=
  ⟨e2TensorMapSimp_injective n p q hn, e2TensorMapSimp_surjective n p q hn⟩

private lemma edgeBaseSimp_comm (n p₁ p₂ : ℕ)
    (b₁ : SimpCohomology (emSimpSet (n + 1)) p₁) (b₂ : SimpCohomology (emSimpSet (n + 1)) p₂) :
    (dressDGA n).mulE 2 (edgeBaseSimp n p₁ b₁) (edgeBaseSimp n p₂ b₂) =
      (dressDGA n).mulE 2 (edgeBaseSimp n p₂ b₂) (edgeBaseSimp n p₁ b₁) := by
  obtain ⟨x₁, rfl⟩ := (geomRealUnitCohomEquiv (emSimpSet (n + 1)) p₁).surjective b₁
  obtain ⟨x₂, rfl⟩ := (geomRealUnitCohomEquiv (emSimpSet (n + 1)) p₂).surjective b₂
  change (dressDGA n).mulE 2 (edgeBaseSimp n p₁ (geomRealUnitCohom (emSimpSet (n + 1)) p₁ x₁))
      (edgeBaseSimp n p₂ (geomRealUnitCohom (emSimpSet (n + 1)) p₂ x₂)) =
    (dressDGA n).mulE 2 (edgeBaseSimp n p₂ (geomRealUnitCohom (emSimpSet (n + 1)) p₂ x₂))
      (edgeBaseSimp n p₁ (geomRealUnitCohom (emSimpSet (n + 1)) p₁ x₁))
  rw [← edgeBaseSimp_mul, ← edgeBaseSimp_mul, ← geomRealUnitCohom_cupProduct,
    ← geomRealUnitCohom_cupProduct, cupProduct_comm]
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : SingCohomology (GeomReal (emSimpSet (n + 1))) a),
      edgeBaseSimp n b (geomRealUnitCohom (emSimpSet (n + 1)) b (cohomologyCast h x)) =
        edgeBaseSimp n a (geomRealUnitCohom (emSimpSet (n + 1)) a x) := by
    intro a b h x; subst h; simp [cohomologyCast]
  exact hcast (Nat.add_comm p₂ p₁) _

private lemma edgeFiberSimp_comm (n q₁ q₂ : ℕ) (hn : 1 ≤ n)
    (f₁ : SimpCohomology (emSimpSet n) q₁) (f₂ : SimpCohomology (emSimpSet n) q₂) :
    (dressDGA n).mulE 2 (edgeFiberSimp n q₁ hn f₁) (edgeFiberSimp n q₂ hn f₂) =
      (dressDGA n).mulE 2 (edgeFiberSimp n q₂ hn f₂) (edgeFiberSimp n q₁ hn f₁) := by
  obtain ⟨x₁, rfl⟩ := (geomRealUnitCohomEquiv (emSimpSet n) q₁).surjective f₁
  obtain ⟨x₂, rfl⟩ := (geomRealUnitCohomEquiv (emSimpSet n) q₂).surjective f₂
  change (dressDGA n).mulE 2 (edgeFiberSimp n q₁ hn (geomRealUnitCohom (emSimpSet n) q₁ x₁))
      (edgeFiberSimp n q₂ hn (geomRealUnitCohom (emSimpSet n) q₂ x₂)) =
    (dressDGA n).mulE 2 (edgeFiberSimp n q₂ hn (geomRealUnitCohom (emSimpSet n) q₂ x₂))
      (edgeFiberSimp n q₁ hn (geomRealUnitCohom (emSimpSet n) q₁ x₁))
  rw [← edgeFiberSimp_mul, ← edgeFiberSimp_mul, ← geomRealUnitCohom_cupProduct,
    ← geomRealUnitCohom_cupProduct, cupProduct_comm]
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : SingCohomology (GeomReal (emSimpSet n)) a),
      edgeFiberSimp n b hn (geomRealUnitCohom (emSimpSet n) b (cohomologyCast h x)) =
        edgeFiberSimp n a hn (geomRealUnitCohom (emSimpSet n) a x) := by
    intro a b h x; subst h; simp [cohomologyCast]
  exact hcast (Nat.add_comm q₂ q₁) _

/-- Multiplication on `(dressDGA n).E 2` is commutative for `n ≥ 1`. -/
theorem dressDGA_E2_mul_comm (n : ℕ) (hn : 1 ≤ n) (x y : (dressDGA n).E 2) :
    (dressDGA n).mulE 2 x y = (dressDGA n).mulE 2 y x := by
  letI := (dressDGA n).ringE 2
  have hpiece : ∀ (p₁ q₁ p₂ q₂ : ℕ) (u : (dressDGA n).E_piece 2 p₁ q₁)
      (v : (dressDGA n).E_piece 2 p₂ q₂), (u : (dressDGA n).E 2) * v = v * u := by
    intro p₁ q₁ p₂ q₂ u v
    obtain ⟨t₁, ht₁⟩ := (e2TensorMapSimp_bijective n p₁ q₁ hn).2 u
    obtain ⟨t₂, ht₂⟩ := (e2TensorMapSimp_bijective n p₂ q₂ hn).2 v
    rw [← ht₁, ← ht₂]
    clear ht₁ ht₂ u v
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Submodule.coe_add, add_mul, mul_add, ha, hb]
    | tmul b₁ f₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, Submodule.coe_add, add_mul, mul_add, ha, hb]
      | tmul b₂ f₂ =>
        change (edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₁ hn f₁) *
            (edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₂ hn f₂) =
          (edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₂ hn f₂) *
            (edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₁ hn f₁)
        have hbf₁ : edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₂ hn f₂ =
            edgeFiberSimp n q₂ hn f₂ * edgeBaseSimp n p₁ b₁ :=
          edgeBaseSimp_mul_edgeFiberSimp_comm n p₁ q₂ hn b₁ f₂
        have hbf₂ : edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₁ hn f₁ =
            edgeFiberSimp n q₁ hn f₁ * edgeBaseSimp n p₂ b₂ :=
          edgeBaseSimp_mul_edgeFiberSimp_comm n p₂ q₁ hn b₂ f₁
        have hbb : edgeBaseSimp n p₁ b₁ * edgeBaseSimp n p₂ b₂ =
            edgeBaseSimp n p₂ b₂ * edgeBaseSimp n p₁ b₁ :=
          edgeBaseSimp_comm n p₁ p₂ b₁ b₂
        have hff : edgeFiberSimp n q₁ hn f₁ * edgeFiberSimp n q₂ hn f₂ =
            edgeFiberSimp n q₂ hn f₂ * edgeFiberSimp n q₁ hn f₁ :=
          edgeFiberSimp_comm n q₁ q₂ hn f₁ f₂
        calc (edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₁ hn f₁) *
              (edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₂ hn f₂)
            = edgeBaseSimp n p₁ b₁ * (edgeFiberSimp n q₁ hn f₁ * edgeBaseSimp n p₂ b₂) *
                edgeFiberSimp n q₂ hn f₂ := by simp only [mul_assoc]
          _ = edgeBaseSimp n p₁ b₁ * (edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₁ hn f₁) *
                edgeFiberSimp n q₂ hn f₂ := by rw [← hbf₂]
          _ = (edgeBaseSimp n p₁ b₁ * edgeBaseSimp n p₂ b₂) *
                (edgeFiberSimp n q₁ hn f₁ * edgeFiberSimp n q₂ hn f₂) := by simp only [mul_assoc]
          _ = (edgeBaseSimp n p₂ b₂ * edgeBaseSimp n p₁ b₁) *
                (edgeFiberSimp n q₂ hn f₂ * edgeFiberSimp n q₁ hn f₁) := by rw [hbb, hff]
          _ = edgeBaseSimp n p₂ b₂ * (edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₂ hn f₂) *
                edgeFiberSimp n q₁ hn f₁ := by simp only [mul_assoc]
          _ = edgeBaseSimp n p₂ b₂ * (edgeFiberSimp n q₂ hn f₂ * edgeBaseSimp n p₁ b₁) *
                edgeFiberSimp n q₁ hn f₁ := by rw [hbf₁]
          _ = (edgeBaseSimp n p₂ b₂ * edgeFiberSimp n q₂ hn f₂) *
                (edgeBaseSimp n p₁ b₁ * edgeFiberSimp n q₁ hn f₁) := by simp only [mul_assoc]
  change x * y = y * x
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ hx₁ hx₂ => simp only [add_mul, mul_add, hx₁, hx₂]
  | H_basic pq₁ v₁ =>
    induction y using DirectSum.induction_on with
    | H_zero => simp
    | H_plus y₁ y₂ hy₁ hy₂ => simp only [add_mul, mul_add, hy₁, hy₂]
    | H_basic pq₂ v₂ =>
      exact hpiece pq₁.1 pq₁.2 pq₂.1 pq₂.2
        ⟨(dressDGA n).ofEpq 2 pq₁.1 pq₁.2 v₁, ⟨v₁, rfl⟩⟩
        ⟨(dressDGA n).ofEpq 2 pq₂.1 pq₂.2 v₂, ⟨v₂, rfl⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

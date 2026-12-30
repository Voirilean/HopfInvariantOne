import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.MilnorAux

/-!
# Faithfulness, degree orthogonality, and finite-dimensional dualization on `MCochain k s`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate
open HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

/-! ### Faithfulness of `pair3` via tensor injectivity -/

private lemma exists_finset_basis_decomp {V₁ V₂ ι : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (b₂ : Basis ι (ZMod 2) V₂) (t : TensorProduct (ZMod 2) V₁ V₂) :
    ∃ (s : Finset ι) (v : ι → V₁), t = ∑ i ∈ s, v i ⊗ₜ[ZMod 2] b₂ i := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ => 0, by simp⟩
  | tmul v₁ v₂ =>
    refine ⟨(b₂.repr v₂).support, fun i => (b₂.repr v₂ i) • v₁, ?_⟩
    have hv₂ : v₂ = ∑ i ∈ (b₂.repr v₂).support, (b₂.repr v₂ i) • b₂ i := by
      conv_lhs => rw [← b₂.linearCombination_repr v₂, Finsupp.linearCombination_apply, Finsupp.sum]
    conv_lhs => rw [hv₂]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul]
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, v₁, rfl⟩
    rcases ih₂ with ⟨s₂, v₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then v₁ i else 0) + (if i ∈ s₂ then v₂ i else 0), ?_⟩
    have h1 : ∑ i ∈ s₁, v₁ i ⊗ₜ[ZMod 2] b₂ i =
        ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then v₁ i else 0) ⊗ₜ[ZMod 2] b₂ i := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    have h2 : ∑ i ∈ s₂, v₂ i ⊗ₜ[ZMod 2] b₂ i =
        ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then v₂ i else 0) ⊗ₜ[ZMod 2] b₂ i := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [TensorProduct.add_tmul]

private lemma tensor_pairing_injective {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (f₁ : V₁ →ₗ[ZMod 2] (W₁ → ZMod 2)) (hf₁ : Function.Injective f₁)
    (f₂ : V₂ →ₗ[ZMod 2] (W₂ → ZMod 2)) (hf₂ : Function.Injective f₂)
    (t : TensorProduct (ZMod 2) V₁ V₂)
    (ht : ∀ (w₁ : W₁) (w₂ : W₂),
      TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
        (fun v₁ v₂ => f₁ v₁ w₁ * f₂ v₂ w₂)
        (fun _ _ _ => by simp [add_mul])
        (fun _ _ _ => by simp [mul_assoc])
        (fun _ _ _ => by simp [mul_add])
        (fun _ _ _ => by simp [mul_left_comm, mul_assoc])) t = 0) :
    t = 0 := by
  classical
  let b₂ := Basis.ofVectorSpace (ZMod 2) V₂
  have hcoord : ∀ (w₁ : W₁),
      TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
        (fun v₁ v₂ => f₁ v₁ w₁ • v₂)
        (fun _ _ _ => by dsimp only; rw [map_add, Pi.add_apply, add_smul])
        (fun _ _ _ => by dsimp only; rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul])
        (fun _ _ _ => by dsimp only; rw [smul_add])
        (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)) t = 0 := by
    intro w₁
    apply hf₂
    rw [map_zero]
    funext w₂
    have hcomp : ∀ u : TensorProduct (ZMod 2) V₁ V₂,
        f₂ (TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
          (fun v₁ v₂ => f₁ v₁ w₁ • v₂)
          (fun _ _ _ => by dsimp only; rw [map_add, Pi.add_apply, add_smul])
          (fun _ _ _ => by dsimp only; rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul])
          (fun _ _ _ => by dsimp only; rw [smul_add])
          (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)) u) w₂ =
        TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
          (fun v₁ v₂ => f₁ v₁ w₁ * f₂ v₂ w₂)
          (fun _ _ _ => by simp [add_mul])
          (fun _ _ _ => by simp [mul_assoc])
          (fun _ _ _ => by simp [mul_add])
          (fun _ _ _ => by simp [mul_left_comm, mul_assoc])) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | tmul v₁ v₂ => simp [smul_eq_mul]
    rw [hcomp]
    exact ht w₁ w₂
  have hfun : ∀ (β : V₂ →ₗ[ZMod 2] ZMod 2),
      TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
        (fun v₁ v₂ => β v₂ • v₁)
        (fun _ _ _ => by dsimp only; rw [smul_add])
        (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)
        (fun _ _ _ => by dsimp only; rw [map_add, add_smul])
        (fun _ _ _ => by dsimp only; rw [map_smul, smul_eq_mul, mul_smul])) t = 0 := by
    intro β
    apply hf₁
    rw [map_zero]
    funext w₁
    have hcomp : ∀ u : TensorProduct (ZMod 2) V₁ V₂,
        f₁ (TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
          (fun v₁ v₂ => β v₂ • v₁)
          (fun _ _ _ => by dsimp only; rw [smul_add])
          (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)
          (fun _ _ _ => by dsimp only; rw [map_add, add_smul])
          (fun _ _ _ => by dsimp only; rw [map_smul, smul_eq_mul, mul_smul])) u) w₁ =
        β (TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
          (fun v₁ v₂ => f₁ v₁ w₁ • v₂)
          (fun _ _ _ => by dsimp only; rw [map_add, Pi.add_apply, add_smul])
          (fun _ _ _ => by dsimp only; rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul])
          (fun _ _ _ => by dsimp only; rw [smul_add])
          (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)) u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | tmul v₁ v₂ => simp [smul_eq_mul, mul_comm]
    rw [hcomp, hcoord w₁, map_zero]; rfl
  rcases exists_finset_basis_decomp b₂ t with ⟨s, v, ht_eq⟩
  rw [ht_eq]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hvj : v j = 0 := by
    have h0 := hfun (b₂.coord j)
    rw [ht_eq, map_sum] at h0
    have hrew : (∑ i ∈ s, TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
        (fun v₁ v₂ => (b₂.coord j) v₂ • v₁)
        (fun _ _ _ => by dsimp only; rw [smul_add])
        (fun _ _ _ => by dsimp only; exact smul_comm _ _ _)
        (fun _ _ _ => by dsimp only; rw [map_add, add_smul])
        (fun _ _ _ => by dsimp only; rw [map_smul, smul_eq_mul, mul_smul]))
        (v i ⊗ₜ[ZMod 2] b₂ i)) = ∑ i ∈ s, (b₂.coord j (b₂ i)) • v i :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hrew] at h0
    have hsum : (∑ i ∈ s, (b₂.coord j (b₂ i)) • v i) = v j := by
      rw [Finset.sum_eq_single j]
      · simp [Basis.coord_apply, Basis.repr_self]
      · intro i _ hij
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hij, zero_smul]
      · intro hnot; exact absurd hj hnot
    rw [hsum] at h0
    exact h0
  rw [hvj, TensorProduct.zero_tmul]

lemma eq_zero_of_pair3_eq_zero (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (u : MCochain k 3)
    (hu : ∀ (q : Fin 3) (x y z : SteenrodAlgebra), pair3 P k q x y z u = 0) :
    u = 0 := by
  let fAug : milnorAugIdeal →ₗ[ZMod 2] (SteenrodAlgebra → ZMod 2) :=
    { toFun := fun α x => P α.1 x
      map_add' := fun _ _ => by funext x; simp [map_add]
      map_smul' := fun _ _ => by funext x; simp [map_smul] }
  have hinj_aug : Function.Injective fAug := by
    intro α β h
    apply P_aug_injective P hP
    ext x
    exact congrFun h x
  let f1 : CobarTerm 1 →ₗ[ZMod 2] (SteenrodAlgebra → ZMod 2) :=
    { toFun := fun v x => cobarPair1 P x v
      map_add' := fun _ _ => by funext x; simp [map_add]
      map_smul' := fun _ _ => by funext x; simp [map_smul] }
  have hinj1 : Function.Injective f1 := by
    intro v₁ v₂ h
    rw [← sub_eq_zero]
    refine tensor_pairing_injective
      ({ toFun := fun (c : ZMod 2) (_ : Unit) => c
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : ZMod 2 →ₗ[ZMod 2] (Unit → ZMod 2))
      (fun c₁ c₂ hc => congrFun hc ()) fAug hinj_aug (v₁ - v₂) ?_
    intro _ x
    change cobarPair1 P x (v₁ - v₂) = 0
    rw [map_sub, show cobarPair1 P x v₁ = cobarPair1 P x v₂ from congrFun h x, sub_self]
  let f2 : CobarTerm 2 →ₗ[ZMod 2] (SteenrodAlgebra × SteenrodAlgebra → ZMod 2) :=
    { toFun := fun v xy => cobarPair2 P xy.1 xy.2 v
      map_add' := fun _ _ => by funext xy; simp [map_add]
      map_smul' := fun _ _ => by funext xy; simp [map_smul] }
  have hinj2 : Function.Injective f2 := by
    intro v₁ v₂ h
    rw [← sub_eq_zero]
    refine tensor_pairing_injective f1 hinj1 fAug hinj_aug (v₁ - v₂) ?_
    intro x y
    change cobarPair2 P x y (v₁ - v₂) = 0
    rw [map_sub, show cobarPair2 P x y v₁ = cobarPair2 P x y v₂ from congrFun h (x, y), sub_self]
  let f3 : CobarTerm 3 →ₗ[ZMod 2]
      ((SteenrodAlgebra × SteenrodAlgebra) × SteenrodAlgebra → ZMod 2) :=
    { toFun := fun v xyz => cobarPair3 P xyz.1.1 xyz.1.2 xyz.2 v
      map_add' := fun _ _ => by funext xyz; simp [map_add]
      map_smul' := fun _ _ => by funext xyz; simp [map_smul] }
  have hinj3 : Function.Injective f3 := by
    intro v₁ v₂ h
    rw [← sub_eq_zero]
    refine tensor_pairing_injective f2 hinj2 fAug hinj_aug (v₁ - v₂) ?_
    intro xy z
    change cobarPair3 P xy.1 xy.2 z (v₁ - v₂) = 0
    rw [map_sub,
      show cobarPair3 P xy.1 xy.2 z v₁ = cobarPair3 P xy.1 xy.2 z v₂ from congrFun h (xy, z),
      sub_self]
  refine tensor_pairing_injective
    ({ toFun := fun (f : MStar k) => f
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : MStar k →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (fun _ _ h => h) f3 hinj3 u ?_
  intro q xyz
  exact hu q xyz.1.1 xyz.1.2 xyz.2

/-! ### Degree orthogonality of `pair2` on `mCochainPiece` -/

lemma pair2_eq_zero_of_mem_mCochainPiece_ne
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k t : ℕ) (u : MCochain k 2)
    (hu : u ∈ mCochainPiece k 2 t)
    (q : Fin 3) {a b : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (hne : mStarDeg k q + a + b ≠ t) :
    pair2 P k q x y u = 0 := by
  have hle : mCochainPiece k 2 t ≤ LinearMap.ker (pair2 P k q x y) := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨i, j, f, w, hij, hf, hw, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change f q * cobarPair2 P x y w = 0
    by_cases hfq : f q = 0
    · rw [hfq, zero_mul]
    · have hi : mStarDeg k q = i := by
        by_contra hne_i
        let pM : Submodule (ZMod 2) (MStar k) :=
          { carrier := { g : MStar k | g q = 0 }
            add_mem' := by
              intro g₁ g₂ h₁ h₂
              change g₁ q + g₂ q = 0
              rw [show g₁ q = 0 from h₁, show g₂ q = 0 from h₂, add_zero]
            zero_mem' := rfl
            smul_mem' := by
              intro r g hg
              change r * g q = 0
              rw [show g q = 0 from hg, mul_zero] }
        have hle_m : mStarPiece k i ≤ pM := by
          refine Submodule.span_le.2 ?_
          rintro g ⟨idx, hdeg, rfl⟩
          change (if q = idx then (1 : ZMod 2) else 0) = 0
          have hqi : q ≠ idx := by intro h; subst h; exact hne_i hdeg
          simp [hqi]
        exact hfq (hle_m hf)
      have hj : a + b ≠ j := by omega
      have hle_c2 : cobarDegreePiece 2 j ≤ LinearMap.ker (cobarPair2 P x y) := by
        refine Submodule.span_le.2 ?_
        rintro w' ⟨j₁, j₂, hj12, v₁, hv₁, β, hβ, rfl⟩
        refine LinearMap.mem_ker.2 ?_
        change cobarPair1 P x v₁ * P β.1 y = 0
        by_cases hbj : j₂ = b
        · have hj1a : j₁ ≠ a := by omega
          have hle_c1 : cobarDegreePiece 1 j₁ ≤ LinearMap.ker (cobarPair1 P x) := by
            refine Submodule.span_le.2 ?_
            rintro v' ⟨i₀, i₁, hi01, c, hc, α, hα, rfl⟩
            refine LinearMap.mem_ker.2 ?_
            change c * P α.1 x = 0
            by_cases hi0 : i₀ = 0
            · have hi1a : i₁ ≠ a := by omega
              rw [hP.graded i₁ a hi1a α.1 hα x hx, mul_zero]
            · simp [cobarDegreePiece, hi0] at hc
              rw [hc, zero_mul]
          rw [LinearMap.mem_ker.1 (hle_c1 hv₁), zero_mul]
        · rw [hP.graded j₂ b hbj β.1 hβ y hy, mul_zero]
      rw [LinearMap.mem_ker.1 (hle_c2 hw), mul_zero]
  exact LinearMap.mem_ker.1 (hle hu)

/-! ### Finite-dimensional dualization into `mCochainPiece k 2 N` -/

lemma dualize_bilinear_piece
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (B : steenrodDegreePiece a →ₗ[ZMod 2] steenrodDegreePiece b →ₗ[ZMod 2] ZMod 2) :
    ∃ z : MCochain k 2,
      z ∈ mCochainPiece k 2 (mStarDeg k q + a + b) ∧
      ∀ (q' : Fin 3) {a' b' : ℕ} (x : steenrodDegreePiece a') (y : steenrodDegreePiece b'),
        pair2 P k q' x.1 y.1 z =
          if _ : q' = q then
            if ha' : a' = a then
              if hb' : b' = b then
                B ⟨x.1, ha' ▸ x.2⟩ ⟨y.1, hb' ▸ y.2⟩
              else 0
            else 0
          else 0 := by
  classical
  haveI : Module.Finite (ZMod 2) (steenrodDegreePiece a) := steenrodDegreePiece_finite a
  let eA := Module.finBasis (ZMod 2) (steenrodDegreePiece a)
  let eqA : milnorDegreePiece a ≃ₗ[ZMod 2] (steenrodDegreePiece a →ₗ[ZMod 2] ZMod 2) :=
    LinearEquiv.ofBijective
      { toFun := fun p => (P p.1).comp (steenrodDegreePiece a).subtype
        map_add' := fun p₁ p₂ => by ext x; simp [map_add]
        map_smul' := fun r p => by ext x; simp [map_smul] }
      (milnor_pairing_bijective P hP a)
  let eqB : milnorDegreePiece b ≃ₗ[ZMod 2] (steenrodDegreePiece b →ₗ[ZMod 2] ZMod 2) :=
    LinearEquiv.ofBijective
      { toFun := fun p => (P p.1).comp (steenrodDegreePiece b).subtype
        map_add' := fun p₁ p₂ => by ext x; simp [map_add]
        map_smul' := fun r p => by ext x; simp [map_smul] }
      (milnor_pairing_bijective P hP b)
  let α : Fin (Module.finrank (ZMod 2) (steenrodDegreePiece a)) → milnorAugIdeal :=
    fun i => ⟨(eqA.symm (eA.coord i)).1,
      mem_milnorAugIdeal_of_mem_degreePiece ha (eqA.symm (eA.coord i)).2⟩
  let β : Fin (Module.finrank (ZMod 2) (steenrodDegreePiece a)) → milnorAugIdeal :=
    fun i => ⟨(eqB.symm (B (eA i))).1,
      mem_milnorAugIdeal_of_mem_degreePiece hb (eqB.symm (B (eA i))).2⟩
  let fq : MStar k := fun j => if j = q then 1 else 0
  let z : MCochain k 2 :=
    ∑ i, fq ⊗ₜ[ZMod 2] (((1 : ZMod 2) ⊗ₜ[ZMod 2] α i) ⊗ₜ[ZMod 2] β i)
  refine ⟨z, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    refine ⟨mStarDeg k q, a + b, fq, ((1 : ZMod 2) ⊗ₜ[ZMod 2] α i) ⊗ₜ[ZMod 2] β i,
      by omega, Submodule.subset_span ⟨q, rfl, rfl⟩, ?_, rfl⟩
    refine Submodule.subset_span ⟨a, b, rfl, (1 : ZMod 2) ⊗ₜ[ZMod 2] α i, ?_, β i,
      (eqB.symm (B (eA i))).2, rfl⟩
    refine Submodule.subset_span ⟨0, a, by omega, (1 : ZMod 2), by simp [cobarDegreePiece],
      α i, (eqA.symm (eA.coord i)).2, rfl⟩
  · intro q' a' b' x y
    have hpt : ∀ i, pair2 P k q' x.1 y.1
        (fq ⊗ₜ[ZMod 2] (((1 : ZMod 2) ⊗ₜ[ZMod 2] α i) ⊗ₜ[ZMod 2] β i)) =
        fq q' * (P (α i).1 x.1 * P (β i).1 y.1) := fun i => by
      change fq q' * ((1 : ZMod 2) * P (α i).1 x.1 * P (β i).1 y.1) = _
      rw [one_mul]
    simp only [z, map_sum, hpt]
    by_cases hq : q' = q
    · subst hq
      have hfq : fq q' = 1 := by simp [fq]
      simp only [hfq, one_mul, ↓reduceDIte]
      by_cases ha' : a' = a
      · subst ha'
        simp only [↓reduceDIte]
        by_cases hb' : b' = b
        · subst hb'
          simp only [↓reduceDIte]
          have hPα : ∀ i, P (α i).1 x.1 = eA.coord i x := fun i =>
            LinearMap.congr_fun (eqA.apply_symm_apply (eA.coord i)) x
          have hPβ : ∀ i, P (β i).1 y.1 = B (eA i) y := fun i =>
            LinearMap.congr_fun (eqB.apply_symm_apply (B (eA i))) y
          simp only [hPα, hPβ, Subtype.eta]
          conv_rhs => rw [← eA.sum_repr x]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Basis.coord_apply]
        · simp only [hb', ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hP.graded b b' (Ne.symm hb') (β i).1 (eqB.symm (B (eA i))).2 y.1 y.2, mul_zero]
      · simp only [ha', ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hP.graded a a' (Ne.symm ha') (α i).1 (eqA.symm (eA.coord i)).2 x.1 x.2, zero_mul]
    · simp only [hq, ↓reduceDIte]
      have hfq : fq q' = 0 := by simp [fq, hq]
      simp [hfq]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

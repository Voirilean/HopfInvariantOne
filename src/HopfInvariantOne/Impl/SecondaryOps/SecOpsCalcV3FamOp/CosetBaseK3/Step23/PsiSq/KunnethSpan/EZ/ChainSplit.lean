import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Chain
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Mod-2 Chain Complex Splitting and Finite Homology

Splits `SingChain X p = B_p ⊕ H_p ⊕ D_p` over the field `ZMod 2`, constructs the cycle
projection `projH` and contracting homotopy `s` with `∂ s + s ∂ = id + projH`, and proves
that `Finite (SingCohomology X p)` implies `Finite (H_p)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open HopfInvariantOne.Specs.SingularCohomology

/-- Mod-2 singular `p`-cycles `Z_p(X) ⊆ C_p(X)`. -/
noncomputable def cyclesSub (X : Type) [TopologicalSpace X] :
    (p : ℕ) → Submodule (ZMod 2) (SingChain X p)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (boundary X m)

/-- Mod-2 singular `p`-boundaries `B_p(X) = im(∂_p) ⊆ C_p(X)`. -/
noncomputable def boundariesSub (X : Type) [TopologicalSpace X] (p : ℕ) :
    Submodule (ZMod 2) (SingChain X p) :=
  LinearMap.range (boundary X p)

lemma boundariesSub_le_cyclesSub (X : Type) [TopologicalSpace X] (p : ℕ) :
    boundariesSub X p ≤ cyclesSub X p := by
  cases p with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨y, rfl⟩
    change boundary X m (boundary X (m + 1) y) = 0
    exact boundary_boundary X m y

/-- Chosen direct-sum complements `Z_p ⊕ D_p = C_p` and `B_p ⊕ H_p = Z_p` over `ZMod 2`. -/
structure ChainSplit (X : Type) [TopologicalSpace X] where
  D : (p : ℕ) → Submodule (ZMod 2) (SingChain X p)
  hZD : ∀ p, IsCompl (cyclesSub X p) (D p)
  H : (p : ℕ) → Submodule (ZMod 2) (cyclesSub X p)
  hBH : ∀ p, IsCompl ((boundariesSub X p).comap (cyclesSub X p).subtype) (H p)

/-- Every topological space admits a `ChainSplit` over the field `ZMod 2`. -/
noncomputable def mkChainSplit (X : Type) [TopologicalSpace X] : ChainSplit X where
  D p := (Submodule.exists_isCompl (cyclesSub X p)).choose
  hZD p := (Submodule.exists_isCompl (cyclesSub X p)).choose_spec
  H p := (Submodule.exists_isCompl ((boundariesSub X p).comap (cyclesSub X p).subtype)).choose
  hBH p := (Submodule.exists_isCompl ((boundariesSub X p).comap (cyclesSub X p).subtype)).choose_spec

namespace ChainSplit

variable {X : Type} [TopologicalSpace X] (S : ChainSplit X)

/-- Projection `C_p → Z_p` along `D_p`. -/
noncomputable def projZ (p : ℕ) : SingChain X p →ₗ[ZMod 2] cyclesSub X p :=
  Submodule.linearProjOfIsCompl (cyclesSub X p) (S.D p) (S.hZD p)

/-- Projection `C_p → D_p` along `Z_p`. -/
noncomputable def projD (p : ℕ) : SingChain X p →ₗ[ZMod 2] S.D p :=
  Submodule.linearProjOfIsCompl (S.D p) (cyclesSub X p) (S.hZD p).symm

lemma projZ_add_projD (p : ℕ) (x : SingChain X p) :
    (S.projZ p x).1 + (S.projD p x).1 = x := by
  have hsup : x ∈ cyclesSub X p ⊔ S.D p := by rw [(S.hZD p).sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hsup with ⟨z, hz, d, hd, rfl⟩
  have hz1 : S.projZ p z = ⟨z, hz⟩ := Submodule.linearProjOfIsCompl_apply_left (S.hZD p) ⟨z, hz⟩
  have hz2 : S.projZ p d = 0 := Submodule.linearProjOfIsCompl_apply_right (S.hZD p) ⟨d, hd⟩
  have hd1 : S.projD p z = 0 := Submodule.linearProjOfIsCompl_apply_right (S.hZD p).symm ⟨z, hz⟩
  have hd2 : S.projD p d = ⟨d, hd⟩ := Submodule.linearProjOfIsCompl_apply_left (S.hZD p).symm ⟨d, hd⟩
  simp [hz1, hz2, hd1, hd2]

/-- Projection `Z_p → B'_p` along `H_p`. -/
noncomputable def projB' (p : ℕ) :
    cyclesSub X p →ₗ[ZMod 2] (boundariesSub X p).comap (cyclesSub X p).subtype :=
  Submodule.linearProjOfIsCompl _ (S.H p) (S.hBH p)

/-- Projection `Z_p → H_p` along `B'_p`. -/
noncomputable def projH' (p : ℕ) : cyclesSub X p →ₗ[ZMod 2] S.H p :=
  Submodule.linearProjOfIsCompl (S.H p) _ (S.hBH p).symm

lemma projB'_add_projH' (p : ℕ) (z : cyclesSub X p) :
    (S.projB' p z).1 + (S.projH' p z).1 = z := by
  have hsup : z ∈ (boundariesSub X p).comap (cyclesSub X p).subtype ⊔ S.H p := by
    rw [(S.hBH p).sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hsup with ⟨b, hb, h, hh, rfl⟩
  have hb1 : S.projB' p b = ⟨b, hb⟩ := Submodule.linearProjOfIsCompl_apply_left (S.hBH p) ⟨b, hb⟩
  have hb2 : S.projB' p h = 0 := Submodule.linearProjOfIsCompl_apply_right (S.hBH p) ⟨h, hh⟩
  have hh1 : S.projH' p b = 0 := Submodule.linearProjOfIsCompl_apply_right (S.hBH p).symm ⟨b, hb⟩
  have hh2 : S.projH' p h = ⟨h, hh⟩ := Submodule.linearProjOfIsCompl_apply_left (S.hBH p).symm ⟨h, hh⟩
  simp [hb1, hb2, hh1, hh2]

/-- Projection `C_p → H_p`. -/
noncomputable def toH (p : ℕ) : SingChain X p →ₗ[ZMod 2] S.H p :=
  (S.projH' p).comp (S.projZ p)

/-- Projection `C_p → C_p` onto the homology summand `H_p`. -/
noncomputable def projH (p : ℕ) : SingChain X p →ₗ[ZMod 2] SingChain X p :=
  (cyclesSub X p).subtype.comp ((S.H p).subtype.comp (S.toH p))

/-- Projection `C_p → C_p` onto the boundary summand `B_p`. -/
noncomputable def projB (p : ℕ) : SingChain X p →ₗ[ZMod 2] SingChain X p :=
  (cyclesSub X p).subtype.comp (((boundariesSub X p).comap (cyclesSub X p).subtype).subtype.comp
    ((S.projB' p).comp (S.projZ p)))

lemma projB_add_projH_add_projD (p : ℕ) (x : SingChain X p) :
    S.projB p x + S.projH p x + (S.projD p x).1 = x := by
  have h1 := congrArg Subtype.val (S.projB'_add_projH' p (S.projZ p x))
  simp only [Submodule.coe_add] at h1
  change (S.projB' p (S.projZ p x)).1.1 + (S.projH' p (S.projZ p x)).1.1 + (S.projD p x).1 = x
  rw [h1, S.projZ_add_projD]

lemma projB_mem_boundaries (p : ℕ) (x : SingChain X p) :
    S.projB p x ∈ boundariesSub X p :=
  (S.projB' p (S.projZ p x)).2

lemma toH_boundary (p : ℕ) (y : SingChain X (p + 1)) :
    S.toH p (boundary X p y) = 0 := by
  have hmemZ : boundary X p y ∈ cyclesSub X p :=
    boundariesSub_le_cyclesSub X p ⟨y, rfl⟩
  have hZ : S.projZ p (boundary X p y) = ⟨boundary X p y, hmemZ⟩ :=
    Submodule.linearProjOfIsCompl_apply_left (S.hZD p) ⟨boundary X p y, hmemZ⟩
  change S.projH' p (S.projZ p (boundary X p y)) = 0
  rw [hZ]
  exact Submodule.linearProjOfIsCompl_apply_right (S.hBH p).symm ⟨⟨boundary X p y, hmemZ⟩, ⟨y, rfl⟩⟩

lemma projB_boundary (p : ℕ) (y : SingChain X (p + 1)) :
    S.projB p (boundary X p y) = boundary X p y := by
  have hmemZ : boundary X p y ∈ cyclesSub X p :=
    boundariesSub_le_cyclesSub X p ⟨y, rfl⟩
  have hZ : S.projZ p (boundary X p y) = ⟨boundary X p y, hmemZ⟩ :=
    Submodule.linearProjOfIsCompl_apply_left (S.hZD p) ⟨boundary X p y, hmemZ⟩
  have hB : S.projB' p ⟨boundary X p y, hmemZ⟩ = ⟨⟨boundary X p y, hmemZ⟩, ⟨y, rfl⟩⟩ :=
    Submodule.linearProjOfIsCompl_apply_left (S.hBH p) ⟨⟨boundary X p y, hmemZ⟩, ⟨y, rfl⟩⟩
  change (S.projB' p (S.projZ p (boundary X p y))).1.1 = boundary X p y
  rw [hZ, hB]

lemma toH_of_H (p : ℕ) (h : S.H p) : S.toH p h.1.1 = h := by
  have hZ : S.projZ p h.1.1 = h.1 :=
    Submodule.linearProjOfIsCompl_apply_left (S.hZD p) h.1
  change S.projH' p (S.projZ p h.1.1) = h
  rw [hZ]
  exact Submodule.linearProjOfIsCompl_apply_left (S.hBH p).symm h

/-- Isomorphism `∂_p|_{D_{p+1}} : D_{p+1} ≃ₗ B_p`. -/
noncomputable def boundaryIso (p : ℕ) : S.D (p + 1) ≃ₗ[ZMod 2] boundariesSub X p :=
  LinearEquiv.ofBijective
    { toFun := fun d => ⟨boundary X p d.1, ⟨d.1, rfl⟩⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun r a => by apply Subtype.ext; simp }
    ⟨by
      intro a b hab
      have h0 : boundary X p (a.1 - b.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have hmemZ : a.1 - b.1 ∈ cyclesSub X (p + 1) := h0
      have hmemD : a.1 - b.1 ∈ S.D (p + 1) := (S.D (p + 1)).sub_mem a.2 b.2
      have hbot : a.1 - b.1 ∈ cyclesSub X (p + 1) ⊓ S.D (p + 1) := ⟨hmemZ, hmemD⟩
      rw [(S.hZD (p + 1)).inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
      exact Subtype.ext hbot,
     by
      rintro ⟨_, ⟨y, rfl⟩⟩
      refine ⟨S.projD (p + 1) y, ?_⟩
      apply Subtype.ext
      have hy := S.projZ_add_projD (p + 1) y
      have hz : boundary X p (S.projZ (p + 1) y).1 = 0 := (S.projZ (p + 1) y).2
      calc boundary X p (S.projD (p + 1) y).1
          = boundary X p (S.projZ (p + 1) y).1 + boundary X p (S.projD (p + 1) y).1 := by
            rw [hz, zero_add]
        _ = boundary X p ((S.projZ (p + 1) y).1 + (S.projD (p + 1) y).1) := (map_add _ _ _).symm
        _ = boundary X p y := by rw [hy]⟩

/-- Contracting chain homotopy `s_p : C_p → C_{p+1}`. -/
noncomputable def homotopy (p : ℕ) : SingChain X p →ₗ[ZMod 2] SingChain X (p + 1) where
  toFun x := ((S.boundaryIso p).symm ⟨S.projB p x, S.projB_mem_boundaries p x⟩).1
  map_add' x y := by
    dsimp only
    have h : (⟨S.projB p (x + y), S.projB_mem_boundaries p (x + y)⟩ : boundariesSub X p) =
        ⟨S.projB p x, S.projB_mem_boundaries p x⟩ + ⟨S.projB p y, S.projB_mem_boundaries p y⟩ := by
      apply Subtype.ext; simp
    rw [h, map_add, Submodule.coe_add]
  map_smul' r x := by
    dsimp only
    have h : (⟨S.projB p (r • x), S.projB_mem_boundaries p (r • x)⟩ : boundariesSub X p) =
        r • ⟨S.projB p x, S.projB_mem_boundaries p x⟩ := by
      apply Subtype.ext; simp
    rw [h, map_smul]; rfl

lemma boundary_homotopy (p : ℕ) (x : SingChain X p) :
    boundary X p (S.homotopy p x) = S.projB p x := by
  have h := (S.boundaryIso p).apply_symm_apply ⟨S.projB p x, S.projB_mem_boundaries p x⟩
  exact congrArg Subtype.val h

lemma homotopy_boundary (p : ℕ) (y : SingChain X (p + 1)) :
    S.homotopy p (boundary X p y) = (S.projD (p + 1) y).1 := by
  have h : (⟨S.projB p (boundary X p y), S.projB_mem_boundaries p (boundary X p y)⟩ : boundariesSub X p) =
      S.boundaryIso p (S.projD (p + 1) y) := by
    apply Subtype.ext
    dsimp only
    rw [S.projB_boundary]
    have hy := S.projZ_add_projD (p + 1) y
    have hz : boundary X p (S.projZ (p + 1) y).1 = 0 := (S.projZ (p + 1) y).2
    change boundary X p y = boundary X p (S.projD (p + 1) y).1
    conv_lhs => rw [← hy, map_add, hz, zero_add]
  change ((S.boundaryIso p).symm _).1 = _
  rw [h, LinearEquiv.symm_apply_apply]

lemma boundary_homotopy_zero (x : SingChain X 0) :
    boundary X 0 (S.homotopy 0 x) = x + S.projH 0 x := by
  rw [S.boundary_homotopy]
  have hD0 : S.projD 0 x = 0 := by
    have hbot : S.D 0 = ⊥ := by
      have h := (S.hZD 0).inf_eq_bot
      simpa [cyclesSub] using h
    apply Subtype.ext
    have hmem : (S.projD 0 x).1 ∈ (⊥ : Submodule (ZMod 2) (SingChain X 0)) := hbot ▸ (S.projD 0 x).2
    simpa using hmem
  have hsum := S.projB_add_projH_add_projD 0 x
  rw [hD0, Submodule.coe_zero, add_zero] at hsum
  calc S.projB 0 x
      = S.projB 0 x + (S.projH 0 x + S.projH 0 x) := by rw [add_self_eq_zero_mod2, add_zero]
    _ = (S.projB 0 x + S.projH 0 x) + S.projH 0 x := (add_assoc _ _ _).symm
    _ = x + S.projH 0 x := by rw [hsum]

lemma boundary_homotopy_succ (m : ℕ) (x : SingChain X (m + 1)) :
    boundary X (m + 1) (S.homotopy (m + 1) x) + S.homotopy m (boundary X m x) =
      x + S.projH (m + 1) x := by
  rw [S.boundary_homotopy, S.homotopy_boundary]
  have hsum := S.projB_add_projH_add_projD (m + 1) x
  calc S.projB (m + 1) x + (S.projD (m + 1) x).1
      = S.projB (m + 1) x + (S.projH (m + 1) x + S.projH (m + 1) x) + (S.projD (m + 1) x).1 := by
        rw [add_self_eq_zero_mod2, add_zero]
    _ = (S.projB (m + 1) x + S.projH (m + 1) x + (S.projD (m + 1) x).1) + S.projH (m + 1) x := by
        abel
    _ = x + S.projH (m + 1) x := by rw [hsum]

/-! ### Finiteness of `H_p` from `Finite (SingCohomology X p)` -/

/-- Cocycle associated to a linear functional `f : H_p → ℤ₂`. -/
noncomputable def cocycleOfDual (p : ℕ) (f : S.H p →ₗ[ZMod 2] ZMod 2) :
    LinearMap.ker (coboundary X p) :=
  ⟨fun σ => f (S.toH p (Finsupp.single σ 1)), by
    change coboundary X p (fun σ => f (S.toH p (Finsupp.single σ 1))) = 0
    ext τ
    change ∑ i : Fin (p + 2), f (S.toH p (Finsupp.single (τ.comp (faceMap i)) 1)) = 0
    rw [← map_sum, ← map_sum, ← boundary_single, S.toH_boundary, map_zero]⟩

lemma evalCochain_cocycleOfDual (p : ℕ) (f : S.H p →ₗ[ZMod 2] ZMod 2) (c : SingChain X p) :
    evalCochain p (S.cocycleOfDual p f).1 c = f (S.toH p c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle σ r =>
    rw [← Finsupp.smul_single_one σ r]
    simp only [map_smul, evalCochain_single, cocycleOfDual]

lemma finite_H_of_finite_cohom (p : ℕ) [Finite (SingCohomology X p)] :
    Finite (S.H p) := by
  have hinjDual : Function.Injective (fun f : S.H p →ₗ[ZMod 2] ZMod 2 =>
      toCohomologyClass p (S.cocycleOfDual p f)) := by
    intro f₁ f₂ hEq
    dsimp only at hEq
    have hdiff : toCohomologyClass p (S.cocycleOfDual p (f₁ - f₂)) = 0 := by
      have hsub : S.cocycleOfDual p (f₁ - f₂) = S.cocycleOfDual p f₁ - S.cocycleOfDual p f₂ := by
        apply Subtype.ext; ext σ; simp [cocycleOfDual]
      rw [hsub, map_sub, hEq, sub_self]
    ext h
    have heval : evalCochain p (S.cocycleOfDual p (f₁ - f₂)).1 h.1.1 = 0 := by
      cases p with
      | zero =>
        have h0 : S.cocycleOfDual 0 (f₁ - f₂) = 0 := by
          simpa [toCohomologyClass] using hdiff
        rw [h0]; simp
      | succ m =>
        change Submodule.Quotient.mk (S.cocycleOfDual (m + 1) (f₁ - f₂)) = 0 at hdiff
        rw [Submodule.Quotient.mk_eq_zero] at hdiff
        rcases hdiff with ⟨β, hβ⟩
        have hβ' : coboundary X m β = (S.cocycleOfDual (m + 1) (f₁ - f₂)).1 :=
          congrArg Subtype.val hβ
        rw [← hβ', evalCochain_coboundary]
        have hcycle : boundary X m h.1.1 = 0 := h.1.2
        rw [hcycle, map_zero]
    rw [S.evalCochain_cocycleOfDual, S.toH_of_H] at heval
    exact sub_eq_zero.mp heval
  haveI : Finite (S.H p →ₗ[ZMod 2] ZMod 2) := Finite.of_injective _ hinjDual
  refine Finite.of_injective (fun (h : S.H p) (f : S.H p →ₗ[ZMod 2] ZMod 2) => f h) ?_
  intro h₁ h₂ hEq
  by_contra hne
  have hsub : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {h₁ - h₂})
  let q := Submodule.linearProjOfIsCompl (Submodule.span (ZMod 2) {h₁ - h₂}) K hK
  let coord : Submodule.span (ZMod 2) {h₁ - h₂} →ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (S.H p) (h₁ - h₂) hsub).symm.toLinearMap
  let f : S.H p →ₗ[ZMod 2] ZMod 2 := coord.comp q
  have hf : f (h₁ - h₂) = 1 := by
    change coord (q (h₁ - h₂)) = 1
    have hmem : h₁ - h₂ ∈ Submodule.span (ZMod 2) {h₁ - h₂} := Submodule.subset_span rfl
    have hq : q (h₁ - h₂) = ⟨h₁ - h₂, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hK ⟨h₁ - h₂, hmem⟩
    rw [hq]
    have h1 : (⟨h₁ - h₂, hmem⟩ : Submodule.span (ZMod 2) {h₁ - h₂}) =
        LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (S.H p) (h₁ - h₂) hsub 1 := by
      apply Subtype.ext; simp
    rw [h1]
    exact (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (S.H p) (h₁ - h₂) hsub).symm_apply_apply 1
  have hf0 : f (h₁ - h₂) = 0 := by
    have hEqf : f h₁ = f h₂ := congrFun hEq f
    rw [map_sub, hEqf, sub_self]
  exact one_ne_zero (hf.symm.trans hf0)

end ChainSplit

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

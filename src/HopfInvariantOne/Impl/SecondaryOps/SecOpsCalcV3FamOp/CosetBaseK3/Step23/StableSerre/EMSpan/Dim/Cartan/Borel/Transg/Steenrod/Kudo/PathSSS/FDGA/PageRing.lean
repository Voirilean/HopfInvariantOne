import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps

/-!
# Bigraded Page Algebras `E_r` and Homology Transition `next_r`

Packages `filtPage A r p q` into the direct sum `PageAlg A r = ⨁_{p,q} E_r^{p,q}` with:
- commutative `ℤ₂`-algebra structure (for `r ≥ 2`, using `w.e2_comm`),
- `DirectSum.Decomposition` into bidegree pieces `pagePiece A r p q`,
- differential `pageDiff A r hr` satisfying `d_r² = 0` and the Leibniz rule,
- homology projection `pageNext A r hr : ker(d_r) → PageAlg A (r + 1)` realizing
  `E_{r+1} ≅ H(E_r, d_r)` as bigraded algebras.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageRing

open scoped Classical BigOperators
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps

noncomputable section

/-- The total `r`-th page `E_r = ⨁_{p,q} E_r^{p,q}` of a `BoundedFilteredMod2DGA`. -/
abbrev PageAlg (A : BoundedFilteredMod2DGA) (r : ℕ) : Type :=
  DirectSum (ℕ × ℕ) (fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2)

/-- Canonical inclusion `E_r^{p,q} →ₗ[ℤ₂] PageAlg A r`. -/
def pageOf (A : BoundedFilteredMod2DGA) (r p q : ℕ) :
    filtPage A r p q →ₗ[ZMod 2] PageAlg A r :=
  DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2) (p, q)

lemma pageOf_eq_of (A : BoundedFilteredMod2DGA) (r p q : ℕ) (u : filtPage A r p q) :
    pageOf A r p q u = DirectSum.of (fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2) (p, q) u := rfl

lemma pageOf_apply_same (A : BoundedFilteredMod2DGA) (r p q : ℕ) (u : filtPage A r p q) :
    (pageOf A r p q u) (p, q) = u := by
  simp [pageOf]

lemma pageOf_apply_ne (A : BoundedFilteredMod2DGA) (r p₁ q₁ p₂ q₂ : ℕ)
    (h : (p₂, q₂) ≠ (p₁, q₁)) (u : filtPage A r p₁ q₁) :
    (pageOf A r p₁ q₁ u) (p₂, q₂) = 0 := by
  exact DirectSum.of_eq_of_ne (β := fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2)
    (p₁, q₁) (p₂, q₂) u h.symm

lemma pageOf_filtPageCast (A : BoundedFilteredMod2DGA) {r p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (u : filtPage A r p₁ q₁) :
    pageOf A r p₂ q₂ (filtPageCast A hp hq u) = pageOf A r p₁ q₁ u := by
  subst hp; subst hq; rfl

lemma pageOf_injective (A : BoundedFilteredMod2DGA) (r p q : ℕ) :
    Function.Injective (pageOf A r p q) := by
  intro u v huv
  have h := congrArg (fun x : PageAlg A r => x (p, q)) huv
  simpa [pageOf_apply_same] using h

lemma pageAlg_eq_sum_support (A : BoundedFilteredMod2DGA) (r : ℕ) (x : PageAlg A r) :
    x = ∑ pq ∈ x.support, pageOf A r pq.1 pq.2 (x pq) := by
  ext ⟨p, q⟩
  rw [DFinsupp.finset_sum_apply]
  by_cases hmem : (p, q) ∈ x.support
  · rw [Finset.sum_eq_single (p, q)]
    · exact (pageOf_apply_same A r p q (x (p, q))).symm
    · intro pq _ hne
      exact pageOf_apply_ne A r pq.1 pq.2 p q (Ne.symm hne) (x pq)
    · intro habs; exact absurd hmem habs
  · have hx0 : x (p, q) = 0 := DFinsupp.not_mem_support_iff.mp hmem
    rw [hx0, Finset.sum_eq_zero]
    intro pq hpq
    have hne : (p, q) ≠ pq := fun heq => hmem (heq ▸ hpq)
    exact pageOf_apply_ne A r pq.1 pq.2 p q hne (x pq)

/-- Unit element `1 ∈ PageAlg A r`. -/
def pageOne (A : BoundedFilteredMod2DGA) (r : ℕ) : PageAlg A r :=
  pageOf A r 0 0 (filtPageOne A r)

/-- Bigraded multiplication on `PageAlg A r` (`r ≥ 1`). -/
def pageMul (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) :
    PageAlg A r →ₗ[ZMod 2] PageAlg A r →ₗ[ZMod 2] PageAlg A r :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (PageAlg A r →ₗ[ZMod 2] PageAlg A r) fun pq₁ =>
    { toFun := fun u =>
        DirectSum.toModule (ZMod 2) (ℕ × ℕ) (PageAlg A r) fun pq₂ =>
          (pageOf A r (pq₁.1 + pq₂.1) (pq₁.2 + pq₂.2)).comp
            (filtMul A r hr pq₁.1 pq₁.2 pq₂.1 pq₂.2 u)
      map_add' := fun u₁ u₂ => by
        apply DirectSum.linearMap_ext; intro pq₂; ext v; simp [map_add]
      map_smul' := fun c u => by
        apply DirectSum.linearMap_ext; intro pq₂; ext v; simp [map_smul] }

lemma pageMul_of_of (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (p₁ q₁ p₂ q₂ : ℕ) (u : filtPage A r p₁ q₁) (v : filtPage A r p₂ q₂) :
    pageMul A r hr (pageOf A r p₁ q₁ u) (pageOf A r p₂ q₂ v) =
      pageOf A r (p₁ + p₂) (q₁ + q₂) (filtMul A r hr p₁ q₁ p₂ q₂ u v) := by
  simp [pageMul, pageOf]

lemma pageMul_one_left (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (x : PageAlg A r) :
    pageMul A r hr (pageOne A r) x = x := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p, q⟩ u => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy])
  change pageMul A r hr (pageOf A r 0 0 (filtPageOne A r)) (pageOf A r p q u) = pageOf A r p q u
  rw [pageMul_of_of, filtMul_one_left, pageOf_filtPageCast]

lemma pageMul_one_right (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (x : PageAlg A r) :
    pageMul A r hr x (pageOne A r) = x := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p, q⟩ u => ?_) (fun x y hx hy => by
    rw [map_add, LinearMap.add_apply, hx, hy])
  change pageMul A r hr (pageOf A r p q u) (pageOf A r 0 0 (filtPageOne A r)) = pageOf A r p q u
  rw [pageMul_of_of, filtMul_one_right, pageOf_filtPageCast]

lemma pageMul_assoc (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x y z : PageAlg A r) :
    pageMul A r hr (pageMul A r hr x y) z = pageMul A r hr x (pageMul A r hr y z) := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p₁, q₁⟩ u => ?_) (fun x₁ x₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2])
  refine DirectSum.induction_on y (by simp) (fun ⟨p₂, q₂⟩ v => ?_) (fun y₁ y₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2])
  refine DirectSum.induction_on z (by simp) (fun ⟨p₃, q₃⟩ w => ?_) (fun z₁ z₂ h1 h2 => by
    simp only [map_add, h1, h2])
  change pageMul A r hr (pageMul A r hr (pageOf A r p₁ q₁ u) (pageOf A r p₂ q₂ v)) (pageOf A r p₃ q₃ w) =
    pageMul A r hr (pageOf A r p₁ q₁ u) (pageMul A r hr (pageOf A r p₂ q₂ v) (pageOf A r p₃ q₃ w))
  rw [pageMul_of_of, pageMul_of_of, pageMul_of_of, pageMul_of_of, filtMul_assoc, pageOf_filtPageCast]

lemma pageMul_comm (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (hr : 2 ≤ r) (x y : PageAlg A r) :
    pageMul A r (by omega) x y = pageMul A r (by omega) y x := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p₁, q₁⟩ u => ?_) (fun x₁ x₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2])
  refine DirectSum.induction_on y (by simp) (fun ⟨p₂, q₂⟩ v => ?_) (fun y₁ y₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2])
  change pageMul A r (by omega) (pageOf A r p₁ q₁ u) (pageOf A r p₂ q₂ v) =
    pageMul A r (by omega) (pageOf A r p₂ q₂ v) (pageOf A r p₁ q₁ u)
  rw [pageMul_of_of, pageMul_of_of, filtMul_comm A he2_comm r hr, pageOf_filtPageCast]

/-- `CommRing` instance on `PageAlg A r` for `r ≥ 2` given `E_2`-commutativity. -/
def pageCommRing (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (hr : 2 ≤ r) : CommRing (PageAlg A r) :=
  { (inferInstance : AddCommGroup (PageAlg A r)) with
    one := pageOne A r
    mul := fun x y => pageMul A r (by omega) x y
    mul_assoc := pageMul_assoc A r (by omega)
    one_mul := pageMul_one_left A r (by omega)
    mul_one := pageMul_one_right A r (by omega)
    left_distrib := fun x y z => map_add (pageMul A r (by omega) x) y z
    right_distrib := fun x y z => by
      change (pageMul A r (by omega) (x + y)) z = _
      rw [map_add, LinearMap.add_apply]; rfl
    zero_mul := fun x => by
      change (pageMul A r (by omega) 0) x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero (pageMul A r (by omega) x)
    mul_comm := pageMul_comm A he2_comm r hr }

/-- `Algebra (ZMod 2)` instance on `PageAlg A r` for `r ≥ 2` given `E_2`-commutativity. -/
def pageAlgebra (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (hr : 2 ≤ r) :
    letI := pageCommRing A he2_comm r hr
    Algebra (ZMod 2) (PageAlg A r) :=
  letI := pageCommRing A he2_comm r hr
  Algebra.ofModule
    (fun c x y => by
      change pageMul A r (by omega) (c • x) y = c • pageMul A r (by omega) x y
      rw [map_smul, LinearMap.smul_apply])
    (fun c x y => by
      change pageMul A r (by omega) x (c • y) = c • pageMul A r (by omega) x y
      rw [map_smul])

/-! ## Bidegree Pieces and Direct-Sum Decomposition -/

/-- Bidegree `(p, q)` submodule of `PageAlg A r`. -/
def pagePiece (A : BoundedFilteredMod2DGA) (r p q : ℕ) : Submodule (ZMod 2) (PageAlg A r) :=
  LinearMap.range (pageOf A r p q)

lemma pageOf_mem_pagePiece (A : BoundedFilteredMod2DGA) (r p q : ℕ) (u : filtPage A r p q) :
    pageOf A r p q u ∈ pagePiece A r p q :=
  ⟨u, rfl⟩

lemma pageOne_mem_pagePiece (A : BoundedFilteredMod2DGA) (r : ℕ) :
    pageOne A r ∈ pagePiece A r 0 0 :=
  pageOf_mem_pagePiece A r 0 0 (filtPageOne A r)

lemma pageMul_mem_pagePiece (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (p₁ q₁ p₂ q₂ : ℕ) {x y : PageAlg A r}
    (hx : x ∈ pagePiece A r p₁ q₁) (hy : y ∈ pagePiece A r p₂ q₂) :
    pageMul A r hr x y ∈ pagePiece A r (p₁ + p₂) (q₁ + q₂) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  rw [pageMul_of_of]
  exact pageOf_mem_pagePiece A r _ _ _

/-- Direct-sum decomposition of `PageAlg A r` into its bidegree pieces `pagePiece A r p q`. -/
def pageDecomp (A : BoundedFilteredMod2DGA) (r : ℕ) :
    DirectSum.Decomposition (fun pq : ℕ × ℕ => pagePiece A r pq.1 pq.2) :=
  let M : ℕ × ℕ → Submodule (ZMod 2) (PageAlg A r) := fun pq => pagePiece A r pq.1 pq.2
  let f : PageAlg A r →ₗ[ZMod 2] DirectSum (ℕ × ℕ) (fun pq => M pq) :=
    DirectSum.toModule (ZMod 2) (ℕ × ℕ) (DirectSum (ℕ × ℕ) (fun pq => M pq)) fun pq =>
      (DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq => M pq) pq).comp
        (LinearMap.rangeRestrict (pageOf A r pq.1 pq.2))
  let g : DirectSum (ℕ × ℕ) (fun pq => M pq) →ₗ[ZMod 2] PageAlg A r :=
    DirectSum.coeLinearMap M
  have hleft : g.comp f = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro ⟨p, q⟩
    apply LinearMap.ext
    intro u
    change g (f (pageOf A r p q u)) = pageOf A r p q u
    have h1 : f (pageOf A r p q u) =
        DirectSum.of (fun pq => M pq) (p, q) ⟨pageOf A r p q u, ⟨u, rfl⟩⟩ := by
      change DirectSum.toModule (ZMod 2) (ℕ × ℕ) (DirectSum (ℕ × ℕ) (fun pq => M pq)) _
        (DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2) (p, q) u) = _
      rw [DirectSum.toModule_lof]
      rfl
    rw [h1]
    exact DirectSum.coeLinearMap_of M (p, q) ⟨pageOf A r p q u, ⟨u, rfl⟩⟩
  have hright : f.comp g = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro ⟨p, q⟩
    apply LinearMap.ext
    rintro ⟨v, ⟨u, hu⟩⟩
    subst hu
    change f (g (DirectSum.of (fun pq => M pq) (p, q) ⟨pageOf A r p q u, ⟨u, rfl⟩⟩)) = _
    rw [DirectSum.coeLinearMap_of]
    change DirectSum.toModule (ZMod 2) (ℕ × ℕ) (DirectSum (ℕ × ℕ) (fun pq => M pq)) _
      (DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq : ℕ × ℕ => filtPage A r pq.1 pq.2) (p, q) u) = _
    rw [DirectSum.toModule_lof]
    rfl
  { decompose' := f
    left_inv := fun x => LinearMap.congr_fun hleft x
    right_inv := fun y => LinearMap.congr_fun hright y }

/-! ## Differential `d_r` on `PageAlg A r` -/

/-- Differential `d_r : PageAlg A r →ₗ[ℤ₂] PageAlg A r` (`r ≥ 1`). -/
def pageDiff (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) :
    PageAlg A r →ₗ[ZMod 2] PageAlg A r :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (PageAlg A r) fun pq =>
    if hq : r ≤ pq.2 + 1 then
      (pageOf A r (pq.1 + r) (pq.2 + 1 - r)).comp (filtDiff A r hr pq.1 pq.2 hq)
    else 0

lemma pageDiff_of (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (p q : ℕ) (u : filtPage A r p q) :
    pageDiff A r hr (pageOf A r p q u) =
      if hq : r ≤ q + 1 then
        pageOf A r (p + r) (q + 1 - r) (filtDiff A r hr p q hq u)
      else 0 := by
  unfold pageDiff pageOf
  rw [DirectSum.toModule_lof]
  split_ifs with hq <;> rfl

lemma pageDiff_sq (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (x : PageAlg A r) :
    pageDiff A r hr (pageDiff A r hr x) = 0 := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p, q⟩ u => ?_) (fun x y hx hy => by
    rw [map_add, map_add, hx, hy, add_zero])
  change pageDiff A r hr (pageDiff A r hr (pageOf A r p q u)) = 0
  rw [pageDiff_of]
  split_ifs with h1
  · rw [pageDiff_of]
    split_ifs with h2
    · rw [filtDiff_sq, map_zero]
    · rfl
  · rw [map_zero]

lemma pageDiff_leibniz (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (x y : PageAlg A r) :
    pageDiff A r hr (pageMul A r hr x y) =
      pageMul A r hr (pageDiff A r hr x) y + pageMul A r hr x (pageDiff A r hr y) := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p₁, q₁⟩ u => ?_) (fun x₁ x₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2]
    abel)
  refine DirectSum.induction_on y (by simp) (fun ⟨p₂, q₂⟩ v => ?_) (fun y₁ y₂ h1 h2 => by
    simp only [map_add, LinearMap.add_apply, h1, h2]
    abel)
  change pageDiff A r hr (pageMul A r hr (pageOf A r p₁ q₁ u) (pageOf A r p₂ q₂ v)) =
    pageMul A r hr (pageDiff A r hr (pageOf A r p₁ q₁ u)) (pageOf A r p₂ q₂ v) +
    pageMul A r hr (pageOf A r p₁ q₁ u) (pageDiff A r hr (pageOf A r p₂ q₂ v))
  rw [pageMul_of_of, pageDiff_of, pageDiff_of, pageDiff_of]
  by_cases hq : r ≤ q₁ + q₂ + 1
  · rw [dif_pos hq, filtDiff_mul A r hr p₁ q₁ p₂ q₂ hq u v, map_add]
    congr 1
    · split_ifs with h1
      · rw [pageOf_filtPageCast, pageMul_of_of]
      · simp
    · split_ifs with h2
      · rw [pageOf_filtPageCast, pageMul_of_of]
      · simp
  · have h1 : ¬ (r ≤ q₁ + 1) := by omega
    have h2 : ¬ (r ≤ q₂ + 1) := by omega
    rw [dif_neg hq, dif_neg h1, dif_neg h2]
    simp

lemma pageDiff_mem (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    {x : PageAlg A r} (hx : x ∈ pagePiece A r p q) :
    if r ≤ q + 1 then pageDiff A r hr x ∈ pagePiece A r (p + r) (q + 1 - r)
    else pageDiff A r hr x = 0 := by
  rcases hx with ⟨u, rfl⟩
  rw [pageDiff_of]
  split_ifs with hq
  · exact pageOf_mem_pagePiece A r _ _ _
  · rfl

lemma pageDiff_apply_coord (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : PageAlg A r) (p q : ℕ) (hq : r ≤ q + 1) :
    (pageDiff A r hr x) (p + r, q + 1 - r) = filtDiff A r hr p q hq (x (p, q)) := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p', q'⟩ u => ?_) (fun x y hx hy => by
    simp only [map_add, DirectSum.add_apply, hx, hy])
  change (pageDiff A r hr (pageOf A r p' q' u)) (p + r, q + 1 - r) =
    filtDiff A r hr p q hq ((pageOf A r p' q' u) (p, q))
  rw [pageDiff_of]
  by_cases heq : (p', q') = (p, q)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [dif_pos hq, pageOf_apply_same, pageOf_apply_same]
  · rw [pageOf_apply_ne A r p' q' p q (Ne.symm heq), map_zero]
    split_ifs with hq'
    · apply pageOf_apply_ne A r (p' + r) (q' + 1 - r) (p + r) (q + 1 - r)
      intro hpair
      rcases Prod.mk.inj hpair with ⟨hp, hq_eq⟩
      apply heq; ext <;> omega
    · rfl

lemma pageDiff_apply_of_lt (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : PageAlg A r) (p q : ℕ) (hpr : p < r) :
    (pageDiff A r hr x) (p, q) = 0 := by
  refine DirectSum.induction_on x (by simp) (fun ⟨p', q'⟩ u => ?_) (fun x y hx hy => by
    simp only [map_add, DirectSum.add_apply, hx, hy, add_zero])
  change (pageDiff A r hr (pageOf A r p' q' u)) (p, q) = 0
  rw [pageDiff_of]
  split_ifs with hq'
  · apply pageOf_apply_ne A r (p' + r) (q' + 1 - r) p q
    intro hpair
    rcases Prod.mk.inj hpair with ⟨hp, _⟩
    omega
  · rfl

lemma pageDiff_eq_zero_coord (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : PageAlg A r) (hx : pageDiff A r hr x = 0) (p q : ℕ) (hq : r ≤ q + 1) :
    filtDiff A r hr p q hq (x (p, q)) = 0 := by
  rw [← pageDiff_apply_coord A r hr x p q hq, hx]
  rfl

lemma pageDiff_one (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) :
    pageDiff A r hr (pageOne A r) = 0 := by
  rw [pageOne, pageDiff_of]
  split_ifs with hq
  · rw [filtPageOne, filtDiff_mk]
    have hz : filtZDiff A r 0 0 hq ⟨A.one, by rw [A.filt_zero]; trivial, by
        rw [A.d_one]; exact (A.filt _ _).zero_mem⟩ = 0 := by
      apply Subtype.ext
      change cochainCastDGA A _ (A.d 0 A.one) = 0
      rw [A.d_one, map_zero]
    rw [hz, map_zero, map_zero]
  · rfl

/-! ## Homology Transition `pageNext : ker(d_r) → PageAlg A (r + 1)` -/

/-- Homology projection `ker(d_r) → PageAlg A (r + 1)` (`r ≥ 1`). -/
def pageNext (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : { z : PageAlg A r // pageDiff A r hr z = 0 }) : PageAlg A (r + 1) :=
  ∑ pq ∈ x.1.support,
    pageOf A (r + 1) pq.1 pq.2
      (filtNextPiece A r hr pq.1 pq.2 (x.1 pq) (pageDiff_eq_zero_coord A r hr x.1 x.2 pq.1 pq.2))

lemma pageNext_apply (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : { z : PageAlg A r // pageDiff A r hr z = 0 }) (p q : ℕ) :
    (pageNext A r hr x) (p, q) =
      filtNextPiece A r hr p q (x.1 (p, q)) (pageDiff_eq_zero_coord A r hr x.1 x.2 p q) := by
  unfold pageNext
  rw [DFinsupp.finset_sum_apply]
  by_cases hmem : (p, q) ∈ x.1.support
  · rw [Finset.sum_eq_single (p, q)]
    · exact pageOf_apply_same A (r + 1) p q _
    · intro pq _ hne
      exact pageOf_apply_ne A (r + 1) pq.1 pq.2 p q (Ne.symm hne) _
    · intro habs; exact absurd hmem habs
  · have hx0 : x.1 (p, q) = 0 := DFinsupp.not_mem_support_iff.mp hmem
    rw [Finset.sum_eq_zero]
    · symm
      have h0 : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq 0 = 0 := fun _ => map_zero _
      have heq : filtNextPiece A r hr p q (x.1 (p, q))
          (pageDiff_eq_zero_coord A r hr x.1 x.2 p q) =
          filtNextPiece A r hr p q 0 h0 := by
        congr 1
      rw [heq, filtNextPiece_zero]
    · intro pq hpq
      have hne : (p, q) ≠ pq := fun heq => hmem (heq ▸ hpq)
      exact pageOf_apply_ne A (r + 1) pq.1 pq.2 p q hne _

lemma pageNext_of (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (p q : ℕ) (u : filtPage A r p q) (hu : pageDiff A r hr (pageOf A r p q u) = 0) :
    pageNext A r hr ⟨pageOf A r p q u, hu⟩ =
      pageOf A (r + 1) p q (filtNextPiece A r hr p q u (fun hq => by
        have h := pageDiff_eq_zero_coord A r hr _ hu p q hq
        simpa [pageOf_apply_same] using h)) := by
  ext ⟨p', q'⟩
  rw [pageNext_apply]
  by_cases heq : (p', q') = (p, q)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [pageOf_apply_same A (r + 1) p' q']
    congr 1
    exact pageOf_apply_same A r p' q' u
  · rw [pageOf_apply_ne A (r + 1) p q p' q' heq]
    have h0 : (pageOf A r p q u) (p', q') = 0 := pageOf_apply_ne A r p q p' q' heq u
    have h0' : ∀ hq : r ≤ q' + 1, filtDiff A r hr p' q' hq 0 = 0 := fun _ => map_zero _
    have : filtNextPiece A r hr p' q' ((pageOf A r p q u) (p', q'))
        (pageDiff_eq_zero_coord A r hr _ hu p' q') = filtNextPiece A r hr p' q' 0 h0' := by
      congr 1
    rw [this, filtNextPiece_zero]

lemma pageNext_add (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x y : { z : PageAlg A r // pageDiff A r hr z = 0 }) :
    pageNext A r hr ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩ =
      pageNext A r hr x + pageNext A r hr y := by
  ext ⟨p, q⟩
  rw [DFinsupp.add_apply, pageNext_apply, pageNext_apply, pageNext_apply]
  exact filtNextPiece_add A r hr p q (x.1 (p, q)) (y.1 (p, q)) _ _ _

lemma pageNext_one (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h1 : pageDiff A r hr (pageOne A r) = 0,
      pageNext A r hr ⟨pageOne A r, h1⟩ = pageOne A (r + 1) := by
  refine ⟨pageDiff_one A r hr, ?_⟩
  unfold pageOne
  rw [pageNext_of, filtNextPiece_one]

lemma pageNext_finset_sum (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    {ι : Type*} (s : Finset ι) (f : ι → PageAlg A r)
    (hf : ∀ i ∈ s, pageDiff A r hr (f i) = 0)
    (hsum : pageDiff A r hr (∑ i ∈ s, f i) = 0) :
    pageNext A r hr ⟨∑ i ∈ s, f i, hsum⟩ =
      ∑ i ∈ s.attach, pageNext A r hr ⟨f i.1, hf i.1 i.2⟩ := by
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨p, q⟩
    simp [pageNext_apply, filtNextPiece_zero]
  | @insert a s ha ih =>
    have hfa : pageDiff A r hr (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, pageDiff A r hr (f i) = 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_diff : pageDiff A r hr (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi => hfs i hi
    have hstep := pageNext_add A r hr ⟨f a, hfa⟩ ⟨∑ i ∈ s, f i, hs_diff⟩
    have hlhs : pageNext A r hr ⟨∑ i ∈ insert a s, f i, hsum⟩ =
        pageNext A r hr ⟨f a + ∑ i ∈ s, f i, by rw [map_add, hfa, hs_diff, add_zero]⟩ := by
      congr 1; apply Subtype.ext; exact Finset.sum_insert ha
    rw [hlhs, hstep, ih hfs hs_diff]
    rw [Finset.attach_insert, Finset.sum_insert]
    · congr 1
      symm
      exact Finset.sum_image
        (f := fun x : {i // i ∈ insert a s} => pageNext A r hr ⟨f x.1, hf x.1 x.2⟩)
        (fun x _ y _ hxy => Subtype.ext (congrArg (fun z : {i // i ∈ insert a s} => z.1) hxy))
    · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro ⟨b, hb, heq⟩
      have hba : b = a := congrArg Subtype.val heq
      exact ha (hba ▸ hb)

lemma pageNext_mul (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x y : { z : PageAlg A r // pageDiff A r hr z = 0 }) :
    ∃ hm : pageDiff A r hr (pageMul A r hr x.1 y.1) = 0,
      pageNext A r hr ⟨pageMul A r hr x.1 y.1, hm⟩ =
        pageMul A (r + 1) (by omega) (pageNext A r hr x) (pageNext A r hr y) := by
  have hm : pageDiff A r hr (pageMul A r hr x.1 y.1) = 0 := by
    rw [pageDiff_leibniz, x.2, y.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  refine ⟨hm, ?_⟩
  have hx_sum := pageAlg_eq_sum_support A r x.1
  have hy_sum := pageAlg_eq_sum_support A r y.1
  have hcoord_x : ∀ pq ∈ x.1.support, pageDiff A r hr (pageOf A r pq.1 pq.2 (x.1 pq)) = 0 := by
    intro pq _
    rw [pageDiff_of]
    split_ifs with hq
    · rw [pageDiff_eq_zero_coord A r hr x.1 x.2 pq.1 pq.2 hq, map_zero]
    · rfl
  have hcoord_y : ∀ pq ∈ y.1.support, pageDiff A r hr (pageOf A r pq.1 pq.2 (y.1 pq)) = 0 := by
    intro pq _
    rw [pageDiff_of]
    split_ifs with hq
    · rw [pageDiff_eq_zero_coord A r hr y.1 y.2 pq.1 pq.2 hq, map_zero]
    · rfl
  have hprod_eq : pageMul A r hr x.1 y.1 =
      ∑ p12 ∈ x.1.support ×ˢ y.1.support,
        pageMul A r hr (pageOf A r p12.1.1 p12.1.2 (x.1 p12.1))
          (pageOf A r p12.2.1 p12.2.2 (y.1 p12.2)) := by
    conv_lhs => rw [hx_sum, hy_sum]
    rw [map_sum, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun pq₂ _ => ?_
    rw [map_sum, LinearMap.sum_apply]
  have hterm_diff : ∀ p12 ∈ x.1.support ×ˢ y.1.support,
      pageDiff A r hr (pageMul A r hr (pageOf A r p12.1.1 p12.1.2 (x.1 p12.1))
        (pageOf A r p12.2.1 p12.2.2 (y.1 p12.2))) = 0 := by
    intro p12 hp12
    rcases Finset.mem_product.mp hp12 with ⟨h1, h2⟩
    rw [pageDiff_leibniz, hcoord_x _ h1, hcoord_y _ h2, map_zero, LinearMap.zero_apply,
      map_zero, add_zero]
  have hlhs : pageNext A r hr ⟨pageMul A r hr x.1 y.1, hm⟩ =
      ∑ p12 ∈ (x.1.support ×ˢ y.1.support).attach,
        pageNext A r hr ⟨pageMul A r hr (pageOf A r p12.1.1.1 p12.1.1.2 (x.1 p12.1.1))
          (pageOf A r p12.1.2.1 p12.1.2.2 (y.1 p12.1.2)), hterm_diff p12.1 p12.2⟩ := by
    have h1 : pageNext A r hr ⟨pageMul A r hr x.1 y.1, hm⟩ =
        pageNext A r hr ⟨∑ p12 ∈ x.1.support ×ˢ y.1.support,
          pageMul A r hr (pageOf A r p12.1.1 p12.1.2 (x.1 p12.1))
            (pageOf A r p12.2.1 p12.2.2 (y.1 p12.2)), hprod_eq ▸ hm⟩ := by
      congr 1; apply Subtype.ext; exact hprod_eq
    rw [h1]
    exact pageNext_finset_sum A r hr _ _ hterm_diff (hprod_eq ▸ hm)
  rw [hlhs]
  have hrhs : pageMul A (r + 1) (by omega) (pageNext A r hr x) (pageNext A r hr y) =
      ∑ p12 ∈ x.1.support ×ˢ y.1.support,
        pageOf A (r + 1) (p12.1.1 + p12.2.1) (p12.1.2 + p12.2.2)
          (filtMul A (r + 1) (by omega) p12.1.1 p12.1.2 p12.2.1 p12.2.2
            (filtNextPiece A r hr p12.1.1 p12.1.2 (x.1 p12.1)
              (pageDiff_eq_zero_coord A r hr x.1 x.2 p12.1.1 p12.1.2))
            (filtNextPiece A r hr p12.2.1 p12.2.2 (y.1 p12.2)
              (pageDiff_eq_zero_coord A r hr y.1 y.2 p12.2.1 p12.2.2))) := by
    unfold pageNext
    rw [map_sum, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun pq₂ _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun pq₁ _ => ?_
    exact pageMul_of_of A (r + 1) (by omega) pq₁.1 pq₁.2 pq₂.1 pq₂.2 _ _
  rw [hrhs, ← Finset.sum_attach (x.1.support ×ˢ y.1.support)]
  refine Finset.sum_congr rfl fun p12 _ => ?_
  have hmul_eq : pageMul A r hr (pageOf A r p12.1.1.1 p12.1.1.2 (x.1 p12.1.1))
      (pageOf A r p12.1.2.1 p12.1.2.2 (y.1 p12.1.2)) =
      pageOf A r (p12.1.1.1 + p12.1.2.1) (p12.1.1.2 + p12.1.2.2)
        (filtMul A r hr p12.1.1.1 p12.1.1.2 p12.1.2.1 p12.1.2.2 (x.1 p12.1.1) (y.1 p12.1.2)) :=
    pageMul_of_of A r hr _ _ _ _ _ _
  have hstep : pageNext A r hr ⟨pageMul A r hr (pageOf A r p12.1.1.1 p12.1.1.2 (x.1 p12.1.1))
      (pageOf A r p12.1.2.1 p12.1.2.2 (y.1 p12.1.2)), hterm_diff p12.1 p12.2⟩ =
      pageNext A r hr ⟨pageOf A r (p12.1.1.1 + p12.1.2.1) (p12.1.1.2 + p12.1.2.2)
        (filtMul A r hr p12.1.1.1 p12.1.1.2 p12.1.2.1 p12.1.2.2 (x.1 p12.1.1) (y.1 p12.1.2)),
        hmul_eq ▸ hterm_diff p12.1 p12.2⟩ := by
    congr 1; apply Subtype.ext; exact hmul_eq
  rw [hstep, pageNext_of]
  congr 1
  exact filtNextPiece_mul A r hr p12.1.1.1 p12.1.1.2 p12.1.2.1 p12.1.2.2 _ _ _ _ _

lemma pageNext_mem (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (x : { z : PageAlg A r // pageDiff A r hr z = 0 })
    (hx : x.1 ∈ pagePiece A r p q) :
    pageNext A r hr x ∈ pagePiece A (r + 1) p q := by
  rcases hx with ⟨u, hu⟩
  have hstep : pageNext A r hr x =
      pageNext A r hr ⟨pageOf A r p q u, hu ▸ x.2⟩ := by
    congr 1; apply Subtype.ext; exact hu.symm
  rw [hstep, pageNext_of]
  exact pageOf_mem_pagePiece A (r + 1) p q _

lemma pageNext_surj (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (y : PageAlg A (r + 1)) (hy : y ∈ pagePiece A (r + 1) p q) :
    ∃ x : { z : PageAlg A r // pageDiff A r hr z = 0 },
      x.1 ∈ pagePiece A r p q ∧ pageNext A r hr x = y := by
  rcases hy with ⟨v, rfl⟩
  obtain ⟨z, rfl⟩ := mkFiltPage_surjective A (r + 1) p q v
  let z_r : filtZ A r p q := ⟨z.1, filtZ_mono A (Nat.le_succ r) p q z.2⟩
  have hd : pageDiff A r hr (pageOf A r p q (mkFiltPage A r p q z_r)) = 0 := by
    rw [pageDiff_of]
    split_ifs with hq
    · rw [filtDiff_mk]
      have hmem : filtZDiff A r p q hq z_r ∈ filtDenom A r (p + r) (q + 1 - r) := by
        apply Submodule.mem_sup_left
        exact cochainCastDGA_mem_filt A _ (filt_mono A (by omega) _ z.2.2)
      have hq0 : mkFiltPage A r (p + r) (q + 1 - r) (filtZDiff A r p q hq z_r) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hq0, map_zero]
    · rfl
  refine ⟨⟨pageOf A r p q (mkFiltPage A r p q z_r), hd⟩,
    pageOf_mem_pagePiece A r p q _, ?_⟩
  rw [pageNext_of, filtNextPiece_mk]

lemma pageNext_ker (A : BoundedFilteredMod2DGA) (r : ℕ) (hr : 1 ≤ r)
    (x : { z : PageAlg A r // pageDiff A r hr z = 0 }) :
    pageNext A r hr x = 0 ↔ ∃ z : PageAlg A r, pageDiff A r hr z = x.1 := by
  constructor
  · intro h0
    have hcoord : ∀ pq ∈ x.1.support,
        ∃ z : PageAlg A r, pageDiff A r hr z = pageOf A r pq.1 pq.2 (x.1 pq) := by
      intro pq _
      have h0_pq : filtNextPiece A r hr pq.1 pq.2 (x.1 pq)
          (pageDiff_eq_zero_coord A r hr x.1 x.2 pq.1 pq.2) = 0 := by
        rw [← pageNext_apply A r hr x pq.1 pq.2, h0]; rfl
      rcases (filtNextPiece_eq_zero_iff A r hr pq.1 pq.2 (x.1 pq) _).mp h0_pq with
        hzero | ⟨hpr, w, hw⟩
      · exact ⟨0, by rw [map_zero, hzero, map_zero]⟩
      · refine ⟨pageOf A r (pq.1 - r) (pq.2 + r - 1) w, ?_⟩
        rw [pageDiff_of, dif_pos (by omega)]
        rw [← pageOf_filtPageCast A (by omega : pq.1 - r + r = pq.1)
          (by omega : pq.2 + r - 1 + 1 - r = pq.2), hw]
    choose g hg using hcoord
    refine ⟨∑ pq ∈ x.1.support.attach, g pq.1 pq.2, ?_⟩
    rw [map_sum]
    calc ∑ pq ∈ x.1.support.attach, pageDiff A r hr (g pq.1 pq.2)
        = ∑ pq ∈ x.1.support.attach, pageOf A r pq.1.1 pq.1.2 (x.1 pq.1) :=
          Finset.sum_congr rfl fun pq _ => hg pq.1 pq.2
      _ = ∑ pq ∈ x.1.support, pageOf A r pq.1 pq.2 (x.1 pq) :=
          Finset.sum_attach x.1.support (fun pq => pageOf A r pq.1 pq.2 (x.1 pq))
      _ = x.1 := (pageAlg_eq_sum_support A r x.1).symm
  · rintro ⟨z, hz⟩
    ext ⟨p, q⟩
    rw [pageNext_apply]
    change filtNextPiece A r hr p q (x.1 (p, q)) _ = 0
    rw [filtNextPiece_eq_zero_iff]
    by_cases hpr : r ≤ p
    · right
      refine ⟨hpr, z (p - r, q + r - 1), ?_⟩
      have hcoord := pageDiff_apply_coord A r hr z (p - r) (q + r - 1) (by omega)
      rw [hz] at hcoord
      have hcast : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (y : PageAlg A r),
          filtPageCast A hp hq (y (p₁, q₁)) = y (p₂, q₂) := fun hp hq y => by
        subst hp; subst hq; rfl
      rw [← hcoord, hcast]
    · left
      rw [← hz]
      exact pageDiff_apply_of_lt A r hr z p q (by omega)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageRing

import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.PullbackE2Comm

/-!
# Serre Spectral Sequence for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` (`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_SS`)

Constructs the multiplicative mod 2 cohomological Serre spectral sequence `FibrationSerreSS`
from a `BoundedFilteredMod2DGA` equipped with a `FibrationE2Witness` and `E_2`-commutativity,
verifies the abutment criterion and filtrational `d_2 = 0`, `d_3`, `d_5` transgressions,
and instantiates it on the simplicial path-pullback model `emPathPullbackDGA φ` to prove
`PsiLoopE2PrimeKer6SerreSS`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageRing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.PullbackE2Comm

noncomputable section

private def ssNextLin (A : BoundedFilteredMod2DGA) (r : ℕ) :
    LinearMap.ker (ssDiff A r) →ₗ[ZMod 2] PageAlg A (effR (r + 1)) where
  toFun x := ssNext A r ⟨x.1, x.2⟩
  map_add' x y := by
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => rfl
      | succ r => exact pageNext_add A (r + 2) (by omega) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_smul' c x := by
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · rw [zero_smul, map_zero, zero_smul]
      change ssNext A r ⟨0, _⟩ = 0
      cases r with
      | zero => rfl
      | succ r =>
        cases r with
        | zero => rfl
        | succ r =>
          ext ⟨p, q⟩
          change (pageNext A (r + 2) (by omega) ⟨0, _⟩) (p, q) = 0
          rw [pageNext_apply]
          change filtNextPiece A (r + 2) (by omega) p q 0 _ = 0
          exact filtNextPiece_zero A (r + 2) (by omega) p q _
    · rw [one_smul, map_one, one_smul]

private lemma dgaFiltCohom_step (A : BoundedFilteredMod2DGA) (n m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m < n)
    (hvan : pagePiece A (n + 2) m (n - m) = ⊥)
    (y : dgaCohom A n) (hy : y ∈ dgaFiltCohom A m n) :
    y ∈ dgaFiltCohom A (m + 1) n := by
  obtain ⟨z, hz_filt, rfl⟩ := hy
  have hmk : m + (n - m) = n := by omega
  let z' : filtZ A (n + 2) m (n - m) :=
    ⟨cochainCastDGA A hmk.symm z.1,
     cochainCastDGA_mem_filt A hmk.symm hz_filt,
     by
       rw [d_cochainCastDGA]
       have hz0 : A.d n z.1 = 0 := z.2
       rw [hz0, map_zero]
       exact (A.filt _ _).zero_mem⟩
  have hp0 : pageOf A (n + 2) m (n - m) (mkFiltPage A (n + 2) m (n - m) z') = 0 := by
    have hmem : pageOf A (n + 2) m (n - m) (mkFiltPage A (n + 2) m (n - m) z') ∈
        pagePiece A (n + 2) m (n - m) := pageOf_mem_pagePiece A (n + 2) m (n - m) _
    rw [hvan] at hmem
    exact hmem
  have hmk0 : mkFiltPage A (n + 2) m (n - m) z' = 0 := by
    apply pageOf_injective A (n + 2) m (n - m)
    rw [hp0, map_zero]
  have hdenom : z' ∈ filtDenom A (n + 2) m (n - m) := (Submodule.Quotient.mk_eq_zero _).mp hmk0
  rcases Submodule.mem_sup.mp hdenom with ⟨u, hu, v, hv, huv⟩
  change u + v = z'.1 at huv
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  subst hn'
  obtain ⟨w, _hw_filt, hdw⟩ := hv.2.2 n' hmk.symm
  have hv_cast : cochainCastDGA A hmk v = A.d n' w := by
    have h := congrArg (cochainCastDGA A hmk) hdw
    rw [cochainCastDGA_comp, cochainCastDGA_rfl] at h
    exact h.symm
  have hu_cast_eq : cochainCastDGA A hmk u + A.d n' w = z.1 := by
    have h := congrArg (cochainCastDGA A hmk) huv
    rw [map_add, hv_cast] at h
    have hz_eq : cochainCastDGA A hmk z'.1 = z.1 := by
      dsimp only [z']
      rw [cochainCastDGA_comp, cochainCastDGA_rfl]
    rw [hz_eq] at h
    exact h
  have hu_ker : A.d (n' + 1) (cochainCastDGA A hmk u) = 0 := by
    have h1 : A.d (n' + 1) (cochainCastDGA A hmk u + A.d n' w) = 0 := by
      rw [hu_cast_eq]; exact z.2
    rw [map_add, A.d_sq n' w, add_zero] at h1
    exact h1
  let u_ker : LinearMap.ker (A.d (n' + 1)) := ⟨cochainCastDGA A hmk u, hu_ker⟩
  refine ⟨u_ker, cochainCastDGA_mem_filt A hmk hu, ?_⟩
  change Submodule.Quotient.mk u_ker = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change A.d n' w = cochainCastDGA A hmk u - z.1
  rw [dga_sub_eq_add, ← hu_cast_eq, add_comm (cochainCastDGA A hmk u) (A.d n' w),
    ← add_assoc, add_comm (cochainCastDGA A hmk u), add_assoc, dga_add_self, add_zero]

private lemma dgaFiltCohom_advance (A : BoundedFilteredMod2DGA) (n : ℕ) (hn : 1 ≤ n)
    (hvan : ∀ m k, m + k = n → 1 ≤ m → m < n → pagePiece A (n + 2) m k = ⊥)
    (y : dgaCohom A n) (hy : y ∈ dgaFiltCohom A 1 n) :
    y ∈ dgaFiltCohom A n n := by
  suffices h : ∀ d : ℕ, 1 + d ≤ n → y ∈ dgaFiltCohom A (1 + d) n by
    have := h (n - 1) (by omega)
    rwa [show 1 + (n - 1) = n by omega] at this
  intro d
  induction d with
  | zero => intro _; exact hy
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hv := hvan (1 + d) (n - (1 + d)) (by omega) (by omega) (by omega)
    exact dgaFiltCohom_step A n (1 + d) (by omega) (by omega) hv y hprev

private lemma pageCommRing_mul (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (hr : 2 ≤ r) (x y : PageAlg A r) :
    letI := pageCommRing A he2_comm r hr
    x * y = pageMul A r (by omega) x y := rfl

private lemma ssDiff_leibniz (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (x y : PageAlg A (effR r)) :
    letI := pageCommRing A he2_comm (effR r) (two_le_effR r)
    ssDiff A r (x * y) = ssDiff A r x * y + x * ssDiff A r y := by
  letI := pageCommRing A he2_comm (effR r) (two_le_effR r)
  rw [pageCommRing_mul, pageCommRing_mul, pageCommRing_mul]
  cases r with
  | zero =>
    change (0 : PageAlg A 2) = pageMul A 2 (by omega) 0 y + pageMul A 2 (by omega) x 0
    simp
  | succ r =>
    cases r with
    | zero =>
      change (0 : PageAlg A 2) = pageMul A 2 (by omega) 0 y + pageMul A 2 (by omega) x 0
      simp
    | succ r => exact pageDiff_leibniz A (r + 2) (by omega) x y

private lemma ssNext_mul (A : BoundedFilteredMod2DGA)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (x y xy : LinearMap.ker (ssDiff A r)) :
    letI := pageCommRing A he2_comm (effR r) (two_le_effR r)
    letI := pageCommRing A he2_comm (effR (r + 1)) (two_le_effR (r + 1))
    xy.1 = x.1 * y.1 → ssNextLin A r xy = ssNextLin A r x * ssNextLin A r y := by
  intro hxy
  rw [pageCommRing_mul A he2_comm (effR r) (two_le_effR r)] at hxy
  rw [pageCommRing_mul A he2_comm (effR (r + 1)) (two_le_effR (r + 1))]
  cases r with
  | zero => exact hxy
  | succ r =>
    cases r with
    | zero => exact hxy
    | succ r =>
      obtain ⟨hm, hmul⟩ := pageNext_mul A (r + 2) (by omega) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      have hsub : (⟨xy.1, xy.2⟩ : { z : PageAlg A (r + 2) // pageDiff A (r + 2) (by omega) z = 0 }) =
          ⟨pageMul A (r + 2) (by omega) x.1 y.1, hm⟩ := Subtype.ext hxy
      change pageNext A (r + 2) (by omega) ⟨xy.1, xy.2⟩ =
        pageMul A (r + 2 + 1) (by omega) (pageNext A (r + 2) (by omega) ⟨x.1, x.2⟩)
          (pageNext A (r + 2) (by omega) ⟨y.1, y.2⟩)
      rw [hsub, hmul]

private lemma ssDiff_range_piece (A : BoundedFilteredMod2DGA) (r m n : ℕ)
    (x : PageAlg A (effR r)) (hx : x ∈ pagePiece A (effR r) m n)
    (hrange : x ∈ LinearMap.range (ssDiff A r)) :
    x = 0 ∨ (r ≤ m ∧ ∃ z ∈ pagePiece A (effR r) (m - r) (n + r - 1), ssDiff A r z = x) := by
  cases r with
  | zero =>
    left; rcases hrange with ⟨_, rfl⟩; rfl
  | succ r =>
    cases r with
    | zero =>
      left; rcases hrange with ⟨_, rfl⟩; rfl
    | succ r =>
      rcases hx with ⟨u, rfl⟩
      rcases hrange with ⟨y, hy⟩
      dsimp only [effR] at u y hy
      change pageDiff A (r + 2) (by omega) y = pageOf A (r + 2) m n u at hy
      by_cases hrm : r + 2 ≤ m
      · right
        refine ⟨hrm, pageOf A (r + 2) (m - (r + 2)) (n + (r + 2) - 1)
          (y (m - (r + 2), n + (r + 2) - 1)),
          pageOf_mem_pagePiece A (r + 2) _ _ _, ?_⟩
        change pageDiff A (r + 2) (by omega) _ = pageOf A (r + 2) m n u
        rw [pageDiff_of, dif_pos (by omega)]
        have hcoord := pageDiff_apply_coord A (r + 2) (by omega) y
          (m - (r + 2)) (n + (r + 2) - 1) (by omega)
        rw [← hcoord]
        have hcast : pageOf A (r + 2) (m - (r + 2) + (r + 2))
            (n + (r + 2) - 1 + 1 - (r + 2))
            ((pageDiff A (r + 2) (by omega) y)
              (m - (r + 2) + (r + 2), n + (r + 2) - 1 + 1 - (r + 2))) =
            pageOf A (r + 2) m n ((pageDiff A (r + 2) (by omega) y) (m, n)) := by
          have hm_eq : m - (r + 2) + (r + 2) = m := by omega
          have hn_eq : n + (r + 2) - 1 + 1 - (r + 2) = n := by omega
          rw [← pageOf_filtPageCast A hm_eq hn_eq]
          congr 1
          generalize (pageDiff A (r + 2) (by omega) y) = dy
          clear hcoord hy
          generalize m - (r + 2) + (r + 2) = m' at hm_eq ⊢
          generalize n + (r + 2) - 1 + 1 - (r + 2) = n' at hn_eq ⊢
          subst hm_eq; subst hn_eq; rfl
        rw [hcast, hy, pageOf_apply_same]
      · left
        have hlt := pageDiff_apply_of_lt A (r + 2) (by omega) y m n (by omega)
        rw [hy, pageOf_apply_same] at hlt
        change pageOf A (r + 2) m n u = 0
        rw [hlt, map_zero]

set_option maxHeartbeats 400000 in
/-- Construct `FibrationSerreSS p i` from a `BoundedFilteredMod2DGA` equipped with a
`FibrationE2Witness` and `E_2`-commutativity. -/
def mkFibrationSerreSS {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {p : C(E, B)} {i : C(F, E)}
    (A : BoundedFilteredMod2DGA) (W : FibrationE2Witness A p i)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u)) :
    FibrationSerreSS p i where
  page r := PageAlg A (effR r)
  ring r := pageCommRing A he2_comm (effR r) (two_le_effR r)
  alg r := pageAlgebra A he2_comm (effR r) (two_le_effR r)
  piece r m n := pagePiece A (effR r) m n
  d r := ssDiff A r
  d_leibniz r x y := ssDiff_leibniz A he2_comm r x y
  d_piece r m n x hx hr := by
    cases r with
    | zero => exact Submodule.zero_mem _
    | succ r =>
      cases r with
      | zero => exact Submodule.zero_mem _
      | succ r =>
        have h := pageDiff_mem A (r + 2) (by omega) m n hx
        rwa [if_pos hr] at h
  d_piece_zero r m n x hx hr := by
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => rfl
      | succ r =>
        have h := pageDiff_mem A (r + 2) (by omega) m n hx
        rw [if_neg (by omega)] at h
        exact h
  next r := ssNextLin A r
  next_ker r x := by
    cases r with
    | zero =>
      change x.1 = 0 ↔ x.1 ∈ LinearMap.range (0 : PageAlg A 2 →ₗ[ZMod 2] PageAlg A 2)
      simp [eq_comm]
    | succ r =>
      cases r with
      | zero =>
        change x.1 = 0 ↔ x.1 ∈ LinearMap.range (0 : PageAlg A 2 →ₗ[ZMod 2] PageAlg A 2)
        simp [eq_comm]
      | succ r => exact pageNext_ker A (r + 2) (by omega) ⟨x.1, x.2⟩
  next_mul r x y xy hxy := ssNext_mul A he2_comm r x y xy hxy
  next_piece r m n x hx := by
    cases r with
    | zero => exact hx
    | succ r =>
      cases r with
      | zero => exact hx
      | succ r => exact pageNext_mem A (r + 2) (by omega) m n ⟨x.1, x.2⟩ hx
  piece_next_surj r m n y hy := by
    cases r with
    | zero => exact ⟨⟨y, rfl⟩, hy, rfl⟩
    | succ r =>
      cases r with
      | zero => exact ⟨⟨y, rfl⟩, hy, rfl⟩
      | succ r =>
        obtain ⟨x, hx, hnext⟩ := pageNext_surj A (r + 2) (by omega) m n y hy
        exact ⟨⟨x.1, x.2⟩, hx, hnext⟩
  d_range_piece r m n x hx hrange := ssDiff_range_piece A r m n x hx hrange
  edgeBase m := (pageOf A 2 m 0).comp (W.e2Base m)
  edgeFiber n := (pageOf A 2 0 n).comp (W.e2Fiber n)
  edgeBase_mem m b := pageOf_mem_pagePiece A 2 m 0 (W.e2Base m b)
  edgeFiber_mem n f := pageOf_mem_pagePiece A 2 0 n (W.e2Fiber n f)
  edgeBase_inj m := (pageOf_injective A 2 m 0).comp (W.e2Base_inj m)
  edgeBase_mul m₁ m₂ b₁ b₂ := by
    rw [pageCommRing_mul A he2_comm 2 le_rfl]
    change pageOf A 2 (m₁ + m₂) 0 (W.e2Base (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂)) =
      pageMul A 2 (by omega) (pageOf A 2 m₁ 0 (W.e2Base m₁ b₁))
        (pageOf A 2 m₂ 0 (W.e2Base m₂ b₂))
    rw [W.e2Base_mul, pageMul_of_of, filtMul_two_eq_e2Mul]
  edgeFiber_mul n₁ n₂ f₁ f₂ := by
    rw [pageCommRing_mul A he2_comm 2 le_rfl]
    change pageOf A 2 0 (n₁ + n₂) (W.e2Fiber (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂)) =
      pageMul A 2 (by omega) (pageOf A 2 0 n₁ (W.e2Fiber n₁ f₁))
        (pageOf A 2 0 n₂ (W.e2Fiber n₂ f₂))
    rw [W.e2Fiber_mul, pageMul_of_of, filtMul_two_eq_e2Mul]
  piece_e2_span m n := by
    intro x hx
    rcases hx with ⟨u, rfl⟩
    have hu := W.e2_span m n u
    have hmap := Submodule.apply_mem_span_image_of_mem_span (pageOf A 2 m n) hu
    refine Submodule.span_mono ?_ hmap
    rintro z ⟨w, ⟨b, f, rfl⟩, rfl⟩
    refine ⟨b, f, ?_⟩
    rw [pageCommRing_mul A he2_comm 2 le_rfl, pageOf_filtPageCast]
    change pageOf A 2 (m + 0) (0 + n) (e2Mul A m 0 0 n (W.e2Base m b) (W.e2Fiber n f)) =
      pageMul A 2 (by omega) (pageOf A 2 m 0 (W.e2Base m b)) (pageOf A 2 0 n (W.e2Fiber n f))
    rw [pageMul_of_of, filtMul_two_eq_e2Mul]
  ker_incl_subset_im_proj n c hc hvan := by
    cases n with
    | zero =>
      apply W.filt_top_mem_im_proj 0 c
      exact ⟨W.cohomIso 0 c, by rw [A.filt_zero]; trivial, rfl⟩
    | succ n' =>
      apply W.filt_top_mem_im_proj (n' + 1) c
      exact dgaFiltCohom_advance A (n' + 1) (Nat.succ_pos n') hvan
        (W.cohomIso (n' + 1) c) (W.ker_incl_mem_filt1 (n' + 1) c hc)

private lemma mkFibrationSerreSS_d2_zero {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {p : C(E, B)} {i : C(F, E)}
    (A : BoundedFilteredMod2DGA) (W : FibrationE2Witness A p i)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (f₃ : SingCohomology F 3) (hd2 : FiltD2Zero A W 3 f₃) :
    (mkFibrationSerreSS A W he2_comm).d 2 ((mkFibrationSerreSS A W he2_comm).edgeFiber 3 f₃) = 0 := by
  rcases hd2 with ⟨x, hx_mk, hdx_filt⟩
  change pageDiff A 2 (by omega) (pageOf A 2 0 3 (W.e2Fiber 3 f₃)) = 0
  rw [← hx_mk, pageDiff_of, dif_pos (by omega), filtDiff_mk]
  have hmem : filtZDiff A 2 0 3 (by omega) x ∈ filtDenom A 2 (0 + 2) (3 + 1 - 2) := by
    apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A (by decide) hdx_filt
  have hq0 : mkFiltPage A 2 (0 + 2) (3 + 1 - 2) (filtZDiff A 2 0 3 (by omega) x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [hq0, map_zero]

private lemma pageNext_lift_step (A : BoundedFilteredMod2DGA) (r' p q : ℕ)
    (x : filtZ A (r' + 3) p q)
    (z : LinearMap.ker (ssDiff A (r' + 2)))
    (hz : z.1 = pageOf A (r' + 2) p q
      (mkFiltPage A (r' + 2) p q ⟨x.1, filtZ_mono A (Nat.le_succ (r' + 2)) p q x.2⟩)) :
    ssNextLin A (r' + 2) z = pageOf A (r' + 3) p q (mkFiltPage A (r' + 3) p q x) := by
  change pageNext A (r' + 2) (by omega) ⟨z.1, z.2⟩ = _
  have hsub : (⟨z.1, z.2⟩ : { u : PageAlg A (r' + 2) // pageDiff A (r' + 2) (by omega) u = 0 }) =
      ⟨pageOf A (r' + 2) p q (mkFiltPage A (r' + 2) p q ⟨x.1, filtZ_mono A (Nat.le_succ _) p q x.2⟩),
       hz ▸ z.2⟩ := Subtype.ext hz
  rw [hsub, pageNext_of, filtNextPiece_mk]

private lemma mkFibrationSerreSS_d3_transg {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {p : C(E, B)} {i : C(F, E)}
    (A : BoundedFilteredMod2DGA) (W : FibrationE2Witness A p i)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (f₂ : SingCohomology F 2) (b₃ : SingCohomology B 3)
    (hd3 : FiltTransgresses A W 2 f₂ b₃) :
    let ss := mkFibrationSerreSS A W he2_comm
    ∀ (hf₂ : ss.edgeFiber 2 f₂ ∈ LinearMap.ker (ss.d 2))
      (hb₃ : ss.edgeBase 3 b₃ ∈ LinearMap.ker (ss.d 2)),
      ss.d 3 (ss.next 2 ⟨ss.edgeFiber 2 f₂, hf₂⟩) =
        ss.next 2 ⟨ss.edgeBase 3 b₃, hb₃⟩ := by
  rcases hd3 with ⟨x, y, hx_mk, hy_mk, hdx_eq⟩
  intro ss hf₂ hb₃
  have hx3_d : A.d (0 + 2) x.1 ∈ A.filt (0 + 3) (0 + 2 + 1) := by
    rw [hdx_eq]
    exact cochainCastDGA_mem_filt A _ y.2.1
  let x3 : filtZ A 3 0 2 := ⟨x.1, x.2.1, hx3_d⟩
  have hy_d0 : A.d (3 + 0) y.1 = 0 := by
    have h1 : y.1 = cochainCastDGA A (by omega : 0 + 2 + 1 = 3 + 0) (A.d (0 + 2) x.1) := by
      rw [hdx_eq, cochainCastDGA_comp, cochainCastDGA_rfl]
    rw [h1, d_cochainCastDGA, A.d_sq, map_zero]
  let y3 : filtZ A 3 3 0 := ⟨y.1, y.2.1, by rw [hy_d0]; exact (A.filt _ _).zero_mem⟩
  have hx_next : ss.next 2 ⟨ss.edgeFiber 2 f₂, hf₂⟩ = pageOf A 3 0 2 (mkFiltPage A 3 0 2 x3) :=
    pageNext_lift_step A 0 0 2 x3 ⟨ss.edgeFiber 2 f₂, hf₂⟩
      (by change pageOf A 2 0 2 (W.e2Fiber 2 f₂) = _; rw [← hx_mk])
  have hy_next : ss.next 2 ⟨ss.edgeBase 3 b₃, hb₃⟩ = pageOf A 3 3 0 (mkFiltPage A 3 3 0 y3) :=
    pageNext_lift_step A 0 3 0 y3 ⟨ss.edgeBase 3 b₃, hb₃⟩
      (by change pageOf A 2 3 0 (W.e2Base 3 b₃) = _; rw [← hy_mk])
  rw [hx_next, hy_next]
  change pageDiff A 3 (by omega) (pageOf A 3 0 2 (mkFiltPage A 3 0 2 x3)) =
    pageOf A 3 3 0 (mkFiltPage A 3 3 0 y3)
  rw [pageDiff_of, dif_pos (by omega), filtDiff_mk]
  have hzeq : filtZDiff A 3 0 2 (by omega) x3 = y3 := by
    apply Subtype.ext
    change cochainCastDGA A (by omega : 0 + 2 + 1 = 3 + 0) (A.d (0 + 2) x.1) = y.1
    rw [hdx_eq, cochainCastDGA_comp, cochainCastDGA_rfl]
  rw [hzeq]

private lemma mkFibrationSerreSS_d5_transg {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {p : C(E, B)} {i : C(F, E)}
    (A : BoundedFilteredMod2DGA) (W : FibrationE2Witness A p i)
    (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (f₄ : SingCohomology F 4) (b₅ : SingCohomology B 5)
    (hd5 : FiltTransgresses A W 4 f₄ b₅) :
    let ss := mkFibrationSerreSS A W he2_comm
    ∀ (x₂ : LinearMap.ker (ss.d 2)) (x₃ : LinearMap.ker (ss.d 3))
      (x₄ : LinearMap.ker (ss.d 4))
      (y₂ : LinearMap.ker (ss.d 2)) (y₃ : LinearMap.ker (ss.d 3))
      (y₄ : LinearMap.ker (ss.d 4)),
      x₂.1 = ss.edgeFiber 4 f₄ →
      x₃.1 = ss.next 2 x₂ → x₄.1 = ss.next 3 x₃ →
      y₂.1 = ss.edgeBase 5 b₅ →
      y₃.1 = ss.next 2 y₂ → y₄.1 = ss.next 3 y₃ →
      ss.d 5 (ss.next 4 x₄) = ss.next 4 y₄ := by
  rcases hd5 with ⟨x, y, hx_mk, hy_mk, hdx_eq⟩
  intro ss x₂ x₃ x₄ y₂ y₃ y₄ hx₂ hx₃ hx₄ hy₂ hy₃ hy₄
  have hx5_d : A.d (0 + 4) x.1 ∈ A.filt (0 + 5) (0 + 4 + 1) := by
    rw [hdx_eq]
    exact cochainCastDGA_mem_filt A _ y.2.1
  let x5 : filtZ A 5 0 4 := ⟨x.1, x.2.1, hx5_d⟩
  let x4 : filtZ A 4 0 4 := ⟨x.1, filtZ_mono A (by omega) 0 4 x5.2⟩
  let x3 : filtZ A 3 0 4 := ⟨x.1, filtZ_mono A (by omega) 0 4 x4.2⟩
  have hy_d0 : A.d (5 + 0) y.1 = 0 := by
    have h1 : y.1 = cochainCastDGA A (by omega : 0 + 4 + 1 = 5 + 0) (A.d (0 + 4) x.1) := by
      rw [hdx_eq, cochainCastDGA_comp, cochainCastDGA_rfl]
    rw [h1, d_cochainCastDGA, A.d_sq, map_zero]
  let y5 : filtZ A 5 5 0 := ⟨y.1, y.2.1, by rw [hy_d0]; exact (A.filt _ _).zero_mem⟩
  let y4 : filtZ A 4 5 0 := ⟨y.1, filtZ_mono A (by omega) 5 0 y5.2⟩
  let y3 : filtZ A 3 5 0 := ⟨y.1, filtZ_mono A (by omega) 5 0 y4.2⟩
  have hx_s3 : ss.next 2 x₂ = pageOf A 3 0 4 (mkFiltPage A 3 0 4 x3) :=
    pageNext_lift_step A 0 0 4 x3 x₂
      (by rw [hx₂]; change pageOf A 2 0 4 (W.e2Fiber 4 f₄) = _; rw [← hx_mk])
  have hx_s4 : ss.next 3 x₃ = pageOf A 4 0 4 (mkFiltPage A 4 0 4 x4) :=
    pageNext_lift_step A 1 0 4 x4 x₃ (by rw [hx₃, hx_s3])
  have hx_s5 : ss.next 4 x₄ = pageOf A 5 0 4 (mkFiltPage A 5 0 4 x5) :=
    pageNext_lift_step A 2 0 4 x5 x₄ (by rw [hx₄, hx_s4])
  have hy_s3 : ss.next 2 y₂ = pageOf A 3 5 0 (mkFiltPage A 3 5 0 y3) :=
    pageNext_lift_step A 0 5 0 y3 y₂
      (by rw [hy₂]; change pageOf A 2 5 0 (W.e2Base 5 b₅) = _; rw [← hy_mk])
  have hy_s4 : ss.next 3 y₃ = pageOf A 4 5 0 (mkFiltPage A 4 5 0 y4) :=
    pageNext_lift_step A 1 5 0 y4 y₃ (by rw [hy₃, hy_s3])
  have hy_s5 : ss.next 4 y₄ = pageOf A 5 5 0 (mkFiltPage A 5 5 0 y5) :=
    pageNext_lift_step A 2 5 0 y5 y₄ (by rw [hy₄, hy_s4])
  rw [hx_s5, hy_s5]
  change pageDiff A 5 (by omega) (pageOf A 5 0 4 (mkFiltPage A 5 0 4 x5)) =
    pageOf A 5 5 0 (mkFiltPage A 5 5 0 y5)
  rw [pageDiff_of, dif_pos (by omega), filtDiff_mk]
  have hzeq : filtZDiff A 5 0 4 (by omega) x5 = y5 := by
    apply Subtype.ext
    change cochainCastDGA A (by omega : 0 + 4 + 1 = 5 + 0) (A.d (0 + 4) x.1) = y.1
    rw [hdx_eq, cochainCastDGA_comp, cochainCastDGA_rfl]
  rw [hzeq]

/-- Transport a `FibrationE2Witness` along compatible multiplicative cohomology isomorphisms. -/
private def transportE2Witness (A : BoundedFilteredMod2DGA)
    {B₁ F₁ E₁ B₂ F₂ E₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace F₁] [TopologicalSpace E₁]
    [TopologicalSpace B₂] [TopologicalSpace F₂] [TopologicalSpace E₂]
    {p₁ : C(E₁, B₁)} {i₁ : C(F₁, E₁)}
    {p₂ : C(E₂, B₂)} {i₂ : C(F₂, E₂)}
    (W : FibrationE2Witness A p₂ i₂)
    (eB : ∀ m, SingCohomology B₁ m ≃ₗ[ZMod 2] SingCohomology B₂ m)
    (eF : ∀ n, SingCohomology F₁ n ≃ₗ[ZMod 2] SingCohomology F₂ n)
    (eE : ∀ n, SingCohomology E₁ n ≃ₗ[ZMod 2] SingCohomology E₂ n)
    (heB_mul : ∀ m₁ m₂ b₁ b₂,
      eB (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) = cupProduct m₁ m₂ (eB m₁ b₁) (eB m₂ b₂))
    (heF_mul : ∀ n₁ n₂ f₁ f₂,
      eF (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = cupProduct n₁ n₂ (eF n₁ f₁) (eF n₂ f₂))
    (he_proj : ∀ n b,
      eE n (cohomologyMap p₁ n b) = cohomologyMap p₂ n (eB n b))
    (he_incl : ∀ n c,
      eF n (cohomologyMap i₁ n c) = cohomologyMap i₂ n (eE n c)) :
    FibrationE2Witness A p₁ i₁ where
  e2Base m := (W.e2Base m).comp (eB m).toLinearMap
  e2Fiber n := (W.e2Fiber n).comp (eF n).toLinearMap
  e2Base_inj m := (W.e2Base_inj m).comp (eB m).injective
  e2Base_mul m₁ m₂ b₁ b₂ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heB_mul, W.e2Base_mul]
  e2Fiber_mul n₁ n₂ f₁ f₂ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heF_mul, W.e2Fiber_mul]
  e2_span m n x := by
    have hx := W.e2_span m n x
    refine Submodule.span_mono ?_ hx
    rintro z ⟨b, f, rfl⟩
    refine ⟨(eB m).symm b, (eF n).symm f, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  cohomIso n := (eE n).trans (W.cohomIso n)
  ker_incl_mem_filt1 n c hc := by
    have hc2 : cohomologyMap i₂ n (eE n c) = 0 := by
      rw [← he_incl n c, hc, map_zero]
    exact W.ker_incl_mem_filt1 n (eE n c) hc2
  filt_top_mem_im_proj n c hc := by
    obtain ⟨w₂, hw₂⟩ := W.filt_top_mem_im_proj n (eE n c) hc
    refine ⟨(eB n).symm w₂, (eE n).injective ?_⟩
    rw [he_proj n ((eB n).symm w₂), LinearEquiv.apply_symm_apply, hw₂]

/-- Main theorem for `M10M_BROWDER_KER_E2PRIME_KER6_SERRE_SS`:
multiplicative mod 2 cohomological Serre spectral sequence for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)`
with `d_2(Sq^1 f_2) = 0`, `d_3(f_2) = Sq^1 b_2`, and `d_5(f_2^2) = Sq^2 Sq^1 b_2`. -/
theorem psiLoopE2PrimeKer6SerreSS : PsiLoopE2PrimeKer6SerreSS := by
  intro S σ hS hσ ι ψ
  obtain ⟨φ, hφ0, eB, eF, eE, heB_mul, heF_mul, he_proj, he_incl,
    heF_class2, heF_sq1, heB_sq1, heB_sq21⟩ :=
    psiLoopE2PrimeSimpModel S σ hS hσ ι ψ
  obtain ⟨W, hW⟩ := emPathPullbackE2Witness φ hφ0
  obtain ⟨hd2, hd3, hd5⟩ := emPathPullbackTransgressions S hS ι φ hφ0 W hW
  let W' := transportE2Witness (emPathPullbackDGA φ) W eB eF eE
    heB_mul heF_mul he_proj he_incl
  have hd2' : FiltD2Zero (emPathPullbackDGA φ) W' 3
      (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) := by
    rcases hd2 with ⟨x, hx, hdx⟩
    refine ⟨x, ?_, hdx⟩
    simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heF_sq1] using hx
  have hd3' : FiltTransgresses (emPathPullbackDGA φ) W' 2
      (psiLoopF2PrimeClass2 S σ ι ψ) (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) := by
    rcases hd3 with ⟨x, y, hx, hy, hdx⟩
    refine ⟨x, y, ?_, ?_, hdx⟩
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heF_class2] using hx
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heB_sq1] using hy
  have hd5' : FiltTransgresses (emPathPullbackDGA φ) W' 4
      (cupProduct 2 2 (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ))
      (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) := by
    rcases hd5 with ⟨x, y, hx, hy, hdx⟩
    refine ⟨x, y, ?_, ?_, hdx⟩
    · have hcup : eF 4 (cupProduct 2 2 (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ)) =
          cupProduct 2 2 (ι.ι 2) (ι.ι 2) := by
        rw [heF_mul 2 2, heF_class2]
      simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, hcup] using hx
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heB_sq21] using hy
  have he2_comm := emPathPullbackDGA_e2_comm φ
  exact ⟨mkFibrationSerreSS (emPathPullbackDGA φ) W' he2_comm,
    mkFibrationSerreSS_d2_zero (emPathPullbackDGA φ) W' he2_comm _ hd2',
    mkFibrationSerreSS_d3_transg (emPathPullbackDGA φ) W' he2_comm _ _ hd3',
    mkFibrationSerreSS_d5_transg (emPathPullbackDGA φ) W' he2_comm _ _ hd5'⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Basic

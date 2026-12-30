import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Vanish
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic
import HopfInvariantOne.Impl.Chapter2Ext.Main
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import Mathlib.LinearAlgebra.Projection

/-!
# Card `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`

Proves `AuxCycleDecomp`: for `k ≥ 3` and `N = 2^r + 1` or `2^(k+1) + 2^r + 1` (`2 ≤ r < k`),
every homogeneous degree-`N` cycle `w` in `C_0''` decomposes as a left `A`-linear combination of
simple cycles (even degrees `2 ≤ M ≤ N`, `2^(k+1) + 1`, or `2^k + 1`) and lower standard cycles
`auxStdVec k M r' hr' z false` (`2 ≤ r' < k`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg

private lemma one_mem_steenrodDegreePiece_zero :
    (1 : SteenrodAlgebra) ∈ steenrodDegreePiece 0 :=
  Submodule.subset_span ⟨[], rfl, rfl⟩

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

private lemma exists_smul_one_of_mem_degreePiece_zero {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece 0) :
    ∃ c : ZMod 2, x = c • (1 : SteenrodAlgebra) := by
  refine Submodule.span_induction (p := fun y _ => ∃ c : ZMod 2, y = c • (1 : SteenrodAlgebra))
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨I, hI, rfl⟩
    exact ⟨1, by rw [sqMonomial_eq_one_of_sum_zero hI, one_smul]⟩
  · exact ⟨0, by simp⟩
  · rintro y z _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by rw [add_smul]⟩
  · rintro a y _ ⟨c, rfl⟩
    exact ⟨a * c, by rw [mul_smul]⟩

private lemma sq_one_ne_zero : Specs.SteenrodAlgebra.sq 1 ≠ 0 := by
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  intro h0
  have h1 := hP.monomial_sq (Finsupp.single (1 : ℕ+) 1) 1
  simp only [↓reduceIte, h0, map_zero] at h1
  exact zero_ne_one h1

private lemma degC0''_gt_one_of_ne_zero (k : ℕ) (i : Fin (2 * (k + 1))) (hi : i.1 ≠ 0) :
    1 < degC0'' k i := by
  unfold degC0''
  split_ifs with h
  · have h1 : 2 ^ 1 ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + 1) + 2 ^ (i.1 - (k + 1)) := Nat.le_add_right _ _
    omega

private lemma kerC0Submodule_eq_zero_of_le_one (k N : ℕ) (hN : N ≤ 1)
    (w : kerC0Submodule k N) : w = 0 := by
  ext i
  change w.1 i = 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
  · exact (w.2.1 i).1 (one_le_degC0'' k i)
  · by_cases hi : i.1 = 0
    · let i0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
      have hi0 : i = i0 := Fin.ext hi
      have hdeg0 : degC0'' k i0 = 1 := by simp [degC0'', i0]
      have hmem : w.1 i0 ∈ steenrodDegreePiece 0 := by
        have h := (w.2.1 i0).2; rw [hdeg0] at h; exact h
      obtain ⟨c, hc⟩ := exists_smul_one_of_mem_degreePiece_zero hmem
      have hsum : w.1 i0 * Specs.SteenrodAlgebra.sq 1 = 0 := by
        have hcyc := w.2.2
        rw [Finset.sum_eq_single i0] at hcyc
        · rw [hdeg0] at hcyc; exact hcyc
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          rw [(w.2.1 j).1 (degC0''_gt_one_of_ne_zero k j hj0), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc, smul_mul_assoc, one_mul] at hsum
      rcases smul_eq_zero.mp hsum with rfl | hsq
      · rw [hi0, hc, zero_smul]
      · exact absurd hsq sq_one_ne_zero
    · exact (w.2.1 i).1 (degC0''_gt_one_of_ne_zero k i hi)

private lemma submodule_eq_top_of_dual_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V)
    (h : ∀ φ : V →ₗ[ZMod 2] ZMod 2, (∀ w ∈ W, φ w = 0) → φ = 0) :
    W = ⊤ := by
  by_contra hne
  haveI : Nontrivial (V ⧸ W) :=
    Submodule.Quotient.nontrivial_of_lt_top W (lt_top_iff_ne_top.mpr hne)
  obtain ⟨x, hx⟩ := exists_ne (0 : V ⧸ W)
  let L : Submodule (ZMod 2) (V ⧸ W) := Submodule.span (ZMod 2) {x}
  obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
  let e : ZMod 2 ≃ₗ[ZMod 2] L := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (V ⧸ W) x hx
  let ψ : V ⧸ W →ₗ[ZMod 2] ZMod 2 := e.symm.toLinearMap.comp (Submodule.linearProjOfIsCompl L K hLK)
  let φ : V →ₗ[ZMod 2] ZMod 2 := ψ.comp W.mkQ
  have hφ : φ = 0 := h φ (fun w hw => by
    change ψ (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero])
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W x
  have h0 : φ v = 0 := by rw [hφ]; rfl
  have h1 : ψ x = 1 := by
    have hxL : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
    have hproj : Submodule.linearProjOfIsCompl L K hLK x = ⟨x, hxL⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hLK ⟨x, hxL⟩
    change e.symm (Submodule.linearProjOfIsCompl L K hLK x) = 1
    rw [hproj]
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    change x = (1 : ZMod 2) • x
    simp
  exact zero_ne_one (by rw [← h1, ← hv]; exact h0.symm)

private lemma sum_z_congr {r₁ r₂ : ℕ} (hr : r₁ = r₂) {z₁ z₂ : ℕ →₀ SteenrodAlgebra} (hz : z₁ = z₂)
    (h : ∑ s : Fin (r₁ + 1), z₁ s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) = 0) :
    ∑ s : Fin (r₂ + 1), z₂ s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1) = 0 := by
  subst hr hz; exact h

private lemma auxStdVec_congr {k : ℕ} {M₁ M₂ : AdemRightMulMatrix k} (hM : M₁ = M₂)
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (h1 : r₁ < k) (h2 : r₂ < k)
    {z₁ z₂ : ℕ →₀ SteenrodAlgebra} (hz : z₁ = z₂)
    {u₁ u₂ : Bool} (hu : u₁ = u₂) (i : Fin (2 * (k + 1))) :
    auxStdVec k M₁ r₁ h1 z₁ u₁ i = auxStdVec k M₂ r₂ h2 z₂ u₂ i := by
  subst hM hr hz hu; rfl

private def AuxAllowedRep (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (N : ℕ) (w : kerC0Submodule k N) : Prop :=
  ∃ d : AuxCycleDecompData k hk N w.1, d.M = M

private def auxAllowedSubmodule (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k) (N : ℕ) :
    Submodule (ZMod 2) (kerC0Submodule k N) where
  carrier := { w | AuxAllowedRep k hk M N w }
  zero_mem' :=
    ⟨{ M := M
       numSimple := 0, M_simple := Fin.elim0, hM_simple := fun j => j.elim0
       u_simple := Fin.elim0, hu_deg := fun j => j.elim0, hu_cyc := fun j => j.elim0
       a_simple := Fin.elim0, ha_simple := fun j => j.elim0
       numStd := 0, r_std := Fin.elim0, hr_lo := fun t => t.elim0, hr_hi := fun t => t.elim0
       isUpper := Fin.elim0, hM_std := fun t => t.elim0, z_std := Fin.elim0
       hz_deg := fun t => t.elim0, hz_supp := fun t => t.elim0, hz_cyc := fun t => t.elim0
       c_std := Fin.elim0, hc_std := fun t => t.elim0
       hdecomp := fun _ => by simp }, rfl⟩
  add_mem' := by
    rintro u v ⟨d₁, hM₁⟩ ⟨d₂, hM₂⟩
    subst hM₁
    let mS := d₁.numSimple; let nS := d₂.numSimple
    let mT := d₁.numStd; let nT := d₂.numStd
    refine ⟨{
      M := d₁.M
      numSimple := mS + nS
      M_simple := Fin.addCases d₁.M_simple d₂.M_simple
      hM_simple := fun j => by
        refine Fin.addCases ?_ ?_ j
        · intro j; simpa only [Fin.addCases_left] using d₁.hM_simple j
        · intro j; simpa only [Fin.addCases_right] using d₂.hM_simple j
      u_simple := Fin.addCases d₁.u_simple d₂.u_simple
      hu_deg := fun j => by
        refine Fin.addCases ?_ ?_ j
        · intro j i; simpa only [Fin.addCases_left] using d₁.hu_deg j i
        · intro j i; simpa only [Fin.addCases_right] using d₂.hu_deg j i
      hu_cyc := fun j => by
        refine Fin.addCases ?_ ?_ j
        · intro j; simpa only [Fin.addCases_left] using d₁.hu_cyc j
        · intro j; simpa only [Fin.addCases_right] using d₂.hu_cyc j
      a_simple := Fin.addCases d₁.a_simple d₂.a_simple
      ha_simple := fun j => by
        refine Fin.addCases ?_ ?_ j
        · intro j; simpa only [Fin.addCases_left] using d₁.ha_simple j
        · intro j; simpa only [Fin.addCases_right] using d₂.ha_simple j
      numStd := mT + nT
      r_std := Fin.addCases d₁.r_std d₂.r_std
      hr_lo := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t; simpa only [Fin.addCases_left] using d₁.hr_lo t
        · intro t; simpa only [Fin.addCases_right] using d₂.hr_lo t
      hr_hi := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t; simpa only [Fin.addCases_left] using d₁.hr_hi t
        · intro t; simpa only [Fin.addCases_right] using d₂.hr_hi t
      isUpper := Fin.addCases d₁.isUpper d₂.isUpper
      hM_std := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t; simpa only [Fin.addCases_left] using d₁.hM_std t
        · intro t; simpa only [Fin.addCases_right] using d₂.hM_std t
      z_std := Fin.addCases d₁.z_std d₂.z_std
      hz_deg := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t s; simpa only [Fin.addCases_left] using d₁.hz_deg t s
        · intro t s; simpa only [Fin.addCases_right] using d₂.hz_deg t s
      hz_supp := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t j hj; simpa only [Fin.addCases_left] using d₁.hz_supp t j (by simpa only [Fin.addCases_left] using hj)
        · intro t j hj; simpa only [Fin.addCases_right] using d₂.hz_supp t j (by simpa only [Fin.addCases_right] using hj)
      hz_cyc := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t
          dsimp only
          refine sum_z_congr ?_ ?_ (d₁.hz_cyc t) <;> simp only [Fin.addCases_left]
        · intro t
          dsimp only
          refine sum_z_congr ?_ ?_ (d₂.hz_cyc t) <;> simp only [Fin.addCases_right]
      c_std := Fin.addCases d₁.c_std d₂.c_std
      hc_std := fun t => by
        refine Fin.addCases ?_ ?_ t
        · intro t; simpa only [Fin.addCases_left] using d₁.hc_std t
        · intro t; simpa only [Fin.addCases_right] using d₂.hc_std t
      hdecomp := fun i => by
        change u.1 i + v.1 i = _
        rw [d₁.hdecomp i, d₂.hdecomp i, Fin.sum_univ_add, Fin.sum_univ_add]
        have hS1 : (∑ j : Fin mS,
            Fin.addCases d₁.a_simple d₂.a_simple (Fin.castAdd nS j) *
            Fin.addCases d₁.u_simple d₂.u_simple (Fin.castAdd nS j) i) =
            ∑ j : Fin mS, d₁.a_simple j * d₁.u_simple j i :=
          Finset.sum_congr rfl fun j _ => by simp only [Fin.addCases_left]
        have hS2 : (∑ j : Fin nS,
            Fin.addCases d₁.a_simple d₂.a_simple (Fin.natAdd mS j) *
            Fin.addCases d₁.u_simple d₂.u_simple (Fin.natAdd mS j) i) =
            ∑ j : Fin nS, d₂.a_simple j * d₂.u_simple j i :=
          Finset.sum_congr rfl fun j _ => by simp only [Fin.addCases_right]
        have hT1 : (∑ t : Fin mT,
            Fin.addCases d₁.c_std d₂.c_std (Fin.castAdd nT t) *
            auxStdVec k d₁.M (Fin.addCases d₁.r_std d₂.r_std (Fin.castAdd nT t))
              (by simpa only [Fin.addCases_left] using d₁.hr_hi t)
              (Fin.addCases d₁.z_std d₂.z_std (Fin.castAdd nT t))
              (Fin.addCases d₁.isUpper d₂.isUpper (Fin.castAdd nT t)) i) =
            ∑ t : Fin mT, d₁.c_std t *
              auxStdVec k d₁.M (d₁.r_std t) (d₁.hr_hi t) (d₁.z_std t) (d₁.isUpper t) i :=
          Finset.sum_congr rfl fun t _ => by
            rw [Fin.addCases_left]
            congr 1
            exact auxStdVec_congr rfl (Fin.addCases_left t) _ _
              (Fin.addCases_left t) (Fin.addCases_left t) i
        have hT2 : (∑ t : Fin nT,
            Fin.addCases d₁.c_std d₂.c_std (Fin.natAdd mT t) *
            auxStdVec k d₁.M (Fin.addCases d₁.r_std d₂.r_std (Fin.natAdd mT t))
              (by simpa only [Fin.addCases_right] using d₂.hr_hi t)
              (Fin.addCases d₁.z_std d₂.z_std (Fin.natAdd mT t))
              (Fin.addCases d₁.isUpper d₂.isUpper (Fin.natAdd mT t)) i) =
            ∑ t : Fin nT, d₂.c_std t *
              auxStdVec k d₂.M (d₂.r_std t) (d₂.hr_hi t) (d₂.z_std t) (d₂.isUpper t) i :=
          Finset.sum_congr rfl fun t _ => by
            rw [Fin.addCases_right]
            congr 1
            exact auxStdVec_congr hM₂.symm (Fin.addCases_right t) _ _
              (Fin.addCases_right t) (Fin.addCases_right t) i
        rw [hS1, hS2, hT1, hT2]
        abel
    }, rfl⟩
  smul_mem' := by
    rintro c u ⟨d, hM⟩
    subst hM
    refine ⟨{
      M := d.M
      numSimple := d.numSimple, M_simple := d.M_simple, hM_simple := d.hM_simple
      u_simple := d.u_simple, hu_deg := d.hu_deg, hu_cyc := d.hu_cyc
      a_simple := fun j => c • d.a_simple j
      ha_simple := fun j => Submodule.smul_mem _ c (d.ha_simple j)
      numStd := d.numStd, r_std := d.r_std, hr_lo := d.hr_lo, hr_hi := d.hr_hi
      isUpper := d.isUpper, hM_std := d.hM_std, z_std := d.z_std
      hz_deg := d.hz_deg, hz_supp := d.hz_supp, hz_cyc := d.hz_cyc
      c_std := fun t => c • d.c_std t
      hc_std := fun t => Submodule.smul_mem _ c (d.hc_std t)
      hdecomp := fun i => by
        change c • u.1 i = _
        rw [d.hdecomp i, smul_add, Finset.smul_sum, Finset.smul_sum]
        simp only [smul_mul_assoc]
    }, rfl⟩

private lemma mul_mem_auxAllowedSubmodule {k N N' : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    (hNN' : N' ≤ N) {b : SteenrodAlgebra} (hb : b ∈ steenrodDegreePiece (N - N'))
    {w' : kerC0Submodule k N'} (hw' : w' ∈ auxAllowedSubmodule k hk M N')
    {w : kerC0Submodule k N} (hw : ∀ i, w.1 i = b * w'.1 i) :
    w ∈ auxAllowedSubmodule k hk M N := by
  rcases hw' with ⟨d, hM⟩
  subst hM
  refine ⟨{
    M := d.M
    numSimple := d.numSimple, M_simple := d.M_simple
    hM_simple := fun j => by
      rcases d.hM_simple j with ⟨he, h2, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩
      · exact Or.inl ⟨he, h2, le_trans hle hNN'⟩
      · exact Or.inr (Or.inl ⟨heq, le_trans hle hNN'⟩)
      · exact Or.inr (Or.inr ⟨heq, le_trans hle hNN'⟩)
    u_simple := d.u_simple, hu_deg := d.hu_deg, hu_cyc := d.hu_cyc
    a_simple := fun j => b * d.a_simple j
    ha_simple := fun j => by
      have hle : d.M_simple j ≤ N' := by
        rcases d.hM_simple j with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
      have heq : (N - N') + (N' - d.M_simple j) = N - d.M_simple j := by omega
      rw [← heq]
      exact steenrodDegreePiece_mul_mem _ _ hb (d.ha_simple j)
    numStd := d.numStd, r_std := d.r_std, hr_lo := d.hr_lo, hr_hi := d.hr_hi
    isUpper := d.isUpper
    hM_std := fun t => le_trans (d.hM_std t) hNN'
    z_std := d.z_std, hz_deg := d.hz_deg, hz_supp := d.hz_supp, hz_cyc := d.hz_cyc
    c_std := fun t => b * d.c_std t
    hc_std := fun t => by
      have hle := d.hM_std t
      have heq : (N - N') + (N' - auxStdDeg k (d.r_std t) (d.isUpper t)) =
          N - auxStdDeg k (d.r_std t) (d.isUpper t) := by omega
      rw [← heq]
      exact steenrodDegreePiece_mul_mem _ _ hb (d.hc_std t)
    hdecomp := fun i => by
      rw [hw i, d.hdecomp i, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
  }, rfl⟩

private lemma simple_mem_auxAllowed {k N : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (hSimple : (Even N ∧ 2 ≤ N) ∨ N = 2 ^ (k + 1) + 1 ∨ N = 2 ^ k + 1)
    (w : kerC0Submodule k N) :
    w ∈ auxAllowedSubmodule k hk M N :=
  ⟨{ M := M
     numSimple := 1, M_simple := fun _ => N
     hM_simple := fun _ => by
       rcases hSimple with ⟨he, h2⟩ | h | h
       · exact Or.inl ⟨he, h2, le_rfl⟩
       · exact Or.inr (Or.inl ⟨h, le_rfl⟩)
       · exact Or.inr (Or.inr ⟨h, le_rfl⟩)
     u_simple := fun _ => w.1, hu_deg := fun _ => w.2.1, hu_cyc := fun _ => w.2.2
     a_simple := fun _ => 1
     ha_simple := fun _ => by simpa using one_mem_steenrodDegreePiece_zero
     numStd := 0, r_std := Fin.elim0, hr_lo := fun t => t.elim0, hr_hi := fun t => t.elim0
     isUpper := Fin.elim0, hM_std := fun t => t.elim0, z_std := Fin.elim0
     hz_deg := fun t => t.elim0, hz_supp := fun t => t.elim0, hz_cyc := fun t => t.elim0
     c_std := Fin.elim0, hc_std := fun t => t.elim0
     hdecomp := fun i => by simp }, rfl⟩

private lemma lowerStd_mem_auxAllowed {k r : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (hr_lo : 2 ≤ r) (hr_hi : r < k) (w : kerC0Submodule k (2 ^ r + 1)) :
    w ∈ auxAllowedSubmodule k hk M (2 ^ r + 1) := by
  let z : ℕ →₀ SteenrodAlgebra :=
    Finsupp.onFinset (Finset.range (r + 1))
      (fun s => if h : s < r + 1 then w.1 ⟨s, by omega⟩ else 0)
      (fun s hs => by
        rw [Finset.mem_range]
        by_contra h
        exact hs (dif_neg h))
  have hz_apply : ∀ s : ℕ, z s = if h : s < r + 1 then w.1 ⟨s, by omega⟩ else 0 := fun _ => rfl
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_lo
  have hpow_hi : ∀ i : Fin (2 * (k + 1)), ¬ i.1 < r + 1 → 2 ^ r + 1 < degC0'' k i := by
    intro i hi
    unfold degC0''
    split_ifs with h
    · have h1 : 2 ^ (r + 1) ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
      omega
    · have h1 : 2 ^ r < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ (i.1 - (k + 1)) := Nat.one_le_two_pow
      have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have h4' : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hr_hi
      omega
  refine ⟨{
    M := M
    numSimple := 0, M_simple := Fin.elim0, hM_simple := fun j => j.elim0
    u_simple := Fin.elim0, hu_deg := fun j => j.elim0, hu_cyc := fun j => j.elim0
    a_simple := Fin.elim0, ha_simple := fun j => j.elim0
    numStd := 1, r_std := fun _ => r, hr_lo := fun _ => hr_lo, hr_hi := fun _ => hr_hi
    isUpper := fun _ => false, hM_std := fun _ => by simp [auxStdDeg]
    z_std := fun _ => z
    hz_deg := fun _ s => by
      rw [hz_apply]
      split_ifs with hs
      · have hdeg : degC0'' k ⟨s, by omega⟩ = 2 ^ s := by
          unfold degC0''; split_ifs with h; rfl; simp only [] at h; omega
        have h1 := w.2.1 ⟨s, by omega⟩
        rw [hdeg] at h1
        exact h1
      · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
    hz_supp := fun _ j hj => by dsimp only at hj; rw [hz_apply, dif_neg (by omega)]
    hz_cyc := fun _ => by
      have hsum : (∑ s : Fin (r + 1), z s.1 * Specs.SteenrodAlgebra.sq (2 ^ s.1)) =
          ∑ i : Fin (2 * (k + 1)), w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (2 * (k + 1)) => i.1 < r + 1)]
        have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => ¬ i.1 < r + 1),
            w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [(w.2.1 i).1 (hpow_hi i (Finset.mem_filter.1 hi).2), zero_mul]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun s _ => ⟨⟨s.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
          (fun i hi => by
            have hlt : i.1 < r + 1 := (Finset.mem_filter.1 hi).2
            have hdeg : degC0'' k i = 2 ^ i.1 := by unfold degC0''; split_ifs; rfl; omega
            rw [hz_apply, dif_pos hlt, hdeg])
      rw [hsum, w.2.2]
    c_std := fun _ => 1
    hc_std := fun _ => by simp [auxStdDeg, one_mem_steenrodDegreePiece_zero]
    hdecomp := fun i => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, one_mul, auxStdVec, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs with hi
      · rw [hz_apply, dif_pos hi]
      · exact (w.2.1 i).1 (hpow_hi i hi)
  }, rfl⟩

private lemma auxAllowedSubmodule_eq_top {k : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D) :
    ∀ N : ℕ, N < 3 * 2 ^ k + 1 → auxAllowedSubmodule k hk M N = ⊤ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNlt
    by_cases hle1 : N ≤ 1
    · rw [eq_top_iff]; intro w _
      rw [kerC0Submodule_eq_zero_of_le_one k N hle1 w]; exact Submodule.zero_mem _
    · have hN2 : 2 ≤ N := by omega
      have hdecomp : decomposableKerSubmodule k N ≤ auxAllowedSubmodule k hk M N := by
        unfold decomposableKerSubmodule
        rw [Submodule.span_le]
        rintro w ⟨N', hlt, b, hb, w', hw⟩
        have hw' : w' ∈ auxAllowedSubmodule k hk M N' := by rw [ih N' hlt (by omega)]; trivial
        exact mul_mem_auxAllowedSubmodule (le_of_lt hlt) hb hw' hw
      by_cases hSimple : (Even N ∧ 2 ≤ N) ∨ N = 2 ^ (k + 1) + 1 ∨ N = 2 ^ k + 1
      · rw [eq_top_iff]; intro w _
        exact simple_mem_auxAllowed hk M hSimple w
      · by_cases hStd : ∃ r : ℕ, 2 ≤ r ∧ r < k ∧ N = 2 ^ r + 1
        · rcases hStd with ⟨r, hr_lo, hr_hi, rfl⟩
          rw [eq_top_iff]; intro w _
          exact lowerStd_mem_auxAllowed hk M hr_lo hr_hi w
        · push_neg at hSimple hStd
          apply submodule_eq_top_of_dual_eq_zero; intro φ hφ
          exact aux_kerC0_vanish hk hP sec D hD N hN2 hNlt
            (fun he => by have := hSimple.1 he; omega) hSimple.2.1 hSimple.2.2 hStd φ
            (fun w hw => hφ w (hdecomp hw))

/-- Main theorem for card `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`. -/
theorem auxCycleDecomp : AuxCycleDecomp := by
  intro k hk N hN w hw_deg hw_cyc
  obtain ⟨M⟩ := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic.ademRightMulMatrixExists k hk
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  obtain ⟨sec⟩ := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic.barToC0SectionExists k hk M P hP
  obtain ⟨D, hD⟩ := HopfInvariantOne.Impl.Chapter2Ext.Main.theorem262 (k + 1) (by omega)
  have hNlt : N < 3 * 2 ^ k + 1 := by
    rcases hN with ⟨r, _, hr_hi, rfl | rfl⟩
    · have h1 : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hr_hi
      omega
    · have h1 : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hr_hi
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      omega
  have htop := auxAllowedSubmodule_eq_top hk M hP sec D hD N hNlt
  have hmem : (⟨w, hw_deg, hw_cyc⟩ : kerC0Submodule k N) ∈ auxAllowedSubmodule k hk M N := by
    rw [htop]; trivial
  rcases hmem with ⟨d, _⟩
  exact ⟨d⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Basic

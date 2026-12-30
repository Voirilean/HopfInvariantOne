import Mathlib.LinearAlgebra.Basis.VectorSpace
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux

/-!
# Bar-to-`C_0''` Linear Section `s₁` up to Internal Degree `2^{k+2} + 1` (`k ≥ 3`)

Implements `BarToC0SectionExists` for card `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_SECTION`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux

local notation "Sq" k:max => Specs.SteenrodAlgebra.sq k

/-! ### Linear lifting over `ZMod 2` with optional prescribed generator -/

private noncomputable def linearLift {V W U : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Module (ZMod 2) U]
    (T : V →ₗ[ZMod 2] U) (D : W →ₗ[ZMod 2] U)
    (hsurj : ∀ x : V, ∃ w : W, D w = T x) :
    { L : V →ₗ[ZMod 2] W // ∀ x : V, D (L x) = T x } := by
  let B := Basis.ofVectorSpace (ZMod 2) V
  let f : Basis.ofVectorSpaceIndex (ZMod 2) V → W :=
    fun b => Classical.choose (hsurj (B b))
  refine ⟨B.constr (ZMod 2) f, fun x => ?_⟩
  have hcomp : D.comp (B.constr (ZMod 2) f) = T := by
    apply B.ext
    intro b
    simp only [LinearMap.comp_apply, Basis.constr_basis]
    exact Classical.choose_spec (hsurj (B b))
  exact LinearMap.congr_fun hcomp x

private noncomputable def linearLiftWithGen {V W U : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Module (ZMod 2) U]
    (T : V →ₗ[ZMod 2] U) (D : W →ₗ[ZMod 2] U)
    (hsurj : ∀ x : V, ∃ w : W, D w = T x)
    (x₀ : V) (hx₀ : x₀ ≠ 0) (w₀ : W) (hw₀ : D w₀ = T x₀) :
    { L : V →ₗ[ZMod 2] W // (∀ x : V, D (L x) = T x) ∧ L x₀ = w₀ } := by
  let S : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {x₀}
  have hex := Submodule.exists_isCompl S
  let C : Submodule (ZMod 2) V := Classical.choose hex
  have hSC : IsCompl S C := Classical.choose_spec hex
  let eS : ZMod 2 ≃ₗ[ZMod 2] S := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V x₀ hx₀
  let LS : S →ₗ[ZMod 2] W :=
    (LinearMap.toSpanSingleton (ZMod 2) W w₀).comp eS.symm.toLinearMap
  have hLS_x₀ : LS ⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩ = w₀ := by
    have he1 : eS 1 = ⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩ := by
      ext; change (1 : ZMod 2) • x₀ = x₀; exact one_smul _ _
    rw [← he1]
    simp [LS]
  have hLS_D : ∀ y : S, D (LS y) = T y.1 := by
    intro y
    obtain ⟨c, rfl⟩ := eS.surjective y
    have hce : (eS c : V) = c • x₀ := rfl
    simp [LS, hce, hw₀]
  let LC := linearLift (T.comp C.subtype) D (fun y => hsurj y.1)
  let eSC : (S × C) ≃ₗ[ZMod 2] V := Submodule.prodEquivOfIsCompl S C hSC
  let L : V →ₗ[ZMod 2] W := (LS.coprod LC.1).comp eSC.symm.toLinearMap
  refine ⟨L, fun x => ?_, ?_⟩
  · obtain ⟨⟨y, z⟩, rfl⟩ := eSC.surjective x
    simp [L, eSC, hLS_D, LC.2]
  · have hpair : eSC (⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩, 0) = x₀ := by
      simp [eSC]
    rw [← hpair]
    simp [L, hLS_x₀]

/-! ### Construction of `s₁` for each `q ∈ {0, 1, 2}` -/

private noncomputable def buildS1_0 {k : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (d : ℕ) (hd : 1 ≤ d)
    (hle : d + mStarDeg (k + 1) 0 ≤ 2 ^ (k + 2) + 1) :
    { L : steenrodDegreePiece d →ₗ[ZMod 2] homC0Submodule k (d + mStarDeg (k + 1) 0) //
      (∀ x, diffC0 k (L x).1 = target0 k P d x) ∧
      (∀ i : Fin (2 * (k + 1)), degC0'' k i = d →
        (L ⟨Sq d, sq_mem_degreePiece d⟩).1 = fun j => if j = i then 1 else 0) } := by
  classical
  have hm0 : mStarDeg (k + 1) 0 = 0 := by simp [mStarDeg]
  have hdle : d ≤ 2 ^ (k + 2) + 1 := by omega
  let D : homC0Submodule k (d + mStarDeg (k + 1) 0) →ₗ[ZMod 2] SteenrodAlgebra :=
    (diffC0 k).comp (homC0Submodule k _).subtype
  have hsurj : ∀ x : steenrodDegreePiece d,
      ∃ w : homC0Submodule k (d + mStarDeg (k + 1) 0), D w = target0 k P d x := by
    intro x
    obtain ⟨v, hv, hdv⟩ := target0_mem_imC0 hk M P hP hd hdle x
    exact ⟨⟨v, by simpa [hm0] using hv⟩, hdv⟩
  by_cases hgen : ∃ i : Fin (2 * (k + 1)), degC0'' k i = d
  · let i₀ : Fin (2 * (k + 1)) := Classical.choose hgen
    have hi₀ : degC0'' k i₀ = d := Classical.choose_spec hgen
    let w₀ : homC0Submodule k (d + mStarDeg (k + 1) 0) :=
      ⟨fun j => if j = i₀ then 1 else 0, by
        intro j
        by_cases hj : j = i₀
        · subst hj
          refine ⟨fun hlt => by omega, ?_⟩
          have hsub : d + mStarDeg (k + 1) 0 - degC0'' k i₀ = 0 := by omega
          dsimp only
          rw [if_pos rfl, hsub, ← sq_zero]
          exact sq_mem_degreePiece 0
        · simp [hj]⟩
    have hw₀ : D w₀ = target0 k P d ⟨Sq d, sq_mem_degreePiece d⟩ := by
      have hd1 : d ≠ 2 ^ (k + 1) := hi₀ ▸ degC0''_ne_pow_succ k i₀
      have hd2 : d ≠ 2 ^ (k + 2) := hi₀ ▸ degC0''_ne_pow_succ2 k i₀
      simp [D, w₀, diffC0, target0, hi₀, hd1, hd2]
    have hx₀ : (⟨Sq d, sq_mem_degreePiece d⟩ : steenrodDegreePiece d) ≠ 0 :=
      fun h => sq_ne_zero_of_pairing P hP d (congrArg Subtype.val h)
    let L := linearLiftWithGen (target0 k P d) D hsurj
      ⟨Sq d, sq_mem_degreePiece d⟩ hx₀ w₀ hw₀
    refine ⟨L.1, L.2.1, fun i hi => ?_⟩
    have hieq : i = i₀ := degC0''_injective k (hi.trans hi₀.symm)
    subst hieq
    exact congrArg Subtype.val L.2.2
  · let L := linearLift (target0 k P d) D hsurj
    exact ⟨L.1, L.2, fun i hi => absurd ⟨i, hi⟩ hgen⟩

private noncomputable def buildS1_1 {k : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (d : ℕ) (hd : 1 ≤ d)
    (hle : d + mStarDeg (k + 1) 1 ≤ 2 ^ (k + 2) + 1) :
    { L : steenrodDegreePiece d →ₗ[ZMod 2] homC0Submodule k (d + mStarDeg (k + 1) 1) //
      (∀ x, diffC0 k (L x).1 = x.1 * Sq (2 ^ (k + 1))) ∧
      (∀ r : Fin (k + 1), 2 ^ r.1 = d →
        (L ⟨Sq d, sq_mem_degreePiece d⟩).1 = M.entry ⟨r.1, by omega⟩) } := by
  classical
  have hm1 : mStarDeg (k + 1) 1 = 2 ^ (k + 1) := by simp [mStarDeg]
  have hdle : d ≤ 2 ^ (k + 1) + 1 := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    omega
  let D : homC0Submodule k (d + mStarDeg (k + 1) 1) →ₗ[ZMod 2] SteenrodAlgebra :=
    (diffC0 k).comp (homC0Submodule k _).subtype
  let T1 : steenrodDegreePiece d →ₗ[ZMod 2] SteenrodAlgebra :=
    (LinearMap.mulRight (ZMod 2) (Sq (2 ^ (k + 1)))).comp (steenrodDegreePiece d).subtype
  have hsurj : ∀ x : steenrodDegreePiece d,
      ∃ w : homC0Submodule k (d + mStarDeg (k + 1) 1), D w = T1 x := by
    intro x
    obtain ⟨v, hv, hdv⟩ := mul_sq_pow_succ_mem_imC0 hk M hd hdle x.2
    exact ⟨⟨v, by simpa [hm1] using hv⟩, hdv⟩
  by_cases hgen : ∃ r : Fin (k + 1), 2 ^ r.1 = d
  · let r₀ : Fin (k + 1) := Classical.choose hgen
    have hr₀ : 2 ^ r₀.1 = d := Classical.choose_spec hgen
    let w₀ : homC0Submodule k (d + mStarDeg (k + 1) 1) :=
      ⟨M.entry ⟨r₀.1, by omega⟩, fun j => by simpa [hm1, hr₀] using M.hdeg ⟨r₀.1, by omega⟩ j⟩
    have hw₀ : D w₀ = T1 ⟨Sq d, sq_mem_degreePiece d⟩ := by
      simp only [D, w₀, T1, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.mulRight_apply, diffC0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← M.hadem ⟨r₀.1, by omega⟩, hr₀]
    have hx₀ : (⟨Sq d, sq_mem_degreePiece d⟩ : steenrodDegreePiece d) ≠ 0 :=
      fun h => sq_ne_zero_of_pairing P hP d (congrArg Subtype.val h)
    let L := linearLiftWithGen T1 D hsurj ⟨Sq d, sq_mem_degreePiece d⟩ hx₀ w₀ hw₀
    refine ⟨L.1, L.2.1, fun r hr => ?_⟩
    have hreq : r = r₀ := by
      ext; exact Nat.pow_right_injective (by omega : 2 ≤ 2) (hr.trans hr₀.symm)
    subst hreq
    exact congrArg Subtype.val L.2.2
  · let L := linearLift T1 D hsurj
    exact ⟨L.1, L.2, fun r hr => absurd ⟨r, hr⟩ hgen⟩

private noncomputable def buildS1_2 {k : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (hle : d + mStarDeg (k + 1) 2 ≤ 2 ^ (k + 2) + 1) :
    { L : steenrodDegreePiece d →ₗ[ZMod 2] homC0Submodule k (d + mStarDeg (k + 1) 2) //
      ∀ x, diffC0 k (L x).1 = x.1 * Sq (2 ^ (k + 2)) } := by
  have hm2 : mStarDeg (k + 1) 2 = 2 ^ (k + 2) := by simp [mStarDeg]
  have hd1 : d = 1 := by omega
  let D : homC0Submodule k (d + mStarDeg (k + 1) 2) →ₗ[ZMod 2] SteenrodAlgebra :=
    (diffC0 k).comp (homC0Submodule k _).subtype
  let T2 : steenrodDegreePiece d →ₗ[ZMod 2] SteenrodAlgebra :=
    (LinearMap.mulRight (ZMod 2) (Sq (2 ^ (k + 2)))).comp (steenrodDegreePiece d).subtype
  have hsurj : ∀ x : steenrodDegreePiece d,
      ∃ w : homC0Submodule k (d + mStarDeg (k + 1) 2), D w = T2 x := by
    intro x
    obtain ⟨v, hv, hdv⟩ := mul_sq_pow_succ2_mem_imC0 (k := k) (by simpa [hd1] using x.2)
    exact ⟨⟨v, by simpa [hm2, hd1] using hv⟩, hdv⟩
  exact linearLift T2 D hsurj

/-! ### Main theorem `barToC0SectionExists` -/

theorem barToC0SectionExists : BarToC0SectionExists := by
  intro k hk M P hP
  let s1Fun : ∀ (q : Fin 3) (d : ℕ), 1 ≤ d → d + mStarDeg (k + 1) q ≤ 2 ^ (k + 2) + 1 →
      steenrodDegreePiece d →ₗ[ZMod 2] (Fin (2 * (k + 1)) → SteenrodAlgebra) :=
    fun q d hd hle =>
      match q with
      | ⟨0, _⟩ => (homC0Submodule k _).subtype.comp (buildS1_0 hk M P hP d hd hle).1
      | ⟨1, _⟩ => (homC0Submodule k _).subtype.comp (buildS1_1 hk M P hP d hd hle).1
      | ⟨2, _⟩ => (homC0Submodule k _).subtype.comp (buildS1_2 d hd hle).1
  refine ⟨{
    s1 := s1Fun
    hs1_deg := fun q d hd hle x i => by
      rcases q with ⟨_ | _ | _ | n, hq⟩
      · exact ((buildS1_0 hk M P hP d hd hle).1 x).2 i
      · exact ((buildS1_1 hk M P hP d hd hle).1 x).2 i
      · exact ((buildS1_2 d hd hle).1 x).2 i
      · omega
    hs1_diff0 := fun d hd hle x => (buildS1_0 hk M P hP d hd hle).2.1 x
    hs1_diff1 := fun d hd hle x => (buildS1_1 hk M P hP d hd hle).2.1 x
    hs1_diff2 := fun d hd hle x => (buildS1_2 d hd hle).2 x
    hs1_gen0 := fun i hd hle => (buildS1_0 hk M P hP (degC0'' k i) hd hle).2.2 i rfl
    hs1_gen1 := fun r hd hle => (buildS1_1 hk M P hP (2 ^ r.1) hd hle).2.2 r rfl
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic

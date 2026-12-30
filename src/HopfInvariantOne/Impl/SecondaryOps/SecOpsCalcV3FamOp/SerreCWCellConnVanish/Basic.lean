import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.RadialExt

/-!
# Vanishing of Mod 2 Singular Cohomology for `m`-Connected Spaces

Proves `ConnectedCohomologyVanishingStatement`: if `F` is `m`-connected, then
`Subsingleton (SingCohomology F k)` for all `1 ≤ k ≤ m`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish

/-! ### Face-map coordinates and dropping a zero coordinate -/

private lemma faceMap_apply_val {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (j : Fin (n + 2)) :
    (faceMap i t).1 j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), t.1 a := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private lemma faceMap_apply_self {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) :
    (faceMap i t).1 i = 0 := by
  rw [faceMap_apply_val]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  exfalso
  exact Fin.succAbove_ne i a (Finset.mem_filter.mp ha).2

private lemma faceMap_apply_succAbove {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n)
    (a : Fin (n + 1)) : (faceMap i t).1 (i.succAbove a) = t.1 a := by
  rw [faceMap_apply_val]
  have hfilt : Finset.univ.filter (fun b : Fin (n + 1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp [Fin.succAbove_right_injective.eq_iff]
  rw [hfilt, Finset.sum_singleton]

/-- Left inverse of `faceMap i` on the `i`-th face `{ x : Δ^{n+1} | x_i = 0 }`. -/
private noncomputable def dropFace {n : ℕ} (i : Fin (n + 2))
    (x : { x : StdSimplex (n + 1) // x.1 i = 0 }) : StdSimplex n :=
  ⟨fun a => x.1.1 (i.succAbove a), by
    have hsum : (∑ j : Fin (n + 2), x.1.1 j) = 1 := x.1.2
    rw [Fin.sum_univ_succAbove _ i, x.2, zero_add] at hsum
    exact hsum⟩

private lemma continuous_dropFace {n : ℕ} (i : Fin (n + 2)) :
    Continuous (dropFace (n := n) i) := by
  refine Continuous.subtype_mk (continuous_pi (fun a => ?_)) _
  exact (continuous_apply (i.succAbove a)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

private lemma faceMap_dropFace {n : ℕ} (i : Fin (n + 2))
    (x : { x : StdSimplex (n + 1) // x.1 i = 0 }) :
    faceMap i (dropFace i x) = x.1 := by
  ext j
  refine Fin.succAboveCases i ?_ ?_ j
  · exact congrArg NNReal.toReal ((faceMap_apply_self i (dropFace i x)).trans x.2.symm)
  · intro a
    exact congrArg NNReal.toReal (faceMap_apply_succAbove i (dropFace i x) a)

private lemma dropFace_faceMap {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) :
    dropFace i ⟨faceMap i t, faceMap_apply_self i t⟩ = t := by
  ext a
  exact congrArg NNReal.toReal (faceMap_apply_succAbove i t a)

/-- If `x ∈ Δ^{n+2}` has `x_{i.castSucc} = 0` and `x_{j.succ} = 0` with `i ≤ j`, then
both face-drops come from a common `n`-simplex `y`. -/
private lemma exists_common_subface {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (x : StdSimplex (n + 2)) (ha : x.1 i.castSucc = 0) (hb : x.1 j.succ = 0) :
    ∃ y : StdSimplex n,
      dropFace j.succ ⟨x, hb⟩ = faceMap i y ∧
      dropFace i.castSucc ⟨x, ha⟩ = faceMap j y := by
  let x_b : StdSimplex (n + 1) := dropFace j.succ ⟨x, hb⟩
  have hxb_i : x_b.1 i = 0 := by
    show x.1 (j.succ.succAbove i) = 0
    have hlt : i.castSucc < j.succ := by
      show i.1 < j.1 + 1
      exact Nat.lt_succ_of_le hij
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    exact ha
  let y : StdSimplex n := dropFace i ⟨x_b, hxb_i⟩
  have hfi : faceMap i y = x_b := faceMap_dropFace i ⟨x_b, hxb_i⟩
  refine ⟨y, hfi.symm, ?_⟩
  have h1 : faceMap j.succ (faceMap i y) = x := by
    rw [hfi]
    exact faceMap_dropFace j.succ ⟨x, hb⟩
  have h2 : faceMap i.castSucc (faceMap j y) = x := by
    have hcomp := congrFun (congrArg DFunLike.coe (faceMap_comp_faceMap hij)) y
    exact hcomp.symm.trans h1
  ext a
  show ((dropFace i.castSucc ⟨x, ha⟩).1 a : ℝ) = ((faceMap j y).1 a : ℝ)
  apply congrArg NNReal.toReal
  show x.1 (i.castSucc.succAbove a) = (faceMap j y).1 a
  rw [← h2, faceMap_apply_succAbove]

/-! ### Gluing continuous maps on the faces of `∂Δ^{n+1}` -/

private noncomputable def glueBdry {n : ℕ} {F : Type} [TopologicalSpace F]
    (f : Fin (n + 2) → C(StdSimplex n, F))
    (hcompat : ∀ (i j : Fin (n + 2)) (x : StdSimplex (n + 1)) (hi : x.1 i = 0) (hj : x.1 j = 0),
      f i (dropFace i ⟨x, hi⟩) = f j (dropFace j ⟨x, hj⟩)) :
    { g : C(SimplexBdry (n + 1), F) //
      ∀ (i : Fin (n + 2)) (t : StdSimplex n),
        g ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩ = f i t } := by
  classical
  let gfun : SimplexBdry (n + 1) → F := fun x =>
    let i := Classical.choose x.2
    let hi : x.1.1 i = 0 := Classical.choose_spec x.2
    f i (dropFace i ⟨x.1, hi⟩)
  have hg_eval : ∀ (i : Fin (n + 2)) (x : SimplexBdry (n + 1)) (hi : x.1.1 i = 0),
      gfun x = f i (dropFace i ⟨x.1, hi⟩) := by
    intro i x hi
    exact hcompat (Classical.choose x.2) i x.1 (Classical.choose_spec x.2) hi
  have hcont : Continuous gfun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let S : Fin (n + 2) → Set (SimplexBdry (n + 1)) :=
      fun i => { x | x.1.1 i = 0 }
    have hS_closed : ∀ i, IsClosed (S i) := fun i => by
      have hci : Continuous (fun x : SimplexBdry (n + 1) => x.1.1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact isClosed_eq hci continuous_const
    have hpre : gfun ⁻¹' C = ⋃ i : Fin (n + 2), (S i ∩ gfun ⁻¹' C) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := x.2
        exact ⟨i, hi, hx⟩
      · rintro ⟨_, _, hx⟩
        exact hx
    rw [hpre]
    refine isClosed_iUnion_of_finite (fun i => ?_)
    have hcont_i : Continuous (fun y : S i => gfun y.1) := by
      have heq : (fun y : S i => gfun y.1) =
          fun y : S i => f i (dropFace i ⟨y.1.1, y.2⟩) := by
        ext y
        exact hg_eval i y.1 y.2
      rw [heq]
      refine (f i).continuous.comp ((continuous_dropFace i).comp ?_)
      exact Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
    have hclosed_sub : IsClosed ((fun y : S i => gfun y.1) ⁻¹' C) :=
      hC.preimage hcont_i
    have himg : Subtype.val '' ((fun y : S i => gfun y.1) ⁻¹' C) = S i ∩ gfun ⁻¹' C := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨y, hyS, hyC, rfl⟩; exact ⟨hyS, hyC⟩
      · rintro ⟨hxS, hxC⟩; exact ⟨x, hxS, hxC, rfl⟩
    rw [← himg]
    exact (hS_closed i).isClosedMap_subtype_val _ hclosed_sub
  refine ⟨⟨gfun, hcont⟩, fun i t => ?_⟩
  show gfun ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩ = f i t
  rw [hg_eval i _ (faceMap_apply_self i t), dropFace_faceMap]

/-! ### Inductive Cone-Simplex System -/

/-- Compatible family of cone-simplex operators `cone d : Sing_d(F) → Sing_{d+1}(F)` for `d ≤ N`. -/
private structure ConeSystem (F : Type) [TopologicalSpace F] (x₀ : F) (N : ℕ) where
  cone : ∀ (d : ℕ), d ≤ N → SingSimplex F d → SingSimplex F (d + 1)
  face_zero : ∀ (d : ℕ) (hd : d ≤ N) (σ : SingSimplex F d),
    (cone d hd σ).comp (faceMap 0) = σ
  face_one_zero : ∀ (h0 : 0 ≤ N) (σ : SingSimplex F 0),
    (cone 0 h0 σ).comp (faceMap 1) = ContinuousMap.const (StdSimplex 0) x₀
  face_succ : ∀ (r : ℕ) (hr : r + 1 ≤ N) (σ : SingSimplex F (r + 1)) (j : Fin (r + 2)),
    (cone (r + 1) hr σ).comp (faceMap j.succ) =
      cone r (Nat.le_of_succ_le hr) (σ.comp (faceMap j))

/-- Base case `N = 0`: connect `x₀` to `σ(v₀)` via a path in `F`. -/
private noncomputable def buildConeZero {F : Type} [TopologicalSpace F]
    (hP : PathConnectedSpace F) (x₀ : F) : ConeSystem F x₀ 0 := by
  let pt0 : StdSimplex 0 := barycenter 0
  have huniq : ∀ t : StdSimplex 0, t = pt0 := by
    intro t
    ext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst hi
    have h1 : t.1 (0 : Fin 1) = 1 := by
      have hs : (∑ j : Fin 1, t.1 j) = 1 := t.2
      simpa using hs
    have h2 : pt0.1 (0 : Fin 1) = 1 := by
      have hs : (∑ j : Fin 1, pt0.1 j) = 1 := pt0.2
      simpa using hs
    exact congrArg NNReal.toReal (h1.trans h2.symm)
  let coord1 : C(StdSimplex 1, unitInterval) :=
    ⟨fun x => ⟨(x.1 (1 : Fin 2) : ℝ), ⟨NNReal.coe_nonneg _, by
        have hsum := stdSimplex_sum_coe x
        rw [Fin.sum_univ_two] at hsum
        linarith [NNReal.coe_nonneg (x.1 (0 : Fin 2))]⟩⟩,
      Continuous.subtype_mk
        (NNReal.continuous_coe.comp
          ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)) _⟩
  let h0 : SingSimplex F 0 → SingSimplex F 1 :=
    fun σ => (hP.somePath x₀ (σ pt0)).toContinuousMap.comp coord1
  refine
    { cone := fun d hd => by
        have hd0 : d = 0 := Nat.le_zero.mp hd
        subst hd0
        exact h0
      face_zero := fun d hd σ => by
        have hd0 : d = 0 := Nat.le_zero.mp hd
        subst hd0
        ext t
        have ht : t = pt0 := huniq t
        subst ht
        have hc : coord1 (faceMap 0 pt0) = 1 := by
          apply Subtype.ext
          show ((faceMap 0 pt0).1 (1 : Fin 2) : ℝ) = 1
          have h01 : (0 : Fin 2).succAbove (0 : Fin 1) = (1 : Fin 2) := rfl
          rw [← h01, faceMap_apply_succAbove]
          have hpt : pt0.1 (0 : Fin 1) = 1 := by
            have hs : (∑ j : Fin 1, pt0.1 j) = 1 := pt0.2
            simpa using hs
          simp [hpt]
        change (hP.somePath x₀ (σ pt0)) (coord1 (faceMap 0 pt0)) = σ pt0
        rw [hc]
        exact (hP.somePath x₀ (σ pt0)).target
      face_one_zero := fun _ σ => by
        ext t
        have ht : t = pt0 := huniq t
        subst ht
        have hc : coord1 (faceMap 1 pt0) = 0 := by
          apply Subtype.ext
          show ((faceMap 1 pt0).1 (1 : Fin 2) : ℝ) = 0
          rw [faceMap_apply_self]
          rfl
        change (hP.somePath x₀ (σ pt0)) (coord1 (faceMap 1 pt0)) = x₀
        rw [hc]
        exact (hP.somePath x₀ (σ pt0)).source
      face_succ := fun r hr => by omega }

/-- Inductive step `r → r + 1` (for `1 ≤ r + 1 ≤ m`). -/
private noncomputable def buildConeSucc {m : ℕ} {F : Type} [TopologicalSpace F]
    (hF : IsNConnected m F) (x₀ : F) (r : ℕ) (hr : r + 1 ≤ m)
    (prev : ConeSystem F x₀ r) : ConeSystem F x₀ (r + 1) := by
  let extSimplex : ∀ σ : SingSimplex F (r + 1),
      { h : SingSimplex F (r + 2) //
        h.comp (faceMap 0) = σ ∧
        ∀ j : Fin (r + 2), h.comp (faceMap j.succ) = prev.cone r (le_refl r) (σ.comp (faceMap j)) } := by
    intro σ
    let faces : Fin (r + 3) → C(StdSimplex (r + 1), F) :=
      Fin.cases σ (fun j => prev.cone r (le_refl r) (σ.comp (faceMap j)))
    have hcompat_ij : ∀ (i j : Fin (r + 2)), i ≤ j →
        ∀ (x : StdSimplex (r + 2)) (ha : x.1 i.castSucc = 0) (hb : x.1 j.succ = 0),
          faces i.castSucc (dropFace i.castSucc ⟨x, ha⟩) =
            faces j.succ (dropFace j.succ ⟨x, hb⟩) := by
      intro i j hij x ha hb
      obtain ⟨y, hyb, hya⟩ := exists_common_subface hij x ha hb
      rw [hya, hyb]
      cases i using Fin.cases with
      | zero =>
        change σ (faceMap j y) = (prev.cone r (le_refl r) (σ.comp (faceMap j))) (faceMap 0 y)
        exact (congrFun (congrArg DFunLike.coe
          (prev.face_zero r (le_refl r) (σ.comp (faceMap j)))) y).symm
      | succ i' =>
        cases r with
        | zero =>
          have hi0 : i' = 0 := Fin.eq_zero i'
          subst hi0
          have hj1 : j = 1 := by
            apply Fin.ext
            show j.1 = 1
            have hle : (1 : ℕ) ≤ j.1 := hij
            have hlt : j.1 < 2 := j.2
            omega
          subst hj1
          change (prev.cone 0 (le_refl 0) (σ.comp (faceMap 0))) (faceMap 1 y) =
            (prev.cone 0 (le_refl 0) (σ.comp (faceMap 1))) (faceMap 1 y)
          have h1 := congrFun (congrArg DFunLike.coe
            (prev.face_one_zero (le_refl 0) (σ.comp (faceMap 0)))) y
          have h2 := congrFun (congrArg DFunLike.coe
            (prev.face_one_zero (le_refl 0) (σ.comp (faceMap 1)))) y
          exact h1.trans h2.symm
        | succ s =>
          have hj_ne0 : j ≠ 0 := by
            intro h0
            rw [h0] at hij
            exact Fin.succ_ne_zero i' (le_antisymm hij (Fin.zero_le _))
          let j' : Fin (s + 2) := j.pred hj_ne0
          have hj_eq : j'.succ = j := Fin.succ_pred j hj_ne0
          have hij' : i' ≤ j' := by
            rw [← hj_eq] at hij
            exact Fin.succ_le_succ_iff.mp hij
          rw [← hj_eq]
          change ((prev.cone (s + 1) (le_refl _) (σ.comp (faceMap i'.castSucc))).comp (faceMap j'.succ)) y =
            ((prev.cone (s + 1) (le_refl _) (σ.comp (faceMap j'.succ))).comp (faceMap i'.succ)) y
          have h1 := congrFun (congrArg DFunLike.coe
            (prev.face_succ s (le_refl _) (σ.comp (faceMap i'.castSucc)) j')) y
          have h2 := congrFun (congrArg DFunLike.coe
            (prev.face_succ s (le_refl _) (σ.comp (faceMap j'.succ)) i')) y
          rw [h1, h2]
          congr 1
          rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, faceMap_comp_faceMap hij']
    have hfaces_congr : ∀ {a a' : Fin (r + 3)} (h : a = a') (x : StdSimplex (r + 2))
        (ha : x.1 a = 0) (ha' : x.1 a' = 0),
        faces a (dropFace a ⟨x, ha⟩) = faces a' (dropFace a' ⟨x, ha'⟩) := by
      rintro a a' rfl x ha ha'
      rfl
    have hcompat_lt : ∀ (a b : Fin (r + 3)), a < b →
        ∀ (x : StdSimplex (r + 2)) (ha : x.1 a = 0) (hb : x.1 b = 0),
          faces a (dropFace a ⟨x, ha⟩) = faces b (dropFace b ⟨x, hb⟩) := by
      intro a b hab x ha hb
      let i : Fin (r + 2) := a.castPred (Fin.ne_last_of_lt hab)
      let j : Fin (r + 2) := b.pred (Fin.ne_zero_of_lt hab)
      have ha_eq : i.castSucc = a := Fin.castSucc_castPred a (Fin.ne_last_of_lt hab)
      have hb_eq : j.succ = b := Fin.succ_pred b (Fin.ne_zero_of_lt hab)
      have hij : i ≤ j := by
        show i.1 ≤ j.1
        have ha1 : i.1 = a.1 := congrArg Fin.val ha_eq
        have hb1 : j.1 + 1 = b.1 := congrArg Fin.val hb_eq
        have hlt : a.1 < b.1 := hab
        omega
      have ha' : x.1 i.castSucc = 0 := by rwa [ha_eq]
      have hb' : x.1 j.succ = 0 := by rwa [hb_eq]
      exact (hfaces_congr ha_eq.symm x ha ha').trans
        ((hcompat_ij i j hij x ha' hb').trans (hfaces_congr hb_eq x hb' hb))
    have hcompat : ∀ (a b : Fin (r + 3)) (x : StdSimplex (r + 2)) (ha : x.1 a = 0) (hb : x.1 b = 0),
        faces a (dropFace a ⟨x, ha⟩) = faces b (dropFace b ⟨x, hb⟩) := by
      intro a b x ha hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hcompat_lt a b hab x ha hb
      · rfl
      · exact (hcompat_lt b a hba x hb ha).symm
    let glued := glueBdry faces hcompat
    have hnull : ContinuousMap.Homotopic
        (glued.1.comp ((bdryHomeoSphere (r + 1)).symm : C(Sphere (r + 1), SimplexBdry (r + 2))))
        (ContinuousMap.const (Sphere (r + 1)) x₀) :=
      hF.2 (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hr _ _
    let extd := extendFromBdry (r + 1) x₀ glued.1 hnull
    refine ⟨extd.1, ?_, ?_⟩
    · ext t
      exact (extd.2 ⟨faceMap 0 t, ⟨0, faceMap_apply_self 0 t⟩⟩).trans (glued.2 0 t)
    · intro j
      ext t
      exact (extd.2 ⟨faceMap j.succ t, ⟨j.succ, faceMap_apply_self j.succ t⟩⟩).trans (glued.2 j.succ t)
  refine
    { cone := fun d hd σ =>
        if h : d ≤ r then prev.cone d h σ
        else
          have hdeq : d = r + 1 := by omega
          hdeq ▸ (extSimplex (hdeq ▸ σ)).1
      face_zero := fun d hd σ => by
        by_cases h : d ≤ r
        · simp only [dif_pos h]
          exact prev.face_zero d h σ
        · have hdeq : d = r + 1 := by omega
          subst hdeq
          simp only [dif_neg h]
          exact (extSimplex σ).2.1
      face_one_zero := fun _ σ => by
        simp only [dif_pos (Nat.zero_le r)]
        exact prev.face_one_zero (Nat.zero_le r) σ
      face_succ := fun k hk σ j => by
        by_cases h : k + 1 ≤ r
        · simp only [dif_pos h, dif_pos (Nat.le_of_succ_le h)]
          exact prev.face_succ k h σ j
        · have hkeq : k = r := by omega
          subst hkeq
          simp only [dif_neg h, dif_pos (le_refl k)]
          exact (extSimplex σ).2.2 j }

private noncomputable def buildCone {m : ℕ} {F : Type} [TopologicalSpace F]
    (hF : IsNConnected m F) (x₀ : F) : ∀ (N : ℕ), N ≤ m → ConeSystem F x₀ N
  | 0, _ => buildConeZero hF.1 x₀
  | r + 1, hr => buildConeSucc hF x₀ r hr (buildCone hF x₀ r (Nat.le_of_succ_le hr))

/-! ### Main Theorem -/

/-- Main theorem: an `m`-connected space `F` has trivial mod 2 singular cohomology
`H^k(F; ℤ₂)` in all degrees `1 ≤ k ≤ m`. -/
theorem connectedCohomologyVanishing : ConnectedCohomologyVanishingStatement := by
  intro m F _ hF k hk1 hkm
  cases k with
  | zero => omega
  | succ n =>
    haveI : Nonempty F := hF.1.nonempty
    let x₀ : F := Classical.arbitrary F
    let cs : ConeSystem F x₀ (n + 1) := buildCone hF x₀ (n + 1) hkm
    refine subsingleton_of_forall_eq (0 : SingCohomology F (n + 1)) (fun z => ?_)
    induction z using Quotient.inductionOn' with
    | h φ =>
      change Submodule.Quotient.mk φ = (0 : SingCohomology F (n + 1))
      rw [Submodule.Quotient.mk_eq_zero]
      let ψ : SingCochain F n := fun τ => φ.1 (cs.cone n (Nat.le_succ n) τ)
      refine ⟨ψ, ?_⟩
      apply Subtype.ext
      ext σ
      have hcoc : coboundary F (n + 1) φ.1 (cs.cone (n + 1) (le_refl _) σ) = 0 := by
        have hmem : coboundary F (n + 1) φ.1 = 0 := φ.2
        rw [hmem]
        rfl
      change (∑ j : Fin (n + 2), φ.1 (cs.cone n (Nat.le_succ n) (σ.comp (faceMap j)))) = φ.1 σ
      have hsplit :
          coboundary F (n + 1) φ.1 (cs.cone (n + 1) (le_refl _) σ) =
            φ.1 σ + ∑ j : Fin (n + 2), φ.1 (cs.cone n (Nat.le_succ n) (σ.comp (faceMap j))) := by
        change (∑ i : Fin (n + 3), φ.1 ((cs.cone (n + 1) (le_refl _) σ).comp (faceMap i))) = _
        rw [Fin.sum_univ_succ, cs.face_zero (n + 1) (le_refl _) σ]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [cs.face_succ n (le_refl _) σ j]
      rw [hsplit] at hcoc
      have heq := add_eq_zero_iff_eq_neg.mp hcoc
      rw [CharTwo.neg_eq] at heq
      exact heq.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic

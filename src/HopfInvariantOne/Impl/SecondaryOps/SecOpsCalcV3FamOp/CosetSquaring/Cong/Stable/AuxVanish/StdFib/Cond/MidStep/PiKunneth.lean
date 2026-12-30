import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma

/-!
# Stable-Range Finite-Product Künneth Splitting and Transgression Vanishing

1. `piCohomSplit_of_isNConnected`: for `n ≥ 1`, `n`-connected spaces `X : Fin (J + 1) → Type`,
   and `1 ≤ q ≤ 2n + 1`, every class in `H^q(∀ j, X j; ℤ₂)` is a sum of coordinate pullbacks
   `∑ j, (ContinuousMap.eval j)^* (u_j j)`.
2. `k_pullback_eq_zero_of_evalSuspLoop_eq_incl`: converse to `exact_fiber_of_evalSuspLoop` in the
   stable range `q + 1 ≤ 2n`: if `evalSuspLoop z` lies in the image of `(homotopyFiberIncl k x₀)^*`,
   then `k^* z = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.PiKunneth

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

noncomputable section

private def piFinOneHomeo (X : Fin 1 → Type) [∀ j, TopologicalSpace (X j)] :
    (∀ j : Fin 1, X j) ≃ₜ X 0 where
  toFun f := f 0
  invFun x j := by
    have hj : j = 0 := Fin.eq_zero j
    exact hj ▸ x
  left_inv f := by
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj; rfl
  right_inv x := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun j => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj; exact continuous_id

private def piFinSuccHomeo {J : ℕ} (X : Fin (J + 2) → Type) [∀ j, TopologicalSpace (X j)] :
    (∀ j : Fin (J + 2), X j) ≃ₜ X 0 × (∀ j : Fin (J + 1), X j.succ) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k; rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext k; rfl
  continuous_toFun :=
    (continuous_apply 0).prod_mk (continuous_pi fun j => continuous_apply j.succ)
  continuous_invFun := continuous_pi fun j => by
    refine Fin.cases ?_ ?_ j
    · exact continuous_fst
    · intro k; exact (continuous_apply k).comp continuous_snd

/-- Stable-range Künneth splitting for finite products `∀ j : Fin (J + 1), X j` of `n`-connected
spaces (`n ≥ 1`, `1 ≤ q ≤ 2n + 1`). -/
theorem piCohomSplit_of_isNConnected :
    ∀ (J : ℕ) {n : ℕ} (_hn : 1 ≤ n)
      (X : Fin (J + 1) → Type) [∀ j, TopologicalSpace (X j)]
      (_hX : ∀ j, IsNConnected n (X j))
      (_b₀ : ∀ j, X j) {q : ℕ} (_hq1 : 1 ≤ q) (_hq2 : q ≤ 2 * n + 1)
      (u : SingCohomology (∀ j : Fin (J + 1), X j) q),
      ∃ u_j : ∀ j : Fin (J + 1), SingCohomology (X j) q,
        u = ∑ j : Fin (J + 1), cohomologyMap (ContinuousMap.eval j) q (u_j j)
  | 0, n, _, X, _, _, _, q, _, _, u => by
    let e := piFinOneHomeo X
    refine ⟨fun j => by
      have hj : j = 0 := Fin.eq_zero j
      exact hj ▸ cohomologyMap (e.symm : C(X 0, ∀ i : Fin 1, X i)) q u, ?_⟩
    rw [Fin.sum_univ_one]
    have hcomp : (e.symm : C(X 0, ∀ i : Fin 1, X i)).comp (ContinuousMap.eval (0 : Fin 1)) =
        ContinuousMap.id (∀ i : Fin 1, X i) := by
      ext f j
      have hj : j = 0 := Fin.eq_zero j
      subst hj; rfl
    change u = cohomologyMap (ContinuousMap.eval (0 : Fin 1)) q
      (cohomologyMap (e.symm : C(X 0, ∀ i : Fin 1, X i)) q u)
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomp, cohomologyMap_id, LinearMap.id_apply]
  | J + 1, n, hn, X, _, hX, b₀, q, hq1, hq2, u => by
    let e := piFinSuccHomeo X
    let Y := ∀ j : Fin (J + 1), X j.succ
    have hY : IsNConnected n Y := isNConnected_pi fun j => hX j.succ
    let u' : SingCohomology (X 0 × Y) q :=
      cohomologyMap (e.symm : C(X 0 × Y, ∀ j : Fin (J + 2), X j)) q u
    have hsplit := prodCohomSplit_of_isNConnected hn (hX 0) hY (b₀ 0) (fun j => b₀ j.succ) hq1 hq2 u'
    let u0 : SingCohomology (X 0) q := cohomologyMap (prodInl (fun j : Fin (J + 1) => b₀ j.succ)) q u'
    let uTail : SingCohomology Y q := cohomologyMap (prodInr (b₀ 0)) q u'
    obtain ⟨v_j, hv_j⟩ := piCohomSplit_of_isNConnected J hn (fun j => X j.succ)
      (fun j => hX j.succ) (fun j => b₀ j.succ) hq1 hq2 uTail
    refine ⟨Fin.cons u0 v_j, ?_⟩
    have hu_pull : u = cohomologyMap (e : C(∀ j : Fin (J + 2), X j, X 0 × Y)) q u' := by
      dsimp only [u']
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hid : (e.symm : C(X 0 × Y, ∀ j : Fin (J + 2), X j)).comp
          (e : C(∀ j : Fin (J + 2), X j, X 0 × Y)) = ContinuousMap.id _ := by
        ext f j; exact congrFun (e.left_inv f) j
      rw [hid, cohomologyMap_id, LinearMap.id_apply]
    rw [hu_pull, hsplit, map_add, Fin.sum_univ_succ]
    congr 1
    · rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl
    · change cohomologyMap (e : C(∀ j : Fin (J + 2), X j, X 0 × Y)) q
          (cohomologyMap ContinuousMap.snd q uTail) = _
      rw [hv_j, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl

/-- Converse to `exact_fiber_of_evalSuspLoop` in the stable range `q + 1 ≤ 2n`: if
`evalSuspLoop z` lies in the image of `(homotopyFiberIncl k x₀)^*`, then `k^* z = 0`. -/
theorem k_pullback_eq_zero_of_evalSuspLoop_eq_incl
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (n : ℕ) (hn : 1 ≤ n)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (hB : IsNConnected n B) (hK : IsNConnected n K)
    (k : C(B, K)) (x₀ : B) {q : ℕ} (hq : 1 ≤ q) (hqhi : q + 1 ≤ 2 * n)
    (z : SingCohomology K (q + 1))
    (ψ : SingCohomology (HomotopyFiber k (k x₀)) q)
    (hψ : cohomologyMap (homotopyFiberIncl k x₀) q ψ = evalSuspLoop S σ (k x₀) q hq z) :
    cohomologyMap k (q + 1) z = 0 := by
  let b₀ : K := k x₀
  let E := HomotopyFiber k b₀
  let p := homotopyFiberProj k b₀
  let P := HomotopyFiber (ContinuousMap.id K) b₀
  let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
  obtain ⟨z_rel, hz_rel⟩ := (relToAbsMap_singleton_bijective K b₀ q hq).2 z
  let pr2 : C(E, P) :=
    ⟨fun e => ⟨(k e.1.1, e.1.2), e.2.1, e.2.2⟩,
      ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hpr2_maps : Set.MapsTo pr2 (p ⁻¹' {x₀}) (p_P ⁻¹' {b₀}) := by
    intro e he; change k e.1.1 = k x₀; exact congrArg k he
  have hk_maps : Set.MapsTo k ({x₀} : Set B) ({b₀} : Set K) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]
  have hmaster := congrArg (relCohomologyMap pr2 hpr2_maps (q + 1))
    (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ hq z_rel)
  rw [hz_rel, connectingMap_natural pr2 hpr2_maps q] at hmaster
  have htoLoop_comp :
      (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)).comp
        (restrictPairMap pr2 hpr2_maps) =
      (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) := by
    ext a; rfl
  have hcomp_eval :
      cohomologyMap (restrictPairMap pr2 hpr2_maps) q
        (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) q
          ((σ.susp q hq).symm (cohomologyMap (evalLoop K b₀) (q + 1) z))) =
      cohomologyMap (subtypeIncl (p ⁻¹' {x₀})) q ψ := by
    change cohomologyMap (restrictPairMap pr2 hpr2_maps) q
        (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) q
          (evalSuspLoop S σ b₀ q hq z)) = _
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, htoLoop_comp, ← hψ,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hsub : (homotopyFiberIncl k x₀).comp
        (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) =
        subtypeIncl (p ⁻¹' {x₀}) := by
      ext e
      apply Subtype.ext
      apply Prod.ext
      · exact e.2.symm
      · rfl
    rw [hsub]
  rw [hcomp_eval] at hmaster
  have hconn_zero :
      HopfInvariantOne.Impl.Cohomology.PairLES.connectingMap E (p ⁻¹' {x₀}) q
        (cohomologyMap (subtypeIncl (p ⁻¹' {x₀})) q ψ) = 0 := by
    have hmem : cohomologyMap (subtypeIncl (p ⁻¹' {x₀})) q ψ ∈
        LinearMap.range (cohomologyMap (subtypeIncl (p ⁻¹' {x₀})) q) :=
      ⟨ψ, rfl⟩
    rw [HopfInvariantOne.Impl.Cohomology.PairLES.range_pullback_eq_ker_connectingMap] at hmem
    exact hmem
  rw [hconn_zero] at hmaster
  have hcomm : p_P.comp pr2 = k.comp p := by ext e; rfl
  have hp_zero :
      relCohomologyMap p (Set.mapsTo_preimage p {x₀}) (q + 1)
        (relCohomologyMap k hk_maps (q + 1) z_rel) = 0 := by
    have h1 := LinearMap.congr_fun
      (relCohomologyMap_comp
        p_P (Set.mapsTo_preimage p_P {b₀}) pr2 hpr2_maps (q + 1)) z_rel
    have h2 := LinearMap.congr_fun
      (relCohomologyMap_comp
        k hk_maps p (Set.mapsTo_preimage p {x₀}) (q + 1)) z_rel
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h2, ← relCohomologyMap_congr hcomm _ _ (q + 1), h1]
    exact hmaster
  have hp_inj :=
    (homotopyFiberProj_relCohomologyMap_bijective n hn hB hK k x₀ hqhi).1
  have hkz_rel : relCohomologyMap k hk_maps (q + 1) z_rel = 0 := by
    apply hp_inj
    rw [hp_zero, map_zero]
  rw [← hz_rel, relToAbsMap_relCohomologyMap k hk_maps (q + 1) z_rel, hkz_rel, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.PiKunneth

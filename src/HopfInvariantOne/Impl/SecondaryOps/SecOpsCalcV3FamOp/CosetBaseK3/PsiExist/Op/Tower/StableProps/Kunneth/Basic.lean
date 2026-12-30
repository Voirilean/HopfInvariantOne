import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.ProdCW

/-!
# Stable-Range Künneth Cohomology Splitting (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_KUNNETH`)

Proves `StableKunnethK2`: for any `k = 2` standard cycle `d₂`, tower `T : KMapTowerK2`, and
`m ≥ 6`, mod-2 singular cohomology in degree `q = m + (d₂.N - 1) = m + 4` splits as
`z = fst^* (inl^* z) + snd^* (inr^* z)` on both `E_m × F_m` and `E_m × E_m`.

## Proof architecture
1. (`Connectivity.lean`) `E_m` and `F_m` are `(m - 1)`-connected, and products of `n`-connected
   spaces are `n`-connected.
2. (`ProdCW.lean`) For any `n ≥ 1`, any `n`-connected space `Y`, and any finite reduced CW complex
   `W` with cells in dimensions `≥ n + 1`, `fst : (W × Y, {w₀} × Y) → (W, {w₀})` induces a
   bijection on `H^q(-; ℤ₂)` for all `q ≤ 2n + 1`.
3. (`Basic.lean`) Given `n`-connected spaces `X, Y` (`n ≥ 1`) and `1 ≤ q ≤ 2n + 1`, any class
   `z' ∈ H^q(X × Y; ℤ₂)` vanishing on both axes `X × {y₀}` and `{x₀} × Y` must be zero: if
   `z' ≠ 0`, `reducedCWDetection` produces a pointed map `f : (W, w₀) → (X × Y, (x₀, y₀))` from
   a finite reduced CW complex `W` with `f^* z' ≠ 0`; factoring `f = (f₁ × id_Y) ∘ graph(f₂)`
   reduces to `v := (f₁ × id_Y)^* z' ∈ H^q(W × Y; ℤ₂)`, which vanishes on both axes and hence
   vanishes by step 2 + the pair long exact sequence for `(W × Y, {w₀} × Y)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

/-- Any constant map induces the zero map on mod-2 singular cohomology in degrees `q ≥ 1`. -/
private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) {q : ℕ} (hq : 1 ≤ q) (z : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X y₀) q z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hfact : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext _; rfl
  rw [hfact, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    HopfInvariantOne.Impl.Cohomology.SphereCoho.subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) (k + 1) z) 0, map_zero]

/-- Mod-2 singular cohomology of a singleton subspace vanishes in degrees `q ≥ 1`. -/
private lemma subsingleton_singCohomology_singleton {X : Type} [TopologicalSpace X]
    (x₀ : X) {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (SingCohomology ({x₀} : Set X) q) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ u : SingCohomology ({x₀} : Set X) q, u = 0 := fun u => by
    have hid : ContinuousMap.id ({x₀} : Set X) =
        ContinuousMap.const ({x₀} : Set X) ⟨x₀, rfl⟩ := by
      ext ⟨x, hx⟩
      exact Set.mem_singleton_iff.mp hx
    calc u = cohomologyMap (ContinuousMap.id ({x₀} : Set X)) q u := by
            rw [cohomologyMap_id]; rfl
      _ = cohomologyMap (ContinuousMap.const ({x₀} : Set X) ⟨x₀, rfl⟩) q u := by rw [hid]
      _ = 0 := cohomologyMap_const_eq_zero ⟨x₀, rfl⟩ hq u
  rw [hzero a, hzero b]

/-- For any pointed space `(X, x₀)` and `q ≥ 1`, `relToAbsMap X {x₀} q` is surjective. -/
private lemma relToAbsMap_singleton_surjective {X : Type} [TopologicalSpace X]
    (x₀ : X) {q : ℕ} (hq : 1 ≤ q) :
    Function.Surjective (relToAbsMap X {x₀} q) := by
  intro z
  haveI : Subsingleton (SingCohomology ({x₀} : Set X) q) :=
    subsingleton_singCohomology_singleton x₀ hq
  have hz : z ∈ LinearMap.ker (cohomologyMap (subtypeIncl ({x₀} : Set X)) q) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ 0
  rw [← les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle X {x₀} q] at hz
  exact hz

/-- For any pointed space `(X, x₀)` and `q ≥ 1`, `relToAbsMap X {x₀} q` is injective. -/
private lemma relToAbsMap_singleton_injective {X : Type} [TopologicalSpace X]
    (x₀ : X) {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (relToAbsMap X {x₀} q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let hLES := HopfInvariantOne.Impl.Cohomology.PairLES.bundle
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hu_ker : u ∈ LinearMap.ker (relToAbsMap X {x₀} (k + 1)) := hu
  rw [← les_range_delta hLES X {x₀} k] at hu_ker
  obtain ⟨v, rfl⟩ := hu_ker
  let r : C(X, ({x₀} : Set X)) := ContinuousMap.const X ⟨x₀, rfl⟩
  have hri : r.comp (subtypeIncl ({x₀} : Set X)) = ContinuousMap.id ({x₀} : Set X) := by
    ext ⟨x, hx⟩
    exact (Set.mem_singleton_iff.mp hx).symm
  have hv_mem : v ∈ LinearMap.range (cohomologyMap (subtypeIncl ({x₀} : Set X)) k) := by
    refine ⟨cohomologyMap r k v, ?_⟩
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hri, cohomologyMap_id]; rfl
  rw [les_range_incl hLES X {x₀} k, LinearMap.mem_ker] at hv_mem
  exact hv_mem

/-- General stable-range Künneth cohomology splitting for `n`-connected spaces `X, Y` (`n ≥ 1`)
in degrees `1 ≤ q ≤ 2n + 1`. -/
theorem prodCohomSplit_of_isNConnected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hn : 1 ≤ n) (hX : IsNConnected n X) (hY : IsNConnected n Y)
    (x₀ : X) (y₀ : Y) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * n + 1) :
    ProdCohomSplit x₀ y₀ q := by
  intro z
  let z' : SingCohomology (X × Y) q :=
    z - cohomologyMap ContinuousMap.fst q (cohomologyMap (prodInl y₀) q z) -
      cohomologyMap ContinuousMap.snd q (cohomologyMap (prodInr x₀) q z)
  suffices hz' : z' = 0 by
    have hsub : z - (cohomologyMap ContinuousMap.fst q (cohomologyMap (prodInl y₀) q z) +
        cohomologyMap ContinuousMap.snd q (cohomologyMap (prodInr x₀) q z)) = 0 := by
      rw [← sub_sub]; exact hz'
    exact sub_eq_zero.mp hsub
  -- Axis restrictions of `z'` vanish.
  have hinl : cohomologyMap (prodInl y₀) q z' = 0 := by
    have h1 : ContinuousMap.fst.comp (prodInl y₀) = ContinuousMap.id X := by ext _; rfl
    have h2 : ContinuousMap.snd.comp (prodInl y₀) = ContinuousMap.const X y₀ := by ext _; rfl
    simp only [z', map_sub]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id, LinearMap.id_apply]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h2, cohomologyMap_const_eq_zero y₀ hq1]
    simp
  have hinr : cohomologyMap (prodInr x₀) q z' = 0 := by
    have h1 : ContinuousMap.fst.comp (prodInr x₀) = ContinuousMap.const Y x₀ := by ext _; rfl
    have h2 : ContinuousMap.snd.comp (prodInr x₀) = ContinuousMap.id Y := by ext _; rfl
    simp only [z', map_sub]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_const_eq_zero x₀ hq1]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h2, cohomologyMap_id, LinearMap.id_apply]
    simp
  -- Lift `z'` to relative cohomology `H^q(X × Y, {(x₀, y₀)})`.
  obtain ⟨zRel, hzRel⟩ := relToAbsMap_singleton_surjective (x₀, y₀) hq1 z'
  by_contra hne
  have hzRel_ne : zRel ≠ 0 := by
    intro h0; apply hne; rw [← hzRel, h0, map_zero]
  -- Detect `zRel` by a pointed map `f : (W, w₀) → (X × Y, (x₀, y₀))` from a finite reduced CW complex `W`.
  obtain ⟨W, hW, f, hf, hfzRel⟩ :=
    SqUniqueSuspInjSerreReduced.Basic.reducedCWDetection n hn (isNConnected_prod hX hY)
      (x₀, y₀) q zRel hzRel_ne
  have hfMap : Set.MapsTo f {W.base} {(x₀, y₀)} := fun _ hx => by
    rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hf]
  have hfz' : cohomologyMap f q z' ≠ 0 := by
    intro h0
    apply hfzRel
    apply relToAbsMap_singleton_injective W.base hq1
    rw [map_zero, ← relToAbsMap_natural f hfMap q zRel, hzRel, h0]
  -- Factor `f = g₁ ∘ g₂` through `W.space × Y`, where `g₁ = f₁ × id_Y` and `g₂ = graph(f₂)`.
  let f₁ : C(W.space, X) := ContinuousMap.fst.comp f
  let f₂ : C(W.space, Y) := ContinuousMap.snd.comp f
  let g₁ : C(W.space × Y, X × Y) :=
    ⟨fun wy => (f₁ wy.1, wy.2), (f₁.continuous.comp continuous_fst).prod_mk continuous_snd⟩
  let g₂ : C(W.space, W.space × Y) :=
    ⟨fun w => (w, f₂ w), continuous_id.prod_mk f₂.continuous⟩
  have hg_comp : g₁.comp g₂ = f := by
    ext w
    · rfl
    · rfl
  let v : SingCohomology (W.space × Y) q := cohomologyMap g₁ q z'
  have hv_inl : cohomologyMap (prodInl y₀) q v = 0 := by
    have hcomm : g₁.comp (prodInl y₀) = (prodInl y₀).comp f₁ := by
      ext _
      · rfl
      · rfl
    dsimp only [v]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomm, cohomologyMap_comp,
      LinearMap.comp_apply, hinl, map_zero]
  have hv_inr : cohomologyMap (prodInr W.base) q v = 0 := by
    have hcomm : g₁.comp (prodInr W.base) = prodInr x₀ := by
      apply ContinuousMap.ext; intro y
      exact Prod.ext (show (f W.base).1 = x₀ from congrArg Prod.fst hf) rfl
    dsimp only [v]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomm, hinr]
  -- Restrict `v` to the fiber `F_base = fst⁻¹ {W.base}` and lift to relative cohomology.
  let F_base : Set (W.space × Y) :=
    (ContinuousMap.fst : C(W.space × Y, W.space)) ⁻¹' {W.base}
  let φ : C(↥F_base, Y) := ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hφ : (prodInr W.base).comp φ = subtypeIncl F_base := by
    ext p
    · exact p.2.symm
    · rfl
  have hv_F : cohomologyMap (subtypeIncl F_base) q v = 0 := by
    rw [← hφ, cohomologyMap_comp, LinearMap.comp_apply, hv_inr, map_zero]
  have hv_mem : v ∈ LinearMap.range (relToAbsMap (W.space × Y) F_base q) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle (W.space × Y) F_base q,
      LinearMap.mem_ker]
    exact hv_F
  obtain ⟨w, hw⟩ := hv_mem
  -- Pull `w` back across the isomorphism `fst^* : H^q(W, {w₀}) ≃ H^q(W × Y, {w₀} × Y)`.
  obtain ⟨u, hu⟩ := ((prodCWBijective n hn hY W hW).1 q hq2).2 w
  have hv_eq : v = cohomologyMap ContinuousMap.fst q (relToAbsMap W.space {W.base} q u) := by
    rw [relToAbsMap_natural (ContinuousMap.fst : C(W.space × Y, W.space))
      (Set.mapsTo_preimage _ {W.base}) q u, hu, hw]
  -- Apply `(prodInl y₀)^*` to deduce `relToAbsMap W.space {W.base} q u = 0`, hence `v = 0`.
  have hu_zero : relToAbsMap W.space {W.base} q u = 0 := by
    have h1 : ContinuousMap.fst.comp (prodInl y₀) = ContinuousMap.id W.space := by ext _; rfl
    calc relToAbsMap W.space {W.base} q u
        = cohomologyMap (ContinuousMap.id W.space) q (relToAbsMap W.space {W.base} q u) := by
            rw [cohomologyMap_id]; rfl
      _ = cohomologyMap (ContinuousMap.fst.comp (prodInl y₀)) q
            (relToAbsMap W.space {W.base} q u) := by rw [h1]
      _ = cohomologyMap (prodInl y₀) q
            (cohomologyMap ContinuousMap.fst q (relToAbsMap W.space {W.base} q u)) := by
            rw [cohomologyMap_comp, LinearMap.comp_apply]
      _ = cohomologyMap (prodInl y₀) q v := by rw [← hv_eq]
      _ = 0 := hv_inl
  have hv_zero : v = 0 := by rw [hv_eq, hu_zero, map_zero]
  -- Contradict `cohomologyMap f q z' ≠ 0`.
  apply hfz'
  rw [← hg_comp, cohomologyMap_comp, LinearMap.comp_apply]
  change cohomologyMap g₂ q v = 0
  rw [hv_zero, map_zero]

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_KUNNETH`). -/
theorem stableKunnethK2 : StableKunnethK2 := by
  intro S α σ _ _ _ ι d₂ T m hm
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected m (∀ r : Fin (d₂.J + 1), emSpace (m + 2 ^ r.1)) := by
    refine isNConnected_pi (fun r => ?_)
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : m ≤ m + 2 ^ r.1 - 1)
      (isNConnected_emSpace (m + 2 ^ r.1) (by omega))
  have hF : IsNConnected (m - 1)
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
        (∀ r : Fin (d₂.J + 1), emSpace (m + 2 ^ r.1))
        ((T.kMap m hm1) (emBasepoint m))) :=
    isNConnected_loopSpace hm1 hK ((T.kMap m hm1) (emBasepoint m))
  have hE : IsNConnected (m - 1)
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.HomotopyFiber
        (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))) :=
    isNConnected_homotopyFiber hm1 hB hK (T.kMap m hm1) (emBasepoint m)
  have hN : d₂.N = 5 := by simpa using d₂.hNk
  have hq1 : 1 ≤ m + (d₂.N - 1) := by omega
  have hq2 : m + (d₂.N - 1) ≤ 2 * (m - 1) + 1 := by omega
  exact ⟨
    prodCohomSplit_of_isNConnected hn hE hF _ _ hq1 hq2,
    prodCohomSplit_of_isNConnected hn hE hE _ _ hq1 hq2
  ⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic

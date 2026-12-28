import Mathlib.Analysis.Normed.Module.FiniteDimension
import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.ConeTriad

/-!
# Triad Characteristic Map `Φ : (D^{m+1} × D^{m+1}; D^{m+1} × ∂D^{m+1}, ∂D^{m+1} × D^{m+1}) → (M_f; B₁, B₂)`

Constructs the continuous map `bdryToJoin : ∂(D^{m+1} × D^{m+1}) → S^m * S^m`, extends
`e₁⁻¹ ∘ bdryToJoin` radially to `diskProdToBall : D^{m+1} × D^{m+1} → D^{2(m+1)}`, and composes
with `mappingConeInl f` to obtain `Φ : D^{m+1} × D^{m+1} → MappingCone f`.

When `f = e₂ ∘ hopfConstructionJoin μ ∘ e₁`:
* `Φ` maps `D^{m+1} × ∂D^{m+1}` into `coneOpenLower f e₂` (`B₁`);
* `Φ` maps `∂D^{m+1} × D^{m+1}` into `coneOpenUpper f e₂` (`B₂`);
* on the axial slices `{e} × D^{m+1}` and `D^{m+1} × {e}` (where `e = μ.one`), `Φ` equals
  `mappingConeInr f ∘ e₂ ∘ diskToSuspUpper m` and `mappingConeInr f ∘ e₂ ∘ diskToSuspLower m`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CupSquareFromSlicesAux

private lemma closedBall_norm_le_one' {d : ℕ} (y : ClosedBall d) :
    ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  have h := y.2
  rwa [Metric.mem_closedBall, dist_zero_right] at h

/-! ### Tube lemmas for `Join (Sphere m) (Sphere m)` at `t = 0` and `t = 1` -/

private lemma join_zero_tube (m : ℕ) (y₀ : Sphere m) {W : Set (Join (Sphere m) (Sphere m))}
    (hW : IsOpen W) (h0 : Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (sphereBase m, y₀, 0) ∈ W) :
    ∃ (V_y : Set (Sphere m)) (ε : ℝ), IsOpen V_y ∧ y₀ ∈ V_y ∧ 0 < ε ∧
      ∀ (x : Sphere m) (y : Sphere m) (t : unitInterval), y ∈ V_y → (t : ℝ) < ε →
        Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (x, y, t) ∈ W := by
  have hpre : IsOpen (Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) ⁻¹' W) :=
    hW.preimage continuous_quot_mk
  have hslice : Set.univ ×ˢ ({(y₀, (0 : unitInterval))} : Set (Sphere m × unitInterval)) ⊆
      Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) ⁻¹' W := by
    rintro ⟨x, y, t⟩ ⟨_, hyt⟩
    rw [Set.mem_singleton_iff] at hyt
    obtain ⟨hy, ht⟩ := Prod.mk.inj hyt
    change Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (x, y, t) ∈ W
    rw [hy, ht, Quot.sound (JoinRel.zero x (sphereBase m) y₀)]
    exact h0
  haveI : CompactSpace (Sphere m) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  obtain ⟨U, V, _, hVopen, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hpre hslice
  have hmem : (y₀, (0 : unitInterval)) ∈ V := hV rfl
  rw [isOpen_prod_iff] at hVopen
  obtain ⟨Vy, Vt, hVy_open, hVt_open, hy0_Vy, h0_Vt, hprod⟩ := hVopen y₀ 0 hmem
  rw [Metric.isOpen_iff] at hVt_open
  obtain ⟨ε, hε, hball⟩ := hVt_open 0 h0_Vt
  refine ⟨Vy, ε, hVy_open, hy0_Vy, hε, fun x y t hy ht => ?_⟩
  have htV : t ∈ Vt := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    simpa [abs_of_nonneg ht0] using ht)
  exact hUV (Set.mk_mem_prod (hU (Set.mem_univ x)) (hprod (Set.mk_mem_prod hy htV)))

private lemma join_one_tube (m : ℕ) (x₀ : Sphere m) {W : Set (Join (Sphere m) (Sphere m))}
    (hW : IsOpen W) (h1 : Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (x₀, sphereBase m, 1) ∈ W) :
    ∃ (V_x : Set (Sphere m)) (ε : ℝ), IsOpen V_x ∧ x₀ ∈ V_x ∧ 0 < ε ∧
      ∀ (x : Sphere m) (y : Sphere m) (t : unitInterval), x ∈ V_x → 1 - ε < (t : ℝ) →
        Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (x, y, t) ∈ W := by
  let swap : Sphere m × (Sphere m × unitInterval) → Sphere m × (Sphere m × unitInterval) :=
    fun p => (p.2.1, p.1, p.2.2)
  have hswap : Continuous swap :=
    (continuous_fst.comp continuous_snd).prod_mk
      (continuous_fst.prod_mk (continuous_snd.comp continuous_snd))
  have hpre : IsOpen ((Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) ∘ swap) ⁻¹' W) :=
    hW.preimage (continuous_quot_mk.comp hswap)
  have hslice : Set.univ ×ˢ ({(x₀, (1 : unitInterval))} : Set (Sphere m × unitInterval)) ⊆
      (Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) ∘ swap) ⁻¹' W := by
    rintro ⟨y, x, t⟩ ⟨_, hxt⟩
    rw [Set.mem_singleton_iff] at hxt
    obtain ⟨hx, ht⟩ := Prod.mk.inj hxt
    change Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (x, y, t) ∈ W
    rw [hx, ht, Quot.sound (JoinRel.one x₀ y (sphereBase m))]
    exact h1
  haveI : CompactSpace (Sphere m) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  obtain ⟨U, V, _, hVopen, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hpre hslice
  have hmem : (x₀, (1 : unitInterval)) ∈ V := hV rfl
  rw [isOpen_prod_iff] at hVopen
  obtain ⟨Vx, Vt, hVx_open, hVt_open, hx0_Vx, h1_Vt, hprod⟩ := hVopen x₀ 1 hmem
  rw [Metric.isOpen_iff] at hVt_open
  obtain ⟨ε, hε, hball⟩ := hVt_open 1 h1_Vt
  refine ⟨Vx, ε, hVx_open, hx0_Vx, hε, fun x y t hx ht => ?_⟩
  have htV : t ∈ Vt := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 1| < ε
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hsub : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hsub]; linarith)
  exact hUV (Set.mk_mem_prod (hU (Set.mem_univ y)) (hprod (Set.mk_mem_prod hx htV)))

/-! ### Continuous boundary map `bdryToJoin : ∂(D^{m+1} × D^{m+1}) → S^m * S^m` -/

private noncomputable def bdryToJoinRightFun (m : ℕ) (p : ClosedBall (m + 1) × ClosedBall (m + 1)) :
    Join (Sphere m) (Sphere m) :=
  Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))
    (radialProj m p.1, radialProj m p.2,
      ⟨‖p.1.1‖ / 2, by
        have hle := closedBall_norm_le_one' p.1
        have hnn := norm_nonneg p.1.1
        constructor <;> linarith⟩)

private noncomputable def bdryToJoinLeftFun (m : ℕ) (p : ClosedBall (m + 1) × ClosedBall (m + 1)) :
    Join (Sphere m) (Sphere m) :=
  Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))
    (radialProj m p.1, radialProj m p.2,
      ⟨1 - ‖p.2.1‖ / 2, by
        have hle := closedBall_norm_le_one' p.2
        have hnn := norm_nonneg p.2.1
        constructor <;> linarith⟩)

private lemma continuousAt_radialProj_of_ne_zero (m : ℕ) {x : ClosedBall (m + 1)}
    (hx : ‖x.1‖ ≠ 0) : ContinuousAt (radialProj m) x := by
  have hopen : IsOpen { z : ClosedBall (m + 1) | ‖z.1‖ ≠ 0 } :=
    isOpen_ne.preimage (continuous_norm.comp continuous_subtype_val)
  have hmem : { z : ClosedBall (m + 1) | ‖z.1‖ ≠ 0 } ∈ nhds x := hopen.mem_nhds hx
  have h1 : ContinuousAt (fun z : ClosedBall (m + 1) => ‖z.1‖⁻¹ • z.1) x :=
    ((continuous_norm.comp continuous_subtype_val).continuousAt.inv₀ hx).smul
      continuous_subtype_val.continuousAt
  have h2 : ContinuousAt (fun z : ClosedBall (m + 1) => (radialProj m z).1) x := by
    refine h1.congr ?_
    filter_upwards [hmem] with z hz
    simp [radialProj, hz]
  exact tendsto_subtype_rng.mpr h2

private lemma continuousOn_bdryToJoinRightFun (m : ℕ) :
    ContinuousOn (bdryToJoinRightFun m) (diskProdRightBdry (m + 1)) := by
  intro p hp
  have hp2 : ‖p.2.1‖ = 1 := by
    have h : p.2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hp
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hp2ne : ‖p.2.1‖ ≠ 0 := by rw [hp2]; norm_num
  have hcont2 : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.2) p :=
    (continuousAt_radialProj_of_ne_zero m hp2ne).comp continuous_snd.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hp1 : ‖p.1.1‖ = 0
  · rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro W hW
    rw [mem_nhds_iff] at hW
    obtain ⟨U, hUW, hUopen, hU0⟩ := hW
    have h0' : Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))
        (sphereBase m, radialProj m p.2, 0) ∈ U := by
      have heq : bdryToJoinRightFun m p =
          Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (sphereBase m, radialProj m p.2, 0) := by
        unfold bdryToJoinRightFun
        congr 1
        refine Prod.ext (by simp [radialProj, hp1]) (Prod.ext rfl (Subtype.ext ?_))
        change ‖p.1.1‖ / 2 = 0; rw [hp1]; norm_num
      rwa [← heq]
    obtain ⟨Vy, ε, hVy_open, hy0_Vy, hε, htube⟩ := join_zero_tube m (radialProj m p.2) hUopen h0'
    have hmem_y : (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.2) ⁻¹' Vy ∈ nhds p :=
      hcont2.preimage_mem_nhds (hVy_open.mem_nhds hy0_Vy)
    have hmem_x : { q : ClosedBall (m + 1) × ClosedBall (m + 1) | ‖q.1.1‖ < 2 * ε } ∈ nhds p := by
      have hopen : IsOpen { q : ClosedBall (m + 1) × ClosedBall (m + 1) | ‖q.1.1‖ < 2 * ε } :=
        isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
      exact hopen.mem_nhds (by change ‖p.1.1‖ < 2 * ε; rw [hp1]; linarith)
    filter_upwards [hmem_y, hmem_x] with q hqy hqx
    apply hUW
    exact htube (radialProj m q.1) (radialProj m q.2) _ hqy (by change ‖q.1.1‖ / 2 < ε; linarith [show ‖q.1.1‖ < 2 * ε from hqx])
  · have hcont1 : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.1) p :=
      (continuousAt_radialProj_of_ne_zero m hp1).comp continuous_fst.continuousAt
    have hcontt : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) =>
        (⟨‖q.1.1‖ / 2, by
          have hle := closedBall_norm_le_one' q.1
          have hnn := norm_nonneg q.1.1
          constructor <;> linarith⟩ : unitInterval)) p :=
      (((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).div_const 2).subtype_mk _).continuousAt
    exact continuous_quot_mk.continuousAt.comp (hcont1.prod_mk_nhds (hcont2.prod_mk_nhds hcontt))

private lemma continuousOn_bdryToJoinLeftFun (m : ℕ) :
    ContinuousOn (bdryToJoinLeftFun m) (diskProdLeftBdry (m + 1)) := by
  intro p hp
  have hp1 : ‖p.1.1‖ = 1 := by
    have h : p.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hp
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hp1ne : ‖p.1.1‖ ≠ 0 := by rw [hp1]; norm_num
  have hcont1 : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.1) p :=
    (continuousAt_radialProj_of_ne_zero m hp1ne).comp continuous_fst.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hp2 : ‖p.2.1‖ = 0
  · rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro W hW
    rw [mem_nhds_iff] at hW
    obtain ⟨U, hUW, hUopen, hU1⟩ := hW
    have h1' : Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))
        (radialProj m p.1, sphereBase m, 1) ∈ U := by
      have heq : bdryToJoinLeftFun m p =
          Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m)) (radialProj m p.1, sphereBase m, 1) := by
        unfold bdryToJoinLeftFun
        congr 1
        refine Prod.ext rfl (Prod.ext (by simp [radialProj, hp2]) (Subtype.ext ?_))
        change 1 - ‖p.2.1‖ / 2 = 1; rw [hp2]; norm_num
      rwa [← heq]
    obtain ⟨Vx, ε, hVx_open, hx0_Vx, hε, htube⟩ := join_one_tube m (radialProj m p.1) hUopen h1'
    have hmem_x : (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.1) ⁻¹' Vx ∈ nhds p :=
      hcont1.preimage_mem_nhds (hVx_open.mem_nhds hx0_Vx)
    have hmem_y : { q : ClosedBall (m + 1) × ClosedBall (m + 1) | ‖q.2.1‖ < 2 * ε } ∈ nhds p := by
      have hopen : IsOpen { q : ClosedBall (m + 1) × ClosedBall (m + 1) | ‖q.2.1‖ < 2 * ε } :=
        isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
      exact hopen.mem_nhds (by change ‖p.2.1‖ < 2 * ε; rw [hp2]; linarith)
    filter_upwards [hmem_x, hmem_y] with q hqx hqy
    apply hUW
    exact htube (radialProj m q.1) (radialProj m q.2) _ hqx (by change 1 - ε < 1 - ‖q.2.1‖ / 2; linarith [show ‖q.2.1‖ < 2 * ε from hqy])
  · have hcont2 : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) => radialProj m q.2) p :=
      (continuousAt_radialProj_of_ne_zero m hp2).comp continuous_snd.continuousAt
    have hcontt : ContinuousAt (fun q : ClosedBall (m + 1) × ClosedBall (m + 1) =>
        (⟨1 - ‖q.2.1‖ / 2, by
          have hle := closedBall_norm_le_one' q.2
          have hnn := norm_nonneg q.2.1
          constructor <;> linarith⟩ : unitInterval)) p :=
      ((continuous_const.sub ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).div_const 2)).subtype_mk _).continuousAt
    exact continuous_quot_mk.continuousAt.comp (hcont1.prod_mk_nhds (hcont2.prod_mk_nhds hcontt))

private noncomputable def bdryToJoinFun (m : ℕ) (p : ClosedBall (m + 1) × ClosedBall (m + 1)) :
    Join (Sphere m) (Sphere m) :=
  if ‖p.2.1‖ = 1 then bdryToJoinRightFun m p else bdryToJoinLeftFun m p

private lemma bdryToJoinFun_eq_right (m : ℕ) {p : ClosedBall (m + 1) × ClosedBall (m + 1)}
    (hp : p ∈ diskProdRightBdry (m + 1)) :
    bdryToJoinFun m p = bdryToJoinRightFun m p := by
  have h : ‖p.2.1‖ = 1 := by
    have h' : p.2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hp
    rwa [Metric.mem_sphere, dist_zero_right] at h'
  simp [bdryToJoinFun, h]

private lemma bdryToJoinFun_eq_left (m : ℕ) {p : ClosedBall (m + 1) × ClosedBall (m + 1)}
    (hp : p ∈ diskProdLeftBdry (m + 1)) :
    bdryToJoinFun m p = bdryToJoinLeftFun m p := by
  unfold bdryToJoinFun
  split_ifs with h2
  · have h1 : ‖p.1.1‖ = 1 := by
      have h' : p.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hp
      rwa [Metric.mem_sphere, dist_zero_right] at h'
    unfold bdryToJoinRightFun bdryToJoinLeftFun
    congr 1
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    change ‖p.1.1‖ / 2 = 1 - ‖p.2.1‖ / 2
    rw [h1, h2]; norm_num
  · rfl

private lemma continuousOn_bdryToJoinFun (m : ℕ) :
    ContinuousOn (bdryToJoinFun m) (diskProductBoundary (m + 1)) := by
  have hunion : diskProductBoundary (m + 1) =
      diskProdLeftBdry (m + 1) ∪ diskProdRightBdry (m + 1) := by
    ext p; rfl
  rw [hunion]
  have hclL : IsClosed (diskProdLeftBdry (m + 1)) :=
    Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  have hclR : IsClosed (diskProdRightBdry (m + 1)) :=
    Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_snd)
  have hL : ContinuousOn (bdryToJoinFun m) (diskProdLeftBdry (m + 1)) :=
    (continuousOn_bdryToJoinLeftFun m).congr (fun p hp => bdryToJoinFun_eq_left m hp)
  have hR : ContinuousOn (bdryToJoinFun m) (diskProdRightBdry (m + 1)) :=
    (continuousOn_bdryToJoinRightFun m).congr (fun p hp => bdryToJoinFun_eq_right m hp)
  intro p hp
  unfold ContinuousWithinAt
  rw [nhdsWithin_union]
  by_cases hpL : p ∈ diskProdLeftBdry (m + 1)
  · by_cases hpR : p ∈ diskProdRightBdry (m + 1)
    · exact Filter.Tendsto.sup (hL p hpL) (hR p hpR)
    · have hbot : nhdsWithin p (diskProdRightBdry (m + 1)) = ⊥ := by
        rw [← not_ne_iff, ← Filter.neBot_iff, ← mem_closure_iff_nhdsWithin_neBot, hclR.closure_eq]
        exact hpR
      rw [hbot, sup_bot_eq]
      exact hL p hpL
  · have hpR : p ∈ diskProdRightBdry (m + 1) := hp.resolve_left hpL
    have hbot : nhdsWithin p (diskProdLeftBdry (m + 1)) = ⊥ := by
      rw [← not_ne_iff, ← Filter.neBot_iff, ← mem_closure_iff_nhdsWithin_neBot, hclL.closure_eq]
      exact hpL
    rw [hbot, bot_sup_eq]
    exact hR p hpR

/-! ### Radial cone extension `diskProdToBall` and triad map `Φ` -/

private noncomputable def maxNorm {d : ℕ} (p : ClosedBall d × ClosedBall d) : ℝ :=
  max ‖p.1.1‖ ‖p.2.1‖

private lemma continuous_maxNorm {d : ℕ} : Continuous (maxNorm (d := d)) :=
  (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).max
    (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))

private lemma maxNorm_nonneg {d : ℕ} (p : ClosedBall d × ClosedBall d) : 0 ≤ maxNorm p :=
  (norm_nonneg _).trans (le_max_left _ _)

private lemma maxNorm_le_one {d : ℕ} (p : ClosedBall d × ClosedBall d) : maxNorm p ≤ 1 :=
  max_le (closedBall_norm_le_one' p.1) (closedBall_norm_le_one' p.2)

private noncomputable def scaleToBdry {d : ℕ} (p : ClosedBall d × ClosedBall d) :
    ClosedBall d × ClosedBall d :=
  if h : maxNorm p = 0 then p
  else
    let r := maxNorm p
    have hr : 0 < r := lt_of_le_of_ne (maxNorm_nonneg p) (Ne.symm h)
    (⟨r⁻¹ • p.1.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      have h1 : ‖p.1.1‖ ≤ r := le_max_left _ _
      rw [inv_mul_le_iff₀ hr, mul_one]; exact h1⟩,
     ⟨r⁻¹ • p.2.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      have h2 : ‖p.2.1‖ ≤ r := le_max_right _ _
      rw [inv_mul_le_iff₀ hr, mul_one]; exact h2⟩)

private lemma scaleToBdry_mem_boundary {d : ℕ} {p : ClosedBall d × ClosedBall d}
    (hp : maxNorm p ≠ 0) : scaleToBdry p ∈ diskProductBoundary d := by
  have hr : 0 < maxNorm p := lt_of_le_of_ne (maxNorm_nonneg p) (Ne.symm hp)
  unfold scaleToBdry
  rw [dif_neg hp]
  rcases max_choice ‖p.1.1‖ ‖p.2.1‖ with hmax | hmax
  · left
    change (maxNorm p)⁻¹ • p.1.1 ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), maxNorm, hmax, inv_mul_cancel₀ (by rw [← hmax]; exact hp)]
  · right
    change (maxNorm p)⁻¹ • p.2.1 ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), maxNorm, hmax, inv_mul_cancel₀ (by rw [← hmax]; exact hp)]

private lemma scaleToBdry_of_mem_boundary {d : ℕ} {p : ClosedBall d × ClosedBall d}
    (hp : p ∈ diskProductBoundary d) : scaleToBdry p = p := by
  have hmax : maxNorm p = 1 := by
    rcases hp with h | h
    · have h1 : ‖p.1.1‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at h
      exact le_antisymm (maxNorm_le_one p) (h1 ▸ le_max_left _ _)
    · have h2 : ‖p.2.1‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at h
      exact le_antisymm (maxNorm_le_one p) (h2 ▸ le_max_right _ _)
  unfold scaleToBdry
  rw [dif_neg (by rw [hmax]; norm_num)]
  apply Prod.ext <;> (apply Subtype.ext; change (maxNorm p)⁻¹ • _ = _; rw [hmax, inv_one, one_smul])

private lemma continuousAt_scaleToBdry {d : ℕ} {p : ClosedBall d × ClosedBall d}
    (hp : maxNorm p ≠ 0) : ContinuousAt (scaleToBdry (d := d)) p := by
  have hopen : IsOpen { q : ClosedBall d × ClosedBall d | maxNorm q ≠ 0 } :=
    isOpen_ne.preimage continuous_maxNorm
  have hmem : { q : ClosedBall d × ClosedBall d | maxNorm q ≠ 0 } ∈ nhds p := hopen.mem_nhds hp
  have hinv : ContinuousAt (fun q : ClosedBall d × ClosedBall d => (maxNorm q)⁻¹) p :=
    continuous_maxNorm.continuousAt.inv₀ hp
  have h1 : ContinuousAt (fun q : ClosedBall d × ClosedBall d => (scaleToBdry q).1.1) p := by
    refine (hinv.smul (continuous_subtype_val.comp continuous_fst).continuousAt).congr ?_
    filter_upwards [hmem] with q hq
    simp [scaleToBdry, hq]
  have h2 : ContinuousAt (fun q : ClosedBall d × ClosedBall d => (scaleToBdry q).2.1) p := by
    refine (hinv.smul (continuous_subtype_val.comp continuous_snd).continuousAt).congr ?_
    filter_upwards [hmem] with q hq
    simp [scaleToBdry, hq]
  exact (tendsto_subtype_rng.mpr h1).prod_mk_nhds (tendsto_subtype_rng.mpr h2)

/-- Radial cone extension `D^{m+1} × D^{m+1} → D^{2(m+1)}` of `e₁⁻¹ ∘ bdryToJoin`. -/
noncomputable def diskProdToBall {m : ℕ}
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m)) :
    C(ClosedBall (m + 1) × ClosedBall (m + 1), ClosedBall (2 * (m + 1) - 1 + 1)) where
  toFun p :=
    ⟨maxNorm p • (e₁.symm (bdryToJoinFun m (scaleToBdry p))).1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (maxNorm_nonneg p)]
      have hs : ‖(e₁.symm (bdryToJoinFun m (scaleToBdry p))).1‖ = 1 := by
        have h := (e₁.symm (bdryToJoinFun m (scaleToBdry p))).2
        rwa [Metric.mem_sphere, dist_zero_right] at h
      rw [hs, mul_one]
      exact maxNorm_le_one p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : maxNorm p = 0
    · rw [ContinuousAt, hp, zero_smul]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hopen : IsOpen { q : ClosedBall (m + 1) × ClosedBall (m + 1) | maxNorm q < ε } :=
        isOpen_lt continuous_maxNorm continuous_const
      have hmem : { q : ClosedBall (m + 1) × ClosedBall (m + 1) | maxNorm q < ε } ∈ nhds p :=
        hopen.mem_nhds (by change maxNorm p < ε; rw [hp]; exact hε)
      filter_upwards [hmem] with q hq
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (maxNorm_nonneg q)]
      have hs : ‖(e₁.symm (bdryToJoinFun m (scaleToBdry q))).1‖ = 1 := by
        have h := (e₁.symm (bdryToJoinFun m (scaleToBdry q))).2
        rwa [Metric.mem_sphere, dist_zero_right] at h
      rw [hs, mul_one]
      exact hq
    · have hopen : IsOpen { q : ClosedBall (m + 1) × ClosedBall (m + 1) | maxNorm q ≠ 0 } :=
        isOpen_ne.preimage continuous_maxNorm
      have hmem : { q : ClosedBall (m + 1) × ClosedBall (m + 1) | maxNorm q ≠ 0 } ∈ nhds p :=
        hopen.mem_nhds hp
      have hsc := continuousAt_scaleToBdry hp
      have hmem_bdry : ∀ᶠ q in nhds p, scaleToBdry q ∈ diskProductBoundary (m + 1) := by
        filter_upwards [hmem] with q hq
        exact scaleToBdry_mem_boundary hq
      have hbdry_cont : ContinuousAt (fun q => bdryToJoinFun m (scaleToBdry q)) p := by
        have hwithin := (continuousOn_bdryToJoinFun m) (scaleToBdry p) (scaleToBdry_mem_boundary hp)
        exact hwithin.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hsc, hmem_bdry⟩)
      have he1_cont : ContinuousAt (fun q => (e₁.symm (bdryToJoinFun m (scaleToBdry q))).1) p :=
        (continuous_subtype_val.comp e₁.symm.continuous).continuousAt.comp hbdry_cont
      exact continuous_maxNorm.continuousAt.smul he1_cont

/-- The triad map `Φ : D^{m+1} × D^{m+1} → MappingCone f`. -/
noncomputable def triadCharMap {m : ℕ}
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m)) :
    C(ClosedBall (m + 1) × ClosedBall (m + 1), MappingCone f) :=
  (mappingConeInl f).comp (diskProdToBall e₁)

lemma triadCharMap_of_mem_boundary {m : ℕ}
    (μ : ContinuousProductWithUnit (Sphere m))
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1))
    (hf : f = (e₂ : C(Suspension (Sphere m), Sphere (m + 1))).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * (m + 1) - 1), Join (Sphere m) (Sphere m)))))
    {p : ClosedBall (m + 1) × ClosedBall (m + 1)} (hp : p ∈ diskProductBoundary (m + 1)) :
    triadCharMap f e₁ p =
      mappingConeInr f (e₂ (hopfConstructionJoin μ (bdryToJoinFun m p))) := by
  have hmax : maxNorm p = 1 := by
    rcases hp with h | h
    · have h1 : ‖p.1.1‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at h
      exact le_antisymm (maxNorm_le_one p) (h1 ▸ le_max_left _ _)
    · have h2 : ‖p.2.1‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at h
      exact le_antisymm (maxNorm_le_one p) (h2 ▸ le_max_right _ _)
  let s : Sphere (2 * (m + 1) - 1) := e₁.symm (bdryToJoinFun m p)
  have hball : diskProdToBall e₁ p = sphereToClosedBall (2 * (m + 1) - 1) s := by
    apply Subtype.ext
    change maxNorm p • (e₁.symm (bdryToJoinFun m (scaleToBdry p))).1 = s.1
    rw [hmax, one_smul, scaleToBdry_of_mem_boundary hp]
  change mappingConeInl f (diskProdToBall e₁ p) = _
  rw [hball]
  have hglue := Quot.sound (MappingConeRel.glue (f := f) s)
  change mappingConeInl f (sphereToClosedBall (2 * (m + 1) - 1) s) = mappingConeInr f (f s) at hglue
  have hfs : f s = e₂ (hopfConstructionJoin μ (e₁ s)) := by rw [hf]; rfl
  rw [hglue, hfs, e₁.apply_symm_apply]

theorem mapsTo_triadCharMap_right {m : ℕ}
    (μ : ContinuousProductWithUnit (Sphere m))
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1))
    (hf : f = (e₂ : C(Suspension (Sphere m), Sphere (m + 1))).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * (m + 1) - 1), Join (Sphere m) (Sphere m))))) :
    Set.MapsTo (triadCharMap f e₁) (diskProdRightBdry (m + 1)) (coneOpenLower f e₂) := by
  intro p hp
  have hp_bdry : p ∈ diskProductBoundary (m + 1) := Or.inr hp
  rw [triadCharMap_of_mem_boundary μ f e₁ e₂ hf hp_bdry, bdryToJoinFun_eq_right m hp]
  refine Or.inr ⟨e₂ (hopfConstructionJoin μ (bdryToJoinRightFun m p)), ?_, rfl⟩
  refine ⟨hopfConstructionJoin μ (bdryToJoinRightFun m p), ?_, rfl⟩
  dsimp only [hopfConstructionJoin, bdryToJoinRightFun, suspOpenLower, Set.mem_setOf_eq,
    ContinuousMap.coe_mk]
  rw [suspHeight_mk]
  have hle := closedBall_norm_le_one' p.1
  linarith

theorem mapsTo_triadCharMap_left {m : ℕ}
    (μ : ContinuousProductWithUnit (Sphere m))
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1))
    (hf : f = (e₂ : C(Suspension (Sphere m), Sphere (m + 1))).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * (m + 1) - 1), Join (Sphere m) (Sphere m))))) :
    Set.MapsTo (triadCharMap f e₁) (diskProdLeftBdry (m + 1)) (coneOpenUpper f e₂) := by
  intro p hp
  have hp_bdry : p ∈ diskProductBoundary (m + 1) := Or.inl hp
  rw [triadCharMap_of_mem_boundary μ f e₁ e₂ hf hp_bdry, bdryToJoinFun_eq_left m hp]
  refine Or.inr ⟨e₂ (hopfConstructionJoin μ (bdryToJoinLeftFun m p)), ?_, rfl⟩
  refine ⟨hopfConstructionJoin μ (bdryToJoinLeftFun m p), ?_, rfl⟩
  dsimp only [hopfConstructionJoin, bdryToJoinLeftFun, suspOpenUpper, Set.mem_setOf_eq,
    ContinuousMap.coe_mk]
  rw [suspHeight_mk]
  have hle := closedBall_norm_le_one' p.2
  linarith

/-! ### Axial-slice identities -/

/-- Axial slice `y ↦ (e, y)` where `e = μ.one ∈ ∂D^{m+1}`. -/
def axialInclSecond {m : ℕ} (μ : ContinuousProductWithUnit (Sphere m)) :
    C(ClosedBall (m + 1), ClosedBall (m + 1) × ClosedBall (m + 1)) where
  toFun y := (sphereToClosedBall m μ.one, y)
  continuous_toFun := continuous_const.prod_mk continuous_id

/-- Axial slice `x ↦ (x, e)` where `e = μ.one ∈ ∂D^{m+1}`. -/
def axialInclFirst {m : ℕ} (μ : ContinuousProductWithUnit (Sphere m)) :
    C(ClosedBall (m + 1), ClosedBall (m + 1) × ClosedBall (m + 1)) where
  toFun x := (x, sphereToClosedBall m μ.one)
  continuous_toFun := continuous_id.prod_mk continuous_const

lemma mapsTo_axialInclSecond {m : ℕ} (μ : ContinuousProductWithUnit (Sphere m)) :
    Set.MapsTo (axialInclSecond μ) (ballBoundary m) (diskProdRightBdry (m + 1)) :=
  fun _ hy => hy

lemma mapsTo_axialInclFirst {m : ℕ} (μ : ContinuousProductWithUnit (Sphere m)) :
    Set.MapsTo (axialInclFirst μ) (ballBoundary m) (diskProdLeftBdry (m + 1)) :=
  fun _ hx => hx

theorem triadCharMap_comp_axialInclSecond {m : ℕ}
    (μ : ContinuousProductWithUnit (Sphere m))
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1))
    (hf : f = (e₂ : C(Suspension (Sphere m), Sphere (m + 1))).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * (m + 1) - 1), Join (Sphere m) (Sphere m))))) :
    (triadCharMap f e₁).comp (axialInclSecond μ) =
      ((mappingConeInr f).comp (e₂ : C(Suspension (Sphere m), Sphere (m + 1)))).comp
        (diskToSuspUpper m) := by
  apply ContinuousMap.ext
  intro y
  have hpL : axialInclSecond μ y ∈ diskProdLeftBdry (m + 1) := μ.one.2
  have hpB : axialInclSecond μ y ∈ diskProductBoundary (m + 1) := Or.inl hpL
  change triadCharMap f e₁ (axialInclSecond μ y) = mappingConeInr f (e₂ (diskToSuspUpper m y))
  rw [triadCharMap_of_mem_boundary μ f e₁ e₂ hf hpB, bdryToJoinFun_eq_left m hpL]
  congr 2
  change Quot.mk (SuspRel (X := Sphere m))
      (μ.mul (radialProj m (sphereToClosedBall m μ.one), radialProj m y),
        ⟨1 - ‖y.1‖ / 2, _⟩) =
    suspReflect (Sphere m) (diskToSuspLowerFun m y)
  rw [radialProj_sphere, μ.one_mul]
  unfold diskToSuspLowerFun
  split_ifs with hy
  · have ht : (⟨1 - ‖y.1‖ / 2, by
        have hle := closedBall_norm_le_one' y
        have hnn := norm_nonneg y.1
        constructor <;> linarith⟩ : unitInterval) = 1 := by
      apply Subtype.ext; change 1 - ‖y.1‖ / 2 = 1; rw [hy]; norm_num
    rw [ht]
    change Quot.mk _ (radialProj m y, 1) = Quot.mk _ (sphereBase m, unitInterval.symm 0)
    simp only [unitInterval.symm_zero]
    exact Quot.sound (SuspRel.one (radialProj m y) (sphereBase m))
  · change Quot.mk _ (radialProj m y, _) = Quot.mk _ (_, unitInterval.symm _)
    congr 1
    refine Prod.ext ?_ ?_
    · simp [radialProj, hy]
    · apply Subtype.ext; rfl

theorem triadCharMap_comp_axialInclFirst {m : ℕ}
    (μ : ContinuousProductWithUnit (Sphere m))
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₁ : Sphere (2 * (m + 1) - 1) ≃ₜ Join (Sphere m) (Sphere m))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1))
    (hf : f = (e₂ : C(Suspension (Sphere m), Sphere (m + 1))).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * (m + 1) - 1), Join (Sphere m) (Sphere m))))) :
    (triadCharMap f e₁).comp (axialInclFirst μ) =
      ((mappingConeInr f).comp (e₂ : C(Suspension (Sphere m), Sphere (m + 1)))).comp
        (diskToSuspLower m) := by
  apply ContinuousMap.ext
  intro x
  have hpR : axialInclFirst μ x ∈ diskProdRightBdry (m + 1) := μ.one.2
  have hpB : axialInclFirst μ x ∈ diskProductBoundary (m + 1) := Or.inr hpR
  change triadCharMap f e₁ (axialInclFirst μ x) = mappingConeInr f (e₂ (diskToSuspLower m x))
  rw [triadCharMap_of_mem_boundary μ f e₁ e₂ hf hpB, bdryToJoinFun_eq_right m hpR]
  congr 2
  change Quot.mk (SuspRel (X := Sphere m))
      (μ.mul (radialProj m x, radialProj m (sphereToClosedBall m μ.one)),
        ⟨‖x.1‖ / 2, _⟩) =
    diskToSuspLowerFun m x
  rw [radialProj_sphere, μ.mul_one]
  unfold diskToSuspLowerFun
  split_ifs with hx
  · have ht : (⟨‖x.1‖ / 2, by
        have hle := closedBall_norm_le_one' x
        have hnn := norm_nonneg x.1
        constructor <;> linarith⟩ : unitInterval) = 0 := by
      apply Subtype.ext; change ‖x.1‖ / 2 = 0; rw [hx]; norm_num
    rw [ht]
    exact Quot.sound (SuspRel.zero (radialProj m x) (sphereBase m))
  · congr 1
    refine Prod.ext ?_ ?_
    · simp [radialProj, hx]
    · apply Subtype.ext; rfl

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

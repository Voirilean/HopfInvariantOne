import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

/-!
# High-Dimensional Vanishing `[S^m, |emSimpSet n|] = 0` for `m > n`

Proves `EMSpacePiVanishHighStatement`:
for all `n ≥ 1`, `m > n`, and continuous maps `f g : C(Sphere m, emSpace n)`,
`ContinuousMap.Homotopic f g`.

## Proof Outline
By induction on `n`:
- Base `n = 0`: `emSpace_zero_nullhomotopic` (`PathBundle.lean`) shows every map
  `S^m → emSpace 0` (`m ≥ 1`) is homotopic to a constant map.
- Inductive step `n → n + 1` (with `m = k + 1 > n + 1`, so `k > n`):
  1. Pull `f : S^{k+1} → emSpace (n + 1)` back along the algebraic collapse
     `sphereCollapse k : D^{k+1} → S^{k+1}` and lift to `g : D^{k+1} → |pathEM n|` via
     `lift_ball_sk`.
  2. Shift the boundary restriction `g|_{S^k}` by `e₀ := g(u₀)` using `pathAddSk` so it lands in
     the fiber `|pathProj n|⁻¹(emBasePt (n + 1)) = range |fiberIncl n|`, and pull back along the
     closed embedding `isClosedEmbedding_fiberIncl n` to obtain `h : S^k → emSpace n`.
  3. By the induction hypothesis (`k > n`), `h` is homotopic to a constant map `c₀`. Push the
     homotopy back into `|pathEM n|` via `pathAddSk` and `|fiberIncl n|`.
  4. Glue `g ∘ radialClamp 2` on `{ ‖w‖ ≤ 1/2 }` with the shifted boundary homotopy on
     `{ 1/2 ≤ ‖w‖ ≤ 1 }` (`continuous_paste_closed`) to get `F : D^{k+1} → |pathEM n|` that is
     constant on `∂D^{k+1}` and projects to `f ∘ r ∘ sphereCollapse k`.
  5. Descend `F` to `G : S^{k+1} → |pathEM n|`, contract `G` via `pathEM_contractible n`, and
     compose with `reparamMap_homotopic_id` to conclude `f` is nullhomotopic.
- Finally, for `n ≥ 1`, `emSpacePathConn n hn` joins any two constant maps in `emSpace n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

private lemma emSpace_nullhomotopic_high :
    ∀ n : ℕ, ∀ m : ℕ, n < m →
      ∀ f : C(Sphere m, emSpace n),
        ∃ c : emSpace n, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) c) := by
  intro n
  induction n with
  | zero =>
    intro m hm f
    exact emSpace_zero_nullhomotopic (by omega) f
  | succ n ih =>
    intro m hnm f
    cases m with
    | zero => omega
    | succ k =>
      classical
      have hnk : n < k := by omega
      -- Step 1: Lift `f ∘ sphereCollapse k` from `ClosedBall (k + 1)` to `GeomReal (pathEM n)`.
      haveI : CompactSpace (ClosedBall (k + 1)) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      let fComp : C(ClosedBall (k + 1), emSpace (n + 1)) := f.comp (sphereCollapse k)
      obtain ⟨K, hK⟩ := geomReal_compact_subset_skSet (emSimpSet (n + 1)) (fComp '' Set.univ)
        (isCompact_univ.image fComp.continuous)
      let fSk : C(ClosedBall (k + 1), skSet (emSimpSet (n + 1)) K) :=
        ⟨fun w => ⟨fComp w, hK ⟨w, Set.mem_univ w, rfl⟩⟩, fComp.continuous.subtype_mk _⟩
      obtain ⟨g, hg⟩ := lift_ball_sk n K (k + 1) fSk
      -- Step 2: Shift `g|_{S^k}` into the fiber `range (geomRealMap (fiberIncl n))`.
      let u₀ : Sphere k := ⟨EuclideanSpace.single (0 : Fin (k + 1)) 1, by simp⟩
      let e₀ : GeomReal (pathEM n) := g (sphereToClosedBall k u₀)
      obtain ⟨L₀, hL₀_sub⟩ := geomReal_compact_subset_skSet (pathEM n) {e₀} isCompact_singleton
      have hL₀ : e₀ ∈ skSet (pathEM n) L₀ := hL₀_sub (Set.mem_singleton e₀)
      have he₀_proj : geomRealMap (pathProj n) e₀ = f (southPole k) := by
        dsimp only [e₀]
        rw [hg (sphereToClosedBall k u₀)]
        change f (sphereCollapse k (sphereToClosedBall k u₀)) = f (southPole k)
        have hu0 : ‖(sphereToClosedBall k u₀).1‖ = 1 := by
          have h := Metric.mem_sphere.mp u₀.2; rwa [dist_zero_right] at h
        rw [sphereCollapse_of_norm_eq_one k _ hu0]
      have hfib_mem : ∀ u : Sphere k,
          pathAddFun n e₀ (g (sphereToClosedBall k u)) ∈ Set.range (geomRealMap (fiberIncl n)) := by
        intro u
        rw [mem_range_fiberIncl_iff]
        apply pathProj_pathAddFun_eq_of_eq
        rw [he₀_proj, hg (sphereToClosedBall k u)]
        change f (southPole k) = f (sphereCollapse k (sphereToClosedBall k u))
        have hu : ‖(sphereToClosedBall k u).1‖ = 1 := by
          have h := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at h
        rw [sphereCollapse_of_norm_eq_one k _ hu]
      let hFun : Sphere k → emSpace n := fun u => Classical.choose (hfib_mem u)
      have hh_spec : ∀ u : Sphere k,
          geomRealMap (fiberIncl n) (hFun u) = pathAddFun n e₀ (g (sphereToClosedBall k u)) :=
        fun u => Classical.choose_spec (hfib_mem u)
      have hh_cont : Continuous hFun := by
        rw [(isClosedEmbedding_fiberIncl n).isInducing.continuous_iff]
        have hcomp : Continuous (fun u : Sphere k =>
            pathAddSk n L₀ (⟨e₀, hL₀⟩, g (sphereToClosedBall k u))) :=
          (pathAddSk n L₀).continuous.comp
            (continuous_const.prod_mk (g.continuous.comp (sphereToClosedBall k).continuous))
        exact hcomp.congr fun u => (hh_spec u).symm
      -- Step 3: Apply IH to `h : C(Sphere k, emSpace n)` to contract the boundary lift inside the fiber.
      obtain ⟨c₀, ⟨H⟩⟩ := ih k hnk ⟨hFun, hh_cont⟩
      let H' : C(unitInterval × Sphere k, GeomReal (pathEM n)) :=
        ⟨fun p => pathAddSk n L₀ (⟨e₀, hL₀⟩, geomRealMap (fiberIncl n) (H p)),
          (pathAddSk n L₀).continuous.comp
            (continuous_const.prod_mk ((geomRealMap (fiberIncl n)).continuous.comp H.continuous))⟩
      have hH'_zero : ∀ u : Sphere k, H' (0, u) = g (sphereToClosedBall k u) := by
        intro u
        change pathAddFun n e₀ (geomRealMap (fiberIncl n) (H (0, u))) = _
        have h0 : H (0, u) = hFun u := H.map_zero_left u
        rw [h0, hh_spec u, pathAddFun_cancel_left]
      let c₁ : GeomReal (pathEM n) := pathAddFun n e₀ (geomRealMap (fiberIncl n) c₀)
      have hH'_one : ∀ u : Sphere k, H' (1, u) = c₁ := by
        intro u
        change pathAddFun n e₀ (geomRealMap (fiberIncl n) (H (1, u))) = c₁
        have h1 : H (1, u) = c₀ := H.map_one_left u
        rw [h1]
      have hH'_proj : ∀ p : unitInterval × Sphere k, geomRealMap (pathProj n) (H' p) = f (southPole k) := by
        intro p
        change geomRealMap (pathProj n) (pathAddFun n e₀ (geomRealMap (fiberIncl n) (H p))) = f (southPole k)
        have hfib : geomRealMap (pathProj n) (geomRealMap (fiberIncl n) (H p)) = emBasePt (n + 1) :=
          (mem_range_fiberIncl_iff n _).mp ⟨H p, rfl⟩
        rw [pathAddFun_comm, pathProj_pathAddFun_fiber n _ _ hfib, he₀_proj]
      -- Step 4: Glue `g ∘ radialClamp 2` on `{ ‖w‖ ≤ 1/2 }` with `H'` on `{ 1/2 ≤ ‖w‖ ≤ 1 }`.
      let A : Set (ClosedBall (k + 1)) := { w | ‖w.1‖ ≤ (1 : ℝ) / 2 }
      let B : Set (ClosedBall (k + 1)) := { w | (1 : ℝ) / 2 ≤ ‖w.1‖ }
      have hA_closed : IsClosed A := isClosed_le continuous_subtype_val.norm continuous_const
      have hB_closed : IsClosed B := isClosed_le continuous_const continuous_subtype_val.norm
      have hAB_univ : A ∪ B = Set.univ := by
        ext w; simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact le_total ‖w.1‖ (1 / 2)
      let clamp2 : C(ClosedBall (k + 1), ClosedBall (k + 1)) :=
        ⟨fun w => radialClamp 2 (by norm_num) w, by
          refine Continuous.subtype_mk ?_ _
          have hden : Continuous (fun w : ClosedBall (k + 1) => max (1 : ℝ) (2 * ‖w.1‖)) :=
            continuous_const.max (continuous_const.mul continuous_subtype_val.norm)
          have hne : ∀ w : ClosedBall (k + 1), max (1 : ℝ) (2 * ‖w.1‖) ≠ 0 :=
            fun w => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
          exact (continuous_const.div hden hne).smul continuous_subtype_val⟩
      let fA : C(A, GeomReal (pathEM n)) :=
        ⟨fun w => g (clamp2 w.1), g.continuous.comp (clamp2.continuous.comp continuous_subtype_val)⟩
      have hunit : ∀ w : B, ‖w.1.1‖⁻¹ • w.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        intro w
        have hpos : 0 < ‖w.1.1‖ := lt_of_lt_of_le (by norm_num) w.2
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hpos)]
      let unitDir : C(B, Sphere k) :=
        ⟨fun w => ⟨‖w.1.1‖⁻¹ • w.1.1, hunit w⟩,
          Continuous.subtype_mk
            (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ fun w =>
              ne_of_gt (lt_of_lt_of_le (by norm_num) w.2)).smul
              (continuous_subtype_val.comp continuous_subtype_val)) hunit⟩
      let tParam : C(B, unitInterval) :=
        ⟨fun w => ⟨2 * ‖w.1.1‖ - 1, by
          have hw1 : (1 : ℝ) / 2 ≤ ‖w.1.1‖ := w.2
          linarith, by
          have hw2 : ‖w.1.1‖ ≤ 1 := closedBall_norm_le w.1
          linarith⟩,
          Continuous.subtype_mk
            ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val).norm).sub
              continuous_const) _⟩
      let fB : C(B, GeomReal (pathEM n)) :=
        ⟨fun w => H' (tParam w, unitDir w),
          H'.continuous.comp (tParam.continuous.prod_mk unitDir.continuous)⟩
      have hagree : ∀ w (hwA : w ∈ A) (hwB : w ∈ B), fA ⟨w, hwA⟩ = fB ⟨w, hwB⟩ := by
        intro w hwA hwB
        have hnorm : ‖w.1‖ = (1 : ℝ) / 2 := le_antisymm hwA hwB
        have ht0 : tParam ⟨w, hwB⟩ = 0 := by
          apply Subtype.ext; change 2 * ‖w.1‖ - 1 = 0; rw [hnorm]; norm_num
        have hcl : clamp2 w = sphereToClosedBall k (unitDir ⟨w, hwB⟩) := by
          apply Subtype.ext
          change (radialClamp 2 (by norm_num) w).1 = ‖w.1‖⁻¹ • w.1
          rw [radialClamp_eq_smul (by norm_num) w (by rw [hnorm]; norm_num), hnorm]
          norm_num
        change g (clamp2 w) = H' (tParam ⟨w, hwB⟩, unitDir ⟨w, hwB⟩)
        rw [ht0, hH'_zero, hcl]
      obtain ⟨Fp, hFpA, hFpB⟩ := continuous_paste_closed hA_closed hB_closed fA fB hagree
      let F : C(ClosedBall (k + 1), GeomReal (pathEM n)) :=
        ⟨fun w => Fp ⟨w, hAB_univ.symm ▸ Set.mem_univ w⟩,
          Fp.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
      have hF_bdry : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → F w = c₁ := by
        intro w hw
        have hwB : w ∈ B := by change (1 : ℝ) / 2 ≤ ‖w.1‖; rw [hw]; norm_num
        have hEq : F w = fB ⟨w, hwB⟩ := hFpB w hwB
        rw [hEq]
        have ht1 : tParam ⟨w, hwB⟩ = 1 := by
          apply Subtype.ext; change 2 * ‖w.1‖ - 1 = 1; rw [hw]; norm_num
        change H' (tParam ⟨w, hwB⟩, unitDir ⟨w, hwB⟩) = c₁
        rw [ht1, hH'_one]
      have hF_proj : ∀ w : ClosedBall (k + 1),
          geomRealMap (pathProj n) (F w) = f (sphereCollapse k (radialClamp 2 (by norm_num) w)) := by
        intro w
        by_cases hwA : w ∈ A
        · have hEq : F w = fA ⟨w, hwA⟩ := hFpA w hwA
          rw [hEq]
          exact hg (clamp2 w)
        · have hwB : w ∈ B := by
            change (1 : ℝ) / 2 ≤ ‖w.1‖
            have : ¬ ‖w.1‖ ≤ (1 : ℝ) / 2 := hwA
            linarith
          have hEq : F w = fB ⟨w, hwB⟩ := hFpB w hwB
          rw [hEq]
          change geomRealMap (pathProj n) (H' (tParam ⟨w, hwB⟩, unitDir ⟨w, hwB⟩)) = _
          rw [hH'_proj]
          have hge : 1 ≤ 2 * ‖w.1‖ := by change (1 : ℝ) / 2 ≤ ‖w.1‖ at hwB; linarith
          rw [sphereCollapse_of_norm_eq_one k _ (norm_radialClamp_eq_one (by norm_num) w hge)]
      -- Step 5: Descend `F` to `G : C(Sphere (k + 1), GeomReal (pathEM n))` and contract via `pathEM_contractible`.
      let Gfun : Sphere (k + 1) → GeomReal (pathEM n) :=
        fun y => F (Classical.choose (sphereCollapse_surjective k y))
      have hG_comp : ∀ w : ClosedBall (k + 1), Gfun (sphereCollapse k w) = F w := by
        intro w
        have hspec := Classical.choose_spec (sphereCollapse_surjective k (sphereCollapse k w))
        rcases (sphereCollapse_eq_iff k _ w).mp hspec with heq | ⟨h1, h2⟩
        · exact congrArg F heq
        · dsimp only [Gfun]; rw [hF_bdry _ h1, hF_bdry w h2]
      have hG_cont : Continuous Gfun := by
        rw [(isQuotientMap_sphereCollapse k).continuous_iff]
        exact F.continuous.congr fun w => (hG_comp w).symm
      let G : C(Sphere (k + 1), GeomReal (pathEM n)) := ⟨Gfun, hG_cont⟩
      obtain ⟨r, hr_eq, hr_hom⟩ := exists_reparamMap_homotopic_id k
      have hproj_G : (geomRealMap (pathProj n)).comp G = f.comp r := by
        ext y
        obtain ⟨w, rfl⟩ := sphereCollapse_surjective k y
        change geomRealMap (pathProj n) (Gfun (sphereCollapse k w)) = f (r (sphereCollapse k w))
        rw [hG_comp w, hF_proj w, hr_eq w]
      have hfr_null : ContinuousMap.Homotopic (f.comp r)
          (ContinuousMap.const (Sphere (k + 1)) (geomRealMap (pathProj n) (pathBasePt n))) := by
        rw [← hproj_G]
        obtain ⟨Hc⟩ := pathEM_contractible n
        exact ⟨⟨⟨fun p => geomRealMap (pathProj n) (Hc (p.1, G p.2)),
          (geomRealMap (pathProj n)).continuous.comp
            (Hc.continuous.comp (continuous_fst.prod_mk (G.continuous.comp continuous_snd)))⟩,
          fun y => congrArg (geomRealMap (pathProj n)) (Hc.map_zero_left (G y)),
          fun y => congrArg (geomRealMap (pathProj n)) (Hc.map_one_left (G y))⟩⟩
      have hf_fr : ContinuousMap.Homotopic (f.comp r) f := by
        obtain ⟨Hr⟩ := hr_hom
        exact ⟨⟨⟨fun p => f (Hr p), f.continuous.comp Hr.continuous⟩,
          fun y => congrArg f (Hr.map_zero_left y),
          fun y => congrArg f (Hr.map_one_left y)⟩⟩
      exact ⟨geomRealMap (pathProj n) (pathBasePt n), hf_fr.symm.trans hfr_null⟩

/-- High-dimensional vanishing (`n < m`, `n ≥ 1`): any two continuous maps
`S^m → emSpace n = |emSimpSet n|` are homotopic. -/
theorem emSpacePiVanishHigh : EMSpacePiVanishHighStatement := by
  intro n hn m hnm f g
  obtain ⟨c₁, hf⟩ := emSpace_nullhomotopic_high n m hnm f
  obtain ⟨c₂, hg⟩ := emSpace_nullhomotopic_high n m hnm g
  haveI : PathConnectedSpace (emSpace n) := emSpacePathConn n hn
  obtain ⟨γ⟩ := PathConnectedSpace.joined c₁ c₂
  have hconst : ContinuousMap.Homotopic
      (ContinuousMap.const (Sphere m) c₁) (ContinuousMap.const (Sphere m) c₂) :=
    ⟨⟨⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩,
      fun _ => γ.source, fun _ => γ.target⟩⟩
  exact hf.trans (hconst.trans hg.symm)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Basic

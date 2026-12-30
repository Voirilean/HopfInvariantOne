import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

/-!
# Cylinder Homotopy Extension Across `|pathEM n|`

Given two based lifts `g₁, g₂ : D^{n+1} → |pathEM n|` whose boundary maps `h₁, h₂ : S^n → emSpace n`
are homotopic, extends the boundary map on `∂(I × D^{n+1})` across `I × D^{n+1}` using the
contractibility of `|pathEM n|` and projects to a homotopy `f₁ ≃ f₂ : S^{n+1} → emSpace (n+1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

lemma cylinder_lift_homotopy (n : ℕ)
    (f₁ f₂ : C(Sphere (n + 1), emSpace (n + 1)))
    (g₁ g₂ : C(ClosedBall (n + 1), GeomReal (pathEM n)))
    (h₁ h₂ : C(Sphere n, emSpace n))
    (hg₁_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g₁ w) = f₁ (sphereCollapse n w))
    (hg₂_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g₂ w) = f₂ (sphereCollapse n w))
    (hg₁_bdry : ∀ u : Sphere n, g₁ (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h₁ u))
    (hg₂_bdry : ∀ u : Sphere n, g₂ (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h₂ u))
    (hh : ContinuousMap.Homotopic h₁ h₂) :
    ContinuousMap.Homotopic f₁ f₂ := by
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨H⟩ := hh
  let P := unitInterval × ClosedBall (n + 1)
  let S₀ : Set P := { p | p.1 = 0 }
  let S₁ : Set P := { p | p.1 = 1 }
  let Sside : Set P := { p | ‖p.2.1‖ = 1 }
  have hS₀_cl : IsClosed S₀ := isClosed_eq continuous_fst continuous_const
  have hS₁_cl : IsClosed S₁ := isClosed_eq continuous_fst continuous_const
  have hSside_cl : IsClosed Sside :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const
  let φ₀ : C(S₀, GeomReal (pathEM n)) :=
    ⟨fun p => g₁ p.1.2, g₁.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let φ₁ : C(S₁, GeomReal (pathEM n)) :=
    ⟨fun p => g₂ p.1.2, g₂.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let φside : C(Sside, GeomReal (pathEM n)) :=
    ⟨fun p => geomRealMap (fiberIncl n)
        (H (p.1.1, ⟨p.1.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact p.2⟩)),
      (geomRealMap (fiberIncl n)).continuous.comp
        (H.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prod_mk
            (Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
              (fun p => by rw [Metric.mem_sphere, dist_zero_right]; exact p.2))))⟩
  have hagree01 : ∀ p (h0 : p ∈ S₀) (h1 : p ∈ S₁), φ₀ ⟨p, h0⟩ = φ₁ ⟨p, h1⟩ := by
    intro p h0 h1
    have : (0 : unitInterval) = 1 := h0.symm.trans h1
    exact absurd (congrArg Subtype.val this) (by norm_num)
  obtain ⟨φ01, hφ01_0, hφ01_1⟩ := continuous_paste_closed hS₀_cl hS₁_cl φ₀ φ₁ hagree01
  have hagree01_side : ∀ p (h01 : p ∈ S₀ ∪ S₁) (hs : p ∈ Sside),
      φ01 ⟨p, h01⟩ = φside ⟨p, hs⟩ := by
    intro p h01 hs
    let u : Sphere n := ⟨p.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hs⟩
    have hu_eq : sphereToClosedBall n u = p.2 := Subtype.ext rfl
    rcases h01 with h0 | h1
    · rw [hφ01_0 p h0]
      change g₁ p.2 = geomRealMap (fiberIncl n) (H (p.1, u))
      have h0' : H (0, u) = h₁ u := H.map_zero_left u
      rw [← hu_eq, hg₁_bdry u, h0, h0']
    · rw [hφ01_1 p h1]
      change g₂ p.2 = geomRealMap (fiberIncl n) (H (p.1, u))
      have h1' : H (1, u) = h₂ u := H.map_one_left u
      rw [← hu_eq, hg₂_bdry u, h1, h1']
  obtain ⟨Φ, hΦ_01, hΦ_side⟩ :=
    continuous_paste_closed (hS₀_cl.union hS₁_cl) hSside_cl φ01 φside hagree01_side
  let ρFun : P → ℝ := fun p => max |2 * (p.1 : ℝ) - 1| ‖p.2.1‖
  have hρ_cont : Continuous ρFun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).abs.max
      (continuous_subtype_val.comp continuous_snd).norm
  have hρ_le_one : ∀ p : P, ρFun p ≤ 1 := by
    intro p
    refine max_le ?_ (closedBall_norm_le p.2)
    rw [abs_le]
    exact ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  let A : Set P := { p | ρFun p ≤ (1 : ℝ) / 2 }
  let B : Set P := { p | (1 : ℝ) / 2 ≤ ρFun p }
  have hA_cl : IsClosed A := isClosed_le hρ_cont continuous_const
  have hB_cl : IsClosed B := isClosed_le continuous_const hρ_cont
  have hAB_univ : A ∪ B = Set.univ := by
    ext p; simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total (ρFun p) (1 / 2)
  have hρ_pos : ∀ p : B, 0 < ρFun p.1 := fun p => lt_of_lt_of_le (by norm_num) p.2
  have hρ_ne : ∀ p : B, ρFun p.1 ≠ 0 := fun p => ne_of_gt (hρ_pos p)
  have hrad_t_mem : ∀ p : B,
      (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hpos := hρ_pos p
    have habs : |2 * (p.1.1 : ℝ) - 1| ≤ ρFun p.1 := le_max_left _ _
    have h1 : -ρFun p.1 ≤ 2 * (p.1.1 : ℝ) - 1 := (abs_le.mp habs).1
    have h2 : 2 * (p.1.1 : ℝ) - 1 ≤ ρFun p.1 := (abs_le.mp habs).2
    have hdiv1 : -1 ≤ (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 := by
      rw [le_div_iff₀ hpos]; linarith
    have hdiv2 : (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 ≤ 1 := by
      rw [div_le_iff₀ hpos]; linarith
    exact ⟨by linarith, by linarith⟩
  have hrad_w_mem : ∀ p : B,
      (ρFun p.1)⁻¹ • p.1.2.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro p
    have hpos := hρ_pos p
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _
  have hrad_bdry : ∀ p : B,
      ((⟨(1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2, hrad_t_mem p⟩ : unitInterval),
       (⟨(ρFun p.1)⁻¹ • p.1.2.1, hrad_w_mem p⟩ : ClosedBall (n + 1))) ∈ (S₀ ∪ S₁) ∪ Sside := by
    intro p
    have hpos := hρ_pos p
    rcases max_choice |2 * (p.1.1 : ℝ) - 1| ‖p.1.2.1‖ with hmax | hmax
    · left
      rcases abs_cases (2 * (p.1.1 : ℝ) - 1) with ⟨hab, _⟩ | ⟨hab, _⟩
      · right
        apply Subtype.ext
        change (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 = 1
        have hEq : ρFun p.1 = 2 * (p.1.1 : ℝ) - 1 := hmax.trans hab
        rw [hEq, div_self (ne_of_gt (hEq ▸ hpos))]; norm_num
      · left
        apply Subtype.ext
        change (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 = 0
        have hEq : ρFun p.1 = -(2 * (p.1.1 : ℝ) - 1) := hmax.trans hab
        have hdiv : (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 = -1 := by
          rw [div_eq_iff (ne_of_gt hpos)]; linarith
        rw [hdiv]; norm_num
    · right
      change ‖(ρFun p.1)⁻¹ • p.1.2.1‖ = 1
      have hEq : ρFun p.1 = ‖p.1.2.1‖ := hmax
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hEq,
        inv_mul_cancel₀ (ne_of_gt (hEq ▸ hpos))]
  let radProj : C(B, ↥((S₀ ∪ S₁) ∪ Sside)) :=
    ⟨fun p => ⟨(⟨(1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2, hrad_t_mem p⟩,
        ⟨(ρFun p.1)⁻¹ • p.1.2.1, hrad_w_mem p⟩), hrad_bdry p⟩,
      Continuous.subtype_mk
        ((Continuous.subtype_mk
          ((continuous_const.add
            (((continuous_const.mul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub
              continuous_const).div (hρ_cont.comp continuous_subtype_val) hρ_ne)).div_const 2) _).prod_mk
          (Continuous.subtype_mk
            (((hρ_cont.comp continuous_subtype_val).inv₀ hρ_ne).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)) _⟩
  let sCone : C(B, unitInterval) :=
    ⟨fun p => ⟨2 - 2 * ρFun p.1,
      by linarith [hρ_le_one p.1],
      by have hp2 : (1 : ℝ) / 2 ≤ ρFun p.1 := p.2; linarith⟩,
      Continuous.subtype_mk
        (continuous_const.sub (continuous_const.mul (hρ_cont.comp continuous_subtype_val))) _⟩
  obtain ⟨Hc⟩ := pathEM_contractible n
  let ψA : C(A, GeomReal (pathEM n)) := ContinuousMap.const A (pathBasePt n)
  let ψB : C(B, GeomReal (pathEM n)) :=
    ⟨fun p => Hc (sCone p, Φ (radProj p)),
      Hc.continuous.comp (sCone.continuous.prod_mk (Φ.continuous.comp radProj.continuous))⟩
  have hagree_cone : ∀ p (hpA : p ∈ A) (hpB : p ∈ B), ψA ⟨p, hpA⟩ = ψB ⟨p, hpB⟩ := by
    intro p hpA hpB
    have hρ : ρFun p = (1 : ℝ) / 2 := le_antisymm hpA hpB
    have hs1 : sCone ⟨p, hpB⟩ = 1 := by
      apply Subtype.ext; change 2 - 2 * ρFun p = 1; rw [hρ]; norm_num
    change pathBasePt n = Hc (sCone ⟨p, hpB⟩, Φ (radProj ⟨p, hpB⟩))
    have hHc1 : Hc (1, Φ (radProj ⟨p, hpB⟩)) = pathBasePt n := Hc.map_one_left _
    rw [hs1, hHc1]
  obtain ⟨Ψp, _, hΨB⟩ := continuous_paste_closed hA_cl hB_cl ψA ψB hagree_cone
  let Ψ : C(P, GeomReal (pathEM n)) :=
    ⟨fun p => Ψp ⟨p, hAB_univ.symm ▸ Set.mem_univ p⟩,
      Ψp.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
  have hΨ_bdry : ∀ (p : P) (hp : p ∈ (S₀ ∪ S₁) ∪ Sside), Ψ p = Φ ⟨p, hp⟩ := by
    intro p hp
    have hρ1 : ρFun p = 1 := by
      refine le_antisymm (hρ_le_one p) ?_
      rcases hp with (h0 | h1) | hs
      · refine le_trans ?_ (le_max_left _ _)
        change (1 : ℝ) ≤ |2 * (p.1 : ℝ) - 1|
        rw [h0]; norm_num
      · refine le_trans ?_ (le_max_left _ _)
        change (1 : ℝ) ≤ |2 * (p.1 : ℝ) - 1|
        rw [h1]; norm_num
      · refine le_trans ?_ (le_max_right _ _)
        exact le_of_eq hs.symm
    have hpB : p ∈ B := by change (1 : ℝ) / 2 ≤ ρFun p; rw [hρ1]; norm_num
    have hEq : Ψ p = ψB ⟨p, hpB⟩ := hΨB p hpB
    rw [hEq]
    have hs0 : sCone ⟨p, hpB⟩ = 0 := by
      apply Subtype.ext; change 2 - 2 * ρFun p = 0; rw [hρ1]; norm_num
    have hrad_eq : radProj ⟨p, hpB⟩ = ⟨p, hp⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change (1 + (2 * (p.1 : ℝ) - 1) / ρFun p) / 2 = (p.1 : ℝ)
        rw [hρ1]; ring
      · apply Subtype.ext
        change (ρFun p)⁻¹ • p.2.1 = p.2.1
        rw [hρ1, inv_one, one_smul]
    change Hc (sCone ⟨p, hpB⟩, Φ (radProj ⟨p, hpB⟩)) = Φ ⟨p, hp⟩
    have hHc0 : Hc (0, Φ ⟨p, hp⟩) = Φ ⟨p, hp⟩ := Hc.map_zero_left _
    rw [hs0, hrad_eq, hHc0]
  let projΨ : C(P, emSpace (n + 1)) := (geomRealMap (pathProj n)).comp Ψ
  have hprojΨ_side : ∀ (t : unitInterval) (w : ClosedBall (n + 1)), ‖w.1‖ = 1 →
      projΨ (t, w) = emBasePt (n + 1) := by
    intro t w hw
    have hmem : (t, w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inr hw
    change geomRealMap (pathProj n) (Ψ (t, w)) = emBasePt (n + 1)
    rw [hΨ_bdry (t, w) hmem, hΦ_side (t, w) hw]
    exact (mem_range_fiberIncl_iff n _).mp ⟨_, rfl⟩
  have hprojΨ_zero : ∀ w : ClosedBall (n + 1), projΨ (0, w) = f₁ (sphereCollapse n w) := by
    intro w
    have hmem : ((0 : unitInterval), w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inl (Or.inl rfl)
    change geomRealMap (pathProj n) (Ψ (0, w)) = f₁ (sphereCollapse n w)
    rw [hΨ_bdry (0, w) hmem, hΦ_01 (0, w) (Or.inl rfl), hφ01_0 (0, w) rfl]
    exact hg₁_proj w
  have hprojΨ_one : ∀ w : ClosedBall (n + 1), projΨ (1, w) = f₂ (sphereCollapse n w) := by
    intro w
    have hmem : ((1 : unitInterval), w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inl (Or.inr rfl)
    change geomRealMap (pathProj n) (Ψ (1, w)) = f₂ (sphereCollapse n w)
    rw [hΨ_bdry (1, w) hmem, hΦ_01 (1, w) (Or.inr rfl), hφ01_1 (1, w) rfl]
    exact hg₂_proj w
  let Hfun : unitInterval × Sphere (n + 1) → emSpace (n + 1) :=
    fun p => projΨ (p.1, Classical.choose (sphereCollapse_surjective n p.2))
  have hH_comp : ∀ (t : unitInterval) (w : ClosedBall (n + 1)),
      Hfun (t, sphereCollapse n w) = projΨ (t, w) := by
    intro t w
    have hspec := Classical.choose_spec (sphereCollapse_surjective n (sphereCollapse n w))
    rcases (sphereCollapse_eq_iff n _ w).mp hspec with heq | ⟨h1, h2⟩
    · exact congrArg (fun x => projΨ (t, x)) heq
    · dsimp only [Hfun]; rw [hprojΨ_side t _ h1, hprojΨ_side t w h2]
  have hquot_prod : Topology.IsQuotientMap
      (fun p : unitInterval × ClosedBall (n + 1) => (p.1, sphereCollapse n p.2)) := by
    have hq := isQuotientMap_prod_map_id (Z := unitInterval)
      (sphereCollapse n) (sphereCollapse n).continuous (sphereCollapse_surjective n)
    have hswap1 : Topology.IsQuotientMap
        (Prod.swap : unitInterval × ClosedBall (n + 1) → ClosedBall (n + 1) × unitInterval) :=
      (Homeomorph.prodComm unitInterval (ClosedBall (n + 1))).isQuotientMap
    have hswap2 : Topology.IsQuotientMap
        (Prod.swap : Sphere (n + 1) × unitInterval → unitInterval × Sphere (n + 1)) :=
      (Homeomorph.prodComm (Sphere (n + 1)) unitInterval).isQuotientMap
    exact hswap2.comp (hq.comp hswap1)
  have hH_cont : Continuous Hfun := by
    rw [hquot_prod.continuous_iff]
    exact projΨ.continuous.congr fun p => (hH_comp p.1 p.2).symm
  refine ⟨⟨⟨Hfun, hH_cont⟩, fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    exact (hH_comp 0 w).trans (hprojΨ_zero w)
  · obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    exact (hH_comp 1 w).trans (hprojΨ_one w)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo

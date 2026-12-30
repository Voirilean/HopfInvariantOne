import Mathlib
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.GridAvoid
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.LipschitzApprox

/-!
# Point-avoidance homotopy for `Sphere m → StdSimplexInt k` (`1 ≤ m < k`)

Proves `sphereSimplexAvoid`: for `1 ≤ m < k`, any boundary-proper continuous map
`g : U → StdSimplexInt k` from an open subset `U ⊆ Sphere m` can be homotoped
rel `U \ K` (for a closed `K ⊆ U`) to avoid some interior point `p`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main

open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid

/-- Interior of the standard `k`-simplex. -/
private abbrev StdSimplexInt (k : ℕ) : Type :=
  { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }

/-- Real-valued `j`-th barycentric coordinate (`j < k`) of a point in `StdSimplexInt k`. -/
private def coord {k : ℕ} (t : StdSimplexInt k) (j : Fin k) : ℝ :=
  ((t.1.1 j.castSucc : NNReal) : ℝ)

private lemma continuous_coord {k : ℕ} (j : Fin k) :
    Continuous (fun t : StdSimplexInt k => coord t j) :=
  NNReal.continuous_coe.comp
    ((continuous_apply j.castSucc).comp (continuous_subtype_val.comp continuous_subtype_val))

/-- Convert a vector `y : Fin k → ℝ` with all entries positive and sum `< 1` into `StdSimplexInt k`. -/
private def mkSimplexInt {k : ℕ} (y : Fin k → ℝ)
    (hy_pos : ∀ j : Fin k, 0 < y j) (hy_sum : ∑ j : Fin k, y j < 1) :
    StdSimplexInt k :=
  ⟨⟨Fin.snoc (fun j => (⟨y j, (hy_pos j).le⟩ : NNReal))
      (⟨1 - ∑ j : Fin k, y j, by linarith⟩ : NNReal), by
    change ∑ i : Fin (k + 1), _ = (1 : NNReal)
    apply NNReal.coe_injective
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, NNReal.coe_mk]
    erw [Fin.snoc_last]
    simp only [NNReal.coe_mk]
    ring⟩, fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact NNReal.coe_lt_coe.mp (by simp; linarith)
    · simp only [Fin.snoc_castSucc]
      exact NNReal.coe_lt_coe.mp (by simp [hy_pos j])⟩

private lemma mkSimplexInt_coord {k : ℕ} (y : Fin k → ℝ)
    (hy_pos : ∀ j : Fin k, 0 < y j) (hy_sum : ∑ j : Fin k, y j < 1) (j : Fin k) :
    coord (mkSimplexInt y hy_pos hy_sum) j = y j := by
  simp [coord, mkSimplexInt]

private lemma continuous_mkSimplexInt {α : Type*} [TopologicalSpace α] {k : ℕ}
    (f : α → Fin k → ℝ) (hf : Continuous f)
    (hpos : ∀ a j, 0 < f a j) (hsum : ∀ a, ∑ j : Fin k, f a j < 1) :
    Continuous (fun a => mkSimplexInt (f a) (hpos a) (hsum a)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [mkSimplexInt, Fin.snoc_last]
    exact Continuous.subtype_mk
      (continuous_const.sub (continuous_finset_sum _ (fun j _ =>
        (continuous_apply j).comp hf))) _
  · simp only [mkSimplexInt, Fin.snoc_castSucc]
    exact Continuous.subtype_mk ((continuous_apply j).comp hf) _

private lemma eq_of_coord_eq {k : ℕ} {a b : StdSimplexInt k}
    (h : ∀ j : Fin k, coord a j = coord b j) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply NNReal.coe_injective
  refine Fin.lastCases ?_ (fun j => h j) i
  have ha : ∑ i : Fin (k + 1), ((a.1.1 i : NNReal) : ℝ) = 1 := by exact_mod_cast a.1.2
  have hb : ∑ i : Fin (k + 1), ((b.1.1 i : NNReal) : ℝ) = 1 := by exact_mod_cast b.1.2
  rw [Fin.sum_univ_castSucc] at ha hb
  have hsum : ∑ j : Fin k, ((a.1.1 j.castSucc : NNReal) : ℝ) =
      ∑ j : Fin k, ((b.1.1 j.castSucc : NNReal) : ℝ) :=
    Finset.sum_congr rfl (fun j _ => h j)
  change ((a.1.1 (Fin.last k) : NNReal) : ℝ) = ((b.1.1 (Fin.last k) : NNReal) : ℝ)
  linarith

/-- Any `y : Fin k → ℝ` within `3 * r₀` of the barycenter (with `r₀ = 1 / (8 * (k+1)^2)`)
has all entries positive and sum `< 1`. -/
private lemma near_bary_valid {k : ℕ} (y : Fin k → ℝ)
    (hy : ∀ j : Fin k, |y j - 1 / ((k + 1 : ℕ) : ℝ)| ≤ 3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) :
    (∀ j : Fin k, 0 < y j) ∧ ∑ j : Fin k, y j < 1 := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
  have hk1_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have h3r0_le : 3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ 3 / (8 * ((k + 1 : ℕ) : ℝ)) := by
    have : 8 * ((k + 1 : ℕ) : ℝ) ≤ 8 * ((k + 1 : ℕ) : ℝ) ^ 2 := by linarith
    calc 3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))
        = 3 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ 3 / (8 * ((k + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  constructor
  · intro j
    have h1 := (abs_le.mp (hy j)).1
    have h2 : 3 / (8 * ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) := by
      have : (3 : ℝ) / 8 < 1 := by norm_num
      calc 3 / (8 * ((k + 1 : ℕ) : ℝ)) = (3 / 8) / ((k + 1 : ℕ) : ℝ) := by ring
        _ < 1 / ((k + 1 : ℕ) : ℝ) := div_lt_div_of_pos_right this hk1_pos
    linarith
  · calc ∑ j : Fin k, y j
        ≤ ∑ _j : Fin k, (1 / ((k + 1 : ℕ) : ℝ) + 3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          linarith [(abs_le.mp (hy j)).2]
      _ = (k : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) + 3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < 1 := by
          have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hterm1 : (k : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp
          have hterm2 : (k : ℝ) * (3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) <
              1 / ((k + 1 : ℕ) : ℝ) := by
            have h1 : (k : ℝ) * (3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) ≤
                ((k + 1 : ℕ) : ℝ) * (3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
              apply mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
            have h2 : ((k + 1 : ℕ) : ℝ) * (3 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))) =
                (3 / 8) / ((k + 1 : ℕ) : ℝ) := by field_simp; ring
            have h3 : (3 / 8 : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) :=
              div_lt_div_of_pos_right (by norm_num) hk1_pos
            linarith
          linarith

/-- The closed `ℓ^∞` box of radius `2 * r₀` around the barycenter in `StdSimplexInt k` is compact. -/
private lemma isCompact_baryBox (k : ℕ) :
    IsCompact { t : StdSimplexInt k |
      ∀ j : Fin k, |coord t j - 1 / ((k + 1 : ℕ) : ℝ)| ≤
        2 * (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2)) } := by
  set r₀ : ℝ := 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2)
  set Q : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ =>
    Set.Icc (1 / ((k + 1 : ℕ) : ℝ) - 2 * r₀) (1 / ((k + 1 : ℕ) : ℝ) + 2 * r₀))
  have hQ_comp : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hQ_valid : ∀ y : Q, (∀ j : Fin k, 0 < y.1 j) ∧ ∑ j : Fin k, y.1 j < 1 := by
    intro y
    refine near_bary_valid y.1 (fun j => ?_)
    have hj := y.2 j (Set.mem_univ j)
    rw [abs_le]
    have hr0_nn : 0 ≤ r₀ := by positivity
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  let Φ : Q → StdSimplexInt k := fun y =>
    mkSimplexInt y.1 (hQ_valid y).1 (hQ_valid y).2
  have hΦ_cont : Continuous Φ :=
    continuous_mkSimplexInt (fun y : Q => y.1) continuous_subtype_val
      (fun y => (hQ_valid y).1) (fun y => (hQ_valid y).2)
  have himg : Set.range Φ = { t : StdSimplexInt k |
      ∀ j : Fin k, |coord t j - 1 / ((k + 1 : ℕ) : ℝ)| ≤ 2 * r₀ } := by
    ext t
    constructor
    · rintro ⟨y, rfl⟩ j
      rw [mkSimplexInt_coord]
      have hj := y.2 j (Set.mem_univ j)
      rw [abs_le]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · intro ht
      have hyQ : (fun j : Fin k => coord t j) ∈ Q := by
        intro j _
        have hj := abs_le.mp (ht j)
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      refine ⟨⟨fun j => coord t j, hyQ⟩, eq_of_coord_eq (fun j => ?_)⟩
      exact mkSimplexInt_coord _ _ _ j
  rw [← himg]
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_comp
  exact isCompact_range hΦ_cont

/-- Main point-avoidance homotopy theorem for `Sphere m → StdSimplexInt k` (`1 ≤ m < k`). -/
theorem sphereSimplexAvoid :
    ∀ (m k : ℕ), 1 ≤ m → m < k →
      ∀ (U : Set (Sphere m)), IsOpen U →
      ∀ (g : C(U, { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i })),
        (∀ C : Set { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }, IsCompact C →
          IsClosed { z : Sphere m | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C }) →
        ∃ (p : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }) (K : Set (Sphere m)),
          IsClosed K ∧ K ⊆ U ∧
          ∃ G : C(unitInterval × U, { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }),
            (∀ u : U, G (0, u) = g u) ∧
            (∀ (s : unitInterval) (u : U), u.1 ∉ K → G (s, u) = g u) ∧
            (∀ u : U, G (1, u) ≠ p) := by
  intro m k _hm1 hmk U hU g hproper
  set r₀ : ℝ := 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hr₀ : 0 < r₀ := by positivity
  set baryCoord : Fin k → ℝ := fun _ => 1 / ((k + 1 : ℕ) : ℝ)
  set C_big : Set (StdSimplexInt k) :=
    { t | ∀ j : Fin k, |coord t j - baryCoord j| ≤ 2 * r₀ }
  set C_small : Set (StdSimplexInt k) :=
    { t | ∀ j : Fin k, |coord t j - baryCoord j| ≤ r₀ }
  have hCbig_comp : IsCompact C_big := isCompact_baryBox k
  have hCsmall_closed : IsClosed C_small := by
    have : C_small = ⋂ j : Fin k, { t : StdSimplexInt k | |coord t j - baryCoord j| ≤ r₀ } := by
      ext t; simp [C_small]
    rw [this]
    refine isClosed_iInter (fun j => ?_)
    exact isClosed_le (((continuous_coord j).sub continuous_const).abs) continuous_const
  have hCsmall_comp : IsCompact C_small :=
    hCbig_comp.of_isClosed_subset hCsmall_closed (fun t ht j => (ht j).trans (by linarith))
  set K : Set (Sphere m) := { z | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C_big }
  set K_small : Set (Sphere m) := { z | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C_small }
  have hK_closed : IsClosed K := hproper C_big hCbig_comp
  have hKsmall_closed : IsClosed K_small := hproper C_small hCsmall_comp
  have hK_sub_U : K ⊆ U := fun z hz => hz.1
  have hK_comp : IsCompact K := hK_closed.isCompact
  -- Open neighborhood V_open with K_small ⊆ V_open ⊆ K
  set V_open : Set (Sphere m) :=
    { z | ∃ hz : z ∈ U, ∀ j : Fin k, |coord (g ⟨z, hz⟩) j - baryCoord j| < 2 * r₀ }
  have hV_open : IsOpen V_open := by
    have hW_open : IsOpen { u : U | ∀ j : Fin k, |coord (g u) j - baryCoord j| < 2 * r₀ } := by
      have : { u : U | ∀ j : Fin k, |coord (g u) j - baryCoord j| < 2 * r₀ } =
          ⋂ j : Fin k, { u : U | |coord (g u) j - baryCoord j| < 2 * r₀ } := by
        ext u; simp
      rw [this]
      refine isOpen_iInter_of_finite (fun j => ?_)
      exact isOpen_lt ((((continuous_coord j).comp g.continuous).sub continuous_const).abs)
        continuous_const
    have hV_eq : V_open = Subtype.val '' { u : U | ∀ j : Fin k, |coord (g u) j - baryCoord j| < 2 * r₀ } := by
      ext z
      constructor
      · rintro ⟨hz, h⟩; exact ⟨⟨z, hz⟩, h, rfl⟩
      · rintro ⟨⟨z, hz⟩, h, rfl⟩; exact ⟨hz, h⟩
    rw [hV_eq]
    exact hU.isOpenMap_subtype_val _ hW_open
  have hdisj : Disjoint K_small V_openᶜ := by
    rw [Set.disjoint_compl_right_iff_subset]
    rintro z ⟨hz, h⟩
    exact ⟨hz, fun j => lt_of_le_of_lt (h j) (by linarith)⟩
  -- Urysohn cutoff φ : Sphere m → ℝ with φ = 1 on K_small, φ = 0 on V_openᶜ (hence on Kᶜ)
  obtain ⟨φ, hφ_zero, hφ_one, hφ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl hKsmall_closed hdisj.symm
  -- Lipschitz approximation h of g on K within r₀ / 4
  let F : K → (Fin k → ℝ) := fun x j => coord (g ⟨x.1, hK_sub_U x.2⟩) j
  have hF_cont : Continuous F := by
    apply continuous_pi
    intro j
    have hinc : Continuous (fun x : K => (⟨x.1, hK_sub_U x.2⟩ : U)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_coord j).comp (g.continuous.comp hinc)
  obtain ⟨h, L, hL0, hLip, happrox⟩ :=
    exists_lipschitz_approx_on_compact hK_comp F hF_cont (show 0 < r₀ / 4 by linarith)
  -- Pick q in the r₀/2-box around baryCoord missed by h
  obtain ⟨q, hq_box, hq_avoid⟩ :=
    exists_avoid_point_of_lipschitz hmk h L hL0 hLip baryCoord (show 0 < r₀ / 2 by linarith)
  have hq_valid : (∀ j : Fin k, 0 < q j) ∧ ∑ j : Fin k, q j < 1 :=
    near_bary_valid q (fun j => (hq_box j).trans (by linarith))
  let p : StdSimplexInt k := mkSimplexInt q hq_valid.1 hq_valid.2
  -- Define homotopy coordinates y(s, u) j = (1 - s * φ u) * coord (g u) j + (s * φ u) * h u j
  let yFun : unitInterval × U → (Fin k → ℝ) := fun ⟨s, u⟩ j =>
    (1 - (s : ℝ) * φ u.1) * coord (g u) j + ((s : ℝ) * φ u.1) * h u.1 j
  have hφ_off_K : ∀ z : Sphere m, z ∉ K → φ z = 0 := by
    intro z hz
    apply hφ_zero
    intro hV
    exact hz ⟨hV.1, fun j => (hV.2 j).le⟩
  have hy_valid : ∀ su : unitInterval × U,
      (∀ j : Fin k, 0 < yFun su j) ∧ ∑ j : Fin k, yFun su j < 1 := by
    rintro ⟨s, u⟩
    by_cases huK : u.1 ∈ K
    · refine near_bary_valid (yFun (s, u)) (fun j => ?_)
      have hg_box : |coord (g u) j - baryCoord j| ≤ 2 * r₀ := huK.2 j
      have hh_close : |h u.1 j - coord (g u) j| < r₀ / 4 := happrox ⟨u.1, huK⟩ j
      have ht0 : 0 ≤ (s : ℝ) * φ u.1 := mul_nonneg s.2.1 (hφ_range u.1).1
      have ht1 : (s : ℝ) * φ u.1 ≤ 1 := by
        calc (s : ℝ) * φ u.1 ≤ 1 * 1 := mul_le_mul s.2.2 (hφ_range u.1).2 (hφ_range u.1).1 zero_le_one
          _ = 1 := one_mul 1
      have hdiff : yFun (s, u) j - coord (g u) j =
          ((s : ℝ) * φ u.1) * (h u.1 j - coord (g u) j) := by
        simp only [yFun]; ring
      have hmove : |yFun (s, u) j - coord (g u) j| ≤ r₀ / 4 := by
        rw [hdiff, abs_mul, abs_of_nonneg ht0]
        calc (s : ℝ) * φ u.1 * |h u.1 j - coord (g u) j|
            ≤ 1 * (r₀ / 4) := mul_le_mul ht1 hh_close.le (abs_nonneg _) zero_le_one
          _ = r₀ / 4 := one_mul _
      calc |yFun (s, u) j - baryCoord j|
          = |(yFun (s, u) j - coord (g u) j) + (coord (g u) j - baryCoord j)| := by ring_nf
        _ ≤ |yFun (s, u) j - coord (g u) j| + |coord (g u) j - baryCoord j| := abs_add_le _ _
        _ ≤ r₀ / 4 + 2 * r₀ := add_le_add hmove hg_box
        _ ≤ 3 * r₀ := by linarith
    · have hφ0 : φ u.1 = 0 := hφ_off_K u.1 huK
      have hy_eq : yFun (s, u) = fun j => coord (g u) j := by
        ext j; simp [yFun, hφ0]
      rw [hy_eq]
      refine ⟨fun j => by exact_mod_cast (g u).2 j.castSucc, ?_⟩
      have hsum : ∑ i : Fin (k + 1), (((g u).1.1 i : NNReal) : ℝ) = 1 := by
        exact_mod_cast (g u).1.2
      rw [Fin.sum_univ_castSucc] at hsum
      have hlast : (0 : ℝ) < (((g u).1.1 (Fin.last k) : NNReal) : ℝ) := by
        exact_mod_cast (g u).2 (Fin.last k)
      change ∑ j : Fin k, (((g u).1.1 j.castSucc : NNReal) : ℝ) < 1
      linarith
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    calc dist (h y) (h x) ≤ L * dist y x := hLip y x
      _ < (L + 1) * (ε / (L + 1)) := by
          have h1 : L * dist y x ≤ (L + 1) * dist y x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          have h2 : (L + 1) * dist y x < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left hy (by linarith)
          exact lt_of_le_of_lt h1 h2
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hy_cont : Continuous yFun := by
    apply continuous_pi
    intro j
    have hs : Continuous (fun su : unitInterval × U => (su.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hφu : Continuous (fun su : unitInterval × U => φ su.2.1) :=
      φ.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hgu : Continuous (fun su : unitInterval × U => coord (g su.2) j) :=
      (continuous_coord j).comp (g.continuous.comp continuous_snd)
    have hhu : Continuous (fun su : unitInterval × U => h su.2.1 j) :=
      (continuous_apply j).comp (hh_cont.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub (hs.mul hφu)).mul hgu).add ((hs.mul hφu).mul hhu)
  let G : C(unitInterval × U, StdSimplexInt k) :=
    ⟨fun su => mkSimplexInt (yFun su) (hy_valid su).1 (hy_valid su).2,
      continuous_mkSimplexInt yFun hy_cont (fun su => (hy_valid su).1) (fun su => (hy_valid su).2)⟩
  refine ⟨p, K, hK_closed, hK_sub_U, G, ?_, ?_, ?_⟩
  · intro u
    apply eq_of_coord_eq
    intro j
    simp only [G, ContinuousMap.coe_mk, mkSimplexInt_coord, yFun, Set.Icc.coe_zero,
      zero_mul, sub_zero, one_mul, add_zero]
  · intro s u huK
    apply eq_of_coord_eq
    intro j
    simp only [G, ContinuousMap.coe_mk, mkSimplexInt_coord, yFun, hφ_off_K u.1 huK,
      mul_zero, sub_zero, one_mul, zero_mul, add_zero]
  · intro u hEq
    have hcoord : ∀ j : Fin k, yFun (1, u) j = q j := by
      intro j
      have h1 := congrArg (fun t : StdSimplexInt k => coord t j) hEq
      simpa [G, p, mkSimplexInt_coord] using h1
    by_cases huSmall : u.1 ∈ K_small
    · have hφ1 : φ u.1 = 1 := hφ_one huSmall
      have hheq : h u.1 = q := by
        ext j
        have := hcoord j
        simpa [yFun, hφ1] using this
      exact hq_avoid u.1 hheq
    · by_cases huK : u.1 ∈ K
      · have hnot : ¬ ∀ j : Fin k, |coord (g u) j - baryCoord j| ≤ r₀ :=
          fun hall => huSmall ⟨u.2, hall⟩
        push_neg at hnot
        obtain ⟨j, hj⟩ := hnot
        have hh_close : |h u.1 j - coord (g u) j| < r₀ / 4 := happrox ⟨u.1, huK⟩ j
        have ht0 : 0 ≤ φ u.1 := (hφ_range u.1).1
        have ht1 : φ u.1 ≤ 1 := (hφ_range u.1).2
        have hmove : |yFun (1, u) j - coord (g u) j| ≤ r₀ / 4 := by
          have hdiff : yFun (1, u) j - coord (g u) j =
              φ u.1 * (h u.1 j - coord (g u) j) := by
            simp only [yFun, Set.Icc.coe_one, one_mul]; ring
          rw [hdiff, abs_mul, abs_of_nonneg ht0]
          calc φ u.1 * |h u.1 j - coord (g u) j|
              ≤ 1 * (r₀ / 4) := mul_le_mul ht1 hh_close.le (abs_nonneg _) zero_le_one
            _ = r₀ / 4 := one_mul _
        have htri : |coord (g u) j - baryCoord j| ≤
            |yFun (1, u) j - coord (g u) j| + |yFun (1, u) j - baryCoord j| := by
          have heq : coord (g u) j - baryCoord j =
              -((yFun (1, u) j - coord (g u) j)) + (yFun (1, u) j - baryCoord j) := by ring
          rw [heq]
          calc |-((yFun (1, u) j - coord (g u) j)) + (yFun (1, u) j - baryCoord j)|
              ≤ |-((yFun (1, u) j - coord (g u) j))| + |yFun (1, u) j - baryCoord j| :=
                abs_add_le _ _
            _ = |yFun (1, u) j - coord (g u) j| + |yFun (1, u) j - baryCoord j| := by
                rw [abs_neg]
        have hqb : |yFun (1, u) j - baryCoord j| ≤ r₀ / 2 := by
          rw [hcoord j]; exact hq_box j
        linarith
      · have hnot : ¬ ∀ j : Fin k, |coord (g u) j - baryCoord j| ≤ 2 * r₀ :=
          fun hall => huK ⟨u.2, hall⟩
        push_neg at hnot
        obtain ⟨j, hj⟩ := hnot
        have hφ0 : φ u.1 = 0 := hφ_off_K u.1 huK
        have hgy : yFun (1, u) j = coord (g u) j := by simp [yFun, hφ0]
        have hq_eq : coord (g u) j = q j := by rw [← hgy]; exact hcoord j
        have hqb : |coord (g u) j - baryCoord j| ≤ r₀ / 2 := by
          rw [hq_eq]; exact hq_box j
        linarith

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main

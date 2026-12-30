import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Simplex-to-Ball Homeomorphism

Explicit gauge homeomorphism `simplexBallHomeo p : StdSimplex (p + 1) ≃ₜ ClosedBall (p + 1)`
sending the simplicial boundary `∂Δ^{p+1}` onto the unit sphere `Sphere p`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

private lemma norm_le_one_of_mem_closedBall {d : ℕ} (w : ClosedBall d) : ‖w.1‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

private noncomputable def simplexCoord {p : ℕ} (t : StdSimplex (p + 1)) (i : Fin (p + 2)) : ℝ :=
  (t.1 i : ℝ)

private lemma simplexCoord_nonneg {p : ℕ} (t : StdSimplex (p + 1)) (i : Fin (p + 2)) :
    0 ≤ simplexCoord t i := (t.1 i).2

private lemma euclid_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm f i = f i := rfl

private lemma simplexCoord_sum {p : ℕ} (t : StdSimplex (p + 1)) :
    ∑ i : Fin (p + 2), simplexCoord t i = 1 := by
  have h : ∑ i : Fin (p + 2), t.1 i = 1 := t.2
  unfold simplexCoord
  exact_mod_cast h

private lemma simplexCoord_continuous {p : ℕ} (i : Fin (p + 2)) :
    Continuous (fun t : StdSimplex (p + 1) => simplexCoord t i) :=
  NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

private noncomputable def simplexVec {p : ℕ} (t : StdSimplex (p + 1)) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm
    (fun j => simplexCoord t j.succ - (1 : ℝ) / (p + 2 : ℝ))

private noncomputable def simplexGauge {p : ℕ} (t : StdSimplex (p + 1)) : ℝ :=
  1 - (p + 2 : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i)

private lemma simplexVec_continuous (p : ℕ) : Continuous (@simplexVec p) := by
  refine (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun j => (simplexCoord_continuous j.succ).sub continuous_const

private lemma simplexGauge_continuous (p : ℕ) : Continuous (@simplexGauge p) := by
  refine continuous_const.sub (continuous_const.mul ?_)
  have hfin : ∀ (s : Finset (Fin (p + 2))) (hs : s.Nonempty),
      Continuous (fun t : StdSimplex (p + 1) => s.inf' hs (fun i => simplexCoord t i)) := by
    intro s
    induction s using Finset.induction with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert a s _ ih =>
      intro _
      by_cases hs : s.Nonempty
      · have heq : (fun t : StdSimplex (p + 1) =>
            (insert a s).inf' (Finset.insert_nonempty a s) (fun i => simplexCoord t i)) =
            (fun t => min (simplexCoord t a) (s.inf' hs (fun i => simplexCoord t i))) := by
          ext t; exact Finset.inf'_insert hs _
        rw [heq]
        exact (simplexCoord_continuous a).min (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simpa using simplexCoord_continuous a
  exact hfin Finset.univ Finset.univ_nonempty

private lemma simplexGauge_nonneg {p : ℕ} (t : StdSimplex (p + 1)) : 0 ≤ simplexGauge t := by
  unfold simplexGauge
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i)
  have hm : ∀ i : Fin (p + 2), m ≤ simplexCoord t i :=
    fun i => Finset.inf'_le (fun j => simplexCoord t j) (Finset.mem_univ i)
  have hsum : ∑ _i : Fin (p + 2), m ≤ ∑ i : Fin (p + 2), simplexCoord t i :=
    Finset.sum_le_sum fun i _ => hm i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, simplexCoord_sum] at hsum
  have hcast : ((p + 2 : ℕ) : ℝ) = (p + 2 : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  linarith

private lemma simplexGauge_le_one {p : ℕ} (t : StdSimplex (p + 1)) : simplexGauge t ≤ 1 := by
  unfold simplexGauge
  have h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i) := by
    rw [Finset.le_inf'_iff]; intro i _; exact simplexCoord_nonneg t i
  have hpos : (0 : ℝ) ≤ (p + 2 : ℝ) := by positivity
  nlinarith

private lemma simplexVec_eq_zero_coords {p : ℕ} {t : StdSimplex (p + 1)}
    (hv : simplexVec t = 0) (i : Fin (p + 2)) :
    simplexCoord t i = 1 / (p + 2 : ℝ) := by
  have hp : (p + 2 : ℝ) ≠ 0 := by positivity
  have hsucc : ∀ j : Fin (p + 1), simplexCoord t j.succ = 1 / (p + 2 : ℝ) := by
    intro j
    have hj : simplexVec t j = 0 := by rw [hv]; rfl
    simp only [simplexVec, euclid_symm_apply] at hj
    linarith
  refine Fin.cases ?_ hsucc i
  have h1 := simplexCoord_sum t
  rw [Fin.sum_univ_succ] at h1
  simp only [hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hcast : ((p + 1 : ℕ) : ℝ) = (p + 1 : ℝ) := by push_cast; ring
  rw [hcast] at h1; field_simp [hp] at h1 ⊢; linarith

private lemma simplexGauge_eq_zero_iff {p : ℕ} (t : StdSimplex (p + 1)) :
    simplexGauge t = 0 ↔ simplexVec t = 0 := by
  have hp : (p + 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro hg
    unfold simplexGauge at hg
    set m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i)
    have hm_eq : m = 1 / (p + 2 : ℝ) := by
      have : (p + 2 : ℝ) * m = 1 := by linarith
      field_simp [hp]; linarith
    have hle : ∀ i : Fin (p + 2), 1 / (p + 2 : ℝ) ≤ simplexCoord t i := by
      intro i; rw [← hm_eq]; exact Finset.inf'_le (fun j => simplexCoord t j) (Finset.mem_univ i)
    have hall : ∀ i : Fin (p + 2), simplexCoord t i = 1 / (p + 2 : ℝ) := by
      intro i
      by_contra hne
      have hgt : 1 / (p + 2 : ℝ) < simplexCoord t i := lt_of_le_of_ne (hle i) (Ne.symm hne)
      have hlt : ∑ _j : Fin (p + 2), (1 / (p + 2 : ℝ)) < ∑ j : Fin (p + 2), simplexCoord t j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hgt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, simplexCoord_sum] at hlt
      have hcast : ((p + 2 : ℕ) : ℝ) * (1 / (p + 2 : ℝ)) = 1 := by push_cast; field_simp [hp]
      linarith
    ext j
    simp only [simplexVec, euclid_symm_apply, PiLp.zero_apply]
    rw [hall j.succ, sub_self]
  · intro hv
    have hall := simplexVec_eq_zero_coords hv
    unfold simplexGauge
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i) =
        1 / (p + 2 : ℝ) := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun i => simplexCoord t i) (Finset.mem_univ (0 : Fin (p + 2)))).trans_eq (hall 0)
      · rw [Finset.le_inf'_iff]; intro i _; exact (hall i).ge
    rw [hinf]; field_simp [hp]

private noncomputable def simplexToBallRaw {p : ℕ} (t : StdSimplex (p + 1)) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  if simplexVec t = 0 then 0 else (simplexGauge t / ‖simplexVec t‖) • simplexVec t

private lemma norm_simplexToBallRaw {p : ℕ} (t : StdSimplex (p + 1)) :
    ‖simplexToBallRaw t‖ = simplexGauge t := by
  unfold simplexToBallRaw
  by_cases hv : simplexVec t = 0
  · simp [hv, (simplexGauge_eq_zero_iff t).mpr hv]
  · simp only [hv, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (simplexGauge_nonneg t), abs_of_nonneg (norm_nonneg _)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)

private lemma simplexToBallRaw_continuous (p : ℕ) : Continuous (@simplexToBallRaw p) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hv : simplexVec t = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hgc := (simplexGauge_continuous p).continuousAt (x := t)
    rw [Metric.continuousAt_iff] at hgc
    obtain ⟨δ, hδ, hball⟩ := hgc ε hε
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm, show simplexToBallRaw t = 0 by simp [simplexToBallRaw, hv],
      sub_zero, norm_simplexToBallRaw]
    have hg0 : simplexGauge t = 0 := (simplexGauge_eq_zero_iff t).mpr hv
    have hdist := hball hs
    rw [Real.dist_eq, hg0, sub_zero, abs_of_nonneg (simplexGauge_nonneg s)] at hdist
    exact hdist
  · have hopen : IsOpen { s : StdSimplex (p + 1) | simplexVec s ≠ 0 } :=
      isOpen_ne.preimage (simplexVec_continuous p)
    have hcont : ContinuousAt (fun s : StdSimplex (p + 1) =>
        (simplexGauge s / ‖simplexVec s‖) • simplexVec s) t :=
      ((simplexGauge_continuous p).continuousAt.div
        ((simplexVec_continuous p).norm.continuousAt) (norm_ne_zero_iff.mpr hv)).smul
        (simplexVec_continuous p).continuousAt
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hv] with s hs
    simp [simplexToBallRaw, hs]

private noncomputable def simplexToBall {p : ℕ} (t : StdSimplex (p + 1)) : ClosedBall (p + 1) :=
  ⟨simplexToBallRaw t, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_simplexToBallRaw]
    exact simplexGauge_le_one t⟩

private noncomputable def ballToSimplexVec {p : ℕ} (w : EuclideanSpace ℝ (Fin (p + 1))) :
    Fin (p + 2) → ℝ :=
  Fin.cases (-(∑ j : Fin (p + 1), w j)) (fun j => w j)

private lemma sum_ballToSimplexVec {p : ℕ} (w : EuclideanSpace ℝ (Fin (p + 1))) :
    ∑ i : Fin (p + 2), ballToSimplexVec w i = 0 := by
  rw [Fin.sum_univ_succ]; simp [ballToSimplexVec]

private lemma ballToSimplexVec_inf_neg {p : ℕ} {w : EuclideanSpace ℝ (Fin (p + 1))} (hw : w ≠ 0) :
    Finset.univ.inf' Finset.univ_nonempty (ballToSimplexVec w) < 0 := by
  by_contra hge
  push_neg at hge
  have hnonneg : ∀ i : Fin (p + 2), 0 ≤ ballToSimplexVec w i :=
    fun i => hge.trans (Finset.inf'_le (ballToSimplexVec w) (Finset.mem_univ i))
  have hall : ∀ i : Fin (p + 2), ballToSimplexVec w i = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp
      (sum_ballToSimplexVec w) i (Finset.mem_univ i)
  apply hw; ext j; exact hall j.succ

private noncomputable def ballToSimplex {p : ℕ} (w : ClosedBall (p + 1)) : StdSimplex (p + 1) :=
  if hw : w.1 = 0 then
    ⟨fun _ => ⟨1 / (p + 2 : ℝ), by positivity⟩, by
      show ∑ _i : Fin (p + 2), (⟨1 / (p + 2 : ℝ), by positivity⟩ : NNReal) = 1
      apply Subtype.ext
      push_cast
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp : (p + 2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hp]⟩
  else
    let u := ballToSimplexVec w.1
    let M := - Finset.univ.inf' Finset.univ_nonempty u
    let α := ‖w.1‖ / ((p + 2 : ℝ) * M)
    ⟨fun i => ⟨1 / (p + 2 : ℝ) + α * u i, by
      have hM : 0 < M := neg_pos.mpr (ballToSimplexVec_inf_neg hw)
      have hα : 0 ≤ α := by positivity
      have hui : -M ≤ u i := by dsimp [M]; linarith [Finset.inf'_le u (Finset.mem_univ i)]
      have hw1 : ‖w.1‖ ≤ 1 := norm_le_one_of_mem_closedBall w
      have hstep : α * (-M) ≤ α * u i := mul_le_mul_of_nonneg_left hui hα
      have hcalc : α * (-M) = -(‖w.1‖ / (p + 2 : ℝ)) := by
        dsimp [α]; field_simp [ne_of_gt hM]; ring
      have hp : (0 : ℝ) < (p + 2 : ℝ) := by positivity
      have hdiv : ‖w.1‖ / (p + 2 : ℝ) ≤ 1 / (p + 2 : ℝ) :=
        div_le_div_of_nonneg_right hw1 (le_of_lt hp)
      have hlb : -(‖w.1‖ / (p + 2 : ℝ)) ≤ α * u i := hcalc ▸ hstep
      linarith⟩, by
      show ∑ i : Fin (p + 2), (⟨1 / (p + 2 : ℝ) + α * u i, _⟩ : NNReal) = 1
      apply NNReal.eq
      rw [NNReal.coe_sum, NNReal.coe_one]
      simp only [NNReal.coe_mk]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ballToSimplexVec, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp : (p + 2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hp]⟩

private lemma ballToSimplex_coord_zero {p : ℕ} {w : ClosedBall (p + 1)} (hw : w.1 = 0)
    (i : Fin (p + 2)) :
    simplexCoord (ballToSimplex w) i = 1 / (p + 2 : ℝ) := by
  simp [simplexCoord, ballToSimplex, hw]

private lemma ballToSimplex_coord_ne {p : ℕ} {w : ClosedBall (p + 1)} (hw : w.1 ≠ 0)
    (i : Fin (p + 2)) :
    simplexCoord (ballToSimplex w) i =
      1 / (p + 2 : ℝ) +
        (‖w.1‖ / ((p + 2 : ℝ) * -Finset.univ.inf' Finset.univ_nonempty (ballToSimplexVec w.1))) *
          ballToSimplexVec w.1 i := by
  simp [simplexCoord, ballToSimplex, hw]

private lemma ballToSimplex_left_inv {p : ℕ} (t : StdSimplex (p + 1)) :
    ballToSimplex (simplexToBall t) = t := by
  apply Subtype.ext; funext i; apply Subtype.ext
  change simplexCoord (ballToSimplex (simplexToBall t)) i = simplexCoord t i
  by_cases hv : simplexVec t = 0
  · have hraw : (simplexToBall t).1 = 0 := by simp [simplexToBall, simplexToBallRaw, hv]
    rw [ballToSimplex_coord_zero hraw, simplexVec_eq_zero_coords hv]
  · have hg_pos : 0 < simplexGauge t :=
      lt_of_le_of_ne (simplexGauge_nonneg t) (Ne.symm (mt (simplexGauge_eq_zero_iff t).mp hv))
    have hnv : 0 < ‖simplexVec t‖ := norm_pos_iff.mpr hv
    have hnorm : ‖(simplexToBall t).1‖ = simplexGauge t := norm_simplexToBallRaw t
    have hw_ne : (simplexToBall t).1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    set c : ℝ := simplexGauge t / ‖simplexVec t‖
    have hc_pos : 0 < c := div_pos hg_pos hnv
    have hu_eq : ∀ j : Fin (p + 2),
        ballToSimplexVec (simplexToBall t).1 j = c * (simplexCoord t j - 1 / (p + 2 : ℝ)) := by
      have hsucc : ∀ k : Fin (p + 1),
          (simplexToBall t).1 k = c * (simplexCoord t k.succ - 1 / (p + 2 : ℝ)) := by
        intro k
        change (simplexToBallRaw t) k = _
        rw [simplexToBallRaw, if_neg hv]
        rfl
      refine Fin.cases ?_ hsucc
      change -(∑ k : Fin (p + 1), (simplexToBall t).1 k) = _
      simp only [hsucc, ← Finset.mul_sum]
      have h1 := simplexCoord_sum t
      rw [Fin.sum_univ_succ] at h1
      have hsum : ∑ k : Fin (p + 1), (simplexCoord t k.succ - 1 / (p + 2 : ℝ)) =
          1 / (p + 2 : ℝ) - simplexCoord t 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hp : (p + 2 : ℝ) ≠ 0 := by positivity
        have hcast : ((p + 1 : ℕ) : ℝ) = (p + 1 : ℝ) := by push_cast; ring
        have htail : ∑ i : Fin (p + 1), simplexCoord t i.succ = 1 - simplexCoord t 0 := by linarith
        rw [hcast, htail]; field_simp [hp]; ring
      rw [hsum]; ring
    have hinf : Finset.univ.inf' Finset.univ_nonempty (ballToSimplexVec (simplexToBall t).1) =
        c * (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (p + 2) => simplexCoord t j) -
          1 / (p + 2 : ℝ)) := by
      apply le_antisymm
      · obtain ⟨j, _, hj⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (p + 2) => simplexCoord t j)
        calc Finset.univ.inf' Finset.univ_nonempty (ballToSimplexVec (simplexToBall t).1)
            ≤ ballToSimplexVec (simplexToBall t).1 j := Finset.inf'_le _ (Finset.mem_univ j)
          _ = c * (simplexCoord t j - 1 / (p + 2 : ℝ)) := hu_eq j
          _ = _ := by rw [← hj]
      · rw [Finset.le_inf'_iff]; intro j _; rw [hu_eq j]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Finset.inf'_le (fun k : Fin (p + 2) => simplexCoord t k) (Finset.mem_univ j)) _)
          (le_of_lt hc_pos)
    have hM_eq : -Finset.univ.inf' Finset.univ_nonempty (ballToSimplexVec (simplexToBall t).1) =
        c * (simplexGauge t / (p + 2 : ℝ)) := by
      rw [hinf]; unfold simplexGauge
      have hp : (p + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hp]; ring
    rw [ballToSimplex_coord_ne hw_ne, hnorm, hM_eq, hu_eq i]
    have hp : (p + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hp, ne_of_gt hg_pos, ne_of_gt hc_pos]; ring

private lemma ballToSimplex_right_inv {p : ℕ} (w : ClosedBall (p + 1)) :
    simplexToBall (ballToSimplex w) = w := by
  apply Subtype.ext
  change simplexToBallRaw (ballToSimplex w) = w.1
  by_cases hw : w.1 = 0
  · have hvec : simplexVec (ballToSimplex w) = 0 := by
      ext j
      simp only [simplexVec, euclid_symm_apply, PiLp.zero_apply]
      rw [ballToSimplex_coord_zero hw, sub_self]
    rw [hw, simplexToBallRaw, if_pos hvec]
  · set u := ballToSimplexVec w.1
    set M := -Finset.univ.inf' Finset.univ_nonempty u
    have hM : 0 < M := neg_pos.mpr (ballToSimplexVec_inf_neg hw)
    have hnw : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
    set α := ‖w.1‖ / ((p + 2 : ℝ) * M)
    have hα : 0 < α := by positivity
    have hvec : simplexVec (ballToSimplex w) = α • w.1 := by
      ext j
      simp only [simplexVec, euclid_symm_apply, PiLp.smul_apply, smul_eq_mul]
      rw [ballToSimplex_coord_ne hw j.succ]
      change 1 / (p + 2 : ℝ) + α * w.1 j - 1 / (p + 2 : ℝ) = α * w.1 j; ring
    have hv_ne : simplexVec (ballToSimplex w) ≠ 0 := by
      rw [hvec]; exact smul_ne_zero (ne_of_gt hα) hw
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (p + 2) => simplexCoord (ballToSimplex w) i) = 1 / (p + 2 : ℝ) - α * M := by
      apply le_antisymm
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
        calc Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (p + 2) => simplexCoord (ballToSimplex w) j)
            ≤ simplexCoord (ballToSimplex w) i := Finset.inf'_le _ (Finset.mem_univ i)
          _ = 1 / (p + 2 : ℝ) + α * u i := ballToSimplex_coord_ne hw i
          _ = 1 / (p + 2 : ℝ) - α * M := by dsimp [M]; rw [← hi]; ring
      · rw [Finset.le_inf'_iff]; intro i _
        rw [ballToSimplex_coord_ne hw i]
        have hui : -M ≤ u i := by dsimp [M]; linarith [Finset.inf'_le u (Finset.mem_univ i)]
        have hstep : α * (-M) ≤ α * u i := mul_le_mul_of_nonneg_left hui (le_of_lt hα)
        have hstep' : -(α * M) ≤ α * u i := by linarith
        show 1 / (p + 2 : ℝ) - α * M ≤ 1 / (p + 2 : ℝ) + α * u i
        rw [sub_eq_add_neg]
        exact add_le_add_left hstep' _
    have hgauge : simplexGauge (ballToSimplex w) = ‖w.1‖ := by
      unfold simplexGauge; rw [hinf]
      have hp : (p + 2 : ℝ) ≠ 0 := by positivity
      dsimp [α]; field_simp [hp, ne_of_gt hM]; ring
    rw [simplexToBallRaw, if_neg hv_ne, hgauge, hvec, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα, smul_smul]
    have hcoef : ‖w.1‖ / (α * ‖w.1‖) * α = 1 := by field_simp [ne_of_gt hα, ne_of_gt hnw]; ring
    rw [hcoef, one_smul]

/-- Gauge homeomorphism `StdSimplex (p + 1) ≃ₜ ClosedBall (p + 1)`. -/
noncomputable def simplexBallHomeo (p : ℕ) : StdSimplex (p + 1) ≃ₜ ClosedBall (p + 1) :=
  letI : CompactSpace (StdSimplex (p + 1)) :=
    HopfInvariantOne.Impl.Cohomology.Excision.isCompact_stdSimplex (p + 1)
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := simplexToBall
        invFun := ballToSimplex
        left_inv := ballToSimplex_left_inv
        right_inv := ballToSimplex_right_inv })
    (Continuous.subtype_mk (simplexToBallRaw_continuous p) _)

lemma simplexBallHomeo_boundary_iff {p : ℕ} (t : StdSimplex (p + 1)) :
    ‖(simplexBallHomeo p t).1‖ = 1 ↔ ∃ i : Fin (p + 2), (t.1 i : ℝ) = 0 := by
  change ‖simplexToBallRaw t‖ = 1 ↔ ∃ i : Fin (p + 2), simplexCoord t i = 0
  rw [norm_simplexToBallRaw]; unfold simplexGauge
  have hp : (p + 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i) = 0 := by
      nlinarith
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin (p + 2) => simplexCoord t i)
    exact ⟨i, by linarith⟩
  · rintro ⟨i, hi⟩
    have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (p + 2) => simplexCoord t j) = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun j : Fin (p + 2) => simplexCoord t j) (Finset.mem_univ i)).trans_eq hi
      · rw [Finset.le_inf'_iff]; intro j _; exact simplexCoord_nonneg t j
    rw [hinf0, mul_zero, sub_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.RelNull.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Cocycle.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit

private def cellMap (S : SimpSet) (q : ℕ) (x : S.obj q) : C(StdSimplex q, GeomReal S) where
  toFun t := Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, t⟩
  continuous_toFun := continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun p : (Σ d : ℕ, S.obj d) => StdSimplex p.1) (i := ⟨q, x⟩))

private lemma geomReal_mk_face_of_zero (S : SimpSet) {k : ℕ} (x : S.obj (k + 1))
    (t : StdSimplex (k + 1)) (i : Fin (k + 2)) (hi : t.1 i = 0) :
    ∃ (s : StdSimplex k),
      Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩ =
        Quot.mk (GeomRealRel S) ⟨⟨k, S.map (SimplexCategory.δ i) x⟩, s⟩ := by
  let s : StdSimplex k :=
    ⟨fun j : Fin (k + 1) => t.1 (i.succAbove j), by
      change ∑ j : Fin (k + 1), t.1 (i.succAbove j) = 1
      have hsum : ∑ j : Fin (k + 2), t.1 j = 1 := t.2
      rw [Fin.sum_univ_succAbove (fun j : Fin (k + 2) => t.1 j) i, hi, zero_add] at hsum
      exact hsum⟩
  refine ⟨s, ?_⟩
  have hface : SimplexCategory.toTop.map (SimplexCategory.δ i) s = t := by
    apply Subtype.ext
    funext j
    change (SimplexCategory.toTopMap (SimplexCategory.δ i) s).1 j = t.1 j
    simp only [SimplexCategory.toTopMap, Finset.sum_filter]
    by_cases hj : j = i
    · rw [hj, hi]
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]
      exact Fin.succAbove_ne i a
    · rcases Fin.exists_succAbove_eq hj with ⟨a₀, ha₀⟩
      let a₀' : (forget SimplexCategory).obj (SimplexCategory.mk k) := a₀
      rw [Finset.sum_eq_single a₀']
      · split_ifs with hEq
        · dsimp [s, a₀']; rw [ha₀]
        · exact absurd ha₀ hEq
      · intro a _ hne
        rw [if_neg]
        intro hEq
        exact hne (Fin.succAbove_right_injective (hEq.trans ha₀.symm))
      · intro hnot
        exact absurd (Finset.mem_univ a₀') hnot
  rw [← hface]
  exact (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x s)).symm

theorem killDimQObstructionEM : KillDimQObstructionEM := by
  intro hPin S q hq ι_q hι h h_skel h_coho
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨k, rfl⟩
  obtain ⟨g₁, hg₁_0, hg₁_1, hg₁_bdry, hg₁_kill⟩ :=
    Cocycle.Basic.killDimQCocycleWitness S (k + 1) hq ι_q hι h h_skel h_coho
  have hh_lt : ∀ (d : ℕ), d < k → ∀ (x : S.obj d) (t : StdSimplex d),
      h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (k + 1) :=
    fun d hd x t => h_skel _ ⟨d, by omega, x, t, rfl⟩
  have hg₁_start : ∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (t : StdSimplex k),
      g₁ x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩) := by
    intro x hx t
    rw [hg₁_0 x hx t, h_skel _ ⟨k, le_rfl, x, t, rfl⟩]
  obtain ⟨H₁, hH₁_0, hH₁_lt, hH₁_eq⟩ :=
    HEP.Basic.geomRealCellHEP S k (emBasepoint (k + 1)) h hh_lt g₁ hg₁_start hg₁_bdry
  let h₁ : C(GeomReal S, emSpace (k + 1)) :=
    H₁.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have h_hom₁ : ContinuousMap.Homotopic h h₁ :=
    ⟨{ toFun := H₁
       continuous_toFun := H₁.continuous
       map_zero_left := hH₁_0
       map_one_left := fun _ => rfl }⟩
  have hh₁_lt : ∀ (d : ℕ), d < k + 1 → ∀ (x : S.obj d) (t : StdSimplex d),
      h₁ (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (k + 1) := by
    intro d hd x t
    by_cases hd' : d < k
    · exact hH₁_lt d hd' x t 1
    · have hdeq : d = k := by omega
      subst d
      by_cases hx : IsDegenerate S x
      · rcases hx with ⟨m, α, y, hm, rfl⟩
        have hqeq :
            Quot.mk (GeomRealRel S) ⟨⟨k, S.map α y⟩, t⟩ =
              Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, SimplexCategory.toTop.map α t⟩ :=
          Quot.sound (GeomRealRel.glue α y t)
        change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨k, S.map α y⟩, t⟩) = emBasepoint (k + 1)
        rw [hqeq]
        exact hH₁_lt m hm y _ 1
      · change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩) = emBasepoint (k + 1)
        rw [hH₁_eq x hx 1 t]
        exact hg₁_1 x hx t
  have hnull : ∀ (x : S.obj (k + 1)) (_ : ¬ IsDegenerate S x),
      ∃ G : C(unitInterval × StdSimplex (k + 1), emSpace (k + 1)),
        (∀ t : StdSimplex (k + 1),
          G (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩)) ∧
        (∀ t : StdSimplex (k + 1), G (1, t) = emBasepoint (k + 1)) ∧
        (∀ (s : unitInterval) (t : StdSimplex (k + 1)),
          (∃ i : Fin (k + 2), t.1 i = 0) → G (s, t) = emBasepoint (k + 1)) := by
    intro x _
    apply RelNull.Basic.simplexRelNullOfSphereNull hPin (k + 1) hq ι_q hι
      (h₁.comp (cellMap S (k + 1) x))
    · intro t ⟨i, hi⟩
      obtain ⟨s, hs⟩ := geomReal_mk_face_of_zero S x t i hi
      change h₁ (Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩) = emBasepoint (k + 1)
      rw [hs]
      exact hh₁_lt k (Nat.lt_succ_self k) (S.map (SimplexCategory.δ i) x) s
    · intro fS hfS
      exact hg₁_kill H₁ hH₁_0 hH₁_lt hH₁_eq x fS (fun t => congrArg (fun φ => φ t) hfS)
  classical
  let g₂ : ∀ (x : S.obj (k + 1)), ¬ IsDegenerate S x →
      C(unitInterval × StdSimplex (k + 1), emSpace (k + 1)) :=
    fun x hx => Classical.choose (hnull x hx)
  have hg₂_0 : ∀ (x : S.obj (k + 1)) (hx : ¬ IsDegenerate S x) (t : StdSimplex (k + 1)),
      g₂ x hx (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩) :=
    fun x hx => (Classical.choose_spec (hnull x hx)).1
  have hg₂_1 : ∀ (x : S.obj (k + 1)) (hx : ¬ IsDegenerate S x) (t : StdSimplex (k + 1)),
      g₂ x hx (1, t) = emBasepoint (k + 1) :=
    fun x hx => (Classical.choose_spec (hnull x hx)).2.1
  have hg₂_bdry : ∀ (x : S.obj (k + 1)) (hx : ¬ IsDegenerate S x)
      (s : unitInterval) (t : StdSimplex (k + 1)),
      (∃ i : Fin (k + 2), t.1 i = 0) → g₂ x hx (s, t) = emBasepoint (k + 1) :=
    fun x hx => (Classical.choose_spec (hnull x hx)).2.2
  obtain ⟨H₂, hH₂_0, hH₂_lt, hH₂_eq⟩ :=
    HEP.Basic.geomRealCellHEP S (k + 1) (emBasepoint (k + 1)) h₁ hh₁_lt g₂ hg₂_0 hg₂_bdry
  let h' : C(GeomReal S, emSpace (k + 1)) :=
    H₂.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have h_hom₂ : ContinuousMap.Homotopic h₁ h' :=
    ⟨{ toFun := H₂
       continuous_toFun := H₂.continuous
       map_zero_left := hH₂_0
       map_one_left := fun _ => rfl }⟩
  refine ⟨h', h_hom₁.trans h_hom₂, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  by_cases hd' : d < k + 1
  · exact hH₂_lt d hd' x t 1
  · have hdeq : d = k + 1 := by omega
    subst d
    by_cases hx : IsDegenerate S x
    · rcases hx with ⟨m, α, z, hm, rfl⟩
      have hqeq :
          Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α z⟩, t⟩ =
            Quot.mk (GeomRealRel S) ⟨⟨m, z⟩, SimplexCategory.toTop.map α t⟩ :=
        Quot.sound (GeomRealRel.glue α z t)
      change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α z⟩, t⟩) = emBasepoint (k + 1)
      rw [hqeq]
      exact hH₂_lt m hm z _ 1
    · change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩) = emBasepoint (k + 1)
      rw [hH₂_eq x hx 1 t]
      exact hg₂_1 x hx t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic

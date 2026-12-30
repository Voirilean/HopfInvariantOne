import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.EilenbergZilber

/-!
# Killing the `q`-Dimensional Obstruction Cocycle via `(q - 1)`-Cell Self-Homotopies

Proves `KillDimQCocycleWitness` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_COCYCLE`) using the
prism-obstruction and basepoint-normalized cocycle toolkit from
`CosetExistLiftNullObs.PrismObstruction` and `NormSimpCohomology`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Cocycle.Basic

open CategoryTheory
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction

private lemma geomRealCharMap_comp_face (S : SimpSet) (p : ℕ) (x : S.obj (p + 1))
    (i : Fin (p + 2)) :
    (geomRealCharMap S (p + 1) x).comp (faceMap i) =
      geomRealCharMap S p (S.map (SimplexCategory.δ i) x) := by
  ext s
  exact (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x s)).symm

private lemma model_emBasepoint_eq (n : ℕ) :
    HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint n = emBasepoint n := by
  unfold HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint
  exact geomRealUnit_zeroEMCocycle n 0 _

/-- Constructing `(q - 1)`-cell self-homotopies that kill the `q`-dimensional obstruction
cocycle on every `q`-simplex. -/
theorem killDimQCocycleWitness : KillDimQCocycleWitness := by
  intro S q hq ι_q hι h hh_skel hh_cohom
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  have hh_skel' : ∀ (d : ℕ) (_ : d ≤ p) (x : S.obj d) (t : StdSimplex d),
      h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (p + 1) :=
    fun d hd x t => (hh_skel _ ⟨d, hd, x, t, rfl⟩).trans (model_emBasepoint_eq (p + 1))
  -- Step 1: Basepoint-normalized cocycle `c₀` representing `ι_q`, and coboundary `b` for `z_h`
  obtain ⟨c₀, hc₀_class, hc₀_base⟩ :=
    exists_basepoint_normalized_cocycle (emBasepoint (p + 1)) hq ι_q
  have hc₀_one : c₀.1 (emSimplexMap (oneEMSimplex (p + 1))) = 1 :=
    cocycle_eval_oneEMSimplex hq ι_q hι c₀ hc₀_class hc₀_base
  let z_h : SimpCochain S (p + 1) := fun x => c₀.1 (h.comp (geomRealCharMap S (p + 1) x))
  have hz_norm : z_h ∈ NormSimpCochain S (p + 1) := by
    rintro x ⟨m, α, y, hm, rfl⟩
    have hconst : h.comp (geomRealCharMap S (p + 1) (S.map α y)) =
        ContinuousMap.const (StdSimplex (p + 1)) (emBasepoint (p + 1)) := by
      ext t
      change h (Quot.mk (GeomRealRel S) ⟨⟨p + 1, S.map α y⟩, t⟩) = emBasepoint (p + 1)
      rw [Quot.sound (GeomRealRel.glue α y t)]
      exact hh_skel' m (Nat.lt_succ_iff.mp hm) y (SimplexCategory.toTop.map α t)
    change c₀.1 (h.comp (geomRealCharMap S (p + 1) (S.map α y))) = 0
    rw [hconst, hc₀_base]
  have hz_ker : normSimpCoboundary S (p + 1) ⟨z_h, hz_norm⟩ = 0 := by
    apply Subtype.ext
    have hpull : z_h =
        simpCochainPullback (geomRealUnit S) (p + 1) (cochainPullback h (p + 1) c₀.1) := by
      ext x; rfl
    change simpCoboundary S (p + 1) z_h = 0
    rw [hpull, simpCoboundary_pullback]
    have hcob : coboundary (GeomReal S) (p + 1) (cochainPullback h (p + 1) c₀.1) = 0 := by
      rw [coboundary_pullback, c₀.2, map_zero]
    change simpCochainPullback (geomRealUnit S) (p + 1 + 1)
      (coboundary (GeomReal S) (p + 1) (cochainPullback h (p + 1) c₀.1)) = 0
    rw [hcob, map_zero]
  let zKer : LinearMap.ker (normSimpCoboundary S (p + 1)) := ⟨⟨z_h, hz_norm⟩, hz_ker⟩
  have hz_zero_simp : normToSimpCohom S (p + 1) (Submodule.Quotient.mk zKer) = 0 := by
    have h1 : normToSimpCohom S (p + 1) (Submodule.Quotient.mk zKer) =
        geomRealUnitCohom S (p + 1) (cohomologyMap h (p + 1) ι_q) := by
      rw [← hc₀_class]; rfl
    rw [h1, hh_cohom, map_zero]
  have hz_zero_norm : (Submodule.Quotient.mk zKer : NormSimpCohomology S (p + 1)) = 0 :=
    (normSimpCohomIso S (p + 1)).1 (by rw [hz_zero_simp, map_zero])
  rw [Submodule.Quotient.mk_eq_zero] at hz_zero_norm
  rcases hz_zero_norm with ⟨b, hb⟩
  have hb_eq : ∀ x : S.obj (p + 1),
      ∑ i : Fin (p + 2), b.1 (S.map (SimplexCategory.δ i) x) = z_h x := fun x =>
    congrArg (fun k : LinearMap.ker (normSimpCoboundary S (p + 1)) => k.1.1 x) hb
  -- Step 2: Define the `p`-cell self-homotopy family `g`
  let g : ∀ (x : S.obj p), ¬ IsDegenerate S x →
      C(unitInterval × StdSimplex p, emSpace (p + 1)) :=
    fun x _ =>
      if b.1 x = 0 then
        ContinuousMap.const (unitInterval × StdSimplex p)
          (HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint (p + 1))
      else pinchedPrism p
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    dsimp only [g]
    split_ifs
    · rfl
    · exact (pinchedPrism_zero p t).trans (model_emBasepoint_eq (p + 1)).symm
  · intro x hx t
    dsimp only [g]
    split_ifs
    · rfl
    · exact (pinchedPrism_one p t).trans (model_emBasepoint_eq (p + 1)).symm
  · intro x hx s t ht
    dsimp only [g]
    split_ifs
    · rfl
    · exact (pinchedPrism_boundary p s t ht).trans (model_emBasepoint_eq (p + 1)).symm
  · intro H hH0 hH_lt hH_top x fS hfS
    let h₁ : C(GeomReal S, emSpace (p + 1)) :=
      H.comp (ContinuousMap.prodMk
        (ContinuousMap.const (GeomReal S) (1 : unitInterval))
        (ContinuousMap.id (GeomReal S)))
    -- Value of `H` on any `p`-simplex `y` (degenerate or non-degenerate)
    have hH_p : ∀ (y : S.obj p) (s : unitInterval) (t : StdSimplex p),
        H (s, Quot.mk (GeomRealRel S) ⟨⟨p, y⟩, t⟩) =
          (if b.1 y = 0 then
            ContinuousMap.const (unitInterval × StdSimplex p) (emBasepoint (p + 1))
          else pinchedPrism p) (s, t) := by
      intro y s t
      by_cases hdeg : IsDegenerate S y
      · rw [b.2 y hdeg, if_pos rfl]
        rcases hdeg with ⟨m, α, z, hm, rfl⟩
        rw [Quot.sound (GeomRealRel.glue α z t)]
        exact (hH_lt m hm z (SimplexCategory.toTop.map α t) s).trans
          (model_emBasepoint_eq (p + 1))
      · have htop : H (s, Quot.mk (GeomRealRel S) ⟨⟨p, y⟩, t⟩) = g y hdeg (s, t) :=
          hH_top y hdeg s t
        rw [htop]
        dsimp only [g]
        split_ifs
        · exact model_emBasepoint_eq (p + 1)
        · rfl
    -- Evaluate `c₀` on `h₁ ∘ charMap x` via `cocycle_homotopy_diff`
    have hh₁_eval_zero : c₀.1 (h₁.comp (geomRealCharMap S (p + 1) x)) = 0 := by
      have hdiff := cocycle_homotopy_diff H h h₁ hH0 (fun _ => rfl) p c₀
        (geomRealCharMap S (p + 1) x)
      have hrhs : (∑ i : Fin (p + 2), ∑ k : Fin (p + 1),
          c₀.1 (prismSimplex H ((geomRealCharMap S (p + 1) x).comp (faceMap i)) k)) =
          ∑ i : Fin (p + 2), b.1 (S.map (SimplexCategory.δ i) x) := by
        apply Finset.sum_congr rfl
        intro i _
        let y : S.obj p := S.map (SimplexCategory.δ i) x
        have hface_eq : (geomRealCharMap S (p + 1) x).comp (faceMap i) = geomRealCharMap S p y :=
          geomRealCharMap_comp_face S p x i
        have hps : ∀ k : Fin (p + 1),
            prismSimplex H ((geomRealCharMap S (p + 1) x).comp (faceMap i)) k =
              (if b.1 y = 0 then
                ContinuousMap.const (unitInterval × StdSimplex p) (emBasepoint (p + 1))
              else pinchedPrism p).comp (prismMap k) := by
          intro k; ext t
          rw [hface_eq]
          exact hH_p y (prismTime k t) (degenMap k t)
        simp_rw [hps]
        by_cases hby : b.1 y = 0
        · rw [if_pos hby, hby]
          apply Finset.sum_eq_zero; intro k _
          exact hc₀_base
        · rw [if_neg hby]
          have hby1 : b.1 y = 1 := by
            generalize hv : b.1 y = v
            fin_cases v
            · exact absurd hv hby
            · rfl
          rw [hby1]
          exact pinchedPrism_prism_sum p c₀.1 hc₀_base hc₀_one
      rw [hrhs, hb_eq x] at hdiff
      change c₀.1 (h₁.comp (geomRealCharMap S (p + 1) x)) + z_h x = z_h x at hdiff
      have hadd := congrArg (fun u : ZMod 2 => u + z_h x) hdiff
      dsimp only at hadd
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
      exact hadd
    -- Conclude `cohomologyMap fS (p + 1) ι_q = 0` via `sphere_cohom_eq_zero_of_eval_zero`
    have hfS_comp : fS.comp (stdSimplexToSphere (p + 1)) = h₁.comp (geomRealCharMap S (p + 1) x) :=
      ContinuousMap.ext hfS
    have hfS_eval : c₀.1 (fS.comp (stdSimplexToSphere (p + 1))) = 0 := by
      rw [hfS_comp]; exact hh₁_eval_zero
    have hfS_south : fS (sphereSouth (p + 1)) = emBasepoint (p + 1) := by
      let s₀ : StdSimplex p :=
        ⟨fun (i : Fin (p + 1)) => if i = 0 then (1 : NNReal) else 0, by
          change ∑ i : Fin (p + 1), (if i = 0 then (1 : NNReal) else 0) = 1; simp⟩
      let t₀ : StdSimplex (p + 1) := faceMap (0 : Fin (p + 2)) s₀
      have ht₀ : t₀ ∈ stdSimplexBoundary (p + 1) := faceMap_mem_boundary 0 s₀
      rw [← stdSimplexToSphere_boundary (p + 1) t₀ ht₀, hfS t₀]
      have hglue : Quot.mk (GeomRealRel S) ⟨⟨p + 1, x⟩, t₀⟩ =
          Quot.mk (GeomRealRel S) ⟨⟨p, S.map (SimplexCategory.δ 0) x⟩, s₀⟩ :=
        (Quot.sound (GeomRealRel.glue (SimplexCategory.δ 0) x s₀)).symm
      rw [hglue, hH_p (S.map (SimplexCategory.δ 0) x) 1 s₀]
      split_ifs
      · rfl
      · exact pinchedPrism_one p s₀
    exact sphere_cohom_eq_zero_of_eval_zero hq ι_q hι c₀ hc₀_class hc₀_base fS hfS_south hfS_eval

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Cocycle.Basic

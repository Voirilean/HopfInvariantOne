import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main

/-!
# Single-step stabilization isomorphism `H^j(ℝP^{m+1}; ℤ₂) → H^j(ℝP^m; ℤ₂)` for `j < m`

Proves card `M6C3B`: for `j < m`, any continuous map `f : C(RPFin m, RPFin (m + 1))`
compatible with the canonical inclusions into `RPInfSpace` coincides with the equatorial
inclusion `rpEquatorEmbedding m`, and induces a bijection on `H^j(-; ℤ₂)`.

## Proof outline
1. `rpFinToInf (m + 1)` is injective, so `f = rpEquatorEmbedding m`.
2. Let `initNorm m : C(RPFin (m + 1), ℝ)` be the norm of the first `m + 1` coordinates
   of a unit sphere representative. Set `A = {z | 1/2 ≤ initNorm m z}` (a thickened
   neighborhood of the equator) and `U = {z | 3/4 < initNorm m z}`.
3. `closure U ⊆ interior A`, and excision identifies `H^k(ℝP^{m+1}, A)` with
   `H^k(Uᶜ, A ∩ Uᶜ)`.
4. On `Uᶜ = {z | initNorm m z ≤ 3/4}`, the last coordinate of any sphere representative
   is nonzero, giving a homeomorphism of pairs `(Uᶜ, A ∩ Uᶜ) ≃ₜ (DbSet m (3/4), Ann)`.
5. By the relative cohomology computation for `(DbSet m (3/4), Ann)` in `TwoCell`,
   `H^k(ℝP^{m+1}, A) = 0` for all `k ≠ m + 1` (using `1 ≤ m` from `j < m`).
6. By the pair long exact sequence, `H^j(ℝP^{m+1}) → H^j(A)` is bijective for `j < m`.
7. Finally, `rpEquatorEmbedding m` factors through `A` via a homotopy equivalence
   `ℝP^m ≃ₕ A`, so `cohomologyMap (rpEquatorEmbedding m) j` is bijective.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.StepStab

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.TwoCell
open scoped Classical

private theorem hiBundle : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

private theorem lesBundle : PairExactnessBundle :=
  HopfInvariantOne.Impl.Cohomology.PairLES.bundle

private theorem excBundle : ExcisionBundle :=
  HopfInvariantOne.Impl.Cohomology.Excision.bundle

private theorem sphBundle : SphereCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hiBundle lesBundle excBundle

/-! ### 1. Identification of `f` with `rpEquatorEmbedding m` -/

private lemma rpFinToInfFun_injective (n : ℕ) : Function.Injective (rpFinToInfFun n) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      have hrel : (embedSph n y).1 = (embedSph n x).1 ∨
          (embedSph n y).1 = -(embedSph n x).1 := Quotient.exact hab
      apply Quotient.sound
      change y.1 = x.1 ∨ y.1 = -x.1
      rcases hrel with h | h
      · left
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.2] using hi
      · right
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.2] using hi

private lemma rpFinToInf_comp_rpEquatorEmbedding (m : ℕ) :
    (rpFinToInf (m + 1)).comp (rpEquatorEmbedding m) = rpFinToInf m := by
  ext a
  induction a using Quotient.inductionOn with
  | _ x =>
    apply Quotient.sound
    left
    funext i
    change euclidToFun m x.1 i = euclidToFun (m + 1) (equatorVec m x.1) i
    by_cases h1 : i < m + 1
    · have h2 : i < m + 2 := by omega
      simp only [euclidToFun, h1, h2, dite_true]
      have hcast : (⟨i, h2⟩ : Fin (m + 2)) = (⟨i, h1⟩ : Fin (m + 1)).castSucc := rfl
      rw [hcast, equatorVec_castSucc]
    · by_cases h2 : i < m + 2
      · have heq : i = m + 1 := by omega
        subst heq
        simp only [euclidToFun, h1, h2, dite_false, dite_true]
        have hlast : (⟨m + 1, h2⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
        rw [hlast, equatorVec_last]
      · simp [euclidToFun, h1, h2]

private lemma eq_rpEquatorEmbedding {m : ℕ} (f : C(RPFin m, RPFin (m + 1)))
    (hf : (rpFinToInf (m + 1)).comp f = rpFinToInf m) :
    f = rpEquatorEmbedding m := by
  ext a
  apply rpFinToInfFun_injective (m + 1)
  have h1 := ContinuousMap.congr_fun hf a
  have h2 := ContinuousMap.congr_fun (rpFinToInf_comp_rpEquatorEmbedding m) a
  exact h1.trans h2.symm

/-! ### 2. Open-map quotient criterion for `rpQuot` and its restrictions -/

private noncomputable def sphereNeg (n : ℕ) : EucSphere n → EucSphere n :=
  fun x => ⟨-x.1, by
    have hx := x.2
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [norm_neg]
    exact hx⟩

private lemma continuous_sphereNeg (n : ℕ) : Continuous (sphereNeg n) :=
  Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

private lemma isOpenMap_rpQuot (n : ℕ) : IsOpenMap (rpQuot n) := by
  intro W hW
  rw [isOpen_coinduced]
  have hpre : (rpQuot n) ⁻¹' ((rpQuot n) '' W) = W ∪ (sphereNeg n) ⁻¹' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨y, hyW, hyx⟩
      have hrel : x.1 = y.1 ∨ x.1 = -y.1 := Quotient.exact hyx
      rcases hrel with h | h
      · left
        have hxy : x = y := Subtype.ext h
        rwa [hxy]
      · right
        have hneg : sphereNeg n x = y := by
          apply Subtype.ext
          change -x.1 = y.1
          rw [h, neg_neg]
        rwa [hneg]
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · refine ⟨sphereNeg n x, hx, ?_⟩
        apply Quotient.sound
        right
        change x.1 = -(-x.1)
        simp
  change IsOpen ((rpQuot n) ⁻¹' ((rpQuot n) '' W))
  rw [hpre]
  exact hW.union (hW.preimage (continuous_sphereNeg n))

private lemma continuous_of_comp_surj_isOpenMap {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} (hp_surj : Function.Surjective p) (hp_open : IsOpenMap p)
    {f : Y → Z} (hf : Continuous (f ∘ p)) : Continuous f := by
  rw [continuous_def]
  intro V hV
  have h1 : IsOpen ((f ∘ p) ⁻¹' V) := hf.isOpen_preimage V hV
  have h2 : p '' ((f ∘ p) ⁻¹' V) = f ⁻¹' V := by
    ext y
    obtain ⟨x, rfl⟩ := hp_surj y
    constructor
    · rintro ⟨x', hx', hxx'⟩
      simpa [Set.mem_preimage, Function.comp, hxx'] using hx'
    · intro hy
      exact ⟨x, hy, rfl⟩
  rw [← h2]
  exact hp_open _ h1

private lemma isOpenMap_restrict_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp_open : IsOpenMap p) (S : Set Y) :
    IsOpenMap (fun x : {x : X // p x ∈ S} => (⟨p x.1, x.2⟩ : S)) := by
  intro W hW
  rcases isOpen_induced_iff.mp hW with ⟨U, hU, rfl⟩
  rw [isOpen_induced_iff]
  refine ⟨p '' U, hp_open U hU, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x, hxU, hxy⟩
    refine ⟨x, ?_, hxU, ?_⟩
    · rw [hxy]; exact y.2
    · apply Subtype.ext; exact hxy
  · rintro ⟨x, _, hxU, hxy⟩
    exact ⟨x, hxU, congrArg Subtype.val hxy⟩

private lemma surjective_restrict_preimage {X Y : Type*}
    {p : X → Y} (hp_surj : Function.Surjective p) (S : Set Y) :
    Function.Surjective (fun x : {x : X // p x ∈ S} => (⟨p x.1, x.2⟩ : S)) := by
  intro y
  obtain ⟨x, hx⟩ := hp_surj y.1
  exact ⟨⟨x, by rw [hx]; exact y.2⟩, Subtype.ext hx⟩

/-! ### 3. Initial coordinates, `initNorm`, and the thickened equator pair -/

private noncomputable def initVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => v i.castSucc)

@[simp] private lemma initVec_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2)))
    (i : Fin (m + 1)) : initVec m v i = v i.castSucc := rfl

private lemma initVec_neg (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    initVec m (-v) = -initVec m v := by
  ext i; simp [initVec]

private lemma initVec_equatorVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    initVec m (equatorVec m v) = v := by
  ext i; simp [initVec]

private lemma continuous_initVec (m : ℕ) : Continuous (initVec m) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 1)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  simpa [initVec] using (EuclideanSpace.proj i.castSucc).continuous

private lemma initVec_norm_sq_add_last_sq (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖initVec m v‖ ^ 2 + (v (Fin.last (m + 1))) ^ 2 = ‖v‖ ^ 2 := by
  rw [euclideanSpace_norm_sq', euclideanSpace_norm_sq']
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp [initVec]

private lemma initVec_norm_sq_add_last_sq_sphere (m : ℕ) (x : EucSphere (m + 1)) :
    ‖initVec m x.1‖ ^ 2 + (x.1 (Fin.last (m + 1))) ^ 2 = 1 := by
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  rw [initVec_norm_sq_add_last_sq, hx, one_pow]

private noncomputable def initNorm (m : ℕ) : C(RPFin (m + 1), ℝ) where
  toFun := Quotient.lift (fun x : EucSphere (m + 1) => ‖initVec m x.1‖) (by
    intro x y hxy
    dsimp only
    rcases hxy with h | h
    · have h' : y.1 = x.1 := h
      rw [h']
    · have h' : y.1 = -x.1 := h
      rw [h', initVec_neg, norm_neg])
  continuous_toFun :=
    Continuous.quotient_lift
      (continuous_norm.comp ((continuous_initVec m).comp continuous_subtype_val)) _

private lemma initNorm_mk (m : ℕ) (x : EucSphere (m + 1)) :
    initNorm m (rpQuot (m + 1) x) = ‖initVec m x.1‖ := rfl

private lemma initNorm_rpEquatorEmbedding (m : ℕ) (z : RPFin m) :
    initNorm m (rpEquatorEmbedding m z) = 1 := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change ‖initVec m (equatorVec m x.1)‖ = 1
    rw [initVec_equatorVec]
    have hx := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at hx

/-- Thickened equator `A = {z ∈ ℝP^{m+1} | 1/2 ≤ ‖x'‖}`. -/
private noncomputable def rpThickEq (m : ℕ) : Set (RPFin (m + 1)) :=
  { z : RPFin (m + 1) | (1 / 2 : ℝ) ≤ initNorm m z }

/-- Excised open neighborhood `U = {z ∈ ℝP^{m+1} | 3/4 < ‖x'‖}` of the equator. -/
private noncomputable def rpOpenEq (m : ℕ) : Set (RPFin (m + 1)) :=
  { z : RPFin (m + 1) | (3 / 4 : ℝ) < initNorm m z }

private lemma closure_rpOpenEq_subset_interior_rpThickEq (m : ℕ) :
    closure (rpOpenEq m) ⊆ interior (rpThickEq m) := by
  have hcl : closure (rpOpenEq m) ⊆ { z : RPFin (m + 1) | (3 / 4 : ℝ) ≤ initNorm m z } := by
    refine closure_minimal (fun z hz => ?_) ?_
    · exact le_of_lt (show (3 / 4 : ℝ) < initNorm m z from hz)
    · exact isClosed_le continuous_const (initNorm m).continuous
  have hop : { z : RPFin (m + 1) | (1 / 2 : ℝ) < initNorm m z } ⊆ interior (rpThickEq m) := by
    refine interior_maximal (fun z hz => ?_) ?_
    · exact le_of_lt (show (1 / 2 : ℝ) < initNorm m z from hz)
    · exact isOpen_lt continuous_const (initNorm m).continuous
  intro z hz
  apply hop
  change (1 / 2 : ℝ) < initNorm m z
  have h34 : (3 / 4 : ℝ) ≤ initNorm m z := hcl hz
  linarith

/-! ### 4. Homeomorphism `(ℝP^{m+1} \ U, A \ U) ≃ₜ (DbSet m (3/4), Ann)` -/

private lemma last_ne_zero_of_initNorm_le (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) : x.1 (Fin.last (m + 1)) ≠ 0 := by
  intro h0
  have hsq := initVec_norm_sq_add_last_sq_sphere m x
  rw [h0] at hsq
  nlinarith [norm_nonneg (initVec m x.1)]

private noncomputable def signInitVec (m : ℕ) (x : EucSphere (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (x.1 (Fin.last (m + 1)) / |x.1 (Fin.last (m + 1))|) • initVec m x.1

private lemma norm_signInitVec (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) : ‖signInitVec m x‖ = ‖initVec m x.1‖ := by
  have hne := last_ne_zero_of_initNorm_le m x hx
  have habs_pos : 0 < |x.1 (Fin.last (m + 1))| := abs_pos.mpr hne
  simp only [signInitVec, norm_smul, Real.norm_eq_abs, abs_div, abs_abs,
    div_self (ne_of_gt habs_pos), one_mul]

private lemma signInitVec_antipodal (m : ℕ) (x y : EucSphere (m + 1))
    (hxy : rpFinSetoid (m + 1) x y) : signInitVec m x = signInitVec m y := by
  rcases hxy with h | h
  · have h' : y.1 = x.1 := h
    have heq : y = x := Subtype.ext h'
    rw [heq]
  · have h' : y.1 = -x.1 := h
    simp only [signInitVec, h', PiLp.neg_apply, abs_neg, initVec_neg, neg_div, neg_smul,
      smul_neg, neg_neg]

private noncomputable def appendLast (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (Fin.snoc (fun i => v i) t)

@[simp] private lemma appendLast_castSucc (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ)
    (i : Fin (m + 1)) : appendLast m v t i.castSucc = v i := by
  simp [appendLast]

@[simp] private lemma appendLast_last (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    appendLast m v t (Fin.last (m + 1)) = t := by
  simp [appendLast]

private lemma initVec_appendLast (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    initVec m (appendLast m v t) = v := by
  ext i; simp [initVec]

private lemma appendLast_norm_sq (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    ‖appendLast m v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [← initVec_norm_sq_add_last_sq m (appendLast m v t), initVec_appendLast, appendLast_last]

private lemma continuous_appendLast (m : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => appendLast m p.1 p.2) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 2)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [appendLast] using continuous_snd
  · simpa [appendLast] using (EuclideanSpace.proj j).continuous.comp continuous_fst

private noncomputable def excisedToDbFun (m : ℕ)
    (z : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))) : DbSet m (3 / 4) :=
  let hle : initNorm m z.1 ≤ 3 / 4 := not_lt.mp z.2
  Quotient.liftOn z.1
    (fun x =>
      if hx : ‖initVec m x.1‖ ≤ 3 / 4 then
        ⟨⟨signInitVec m x, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_signInitVec m x hx]
            linarith⟩, by
          change ‖signInitVec m x‖ ≤ 3 / 4
          rw [norm_signInitVec m x hx]
          exact hx⟩
      else
        dbOrigin m (by norm_num))
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : ‖initVec m x.1‖ ≤ 3 / 4
      · have hy : ‖initVec m y.1‖ ≤ 3 / 4 := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Subtype.ext; apply Subtype.ext
        exact signInitVec_antipodal m x y hxy
      · have hy : ¬ ‖initVec m y.1‖ ≤ 3 / 4 := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

private lemma excisedToDbFun_mk (m : ℕ) (x : EucSphere (m + 1))
    (hx : ‖initVec m x.1‖ ≤ 3 / 4) :
    (excisedToDbFun m ⟨rpQuot (m + 1) x, not_lt.mpr hx⟩).1.1 = signInitVec m x := by
  change (if hx' : ‖initVec m x.1‖ ≤ 3 / 4 then
      (⟨⟨signInitVec m x, _⟩, _⟩ : DbSet m (3 / 4))
    else dbOrigin m _).1.1 = signInitVec m x
  rw [dif_pos hx]

private lemma continuous_excisedToDbFun (m : ℕ) : Continuous (excisedToDbFun m) := by
  have hp_surj := surjective_restrict_preimage
    (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep)
    ((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))
  have hp_open := isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) ((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (excisedToDbFun m ∘
        fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
          (⟨rpQuot (m + 1) x.1, x.2⟩ : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))) =
      fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
        ⟨⟨signInitVec m x.1, by
            have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
            rw [Metric.mem_closedBall, dist_zero_right, norm_signInitVec m x.1 hx]
            linarith⟩, by
          have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
          change ‖signInitVec m x.1‖ ≤ 3 / 4
          rw [norm_signInitVec m x.1 hx]
          exact hx⟩ := by
    funext x
    apply Subtype.ext; apply Subtype.ext
    have hx : ‖initVec m x.1.1‖ ≤ 3 / 4 := not_lt.mp x.2
    exact excisedToDbFun_mk m x.1 hx
  rw [hcomp]
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hxval : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} => x.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hlast : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ} =>
        x.1.1 (Fin.last (m + 1))) :=
    (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp hxval
  have hne : ∀ x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ (rpOpenEq m)ᶜ},
      |x.1.1 (Fin.last (m + 1))| ≠ 0 := fun x =>
    abs_ne_zero.mpr (last_ne_zero_of_initNorm_le m x.1 (not_lt.mp x.2))
  exact (hlast.div (continuous_abs.comp hlast) hne).smul ((continuous_initVec m).comp hxval)

private noncomputable def dbToSphere (m : ℕ) (v : DbSet m (3 / 4)) : EucSphere (m + 1) :=
  ⟨appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hv : ‖v.1.1‖ ≤ 3 / 4 := v.2
    have hsub : 0 ≤ 1 - ‖v.1.1‖ ^ 2 := by nlinarith [norm_nonneg v.1.1]
    have hsq : ‖appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2))‖ ^ 2 = 1 := by
      rw [appendLast_norm_sq, Real.sq_sqrt hsub]
      ring
    nlinarith [norm_nonneg (appendLast m v.1.1 (Real.sqrt (1 - ‖v.1.1‖ ^ 2)))]⟩

private noncomputable def dbToExcisedFun (m : ℕ) (v : DbSet m (3 / 4)) :
    ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) :=
  ⟨rpQuot (m + 1) (dbToSphere m v), by
    change ¬ (3 / 4 : ℝ) < initNorm m (rpQuot (m + 1) (dbToSphere m v))
    rw [initNorm_mk]
    change ¬ (3 / 4 : ℝ) < ‖initVec m (appendLast m v.1.1 _)‖
    rw [initVec_appendLast]
    exact not_lt.mpr v.2⟩

private lemma continuous_dbToExcisedFun (m : ℕ) : Continuous (dbToExcisedFun m) := by
  refine Continuous.subtype_mk ?_ _
  refine (rpQuot (m + 1)).continuous.comp ?_
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous (fun v : DbSet m (3 / 4) => v.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ht : Continuous (fun v : DbSet m (3 / 4) => Real.sqrt (1 - ‖v.1.1‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp hv).pow 2))
  exact (continuous_appendLast m).comp (hv.prod_mk ht)

private noncomputable def excisedHomeo (m : ℕ) :
    ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) ≃ₜ DbSet m (3 / 4) where
  toFun := excisedToDbFun m
  invFun := dbToExcisedFun m
  left_inv := by
    rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with
    | _ x =>
      have hx : ‖initVec m x.1‖ ≤ 3 / 4 := not_lt.mp hz
      have hne := last_ne_zero_of_initNorm_le m x hx
      apply Subtype.ext
      change rpQuot (m + 1) (dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)) =
        rpQuot (m + 1) x
      have hv : (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩).1.1 = signInitVec m x :=
        excisedToDbFun_mk m x hx
      have hsqrt : Real.sqrt (1 - ‖signInitVec m x‖ ^ 2) = |x.1 (Fin.last (m + 1))| := by
        rw [norm_signInitVec m x hx]
        have hsq := initVec_norm_sq_add_last_sq_sphere m x
        have h1 : 1 - ‖initVec m x.1‖ ^ 2 = (x.1 (Fin.last (m + 1))) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      apply Quotient.sound
      change x.1 = (dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)).1 ∨
        x.1 = -(dbToSphere m (excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩)).1
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right
        ext i
        change x.1 i = -(appendLast m _ _ i)
        rw [hv, hsqrt]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [abs_of_neg hneg]
        · simp [signInitVec, abs_of_neg hneg, div_neg, div_self (ne_of_lt hneg)]
      · left
        ext i
        change x.1 i = appendLast m _ _ i
        rw [hv, hsqrt]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [abs_of_pos hpos]
        · simp [signInitVec, abs_of_pos hpos, div_self (ne_of_gt hpos)]
  right_inv := by
    intro v
    apply Subtype.ext; apply Subtype.ext
    have hnorm : ‖initVec m (dbToSphere m v).1‖ ≤ 3 / 4 := by
      change ‖initVec m (appendLast m v.1.1 _)‖ ≤ 3 / 4
      rw [initVec_appendLast]
      exact v.2
    have h1 := excisedToDbFun_mk m (dbToSphere m v) hnorm
    change (excisedToDbFun m ⟨rpQuot (m + 1) (dbToSphere m v), _⟩).1.1 = v.1.1
    rw [h1]
    have hpos : 0 < Real.sqrt (1 - ‖v.1.1‖ ^ 2) := by
      apply Real.sqrt_pos.mpr
      have hv : ‖v.1.1‖ ≤ 3 / 4 := v.2
      nlinarith [norm_nonneg v.1.1]
    simp only [signInitVec, dbToSphere, appendLast_last, initVec_appendLast,
      abs_of_pos hpos, div_self (ne_of_gt hpos), one_smul]
  continuous_toFun := continuous_excisedToDbFun m
  continuous_invFun := continuous_dbToExcisedFun m

private lemma excisedHomeo_norm (m : ℕ) (z : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1)))) :
    ‖(excisedHomeo m z).1.1‖ = initNorm m z.1 := by
  rcases z with ⟨z, hz⟩
  induction z using Quotient.inductionOn with
  | _ x =>
    have hx : ‖initVec m x.1‖ ≤ 3 / 4 := not_lt.mp hz
    change ‖(excisedToDbFun m ⟨rpQuot (m + 1) x, hz⟩).1.1‖ = ‖initVec m x.1‖
    rw [excisedToDbFun_mk m x hx, norm_signInitVec m x hx]

/-! ### 5. Vanishing of `H^k(ℝP^{m+1}, A)` for `k ≠ m + 1` (with `1 ≤ m`) -/

private noncomputable def relEquiv_rpThickEq (m k : ℕ) :
    RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet m (3 / 4)) {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} k := by
  have hExc := excBundle.excision (rpOpenEq m) (rpThickEq m)
    (closure_rpOpenEq_subset_interior_rpThickEq m) k
  let e1 : RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k ≃ₗ[ZMod 2]
      RelSingCohomology (↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))
        {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} k :=
    LinearEquiv.ofBijective _ hExc
  have hA : Set.MapsTo (excisedHomeo m : C(_, _))
      {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m}
      {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} := by
    intro z hz
    change (1 / 2 : ℝ) ≤ ‖(excisedHomeo m z).1.1‖
    rw [excisedHomeo_norm]
    exact hz
  have hB : Set.MapsTo ((excisedHomeo m).symm : C(_, _))
      {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖}
      {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} := by
    intro v hv
    change (1 / 2 : ℝ) ≤ initNorm m ((excisedHomeo m).symm v).1
    rw [← excisedHomeo_norm m ((excisedHomeo m).symm v), (excisedHomeo m).apply_symm_apply]
    exact hv
  have hHomeo := bijective_relCohomologyMap_of_homeomorph hiBundle (excisedHomeo m) hA hB k
  let e2 : RelSingCohomology (DbSet m (3 / 4)) {x : DbSet m (3 / 4) | (1 / 2 : ℝ) ≤ ‖x.1.1‖} k
      ≃ₗ[ZMod 2]
      RelSingCohomology (↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))))
        {x : ↑((rpOpenEq m)ᶜ : Set (RPFin (m + 1))) | (x : RPFin (m + 1)) ∈ rpThickEq m} k :=
    LinearEquiv.ofBijective _ hHomeo
  exact e1.trans e2.symm

private lemma rel_rpThickEq_subsingleton (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≠ m + 1) :
    Subsingleton (RelSingCohomology (RPFin (m + 1)) (rpThickEq m) k) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  let E := relEquiv_rpThickEq m k
  rcases k with _ | _ | r
  · exact subsingleton_of_linearEquiv (R := ZMod 2) E
      (rel_pair_zero_subsingleton hiBundle lesBundle sphBundle m ha0 hab hb1 hm)
  · exact subsingleton_of_linearEquiv (R := ZMod 2) E
      (rel_pair_one_subsingleton hiBundle lesBundle sphBundle m ha0 hab hb1 hm)
  · have h2 : 2 ≤ r + 2 := by omega
    let E2 := pair_delta_equiv hiBundle lesBundle m ha0 hab hb1 (r + 2) h2
    let E3 := cohomEquiv_sphere_ann hiBundle m ha0 hab hb1 (r + 2 - 1)
    have hSphere : Subsingleton (SingCohomology (Sphere m) (r + 2 - 1)) :=
      (sphBundle.sphere m hm (r + 2 - 1)).2 (by omega) (by omega)
    exact subsingleton_of_linearEquiv (R := ZMod 2) (E.trans (E2.symm.trans E3.symm)) hSphere

/-! ### 6. Homotopy equivalence `ℝP^m ≃ₕ A` -/

private noncomputable def inclThickEq (m : ℕ) : C(RPFin m, rpThickEq m) where
  toFun z := ⟨rpEquatorEmbedding m z, by
    change (1 / 2 : ℝ) ≤ initNorm m (rpEquatorEmbedding m z)
    rw [initNorm_rpEquatorEmbedding]
    norm_num⟩
  continuous_toFun :=
    (rpEquatorEmbedding m).continuous.subtype_mk (fun z => by
      change (1 / 2 : ℝ) ≤ initNorm m (rpEquatorEmbedding m z)
      rw [initNorm_rpEquatorEmbedding]
      norm_num)

private noncomputable def normalizeInit (m : ℕ) (x : EucSphere (m + 1))
    (hx : 0 < ‖initVec m x.1‖) : EucSphere m :=
  ⟨(‖initVec m x.1‖)⁻¹ • initVec m x.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ (ne_of_gt hx)]⟩

private noncomputable def retractThickEqFun (m : ℕ) (z : rpThickEq m) : RPFin m :=
  Quotient.liftOn z.1
    (fun x =>
      if hx : 0 < ‖initVec m x.1‖ then rpQuot m (normalizeInit m x hx)
      else rpQuot m ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Pi.single 0 1), by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Pi.single (0 : Fin (m + 1)) (1 : ℝ))‖ ^ 2 = 1 := by
          rw [euclideanSpace_norm_sq']
          simp [Pi.single_apply]
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Pi.single (0 : Fin (m + 1)) (1 : ℝ)))]⟩)
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : 0 < ‖initVec m x.1‖
      · have hy : 0 < ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Quotient.sound
        rcases hxy with h | h
        · left
          have h' : y.1 = x.1 := h
          simp [normalizeInit, h']
        · right
          have h' : y.1 = -x.1 := h
          simp [normalizeInit, h', initVec_neg, norm_neg, smul_neg]
      · have hy : ¬ 0 < ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

private lemma retractThickEqFun_mk (m : ℕ) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    retractThickEqFun m ⟨rpQuot (m + 1) x, hx⟩ =
      rpQuot m (normalizeInit m x (by linarith)) := by
  have hpos : 0 < ‖initVec m x.1‖ := by linarith
  change (if h : 0 < ‖initVec m x.1‖ then rpQuot m (normalizeInit m x h) else _) = _
  rw [dif_pos hpos]

private lemma continuous_retractThickEqFun (m : ℕ) : Continuous (retractThickEqFun m) := by
  have hp_surj := surjective_restrict_preimage
    (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep) (rpThickEq m)
  have hp_open := isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) (rpThickEq m)
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (retractThickEqFun m ∘
        fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
          (⟨rpQuot (m + 1) x.1, x.2⟩ : rpThickEq m)) =
      fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        rpQuot m (normalizeInit m x.1 (by
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1.1‖ := x.2
          linarith)) := by
    funext x
    exact retractThickEqFun_mk m x.1 x.2
  rw [hcomp]
  refine (rpQuot m).continuous.comp (Continuous.subtype_mk ?_ _)
  have hinit : Continuous
      (fun x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        initVec m x.1.1) :=
    (continuous_initVec m).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hnorm_ne : ∀ x : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m},
      ‖initVec m x.1.1‖ ≠ 0 := fun x => by
    have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1.1‖ := x.2
    linarith
  exact ((continuous_norm.comp hinit).inv₀ hnorm_ne).smul hinit

private noncomputable def retractThickEq (m : ℕ) : C(rpThickEq m, RPFin m) where
  toFun := retractThickEqFun m
  continuous_toFun := continuous_retractThickEqFun m

private noncomputable def homotRawVec (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  appendLast m (initVec m x.1) ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))

private lemma homotRawVec_norm_ge (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    ‖initVec m x.1‖ ≤ ‖homotRawVec m t x‖ := by
  have hsq : ‖homotRawVec m t x‖ ^ 2 =
      ‖initVec m x.1‖ ^ 2 + ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1))) ^ 2 :=
    appendLast_norm_sq m (initVec m x.1) ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))
  nlinarith [norm_nonneg (initVec m x.1), norm_nonneg (homotRawVec m t x),
    sq_nonneg ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))]

private lemma homotRawVec_norm_le_one (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    ‖homotRawVec m t x‖ ≤ 1 := by
  have hsq : ‖homotRawVec m t x‖ ^ 2 =
      ‖initVec m x.1‖ ^ 2 + ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1))) ^ 2 :=
    appendLast_norm_sq m (initVec m x.1) ((1 - (t : ℝ)) * x.1 (Fin.last (m + 1)))
  have ht0 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have hsq1 : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hsp := initVec_norm_sq_add_last_sq_sphere m x
  have hle : ‖homotRawVec m t x‖ ^ 2 ≤ 1 := by
    rw [hsq]
    nlinarith [sq_nonneg (x.1 (Fin.last (m + 1)))]
  nlinarith [norm_nonneg (homotRawVec m t x)]

private lemma homotRawVec_neg (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1)) :
    homotRawVec m t (sphereNeg (m + 1) x) = -homotRawVec m t x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [homotRawVec, sphereNeg]
  · simp [homotRawVec, sphereNeg, initVec]

private noncomputable def homotSphere (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : 0 < ‖initVec m x.1‖) : EucSphere (m + 1) :=
  let v := homotRawVec m t x
  have hv : 0 < ‖v‖ := lt_of_lt_of_le hx (homotRawVec_norm_ge m t x)
  ⟨(‖v‖)⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ (ne_of_gt hv)]⟩

private lemma homotSphere_mem_thickEq (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    rpQuot (m + 1) (homotSphere m t x (by linarith)) ∈ rpThickEq m := by
  change (1 / 2 : ℝ) ≤ ‖initVec m ((‖homotRawVec m t x‖)⁻¹ • homotRawVec m t x)‖
  have hvpos : 0 < ‖homotRawVec m t x‖ :=
    lt_of_lt_of_le (by linarith) (homotRawVec_norm_ge m t x)
  have hvle : ‖homotRawVec m t x‖ ≤ 1 := homotRawVec_norm_le_one m t x
  have hinit : initVec m ((‖homotRawVec m t x‖)⁻¹ • homotRawVec m t x) =
      (‖homotRawVec m t x‖)⁻¹ • initVec m x.1 := by
    ext i; simp [initVec, homotRawVec]
  rw [hinit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
  have h1 : 1 ≤ (‖homotRawVec m t x‖)⁻¹ := one_le_inv₀ hvpos |>.mpr hvle
  nlinarith

private noncomputable def thickEqHomotopyFun (m : ℕ) (pt : unitInterval × rpThickEq m) :
    rpThickEq m :=
  Quotient.liftOn pt.2.1
    (fun x =>
      if hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ then
        ⟨rpQuot (m + 1) (homotSphere m pt.1 x (by linarith)),
          homotSphere_mem_thickEq m pt.1 x hx⟩
      else pt.2)
    (by
      intro x y hxy
      dsimp only
      have hnorm : ‖initVec m x.1‖ = ‖initVec m y.1‖ := by
        rcases hxy with h | h
        · have h' : y.1 = x.1 := h; rw [h']
        · have h' : y.1 = -x.1 := h; rw [h', initVec_neg, norm_neg]
      by_cases hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖
      · have hy : (1 / 2 : ℝ) ≤ ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_pos hx, dif_pos hy]
        apply Subtype.ext
        apply Quotient.sound
        rcases hxy with h | h
        · left
          have h' : y = x := Subtype.ext h
          change (‖homotRawVec m pt.1 y‖)⁻¹ • homotRawVec m pt.1 y =
            (‖homotRawVec m pt.1 x‖)⁻¹ • homotRawVec m pt.1 x
          rw [h']
        · right
          have h' : y = sphereNeg (m + 1) x := Subtype.ext h
          change (‖homotRawVec m pt.1 y‖)⁻¹ • homotRawVec m pt.1 y =
            -((‖homotRawVec m pt.1 x‖)⁻¹ • homotRawVec m pt.1 x)
          rw [h', homotRawVec_neg, norm_neg, smul_neg]
      · have hy : ¬ (1 / 2 : ℝ) ≤ ‖initVec m y.1‖ := by rwa [← hnorm]
        rw [dif_neg hx, dif_neg hy])

private lemma thickEqHomotopyFun_mk (m : ℕ) (t : unitInterval) (x : EucSphere (m + 1))
    (hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖) :
    thickEqHomotopyFun m (t, ⟨rpQuot (m + 1) x, hx⟩) =
      ⟨rpQuot (m + 1) (homotSphere m t x (by linarith)),
        homotSphere_mem_thickEq m t x hx⟩ := by
  change (if hx' : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ then _ else _) = _
  rw [dif_pos hx]

private lemma continuous_thickEqHomotopyFun (m : ℕ) : Continuous (thickEqHomotopyFun m) := by
  let qA : {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} → rpThickEq m :=
    fun x => ⟨rpQuot (m + 1) x.1, x.2⟩
  have hqA_surj : Function.Surjective qA :=
    surjective_restrict_preimage
      (show Function.Surjective (rpQuot (m + 1)) from Quotient.exists_rep) (rpThickEq m)
  have hqA_open : IsOpenMap qA :=
    isOpenMap_restrict_preimage (isOpenMap_rpQuot (m + 1)) (rpThickEq m)
  have hp_surj : Function.Surjective (Prod.map (id : unitInterval → unitInterval) qA) :=
    Function.Surjective.prodMap Function.surjective_id hqA_surj
  have hp_open : IsOpenMap (Prod.map (id : unitInterval → unitInterval) qA) :=
    IsOpenMap.id.prodMap hqA_open
  refine continuous_of_comp_surj_isOpenMap hp_surj hp_open ?_
  have hcomp :
      (thickEqHomotopyFun m ∘ Prod.map (id : unitInterval → unitInterval) qA) =
      fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        ⟨rpQuot (m + 1) (homotSphere m pt.1 pt.2.1 (by
            have hx : (1 / 2 : ℝ) ≤ ‖initVec m pt.2.1.1‖ := pt.2.2
            linarith)),
          homotSphere_mem_thickEq m pt.1 pt.2.1 pt.2.2⟩ := by
    funext pt
    exact thickEqHomotopyFun_mk m pt.1 pt.2.1 pt.2.2
  rw [hcomp]
  refine Continuous.subtype_mk ((rpQuot (m + 1)).continuous.comp (Continuous.subtype_mk ?_ _)) _
  have ht : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        (pt.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        pt.2.1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hraw : Continuous
      (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
        homotRawVec m pt.1 pt.2.1) := by
    have hlast : Continuous
        (fun pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m} =>
          (1 - (pt.1 : ℝ)) * pt.2.1.1 (Fin.last (m + 1))) :=
      (continuous_const.sub ht).mul ((EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp hx)
    exact (continuous_appendLast m).comp (((continuous_initVec m).comp hx).prod_mk hlast)
  have hne : ∀ pt : unitInterval × {x : EucSphere (m + 1) // rpQuot (m + 1) x ∈ rpThickEq m},
      ‖homotRawVec m pt.1 pt.2.1‖ ≠ 0 := fun pt => by
    have hx' : (1 / 2 : ℝ) ≤ ‖initVec m pt.2.1.1‖ := pt.2.2
    have hge := homotRawVec_norm_ge m pt.1 pt.2.1
    linarith
  exact ((continuous_norm.comp hraw).inv₀ hne).smul hraw

private noncomputable def rpFinHomotopyEquivThickEq (m : ℕ) :
    ContinuousMap.HomotopyEquiv (RPFin m) (rpThickEq m) where
  toFun := inclThickEq m
  invFun := retractThickEq m
  left_inv := by
    have heq : (retractThickEq m).comp (inclThickEq m) = ContinuousMap.id (RPFin m) := by
      ext z
      induction z using Quotient.inductionOn with
      | _ x =>
        have hnorm : ‖initVec m (equatorSphereIncl m x).1‖ = 1 := by
          change ‖initVec m (equatorVec m x.1)‖ = 1
          rw [initVec_equatorVec]
          have hx := x.2
          rwa [Metric.mem_sphere, dist_zero_right] at hx
        have hxge : (1 / 2 : ℝ) ≤ ‖initVec m (equatorSphereIncl m x).1‖ := by linarith
        change retractThickEqFun m ⟨rpQuot (m + 1) (equatorSphereIncl m x), hxge⟩ = rpQuot m x
        rw [retractThickEqFun_mk m (equatorSphereIncl m x) hxge]
        congr 1
        apply Subtype.ext
        change (‖initVec m (equatorVec m x.1)‖)⁻¹ • initVec m (equatorVec m x.1) = x.1
        rw [initVec_equatorVec]
        have hx : ‖x.1‖ = 1 := by
          have h := x.2
          rwa [Metric.mem_sphere, dist_zero_right] at h
        rw [hx, inv_one, one_smul]
    rw [heq]
  right_inv := by
    refine ⟨({
      toContinuousMap := ⟨thickEqHomotopyFun m, continuous_thickEqHomotopyFun m⟩
      map_zero_left := fun z => by
        rcases z with ⟨z, hz⟩
        induction z using Quotient.inductionOn with
        | _ x =>
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ := hz
          change thickEqHomotopyFun m (0, ⟨rpQuot (m + 1) x, hx⟩) = ⟨rpQuot (m + 1) x, hx⟩
          rw [thickEqHomotopyFun_mk m 0 x hx]
          apply Subtype.ext
          change rpQuot (m + 1) (homotSphere m 0 x (by linarith)) = rpQuot (m + 1) x
          congr 1
          apply Subtype.ext
          have hraw0 : homotRawVec m 0 x = x.1 := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [homotRawVec]
            · simp [homotRawVec, initVec]
          have hnorm1 : ‖homotRawVec m 0 x‖ = 1 := by
            rw [hraw0]
            have hx2 := x.2
            rwa [Metric.mem_sphere, dist_zero_right] at hx2
          change (‖homotRawVec m 0 x‖)⁻¹ • homotRawVec m 0 x = x.1
          rw [hnorm1, inv_one, one_smul, hraw0]
      map_one_left := fun z => by
        rcases z with ⟨z, hz⟩
        induction z using Quotient.inductionOn with
        | _ x =>
          have hx : (1 / 2 : ℝ) ≤ ‖initVec m x.1‖ := hz
          change thickEqHomotopyFun m (1, ⟨rpQuot (m + 1) x, hx⟩) =
            inclThickEq m (retractThickEqFun m ⟨rpQuot (m + 1) x, hx⟩)
          rw [thickEqHomotopyFun_mk m 1 x hx, retractThickEqFun_mk m x hx]
          apply Subtype.ext
          change rpQuot (m + 1) (homotSphere m 1 x (by linarith)) =
            rpQuot (m + 1) (equatorSphereIncl m (normalizeInit m x (by linarith)))
          congr 1
          apply Subtype.ext
          have hraw1 : homotRawVec m 1 x = equatorVec m (initVec m x.1) := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [homotRawVec]
            · simp [homotRawVec]
          have hnorm1 : ‖homotRawVec m 1 x‖ = ‖initVec m x.1‖ := by
            rw [hraw1]
            have hsq := equatorVec_norm_sq m (initVec m x.1)
            nlinarith [norm_nonneg (equatorVec m (initVec m x.1)), norm_nonneg (initVec m x.1)]
          change (‖homotRawVec m 1 x‖)⁻¹ • homotRawVec m 1 x =
            equatorVec m ((‖initVec m x.1‖)⁻¹ • initVec m x.1)
          rw [hnorm1, hraw1]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    } : ContinuousMap.Homotopy (ContinuousMap.id (rpThickEq m))
          ((inclThickEq m).comp (retractThickEq m))).symm⟩

/-! ### 7. Main theorem: single-step stabilization isomorphism -/

/-- Card `M6C3B`: for `j < m`, the canonical inclusion `ℝP^m ↪ ℝP^{m+1}` induces a bijection
on `H^j(-; ℤ₂)`. -/
theorem step_stabilization :
    ∀ (m j : ℕ), j < m →
      ∀ (f : C(RPFin m, RPFin (m + 1))),
        (rpFinToInf (m + 1)).comp f = rpFinToInf m →
        Function.Bijective (cohomologyMap f j) := by
  intro m j hjm f hf
  rw [eq_rpEquatorEmbedding f hf]
  have hm : 1 ≤ m := by omega
  have hfac : rpEquatorEmbedding m = (subtypeIncl (rpThickEq m)).comp (inclThickEq m) := by
    ext z; rfl
  rw [hfac, cohomologyMap_comp]
  have h1 : Function.Bijective (cohomologyMap (inclThickEq m) j) :=
    bijective_cohomologyMap_of_homotopyEquiv hiBundle (rpFinHomotopyEquivThickEq m) j
  have h2 : Function.Bijective (cohomologyMap (subtypeIncl (rpThickEq m)) j) :=
    incl_bijective_of_rel_subsingleton lesBundle
      (rel_rpThickEq_subsingleton m hm j (by omega))
      (rel_rpThickEq_subsingleton m hm (j + 1) (by omega))
  exact h1.comp h2

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.StepStab

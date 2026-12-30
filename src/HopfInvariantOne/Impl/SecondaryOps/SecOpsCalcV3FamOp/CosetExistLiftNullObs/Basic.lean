import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PointedNull
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.EilenbergZilber

/-!
# Killing the `q`-Dimensional Obstruction Cocycle on `|S| → emSpace q`

Proves `KillDimQObstructionEM` for `M10M_SQFAM_COSET_EXIST_LIFT_NULL_OBS`:
given `h : |S| → K(ℤ₂, q)` (`q ≥ 1`) constant at `emBasepoint q` on the `(q - 1)`-skeleton
with `h^* ι_q = 0`, constructs `h' : |S| → K(ℤ₂, q)` homotopic to `h` and constant at
`emBasepoint q` on the `q`-skeleton.

## Proof Outline
1. Choose a basepoint-normalized cocycle `c₀` representing `ι_q` (`PrismObstruction`).
2. The pulled-back simplicial cocycle `z_h(x) = c₀(h ∘ Φ_x)` is normalized and represents
   `η_S^*(h^* ι_q) = 0`, so by `normSimpCohomIso` there is a normalized `(q - 1)`-cochain `b`
   with `δ b = z_h`.
3. Attach the pinched fundamental prism `θ_{q-1}` on `(q - 1)`-simplices with `b(x) ≠ 0` and
   extend via `geomReal_homotopy_extend` (`HomotopyExt`) to a homotopy `H : h ≃ h₁`.
   By `cocycle_homotopy_diff` and `pinchedPrism_prism_sum`, `h₁` remains constant on the
   `(q - 1)`-skeleton and satisfies `c₀(h₁ ∘ Φ_x) = 0` for all `x ∈ S_q`.
4. For each non-degenerate `q`-simplex `x`, descend `h₁ ∘ Φ_x` along `stdSimplexToSphere q`
   to `g_x : S^q → K(ℤ₂, q)`, deduce `g_x^* ι_q = 0` via `sphere_cohom_eq_zero_of_eval_zero`,
   obtain a rel-boundary nullhomotopy `K_x` via `hSphere` and `PointedNull`, and extend via
   `geomReal_homotopy_extend` to `K : h₁ ≃ h'` with `h'` constant on the `q`-skeleton.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.Basic

open CategoryTheory
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PointedNull
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PrismObstruction

/-! ### Auxiliary lemmas on simplices and sphere descent -/

private lemma toTop_map_mem_boundary_of_not_surjective {m d : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d)
    (hns : ¬ Function.Surjective α.toOrderHom) (t : StdSimplex m) :
    SimplexCategory.toTop.map α t ∈ stdSimplexBoundary d := by
  unfold Function.Surjective at hns
  push_neg at hns
  rcases hns with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  change (SimplexCategory.toTopMap α t).1 j = 0
  simp only [SimplexCategory.toTopMap, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro a _
  rw [if_neg]
  intro hEq
  exact hj a hEq

private lemma degenerate_of_not_surjective {S : SimpSet} {d : ℕ}
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk d)
    (hns : ¬ Function.Surjective α.toOrderHom) (x : S.obj d) :
    IsDegenerate S (S.map α x) := by
  rcases simplex_epi_mono α with ⟨p, π, ι, _, hpd, hπ, hι, rfl⟩
  have hplt : p < d := by
    by_contra hge
    have hpeq : p = d := by omega
    subst hpeq
    have hι_surj : Function.Surjective ι.toOrderHom :=
      Finite.injective_iff_surjective.mp hι.injective
    exact hns (hι_surj.comp hπ)
  exact ⟨p, π, S.map ι x, hplt, (S.map_comp π ι x).symm⟩

private lemma surj_endo_eq_id {d : ℕ}
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective α.toOrderHom) :
    α = 𝟙 (SimplexCategory.mk d) := by
  have hinj : Function.Injective α.toOrderHom := Finite.injective_iff_surjective.mpr hsurj
  have hsm : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hinj
  have hid := strictMono_fin_eq_id hsm
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact hid i

private lemma boundary_of_lt_dim {m d : ℕ} (hmd : m < d)
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (t : StdSimplex m) :
    SimplexCategory.toTop.map α t ∈ stdSimplexBoundary d := by
  apply toTop_map_mem_boundary_of_not_surjective α
  intro hsurj
  have hle := Fintype.card_le_of_surjective α.toOrderHom hsurj
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hle
  omega

private lemma geomRealCharMap_boundary_mem_skel (S : SimpSet) (p : ℕ) (x : S.obj (p + 1))
    (t : StdSimplex (p + 1)) (ht : t ∈ stdSimplexBoundary (p + 1)) :
    geomRealCharMap S (p + 1) x t ∈ geomRealSkel S p := by
  have hmem := charMapInSkel_mapsTo_bdry S (p + 1) x ht
  rcases hmem with ⟨m, hm, y, s, heq⟩
  exact ⟨m, Nat.lt_succ_iff.mp hm, y, s, heq⟩

private lemma descendToSphere {q : ℕ} (hq : 1 ≤ q) {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (g : C(StdSimplex q, Y)) (hg : ∀ t ∈ stdSimplexBoundary q, g t = y₀) :
    ∃ f : C(Sphere q, Y), f.comp (stdSimplexToSphere q) = g ∧ f (sphereSouth q) = y₀ := by
  haveI : CompactSpace (StdSimplex q) := compactSpace_stdSimplex q
  have hsurj : Function.Surjective (stdSimplexToSphere q) := stdSimplexToSphere_surjective q hq
  have hclosed : IsClosedMap (stdSimplexToSphere q) := (stdSimplexToSphere q).continuous.isClosedMap
  have hquot : Topology.IsQuotientMap (stdSimplexToSphere q) :=
    hclosed.isQuotientMap (stdSimplexToSphere q).continuous hsurj
  let fFun : Sphere q → Y := fun y => g (Classical.choose (hsurj y))
  have hf_comp : ∀ t : StdSimplex q, fFun (stdSimplexToSphere q t) = g t := by
    intro t
    dsimp [fFun]
    set t' := Classical.choose (hsurj (stdSimplexToSphere q t))
    have ht' : stdSimplexToSphere q t' = stdSimplexToSphere q t :=
      Classical.choose_spec (hsurj (stdSimplexToSphere q t))
    by_cases hbd : t ∈ stdSimplexBoundary q
    · have hbd' : t' ∈ stdSimplexBoundary q := by
        by_contra hnot
        have heq := stdSimplexToSphere_inj_off_boundary q hnot ht'
        exact hnot (heq ▸ hbd)
      rw [hg t' hbd', hg t hbd]
    · have heq := stdSimplexToSphere_inj_off_boundary q hbd ht'.symm
      rw [heq]
  have hf_cont : Continuous fFun := by
    rw [hquot.continuous_iff]
    have heq : fFun ∘ stdSimplexToSphere q = g := funext hf_comp
    rw [heq]; exact g.continuous
  refine ⟨⟨fFun, hf_cont⟩, ContinuousMap.ext hf_comp, ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  let t₀ : StdSimplex (p + 1) := faceMap (0 : Fin (p + 2))
    ⟨fun (i : Fin (p + 1)) => if i = 0 then (1 : NNReal) else 0, by
      change ∑ i : Fin (p + 1), (if i = 0 then (1 : NNReal) else 0) = 1; simp⟩
  have ht₀ : t₀ ∈ stdSimplexBoundary (p + 1) := faceMap_mem_boundary 0 _
  rw [← stdSimplexToSphere_boundary (p + 1) t₀ ht₀]
  exact (hf_comp t₀).trans (hg t₀ ht₀)

private lemma geomRealCharMap_comp_face (S : SimpSet) (p : ℕ) (x : S.obj (p + 1))
    (i : Fin (p + 2)) :
    (geomRealCharMap S (p + 1) x).comp (faceMap i) =
      geomRealCharMap S p (S.map (SimplexCategory.δ i) x) := by
  ext s
  exact (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x s)).symm

private lemma homotopy_of_cont_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) (f g : C(X, Y))
    (hf : ∀ x, H (0, x) = f x) (hg : ∀ x, H (1, x) = g x) :
    ContinuousMap.Homotopic f g :=
  ⟨⟨H, hf, hg⟩⟩

private lemma model_emBasepoint_eq (n : ℕ) :
    HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint n = emBasepoint n := by
  unfold HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint
  exact geomRealUnit_zeroEMCocycle n 0 _

/-! ### Main theorem: `KillDimQObstructionEM` -/

/-- Killing the `q`-dimensional obstruction cocycle on `|S| → emSpace q`. -/
theorem killDimQObstruction : KillDimQObstructionEM := by
  intro hSphere S q hq ι_q hι h hh_skel hh_cohom
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  have hh_skel' : ∀ (d : ℕ) (_ : d ≤ p) (x : S.obj d) (t : StdSimplex d),
      h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (p + 1) :=
    fun d hd x t => (hh_skel _ ⟨d, hd, x, t, rfl⟩).trans (model_emBasepoint_eq (p + 1))
  -- Step 0: Basepoint-normalized cocycle `c₀` representing `ι_q`, and coboundary `b` for `z_h`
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
    have hpull : z_h = simpCochainPullback (geomRealUnit S) (p + 1) (cochainPullback h (p + 1) c₀.1) := by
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
  -- Step 1: Attach `pinchedPrism p` on `p`-simplices where `b ≠ 0`, extend to `H : h ≃ h₁`
  let H_le : ∀ (d : ℕ), d ≤ p → S.obj d → C(unitInterval × StdSimplex d, emSpace (p + 1)) :=
    fun d _hd x =>
      if heq : d = p then
        heq.symm.rec (motive := fun k _ => C(unitInterval × StdSimplex k, emSpace (p + 1)))
          (if b.1 (heq ▸ x) = 0 then
            ContinuousMap.const (unitInterval × StdSimplex p) (emBasepoint (p + 1))
          else pinchedPrism p)
      else ContinuousMap.const (unitInterval × StdSimplex d) (emBasepoint (p + 1))
  have hH_le_lt : ∀ (d : ℕ) (hd : d ≤ p) (hlt : d ≠ p) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex d),
      H_le d hd x (r, t) = emBasepoint (p + 1) := fun d hd hlt x r t => by
    simp only [H_le, dif_neg hlt]; rfl
  have hH_le_top : ∀ (x : S.obj p),
      H_le p le_rfl x = if b.1 x = 0 then
        ContinuousMap.const (unitInterval × StdSimplex p) (emBasepoint (p + 1))
      else pinchedPrism p := fun x => by
    simp only [H_le, dif_pos rfl]
  have hH_zero : ∀ (d : ℕ) (hd : d ≤ p) (x : S.obj d) (t : StdSimplex d),
      H_le d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) := by
    intro d hd x t
    rw [hh_skel' d hd x t]
    by_cases heq : d = p
    · subst d; rw [hH_le_top]
      split_ifs
      · rfl
      · exact pinchedPrism_zero p t
    · exact hH_le_lt d hd heq x 0 t
  have hH_compat : ∀ {m d : ℕ} (hm : m ≤ p) (hd : d ≤ p)
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex m),
      H_le d hd x (r, SimplexCategory.toTop.map α t) = H_le m hm (S.map α x) (r, t) := by
    intro m d hm hd α x r t
    by_cases hdp : d = p
    · subst d
      by_cases hmp : m = p
      · subst m
        rw [hH_le_top, hH_le_top]
        by_cases hsurj : Function.Surjective α.toOrderHom
        · have hid := surj_endo_eq_id α hsurj
          subst hid
          rw [SimplexCategory.toTop.map_id, S.map_id]; rfl
        · have hbd := toTop_map_mem_boundary_of_not_surjective α hsurj t
          have hdeg := degenerate_of_not_surjective (S := S) α hsurj x
          rw [b.2 _ hdeg, if_pos rfl]
          split_ifs
          · rfl
          · exact pinchedPrism_boundary p r _ hbd
      · rw [hH_le_top, hH_le_lt m hm hmp]
        have hbd := boundary_of_lt_dim (by omega : m < p) α t
        split_ifs
        · rfl
        · exact pinchedPrism_boundary p r _ hbd
    · rw [hH_le_lt d hd hdp]
      by_cases hmp : m = p
      · subst m
        rw [hH_le_top]
        have hdeg : IsDegenerate S (S.map α x) := ⟨d, α, x, by omega, rfl⟩
        rw [b.2 _ hdeg, if_pos rfl]; rfl
      · rw [hH_le_lt m hm hmp]
  obtain ⟨H, hH0, hH_eq⟩ := geomReal_homotopy_extend p h H_le hH_zero hH_compat
  let h₁ : C(GeomReal S, emSpace (p + 1)) :=
    H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval)) (ContinuousMap.id (GeomReal S)))
  have hh₁_hom : ContinuousMap.Homotopic h h₁ :=
    homotopy_of_cont_map H h h₁ hH0 (fun _ => rfl)
  have hh₁_skel : ∀ (d : ℕ) (_ : d ≤ p) (x : S.obj d) (t : StdSimplex d),
      h₁ (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (p + 1) := by
    intro d hd x t
    change H (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (p + 1)
    rw [hH_eq d hd x 1 t]
    by_cases heq : d = p
    · subst d; rw [hH_le_top]
      split_ifs
      · rfl
      · exact pinchedPrism_one p t
    · exact hH_le_lt d hd heq x 1 t
  -- Verify `c₀ (h₁ ∘ charMap x) = 0` for every `x : S.obj (p + 1)`
  have hh₁_eval_zero : ∀ x : S.obj (p + 1),
      c₀.1 (h₁.comp (geomRealCharMap S (p + 1) x)) = 0 := by
    intro x
    have hdiff := cocycle_homotopy_diff H h h₁ hH0 (fun _ => rfl) p c₀ (geomRealCharMap S (p + 1) x)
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
            (H_le p le_rfl y).comp (prismMap k) := by
        intro k; ext t
        rw [hface_eq]
        exact hH_eq p le_rfl y (prismTime k t) (degenMap k t)
      simp_rw [hps, hH_le_top y]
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
  -- Step 2: For each `x : S.obj (p + 1)`, construct rel-boundary nullhomotopy `K_x`
  have hex_K : ∀ x : S.obj (p + 1),
      ∃ Kx : C(unitInterval × StdSimplex (p + 1), emSpace (p + 1)),
        (∀ t, Kx (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨p + 1, x⟩, t⟩)) ∧
        (∀ t, Kx (1, t) = emBasepoint (p + 1)) ∧
        (∀ r t, t ∈ stdSimplexBoundary (p + 1) → Kx (r, t) = emBasepoint (p + 1)) := by
    intro x
    have hbdry : ∀ t ∈ stdSimplexBoundary (p + 1),
        (h₁.comp (geomRealCharMap S (p + 1) x)) t = emBasepoint (p + 1) := by
      intro t ht
      rcases geomRealCharMap_boundary_mem_skel S p x t ht with ⟨d, hd, y, s, heq⟩
      change h₁ (geomRealCharMap S (p + 1) x t) = emBasepoint (p + 1)
      rw [heq]
      exact hh₁_skel d hd y s
    obtain ⟨g_x, hg_comp, hg_south⟩ :=
      descendToSphere hq (emBasepoint (p + 1)) (h₁.comp (geomRealCharMap S (p + 1) x)) hbdry
    have hg_eval : c₀.1 (g_x.comp (stdSimplexToSphere (p + 1))) = 0 := by
      rw [hg_comp]; exact hh₁_eval_zero x
    have hg_cohom : cohomologyMap g_x (p + 1) ι_q = 0 :=
      sphere_cohom_eq_zero_of_eval_zero hq ι_q hι c₀ hc₀_class hc₀_base g_x hg_south hg_eval
    have hg_null : ContinuousMap.Homotopic g_x (ContinuousMap.const (Sphere (p + 1)) (emBasepoint (p + 1))) := by
      simpa only [model_emBasepoint_eq] using hSphere (p + 1) hq ι_q hι g_x hg_cohom
    exact relBdry_nullhomotopy_of_sphere_nullhomotopic hq (emBasepoint (p + 1))
      (h₁.comp (geomRealCharMap S (p + 1) x)) hbdry g_x hg_comp hg_null
  let K_top : S.obj (p + 1) → C(unitInterval × StdSimplex (p + 1), emSpace (p + 1)) :=
    fun x => Classical.choose (hex_K x)
  have hK_top : ∀ x : S.obj (p + 1),
      (∀ t, K_top x (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨p + 1, x⟩, t⟩)) ∧
      (∀ t, K_top x (1, t) = emBasepoint (p + 1)) ∧
      (∀ r t, t ∈ stdSimplexBoundary (p + 1) → K_top x (r, t) = emBasepoint (p + 1)) :=
    fun x => Classical.choose_spec (hex_K x)
  let K_le : ∀ (d : ℕ), d ≤ p + 1 → S.obj d → C(unitInterval × StdSimplex d, emSpace (p + 1)) :=
    fun d _hd x =>
      if heq : d = p + 1 then
        heq.symm.rec (motive := fun k _ => C(unitInterval × StdSimplex k, emSpace (p + 1)))
          (if IsDegenerate S (heq ▸ x) then
            ContinuousMap.const (unitInterval × StdSimplex (p + 1)) (emBasepoint (p + 1))
          else K_top (heq ▸ x))
      else ContinuousMap.const (unitInterval × StdSimplex d) (emBasepoint (p + 1))
  have hK_le_lt : ∀ (d : ℕ) (hd : d ≤ p + 1) (hlt : d ≠ p + 1) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex d),
      K_le d hd x (r, t) = emBasepoint (p + 1) := fun d hd hlt x r t => by
    simp only [K_le, dif_neg hlt]; rfl
  have hK_le_top : ∀ (x : S.obj (p + 1)),
      K_le (p + 1) le_rfl x = if IsDegenerate S x then
        ContinuousMap.const (unitInterval × StdSimplex (p + 1)) (emBasepoint (p + 1))
      else K_top x := fun x => by
    simp only [K_le, dif_pos rfl]
  have hK_zero : ∀ (d : ℕ) (hd : d ≤ p + 1) (x : S.obj d) (t : StdSimplex d),
      K_le d hd x (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) := by
    intro d hd x t
    by_cases heq : d = p + 1
    · subst d; rw [hK_le_top]
      split_ifs with hdeg
      · rcases hdeg with ⟨m, α, y, hm, rfl⟩
        rw [Quot.sound (GeomRealRel.glue α y t)]
        exact (hh₁_skel m (Nat.lt_succ_iff.mp hm) y _).symm
      · exact (hK_top x).1 t
    · rw [hK_le_lt d hd heq x 0 t]
      exact (hh₁_skel d (by omega) x t).symm
  have hK_compat : ∀ {m d : ℕ} (hm : m ≤ p + 1) (hd : d ≤ p + 1)
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex m),
      K_le d hd x (r, SimplexCategory.toTop.map α t) = K_le m hm (S.map α x) (r, t) := by
    intro m d hm hd α x r t
    by_cases hdp : d = p + 1
    · subst d
      by_cases hmp : m = p + 1
      · subst m
        rw [hK_le_top, hK_le_top]
        by_cases hsurj : Function.Surjective α.toOrderHom
        · have hid := surj_endo_eq_id α hsurj
          subst hid
          rw [SimplexCategory.toTop.map_id, S.map_id]; rfl
        · have hbd := toTop_map_mem_boundary_of_not_surjective α hsurj t
          have hdeg := degenerate_of_not_surjective (S := S) α hsurj x
          rw [if_pos hdeg]
          split_ifs
          · rfl
          · exact (hK_top x).2.2 r _ hbd
      · rw [hK_le_top, hK_le_lt m hm hmp]
        have hbd := boundary_of_lt_dim (by omega : m < p + 1) α t
        split_ifs
        · rfl
        · exact (hK_top x).2.2 r _ hbd
    · rw [hK_le_lt d hd hdp]
      by_cases hmp : m = p + 1
      · subst m
        rw [hK_le_top]
        have hdeg : IsDegenerate S (S.map α x) := ⟨d, α, x, by omega, rfl⟩
        rw [if_pos hdeg]; rfl
      · rw [hK_le_lt m hm hmp]
  obtain ⟨K, hK0, hK_eq⟩ := geomReal_homotopy_extend (p + 1) h₁ K_le hK_zero hK_compat
  let h' : C(GeomReal S, emSpace (p + 1)) :=
    K.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval)) (ContinuousMap.id (GeomReal S)))
  have hh'_hom : ContinuousMap.Homotopic h₁ h' :=
    homotopy_of_cont_map K h₁ h' hK0 (fun _ => rfl)
  refine ⟨h', hh₁_hom.trans hh'_hom, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  rw [model_emBasepoint_eq (p + 1)]
  change K (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint (p + 1)
  rw [hK_eq d hd x 1 t]
  by_cases heq : d = p + 1
  · subst d; rw [hK_le_top]
    split_ifs
    · rfl
    · exact (hK_top x).2.1 t
  · exact hK_le_lt d hd heq x 1 t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.Basic

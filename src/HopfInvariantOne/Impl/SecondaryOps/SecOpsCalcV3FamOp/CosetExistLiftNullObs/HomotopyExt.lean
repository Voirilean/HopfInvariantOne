import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Skeletal Homotopy Extension on `GeomReal S`

Given a continuous map `h : C(GeomReal S, Y)` and a simplicially compatible family of homotopies
`H_le` on all simplices of dimension `d ≤ k` starting at `h`, extends `H_le` inductively across all
higher skeletons using Eilenberg–Zilber factorization and `glueHorn` to produce a global continuous
homotopy `H : C(unitInterval × GeomReal S, Y)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

/-- Whitehead's lemma: if `f : unitInterval × Quot r → Y` becomes continuous after precomposing
with `id × Quot.mk r`, then `f` is continuous. -/
private lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : K ×ˢ ({e'} : Set E) ⊆
        (fun p : unitInterval × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hK_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hK_V ht) he'')
  refine ⟨interior K ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩
    exact hx' t (interior_subset ht)
  · exact ⟨hK_int, fun t ht => hK_sub ht⟩

/-- Characteristic map `Δ^d → GeomReal S` of a `d`-simplex `x : S.obj d`. -/
noncomputable def geomRealCharMap (S : SimpSet) (d : ℕ) (x : S.obj d) :
    C(StdSimplex d, GeomReal S) where
  toFun t := Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun p : (Σ m : ℕ, S.obj m) => StdSimplex p.1))

private lemma toTop_map_comp_apply {a b c : ℕ}
    (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (t : StdSimplex a) :
    SimplexCategory.toTop.map (f ≫ g) t =
      SimplexCategory.toTop.map g (SimplexCategory.toTop.map f t) := by
  rw [Functor.map_comp]; rfl

private lemma le_of_surj_hom {a b : ℕ}
    (ρ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (hρ : Function.Surjective ρ.toOrderHom) : b ≤ a := by
  have hc := Fintype.card_le_of_surjective ρ.toOrderHom hρ
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc
  omega

private lemma surj_self_eq_id {m : ℕ} (ρ : SimplexCategory.mk m ⟶ SimplexCategory.mk m)
    (hρ : Function.Surjective ρ.toOrderHom) : ρ = 𝟙 (SimplexCategory.mk m) := by
  have hinj : Function.Injective ρ.toOrderHom := Finite.injective_iff_surjective.mpr hρ
  have hstrict : StrictMono ρ.toOrderHom := ρ.toOrderHom.monotone.strictMono_of_injective hinj
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact strictMono_fin_eq_id hstrict i

private lemma ez_dim_le_of_deg {S : SimpSet} {n m : ℕ} {x : S.obj (n + 1)}
    (hdeg : IsDegenerate S x)
    (ρ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (y : NonDeg S m)
    (hρ : Function.Surjective ρ.toOrderHom) (heq : S.map ρ y.1 = x) : m ≤ n := by
  have hm_le : m ≤ n + 1 := le_of_surj_hom ρ hρ
  by_contra hgt
  have hmeq : m = n + 1 := by omega
  subst hmeq
  have hρid : ρ = 𝟙 _ := surj_self_eq_id ρ hρ
  have hxy : y.1 = x := by rw [← heq, hρid, S.map_id]
  exact y.2 (hxy.symm ▸ hdeg)

private lemma factor_through_delta {r n : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk (n + 1))
    (hr : r < n + 1) :
    ∃ (i : Fin (n + 2)) (ι' : SimplexCategory.mk r ⟶ SimplexCategory.mk n),
      ι' ≫ SimplexCategory.δ i = ι := by
  have hnot_surj : ¬ Function.Surjective ι.toOrderHom := fun hsurj => by
    have := le_of_surj_hom ι hsurj; omega
  simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
  obtain ⟨i, hi⟩ := hnot_surj
  have hne : ∀ a : Fin (r + 1), ι.toOrderHom a ≠ i := hi
  let f : Fin (r + 1) → Fin (n + 1) := fun a =>
    Classical.choose (Fin.exists_succAbove_eq (hne a))
  have hf_spec : ∀ a : Fin (r + 1), i.succAbove (f a) = ι.toOrderHom a := fun a =>
    Classical.choose_spec (Fin.exists_succAbove_eq (hne a))
  have hf_mono : Monotone f := by
    intro a b hab
    have h1 : i.succAbove (f a) ≤ i.succAbove (f b) := by
      rw [hf_spec a, hf_spec b]; exact ι.toOrderHom.monotone hab
    exact (Fin.succAbove_le_succAbove_iff (p := i)).mp h1
  refine ⟨i, SimplexCategory.Hom.mk ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  exact hf_spec a

/-- Inductive state of a simplicially compatible family of homotopies defined through dimension `n`. -/
private structure SkelHomotopy (S : SimpSet) (Y : Type) [TopologicalSpace Y]
    (h : C(GeomReal S, Y)) (n : ℕ) where
  F : ∀ (d : ℕ), d ≤ n → S.obj d → C(unitInterval × StdSimplex d, Y)
  F_zero : ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
    F d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)
  F_compat : ∀ {m d : ℕ} (hm : m ≤ n) (hd : d ≤ n)
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
    (r : unitInterval) (t : StdSimplex m),
    F d hd x (r, SimplexCategory.toTop.map α t) = F m hm (S.map α x) (r, t)

/-- Extend a `SkelHomotopy` from dimension `n` to dimension `n + 1`. -/
private noncomputable def extendOneStep {S : SimpSet} {Y : Type} [TopologicalSpace Y]
    {h : C(GeomReal S, Y)} {n : ℕ}
    (st : SkelHomotopy S Y h n) :
    { st' : SkelHomotopy S Y h (n + 1) //
      ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d), st'.F d (Nat.le_succ_of_le hd) x = st.F d hd x } := by
  classical
  let F_deg : ∀ (x : S.obj (n + 1)), IsDegenerate S x → C(unitInterval × StdSimplex (n + 1), Y) :=
    fun x hdeg =>
      let m := Classical.choose (ez_exists S (n + 1) x)
      let h1 := Classical.choose_spec (ez_exists S (n + 1) x)
      let ρ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let y := Classical.choose h2
      let h3 := Classical.choose_spec h2
      (st.F m (ez_dim_le_of_deg hdeg ρ y h3.1 h3.2) y.1).comp
        (ContinuousMap.prodMk ContinuousMap.fst
          ((SimplexCategory.toTop.map ρ).comp ContinuousMap.snd))
  have F_deg_eq_of_ez : ∀ (x : S.obj (n + 1)) (hdeg : IsDegenerate S x)
      {m : ℕ} (hm : m ≤ n) (ρ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m)
      (y : NonDeg S m) (hρ : Function.Surjective ρ.toOrderHom) (heq : S.map ρ y.1 = x)
      (r : unitInterval) (t : StdSimplex (n + 1)),
      F_deg x hdeg (r, t) = st.F m hm y.1 (r, SimplexCategory.toTop.map ρ t) := by
    intro x hdeg m hm ρ y hρ heq r t
    dsimp only [F_deg]
    generalize_proofs hm_le'
    set m₀ := Classical.choose (ez_exists S (n + 1) x)
    set h1 := Classical.choose_spec (ez_exists S (n + 1) x)
    set ρ₀ := Classical.choose h1
    set h2 := Classical.choose_spec h1
    set y₀ := Classical.choose h2
    set h3 := Classical.choose_spec h2
    obtain ⟨hmk, hy, hρeq⟩ := ez_unique h3.1 hρ (h3.2.trans heq.symm)
    subst hmk
    simp only [eq_rec_constant] at hy hρeq
    subst hy; subst hρeq
    rfl
  let F_nondeg : (x : S.obj (n + 1)) →
      { K : C(unitInterval × StdSimplex (n + 1), Y) //
        (∀ t, K (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩)) ∧
        (∀ (i : Fin (n + 2)) (r : unitInterval) (u : StdSimplex n),
          K (r, faceMap i u) = st.F n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) } := fun x =>
    let s0 : SingSimplex Y (n + 1) := h.comp (geomRealCharMap S (n + 1) x)
    let H_face : Fin (n + 2) → C(unitInterval × StdSimplex n, Y) := fun i =>
      st.F n le_rfl (S.map (SimplexCategory.δ i) x)
    have h0 : ∀ i u, H_face i (0, u) = s0 (faceMap i u) := fun i u => by
      dsimp only [H_face, s0, geomRealCharMap]
      rw [st.F_zero n le_rfl (S.map (SimplexCategory.δ i) x) u]
      exact congrArg h (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x u))
    have hcompat : ∀ (i j : Fin (n + 2)) (s : unitInterval) (t : StdSimplex (n + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩) := by
      have hlt_case : ∀ {i j : Fin (n + 2)} (hij : i < j) (s : unitInterval)
          (t : StdSimplex (n + 1)) (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
          H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩) := by
        intro i j hij s t hi hj
        cases n with
        | zero =>
          have hij' : i.1 < j.1 := hij
          have hi2 := i.2
          have hj2 := j.2
          have hi0 : i = (0 : Fin 2) := Fin.ext (by simp; omega)
          have hj1 : j = (1 : Fin 2) := Fin.ext (by simp; omega)
          subst hi0; subst hj1
          have hsum : ∑ a : Fin 2, (t.1 a : ℝ) = 1 := by exact_mod_cast t.2
          rw [Fin.sum_univ_two] at hsum
          linarith
        | succ r =>
          set j' : Fin (r + 2) := j.pred (by intro h; rw [h] at hij; exact Nat.not_lt_zero _ hij)
          set i' : Fin (r + 2) := i.castPred (by intro h; rw [h] at hij; exact not_lt.mpr (Fin.le_last j) hij)
          have hcomp_δ : SimplexCategory.δ j' ≫ SimplexCategory.δ i =
              SimplexCategory.δ i' ≫ SimplexCategory.δ j := by
            ext a
            change (i.succAbove (j'.succAbove a)).1 = (j.succAbove (i'.succAbove a)).1
            have hij' : i.1 < j.1 := hij
            have hj'v : j'.1 = j.1 - 1 := Fin.coe_pred _ _
            have hi'v : i'.1 = i.1 := Fin.coe_castPred _ _
            simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
            split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
          have hj'_zero : ((faceUnmap i ⟨t, hi⟩).1 j' : ℝ) = 0 := by
            change (t.1 (i.succAbove j') : ℝ) = 0
            have hsucc : i.succAbove j' = j := by
              apply Fin.ext
              have hij' : i.1 < j.1 := hij
              have hj'v : j'.1 = j.1 - 1 := Fin.coe_pred _ _
              simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
              split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
            rw [hsucc]; exact hj
          let w : StdSimplex r := faceUnmap j' ⟨faceUnmap i ⟨t, hi⟩, hj'_zero⟩
          have hw_i : faceMap j' w = faceUnmap i ⟨t, hi⟩ := faceMap_faceUnmap j' _
          have hw_j : faceMap i' w = faceUnmap j ⟨t, hj⟩ := by
            have h1 : faceMap j (faceMap i' w) = t := by
              have hcomp_top : faceMap i (faceMap j' w) = faceMap j (faceMap i' w) := by
                have := congrArg (fun m => SimplexCategory.toTop.map m w) hcomp_δ
                simpa only [toTop_map_comp_apply] using this
              rw [← hcomp_top, hw_i, faceMap_faceUnmap]
            have h2 : faceUnmap j ⟨faceMap j (faceMap i' w), faceMap_coord_self j _⟩ =
                faceUnmap j ⟨t, hj⟩ := by
              congr 1; exact Subtype.ext h1
            rwa [faceUnmap_faceMap] at h2
          rw [← hw_i, ← hw_j]
          dsimp only [H_face]
          change st.F (r + 1) le_rfl (S.map (SimplexCategory.δ i) x) (s, SimplexCategory.toTop.map (SimplexCategory.δ j') w) =
            st.F (r + 1) le_rfl (S.map (SimplexCategory.δ j) x) (s, SimplexCategory.toTop.map (SimplexCategory.δ i') w)
          rw [st.F_compat (Nat.le_succ r) le_rfl (SimplexCategory.δ j') _ s w,
              st.F_compat (Nat.le_succ r) le_rfl (SimplexCategory.δ i') _ s w,
              ← S.map_comp, ← S.map_comp, hcomp_δ]
      intro i j s t hi hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hlt_case hij s t hi hj
      · rfl
      · exact (hlt_case hji s t hj hi).symm
    let gH := glueHorn s0 H_face h0 hcompat
    let K := gH.1.comp (ContinuousMap.prodMk
      ((ContinuousMap.mk (simplexBallHomeo n) (simplexBallHomeo n).continuous).comp ContinuousMap.snd)
      ContinuousMap.fst)
    (⟨K, gH.2.1, fun i r u => gH.2.2 i r u⟩ :
      { K : C(unitInterval × StdSimplex (n + 1), Y) //
        (∀ t, K (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩)) ∧
        (∀ (i : Fin (n + 2)) (r : unitInterval) (u : StdSimplex n),
          K (r, faceMap i u) = st.F n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) })
  have F_nondeg_zero : ∀ (x : S.obj (n + 1)) (t : StdSimplex (n + 1)),
      (F_nondeg x).1 (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩) :=
    fun x t => (F_nondeg x).2.1 t
  have F_nondeg_face : ∀ (x : S.obj (n + 1)) (i : Fin (n + 2)) (r : unitInterval) (u : StdSimplex n),
      (F_nondeg x).1 (r, faceMap i u) = st.F n le_rfl (S.map (SimplexCategory.δ i) x) (r, u) :=
    fun x i r u => (F_nondeg x).2.2 i r u
  let F_top : S.obj (n + 1) → C(unitInterval × StdSimplex (n + 1), Y) := fun x =>
    if hdeg : IsDegenerate S x then F_deg x hdeg else (F_nondeg x).1
  have F_top_of_factor : ∀ {m : ℕ} (hm : m ≤ n)
      (β : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (z : S.obj m)
      (r : unitInterval) (t : StdSimplex (n + 1)),
      F_top (S.map β z) (r, t) = st.F m hm z (r, SimplexCategory.toTop.map β t) := by
    intro m hm β z r t
    have hdeg : IsDegenerate S (S.map β z) := ⟨m, β, z, by omega, rfl⟩
    simp only [F_top, dif_pos hdeg]
    rcases simplex_epi_mono β with ⟨p, π, ι, _, hpm, hπ, _, rfl⟩
    rcases ez_exists S p (S.map ι z) with ⟨k', ρ', y', hρ', hy'⟩
    have hk'_le : k' ≤ p := le_of_surj_hom ρ' hρ'
    have hfac : S.map (π ≫ ρ') y'.1 = S.map (π ≫ ι) z := by
      rw [S.map_comp, hy', ← S.map_comp]
    rw [F_deg_eq_of_ez _ hdeg (by omega : k' ≤ n) (π ≫ ρ') y' (hρ'.comp hπ) hfac r t]
    rw [toTop_map_comp_apply]
    rw [st.F_compat (by omega : p ≤ n) (by omega : k' ≤ n) ρ' y'.1 r (SimplexCategory.toTop.map π t)]
    rw [hy']
    rw [← st.F_compat (by omega : p ≤ n) hm ι z r (SimplexCategory.toTop.map π t)]
    rw [← toTop_map_comp_apply]
  let F_new : ∀ (d : ℕ), d ≤ n + 1 → S.obj d → C(unitInterval × StdSimplex d, Y) :=
    fun d hd x =>
      if hle : d ≤ n then st.F d hle x
      else
        have heq : d = n + 1 := by omega
        heq ▸ F_top (heq ▸ x)
  have hF_new_le : ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d),
      F_new d (Nat.le_succ_of_le hd) x = st.F d hd x := fun d hd x => dif_pos hd
  have hF_new_top : ∀ (x : S.obj (n + 1)), F_new (n + 1) le_rfl x = F_top x := fun x => by
    simp only [F_new, dif_neg (Nat.not_succ_le_self n)]
  refine ⟨⟨F_new, ?_, ?_⟩, hF_new_le⟩
  · intro d hd x t
    by_cases hle : d ≤ n
    · rw [hF_new_le d hle x]; exact st.F_zero d hle x t
    · have heq : d = n + 1 := by omega
      subst heq; rw [hF_new_top]
      dsimp only [F_top]
      split_ifs with hdeg
      · rcases ez_exists S (n + 1) x with ⟨m, ρ, y, hρ, hy⟩
        have hm_le : m ≤ n := ez_dim_le_of_deg hdeg ρ y hρ hy
        rw [F_deg_eq_of_ez x hdeg hm_le ρ y hρ hy 0 t, st.F_zero m hm_le y.1, ← hy]
        exact congrArg h (Quot.sound (GeomRealRel.glue ρ y.1 t)).symm
      · exact F_nondeg_zero x t
  · intro m d hm hd α x r t
    by_cases hdm : d ≤ n
    · rw [hF_new_le d hdm x]
      by_cases hmm : m ≤ n
      · rw [hF_new_le m hmm (S.map α x)]
        exact st.F_compat hmm hdm α x r t
      · have hmeq : m = n + 1 := by omega
        subst hmeq; rw [hF_new_top]
        exact (F_top_of_factor hdm α x r t).symm
    · have hdeq : d = n + 1 := by omega
      subst hdeq; rw [hF_new_top]
      by_cases hdeg : IsDegenerate S x
      · rcases ez_exists S (n + 1) x with ⟨k', ρ, y, hρ, hy⟩
        have hk'_le : k' ≤ n := ez_dim_le_of_deg hdeg ρ y hρ hy
        simp only [F_top, dif_pos hdeg]
        rw [F_deg_eq_of_ez x hdeg hk'_le ρ y hρ hy r (SimplexCategory.toTop.map α t)]
        rw [← toTop_map_comp_apply]
        by_cases hmm : m ≤ n
        · rw [hF_new_le m hmm (S.map α x)]
          rw [← hy, ← S.map_comp]
          exact st.F_compat hmm hk'_le (α ≫ ρ) y.1 r t
        · have hmeq : m = n + 1 := by omega
          subst hmeq; rw [hF_new_top, ← hy, ← S.map_comp]
          exact (F_top_of_factor hk'_le (α ≫ ρ) y.1 r t).symm
      · simp only [F_top, dif_neg hdeg]
        rcases simplex_epi_mono α with ⟨p, π, ι, hpm, hpd, hπ, hι, rfl⟩
        by_cases hp : p = n + 1
        · subst hp
          have hι_id : ι = 𝟙 _ := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
            exact strictMono_fin_eq_id hι a
          have hmeq : m = n + 1 := by omega
          subst hmeq
          have hπ_id : π = 𝟙 _ := surj_self_eq_id π hπ
          rw [hπ_id, hι_id, Category.id_comp, SimplexCategory.toTop.map_id, S.map_id, hF_new_top]
          simp only [F_top, dif_neg hdeg]; rfl
        · have hplt : p < n + 1 := by omega
          rcases factor_through_delta ι hplt with ⟨i, ι', hι'⟩
          rw [← hι', ← Category.assoc, toTop_map_comp_apply]
          change (F_nondeg x).1 (r, faceMap i (SimplexCategory.toTop.map (π ≫ ι') t)) = _
          rw [F_nondeg_face x i r (SimplexCategory.toTop.map (π ≫ ι') t)]
          rw [S.map_comp]
          by_cases hmm : m ≤ n
          · rw [hF_new_le m hmm _]
            exact st.F_compat hmm le_rfl (π ≫ ι') (S.map (SimplexCategory.δ i) x) r t
          · have hmeq : m = n + 1 := by omega
            subst hmeq; rw [hF_new_top]
            exact (F_top_of_factor le_rfl (π ≫ ι') (S.map (SimplexCategory.δ i) x) r t).symm

/-- Recursive sequence of skeletal homotopies extending `H_le` to all dimensions `n ≥ k`. -/
private noncomputable def skelHomotopyTower {S : SimpSet} {Y : Type} [TopologicalSpace Y]
    (k : ℕ) (h : C(GeomReal S, Y))
    (H_le : ∀ (d : ℕ), d ≤ k → S.obj d → C(unitInterval × StdSimplex d, Y))
    (h0 : ∀ (d : ℕ) (hd : d ≤ k) (x : S.obj d) (t : StdSimplex d),
      H_le d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩))
    (hcompat : ∀ {m d : ℕ} (hm : m ≤ k) (hd : d ≤ k)
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex m),
      H_le d hd x (r, SimplexCategory.toTop.map α t) = H_le m hm (S.map α x) (r, t)) :
    ∀ n : ℕ, SkelHomotopy S Y h (k + n)
  | 0 =>
      { F := fun d hd x => H_le d (by omega) x
        F_zero := fun d hd x t => h0 d (by omega) x t
        F_compat := fun hm hd α x r t => hcompat (by omega) (by omega) α x r t }
  | n + 1 => (extendOneStep (skelHomotopyTower k h H_le h0 hcompat n)).1

private lemma skelHomotopyTower_agree {S : SimpSet} {Y : Type} [TopologicalSpace Y]
    (k : ℕ) (h : C(GeomReal S, Y))
    (H_le : ∀ (d : ℕ), d ≤ k → S.obj d → C(unitInterval × StdSimplex d, Y))
    (h0 : ∀ (d : ℕ) (hd : d ≤ k) (x : S.obj d) (t : StdSimplex d),
      H_le d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩))
    (hcompat : ∀ {m d : ℕ} (hm : m ≤ k) (hd : d ≤ k)
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex m),
      H_le d hd x (r, SimplexCategory.toTop.map α t) = H_le m hm (S.map α x) (r, t)) :
    ∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (d : ℕ) (hd : d ≤ k + n₁) (x : S.obj d),
      (skelHomotopyTower k h H_le h0 hcompat n₂).F d (by omega) x =
        (skelHomotopyTower k h H_le h0 hcompat n₁).F d hd x := by
  intro n₁ n₂ hn
  induction hn with
  | refl => intro d hd x; rfl
  | @step m hm ih =>
    intro d hd x
    have hdm : d ≤ k + m := Nat.le_trans hd (Nat.add_le_add_left hm k)
    have hstep := (extendOneStep (skelHomotopyTower k h H_le h0 hcompat m)).2 d hdm x
    exact hstep.trans (ih d hd x)

/-- CW homotopy extension on `GeomReal S`: any simplicially compatible family of homotopies
defined on simplices of dimension `d ≤ k` starting at `h` extends to a global continuous
homotopy `H : C(unitInterval × GeomReal S, Y)`. -/
theorem geomReal_homotopy_extend {S : SimpSet} {Y : Type} [TopologicalSpace Y]
    (k : ℕ) (h : C(GeomReal S, Y))
    (H_le : ∀ (d : ℕ), d ≤ k → S.obj d → C(unitInterval × StdSimplex d, Y))
    (h0 : ∀ (d : ℕ) (hd : d ≤ k) (x : S.obj d) (t : StdSimplex d),
      H_le d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩))
    (hcompat : ∀ {m d : ℕ} (hm : m ≤ k) (hd : d ≤ k)
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (x : S.obj d)
      (r : unitInterval) (t : StdSimplex m),
      H_le d hd x (r, SimplexCategory.toTop.map α t) = H_le m hm (S.map α x) (r, t)) :
    ∃ H : C(unitInterval × GeomReal S, Y),
      (∀ z, H (0, z) = h z) ∧
      (∀ (d : ℕ) (hd : d ≤ k) (x : S.obj d) (r : unitInterval) (t : StdSimplex d),
        H (r, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = H_le d hd x (r, t)) := by
  let tower := skelHomotopyTower k h H_le h0 hcompat
  let F_all : ∀ (d : ℕ) (x : S.obj d), C(unitInterval × StdSimplex d, Y) :=
    fun d x => (tower d).F d (by omega) x
  have hF_all_eq : ∀ (n d : ℕ) (hd : d ≤ k + n) (x : S.obj d),
      (tower n).F d hd x = F_all d x := by
    intro n d hd x
    by_cases hnd : n ≤ d
    · exact (skelHomotopyTower_agree k h H_le h0 hcompat hnd d hd x).symm
    · exact skelHomotopyTower_agree k h H_le h0 hcompat (by omega : d ≤ n) d (by omega) x
  have hF_compat : ∀ {m d : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d)
      (x : S.obj d) (r : unitInterval) (t : StdSimplex m),
      F_all d x (r, SimplexCategory.toTop.map α t) = F_all m (S.map α x) (r, t) := by
    intro m d α x r t
    let N := max m d
    rw [← hF_all_eq N d (by omega) x, ← hF_all_eq N m (by omega) (S.map α x)]
    exact (tower N).F_compat (by omega) (by omega) α x r t
  let H_fun : unitInterval × GeomReal S → Y := fun p =>
    Quot.lift (fun e : (Σ q : (Σ d : ℕ, S.obj d), StdSimplex q.1) => F_all e.1.1 e.1.2 (p.1, e.2))
      (by
        rintro a b hab
        cases hab with
        | glue α x t =>
          exact (hF_compat α x p.1 t).symm) p.2
  have hH_cont : Continuous H_fun := by
    apply continuous_of_id_prod_quot
    rw [continuous_iff_continuousAt]
    rintro ⟨r, ⟨⟨d, x⟩, t⟩⟩
    let dx : (Σ m : ℕ, S.obj m) := ⟨d, x⟩
    let ι : ∀ q : (Σ m : ℕ, S.obj m), StdSimplex q.1 →
        (Σ q' : (Σ m : ℕ, S.obj m), StdSimplex q'.1) := fun q s => ⟨q, s⟩
    let U : Set (unitInterval × (Σ q : (Σ m : ℕ, S.obj m), StdSimplex q.1)) :=
      Set.univ ×ˢ (Set.range (ι dx))
    have hU_open : IsOpen U := isOpen_univ.prod (isOpen_sigma_iff.mpr fun q => by
      by_cases hq : q = dx
      · subst hq
        have : (ι dx) ⁻¹' Set.range (ι dx) = Set.univ := by
          ext s; simp
        rw [this]; exact isOpen_univ
      · have : (ι q) ⁻¹' Set.range (ι dx) = ∅ := by
          ext s; simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false]
          rintro ⟨s', hs'⟩
          exact hq (congrArg Sigma.fst hs').symm
        rw [this]; exact isOpen_empty)
    have hmem : (r, ⟨dx, t⟩) ∈ U := ⟨trivial, ⟨t, rfl⟩⟩
    have hOn : ContinuousOn
        (fun p : unitInterval × (Σ q : (Σ m : ℕ, S.obj m), StdSimplex q.1) =>
          H_fun (p.1, Quot.mk (GeomRealRel S) p.2)) U := by
      rw [continuousOn_iff_continuous_restrict]
      let proj : C(U, unitInterval × StdSimplex d) :=
        ⟨fun p => (p.1.1, Classical.choose p.2.2), by
          refine Continuous.prod_mk (continuous_fst.comp continuous_subtype_val) ?_
          rw [continuous_def]
          intro V hV
          have hpre : (fun p : U => Classical.choose p.2.2) ⁻¹' V =
              (Subtype.val : U → _) ⁻¹' (Set.univ ×ˢ (ι dx '' V)) := by
            ext ⟨⟨r', e'⟩, _, he'⟩
            simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_image]
            have hspec : ι dx (Classical.choose he') = e' :=
              Classical.choose_spec he'
            constructor
            · intro hv; exact ⟨Classical.choose he', hv, hspec⟩
            · rintro ⟨s, hs, hse⟩
              have : Classical.choose he' = s := by
                have h2 : (⟨dx, Classical.choose he'⟩ :
                    (Σ q : (Σ m : ℕ, S.obj m), StdSimplex q.1)) = ⟨dx, s⟩ :=
                  hspec.trans hse.symm
                exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
              rwa [this]
          rw [hpre]
          refine continuous_subtype_val.isOpen_preimage _ (isOpen_univ.prod ?_)
          rw [isOpen_sigma_iff]
          intro q
          by_cases hq : q = dx
          · subst hq
            have : (ι dx) ⁻¹' (ι dx '' V) = V := by
              ext s
              simp only [Set.mem_preimage, Set.mem_image]
              constructor
              · rintro ⟨s', hs', heq⟩
                have : s' = s := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
                rwa [← this]
              · intro hs; exact ⟨s, hs, rfl⟩
            rw [this]; exact hV
          · have : (ι q) ⁻¹' (ι dx '' V) = ∅ := by
              ext s; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
              rintro ⟨s', _, hs'⟩
              exact hq (congrArg Sigma.fst hs').symm
            rw [this]; exact isOpen_empty⟩
      have hcomp : Set.restrict U (fun p : unitInterval × (Σ q : (Σ m : ℕ, S.obj m), StdSimplex q.1) =>
          H_fun (p.1, Quot.mk (GeomRealRel S) p.2)) = (F_all d x) ∘ proj := by
        ext ⟨⟨r', e'⟩, _, he'⟩
        have hspec : (⟨dx, Classical.choose he'⟩ :
            (Σ q : (Σ m : ℕ, S.obj m), StdSimplex q.1)) = e' :=
          Classical.choose_spec he'
        change H_fun (r', Quot.mk (GeomRealRel S) e') = F_all d x (r', Classical.choose he')
        exact congrArg (fun e => H_fun (r', Quot.mk (GeomRealRel S) e)) hspec.symm
      rw [hcomp]
      exact (F_all d x).continuous.comp proj.continuous
    exact hOn.continuousAt (hU_open.mem_nhds hmem)
  refine ⟨⟨H_fun, hH_cont⟩, ?_, ?_⟩
  · intro z
    obtain ⟨⟨⟨d, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
    exact (tower d).F_zero d (by omega) x t
  · intro d hd x r t
    change F_all d x (r, t) = H_le d hd x (r, t)
    rw [← hF_all_eq 0 d (by omega) x]
    rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt

import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.SimplexFactor

/-! ### 1. Compactness of the standard topological simplex `StdSimplex d` -/

private lemma compactSpace_stdSimplex (d : ℕ) : CompactSpace (StdSimplex d) := by
  have hsub : IsCompact { f : Fin (d + 1) → NNReal | ∑ i, f i = 1 } := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : NNReal) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hclosed : IsClosed { f : Fin (d + 1) → NNReal | ∑ i, f i = 1 } :=
      isClosed_eq (continuous_finset_sum Finset.univ (fun i _ => continuous_apply i)) continuous_const
    refine hbox.of_isClosed_subset hclosed ?_
    intro f hf i _
    refine ⟨zero_le (f i), ?_⟩
    have hle : f i ≤ ∑ j : Fin (d + 1), f j :=
      Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)
    rwa [hf] at hle
  exact isCompact_iff_compactSpace.mp hsub

/-! ### 2. Stage embeddings `EucSphere a ↪ EucSphere b` and injectivity -/

private noncomputable def euclidIncl (a b : ℕ)
    (x : EuclideanSpace ℝ (Fin (a + 1))) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.equiv 2 (Fin (b + 1) → ℝ) |>.symm
    (fun i : Fin (b + 1) => if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0)

private lemma euclidIncl_apply (a b : ℕ)
    (x : EuclideanSpace ℝ (Fin (a + 1))) (i : Fin (b + 1)) :
    euclidIncl a b x i = if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0 := rfl

private lemma euclidToFun_euclidIncl (a b : ℕ) (h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) :
    euclidToFun b (euclidIncl a b x) = euclidToFun a x := by
  funext i
  by_cases hi1 : i < a + 1
  · have hi2 : i < b + 1 := by omega
    simp [euclidToFun, hi1, hi2, euclidIncl_apply]
  · by_cases hi2 : i < b + 1
    · simp [euclidToFun, hi1, hi2, euclidIncl_apply]
    · simp [euclidToFun, hi1, hi2]

private lemma norm_euclidIncl (a b : ℕ) (h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) :
    ‖euclidIncl a b x‖ = ‖x‖ := by
  have h1 : (∑ i : Fin (b + 1), ‖euclidIncl a b x i‖ ^ 2) =
      ∑ i : Fin (a + 1), ‖x i‖ ^ 2 := by
    have hts := euclidToFun_sq_tsum b (euclidIncl a b x)
    rw [euclidToFun_euclidIncl a b h x, euclidToFun_sq_tsum a x] at hts
    simpa [Real.norm_eq_abs, sq_abs] using hts.symm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, h1]

private lemma continuous_euclidIncl (a b : ℕ) :
    Continuous (euclidIncl a b) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (a + 1)) =>
      (fun i : Fin (b + 1) => if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0)) := by
    refine continuous_pi (fun i => ?_)
    by_cases hi : i.1 < a + 1
    · simp only [dif_pos hi]
      exact (EuclideanSpace.proj (⟨i.1, hi⟩ : Fin (a + 1))).continuous
    · simp only [dif_neg hi]
      exact continuous_const
  exact (EuclideanSpace.equiv (Fin (b + 1)) ℝ).symm.continuous.comp hcont

private noncomputable def sphIncl (a b : ℕ) (h : a ≤ b) (x : EucSphere a) : EucSphere b :=
  ⟨euclidIncl a b x.1, by
    have hx : ‖x.1‖ = 1 := by
      have h2 := x.2
      rw [Metric.mem_sphere, dist_zero_right] at h2
      exact h2
    simp [Metric.mem_sphere, dist_zero_right, norm_euclidIncl a b h, hx]⟩

private lemma continuous_sphIncl (a b : ℕ) (h : a ≤ b) : Continuous (sphIncl a b h) :=
  Continuous.subtype_mk ((continuous_euclidIncl a b).comp continuous_subtype_val) _

private lemma embedSph_sphIncl (a b : ℕ) (h : a ≤ b) (x : EucSphere a) :
    embedSph b (sphIncl a b h x) = embedSph a x := by
  apply Subtype.ext
  exact euclidToFun_euclidIncl a b h x.1

private lemma rpFinToInf_injective (m : ℕ) : Function.Injective (rpFinToInf m) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      have hrel : rpInfSetoid.r (embedSph m x) (embedSph m y) := Quotient.exact hpq
      apply Quotient.sound
      rcases hrel with h | h
      · left
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.isLt] using hi
      · right
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.isLt] using hi

private lemma range_rpFinToInf_mono {a b : ℕ} (h : a ≤ b) :
    Set.range (rpFinToInf a) ⊆ Set.range (rpFinToInf b) := by
  rintro _ ⟨p, rfl⟩
  induction p using Quotient.inductionOn with
  | _ x =>
    refine ⟨Quotient.mk (rpFinSetoid b) (sphIncl a b h x), ?_⟩
    change Quotient.mk rpInfSetoid (embedSph b (sphIncl a b h x)) =
      Quotient.mk rpInfSetoid (embedSph a x)
    rw [embedSph_sphIncl]

private lemma exists_stage (y : RPInfSpace) : ∃ m : ℕ, y ∈ Set.range (rpFinToInf m) := by
  induction y using Quotient.inductionOn with
  | _ x =>
    rcases x.2.1 with ⟨N, hN⟩
    let v : EuclideanSpace ℝ (Fin (N + 1)) :=
      WithLp.equiv 2 (Fin (N + 1) → ℝ) |>.symm (fun i : Fin (N + 1) => x.1 i.1)
    have hv_fun : euclidToFun N v = x.1 := by
      funext i
      by_cases hi : i < N + 1
      · simp [euclidToFun, hi, v]
      · simp only [euclidToFun, dif_neg hi]
        exact (hN i (by omega)).symm
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ∑ i : Fin (N + 1), (v i) ^ 2 = 1 := by
        rw [← euclidToFun_sq_tsum N v, hv_fun]
        exact x.2.2
      rw [EuclideanSpace.norm_eq]
      have hsq' : ∑ i : Fin (N + 1), ‖v i‖ ^ 2 = 1 := by
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      rw [hsq', Real.sqrt_one]
    let xN : EucSphere N := ⟨v, by simp [Metric.mem_sphere, dist_zero_right, hv_norm]⟩
    refine ⟨N, Quotient.mk (rpFinSetoid N) xN, ?_⟩
    change Quotient.mk rpInfSetoid (embedSph N xN) = Quotient.mk rpInfSetoid x
    congr 1
    apply Subtype.ext
    exact hv_fun

/-! ### 3. Closedness criterion in `RPInfSpace` and closed embedding of `RPFin m` -/

private noncomputable def stageProj (r : ℕ) : EucSphere r → RPInfSpace :=
  fun x => Quotient.mk rpInfSetoid (embedSph r x)

private lemma isClosed_rpInf_iff {C : Set RPInfSpace} :
    IsClosed C ↔ ∀ r : ℕ, IsClosed (stageProj r ⁻¹' C) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk rpInfSetoid ⁻¹' Cᶜ) ↔ _
  rw [isOpen_iff_stages]
  constructor
  · intro h r
    rw [← isOpen_compl_iff]
    exact h r
  · intro h r
    have hr := h r
    rw [← isOpen_compl_iff] at hr
    exact hr

private lemma compactSpace_eucSphere (m : ℕ) : CompactSpace (EucSphere m) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 : ℝ))

private lemma isClosedMap_rpFinToInf (m : ℕ) : IsClosedMap (rpFinToInf m) := by
  intro F hF
  rw [isClosed_rpInf_iff]
  intro r
  let Sm : Set (EucSphere m) := Quotient.mk (rpFinSetoid m) ⁻¹' F
  have hSm_closed : IsClosed Sm := hF.preimage continuous_quotient_mk'
  haveI : CompactSpace (EucSphere m) := compactSpace_eucSphere m
  have hSm_compact : IsCompact Sm := hSm_closed.isCompact
  by_cases hrm : r ≤ m
  · have hpre : stageProj r ⁻¹' (rpFinToInf m '' F) = sphIncl r m hrm ⁻¹' Sm := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, stageProj, Sm]
      constructor
      · rintro ⟨p, hpF, hpx⟩
        have heq : rpFinToInf m p = rpFinToInf m (Quotient.mk (rpFinSetoid m) (sphIncl r m hrm x)) := by
          rw [hpx]
          change Quotient.mk rpInfSetoid (embedSph r x) =
            Quotient.mk rpInfSetoid (embedSph m (sphIncl r m hrm x))
          rw [embedSph_sphIncl]
        have hpq := rpFinToInf_injective m heq
        rwa [← hpq]
      · intro hx
        refine ⟨Quotient.mk (rpFinSetoid m) (sphIncl r m hrm x), hx, ?_⟩
        change Quotient.mk rpInfSetoid (embedSph m (sphIncl r m hrm x)) =
          Quotient.mk rpInfSetoid (embedSph r x)
        rw [embedSph_sphIncl]
    rw [hpre]
    exact hSm_closed.preimage (continuous_sphIncl r m hrm)
  · have hmr : m ≤ r := by omega
    have hpre : stageProj r ⁻¹' (rpFinToInf m '' F) = sphIncl m r hmr '' Sm := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, stageProj, Sm]
      constructor
      · rintro ⟨p, hpF, hpy⟩
        induction p using Quotient.inductionOn with
        | _ x =>
          have hxSm : Quotient.mk (rpFinSetoid m) x ∈ F := hpF
          have hrel : rpInfSetoid.r (embedSph m x) (embedSph r y) := Quotient.exact hpy
          rcases hrel with h | h
          · refine ⟨x, hxSm, ?_⟩
            apply Subtype.ext
            ext i
            have hi := congrFun h i.1
            have hi' : y.1 i = euclidToFun m x.1 i.1 := by
              simpa [embedSph, euclidToFun, i.isLt] using hi
            rw [hi']
            by_cases hm : i.1 < m + 1
            · simp [sphIncl, euclidIncl_apply, euclidToFun, hm]
            · simp [sphIncl, euclidIncl_apply, euclidToFun, hm]
          · let x' : EucSphere m := ⟨-x.1, by
              have h2 := x.2
              rw [Metric.mem_sphere, dist_zero_right] at h2 ⊢
              simp [h2]⟩
            have hx'eq : Quotient.mk (rpFinSetoid m) x' = Quotient.mk (rpFinSetoid m) x := by
              apply Quotient.sound
              right
              change x.1 = -(-x.1)
              exact (neg_neg x.1).symm
            refine ⟨x', by rwa [hx'eq], ?_⟩
            apply Subtype.ext
            ext i
            have hi := congrFun h i.1
            have hi' : y.1 i = -(euclidToFun m x.1 i.1) := by
              simpa [embedSph, euclidToFun, i.isLt] using hi
            rw [hi']
            by_cases hm : i.1 < m + 1
            · simp [sphIncl, euclidIncl_apply, euclidToFun, x', hm]
            · simp [sphIncl, euclidIncl_apply, euclidToFun, x', hm]
      · rintro ⟨x, hxSm, rfl⟩
        refine ⟨Quotient.mk (rpFinSetoid m) x, hxSm, ?_⟩
        change Quotient.mk rpInfSetoid (embedSph m x) =
          Quotient.mk rpInfSetoid (embedSph r (sphIncl m r hmr x))
        rw [embedSph_sphIncl]
    rw [hpre]
    exact (hSm_compact.image (continuous_sphIncl m r hmr)).isClosed

private lemma isClosedEmbedding_rpFinToInf (m : ℕ) :
    Topology.IsClosedEmbedding (rpFinToInf m) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (rpFinToInf m).continuous (rpFinToInf_injective m) (isClosedMap_rpFinToInf m)

/-! ### 4. Compact subsets of `RPInfSpace` lie in some finite stage -/

private lemma fiber_stageProj_finite (r : ℕ) (p : RPInfSpace) :
    (stageProj r ⁻¹' {p}).Finite := by
  by_cases hne : (stageProj r ⁻¹' {p}).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let x₀neg : EucSphere r := ⟨-x₀.1, by
      have h2 := x₀.2
      rw [Metric.mem_sphere, dist_zero_right] at h2 ⊢
      simp [h2]⟩
    refine (Set.finite_singleton x₀ |>.union (Set.finite_singleton x₀neg)).subset ?_
    intro x hx
    have hpx : stageProj r x = stageProj r x₀ := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hx₀
      rw [hx, hx₀]
    have hq : Quotient.mk (rpFinSetoid r) x = Quotient.mk (rpFinSetoid r) x₀ :=
      rpFinToInf_injective r hpx
    have hrel : rpFinSetoid r |>.r x x₀ := Quotient.exact hq
    rcases hrel with h | h
    · left
      exact Set.mem_singleton_iff.mpr (Subtype.ext h.symm)
    · right
      refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
      change x.1 = -x₀.1
      have h' : x₀.1 = -x.1 := h
      rw [h', neg_neg]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

private lemma compact_subset_stage {K : Set RPInfSpace} (hK : IsCompact K) :
    ∃ m : ℕ, K ⊆ Set.range (rpFinToInf m) := by
  by_contra hall
  push_neg at hall
  have hpick : ∀ m : ℕ, ∃ y ∈ K, y ∉ Set.range (rpFinToInf m) := by
    intro m
    exact Set.not_subset.mp (hall m)
  let stageOf : RPInfSpace → ℕ := fun y => (exists_stage y).choose
  have hstageOf : ∀ y : RPInfSpace, y ∈ Set.range (rpFinToInf (stageOf y)) :=
    fun y => (exists_stage y).choose_spec
  let pairSeq : ℕ → ℕ × RPInfSpace :=
    Nat.rec (0, (hpick 0).choose) (fun _ cur =>
      let M' := max (cur.1 + 1) (stageOf cur.2)
      (M', (hpick M').choose))
  let M : ℕ → ℕ := fun k => (pairSeq k).1
  let y : ℕ → RPInfSpace := fun k => (pairSeq k).2
  have hyK : ∀ k : ℕ, y k ∈ K := by
    intro k
    cases k with
    | zero => exact (hpick 0).choose_spec.1
    | succ k => exact (hpick _).choose_spec.1
  have hyNotMem : ∀ k : ℕ, y k ∉ Set.range (rpFinToInf (M k)) := by
    intro k
    cases k with
    | zero => exact (hpick 0).choose_spec.2
    | succ k => exact (hpick _).choose_spec.2
  have hM_succ : ∀ k : ℕ, M (k + 1) = max (M k + 1) (stageOf (y k)) := fun _ => rfl
  have hM_strictMono : StrictMono M := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    rw [hM_succ k]
    exact lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_ge : ∀ k : ℕ, k ≤ M k := hM_strictMono.id_le
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : stageOf (y i) ≤ M (i + 1) := by
        rw [hM_succ i]; exact le_max_right _ _
      have h2 : M (i + 1) ≤ M j := hM_strictMono.monotone (Nat.succ_le_of_lt hlt)
      have hyin : y i ∈ Set.range (rpFinToInf (M j)) :=
        range_rpFinToInf_mono (h1.trans h2) (hstageOf (y i))
      rw [hij] at hyin
      exact hyNotMem j hyin
    · have h1 : stageOf (y j) ≤ M (j + 1) := by
        rw [hM_succ j]; exact le_max_right _ _
      have h2 : M (j + 1) ≤ M i := hM_strictMono.monotone (Nat.succ_le_of_lt hgt)
      have hyin : y j ∈ Set.range (rpFinToInf (M i)) :=
        range_rpFinToInf_mono (h1.trans h2) (hstageOf (y j))
      rw [← hij] at hyin
      exact hyNotMem i hyin
  let S : Set RPInfSpace := Set.range y
  have hS_sub_closed : ∀ A : Set RPInfSpace, A ⊆ S → IsClosed A := by
    intro A hAS
    rw [isClosed_rpInf_iff]
    intro r
    have hfinA : (A ∩ Set.range (rpFinToInf r)).Finite := by
      refine ((Finset.range (r + 1)).finite_toSet.image y).subset ?_
      rintro p ⟨hpA, hpR⟩
      rcases hAS hpA with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hrk : r ≤ k := by omega
      have hrMk : r ≤ M k := hrk.trans (hM_ge k)
      exact hyNotMem k (range_rpFinToInf_mono hrMk hpR)
    have hpre_eq : stageProj r ⁻¹' A =
        ⋃ p ∈ A ∩ Set.range (rpFinToInf r), stageProj r ⁻¹' {p} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        refine ⟨stageProj r x, ⟨hx, ⟨Quotient.mk (rpFinSetoid r) x, rfl⟩⟩, rfl⟩
      · rintro ⟨p, ⟨hpA, _⟩, hxp⟩
        rwa [hxp]
    rw [hpre_eq]
    exact (hfinA.biUnion (fun p _ => fiber_stageProj_finite r p)).isClosed
  let U : ℕ → Set RPInfSpace := fun k => (S \ {y k})ᶜ
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k =>
    (hS_sub_closed (S \ {y k}) Set.diff_subset).isOpen_compl
  have hU_cover : K ⊆ ⋃ k : ℕ, U k := by
    intro z _
    by_cases hz : z ∈ S
    · rcases hz with ⟨k, rfl⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp [U]
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp [U, hz]
  rcases hK.elim_finite_subcover U hU_open hU_cover with ⟨t, ht⟩
  let N : ℕ := t.sup id + 1
  have hN_not_mem : N ∉ t := by
    intro hNt
    have hle : N ≤ t.sup id := Finset.le_sup (f := id) hNt
    omega
  have hyN_cov := ht (hyK N)
  simp only [Set.mem_iUnion] at hyN_cov
  rcases hyN_cov with ⟨k, hkt, hyUk⟩
  have hyN_in_S : y N ∈ S := ⟨N, rfl⟩
  have hyN_eq : y N = y k := by
    by_contra hne
    exact hyUk ⟨hyN_in_S, hne⟩
  have hNk : N = k := hy_inj hyN_eq
  exact hN_not_mem (hNk ▸ hkt)

/-! ### 5. Main theorem: simplex factorization -/

theorem simplex_factorization :
    ∀ (d : ℕ) (σ : SingSimplex RPInfSpace d),
      ∃ (m : ℕ) (τ : SingSimplex (RPFin m) d),
        σ = (rpFinToInf m).comp τ := by
  intro d σ
  haveI : CompactSpace (StdSimplex d) := compactSpace_stdSimplex d
  have hK : IsCompact (Set.range σ) := isCompact_range σ.continuous
  rcases compact_subset_stage hK with ⟨m, hm⟩
  have hpt : ∀ t : StdSimplex d, ∃ p : RPFin m, rpFinToInf m p = σ t :=
    fun t => hm ⟨t, rfl⟩
  let τFun : StdSimplex d → RPFin m := fun t => (hpt t).choose
  have hτ_spec : ∀ t : StdSimplex d, rpFinToInf m (τFun t) = σ t :=
    fun t => (hpt t).choose_spec
  have hτ_cont : Continuous τFun := by
    rw [(isClosedEmbedding_rpFinToInf m).isInducing.continuous_iff]
    have hcomp : (rpFinToInf m ∘ τFun) = σ := funext hτ_spec
    rw [hcomp]
    exact σ.continuous
  refine ⟨m, ⟨τFun, hτ_cont⟩, ?_⟩
  ext t
  exact (hτ_spec t).symm

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.SimplexFactor

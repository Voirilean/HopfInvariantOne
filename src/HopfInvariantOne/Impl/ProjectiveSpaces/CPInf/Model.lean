import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Topological Model of `ℂP^n` and `ℂP^∞ = colim_n ℂP^n`

Defines:
* `UnitSphereC n`: the unit sphere `S^{2n+1} ⊂ ℂ^{n+1}` (compact Hausdorff).
* `CPn n`: the finite complex projective space `S^{2n+1} / S¹` (compact Hausdorff via the
  continuous injection `[z] ↦ (z_i conj(z_j))_{i,j}`).
* `cpInclLe h : C(CPn m, CPn n)` and `cpIncl n : C(CPn n, CPn (n + 1))`.
* `CPInf`: the colimit `(Σ n, CPn n) / ≈` with the quotient (final/weak) topology, and
  canonical closed embeddings `cpToInf n : C(CPn n, CPInf)`.
* `cpInf_simplex_factorization`: every singular simplex `σ : Δ^r → CPInf` factors continuously
  through some `cpToInf m : CPn m → CPInf`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model

open HopfInvariantOne.Specs.SingularCohomology

/-! ### Unit sphere `UnitSphereC n = S^{2n+1} ⊂ ℂ^{n+1}` -/

/-- The unit sphere `S^{2n+1} ⊂ ℂ^{n+1}` with the subspace topology. -/
def UnitSphereC (n : ℕ) : Type :=
  { z : Fin (n + 1) → ℂ // ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 }

instance (n : ℕ) : TopologicalSpace (UnitSphereC n) :=
  inferInstanceAs (TopologicalSpace { z : Fin (n + 1) → ℂ // _ })

instance (n : ℕ) : T2Space (UnitSphereC n) :=
  inferInstanceAs (T2Space { z : Fin (n + 1) → ℂ // _ })

instance (n : ℕ) : CompactSpace (UnitSphereC n) := by
  rw [← isCompact_univ_iff]
  have hS : IsCompact { z : Fin (n + 1) → ℂ | ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 } := by
    refine (isCompact_closedBall (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset ?_ ?_
    · exact isClosed_eq
        (continuous_finset_sum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2)
        continuous_const
    · intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : ‖z i‖ ^ 2 ≤ 1 := by
        calc ‖z i‖ ^ 2
            ≤ ∑ j : Fin (n + 1), ‖z j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
          _ = 1 := hz
      nlinarith [norm_nonneg (z i)]
  exact isCompact_iff_isCompact_univ.mp hS

/-! ### Finite complex projective space `CPn n = S^{2n+1} / S¹` -/

/-- Diagonal `S¹`-action equivalence relation on `UnitSphereC n`. -/
def cpSetoid (n : ℕ) : Setoid (UnitSphereC n) where
  r z w := ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i : Fin (n + 1), w.1 i = u * z.1 i
  iseqv :=
    { refl := fun z => ⟨1, norm_one, fun _ => by simp⟩
      symm := fun ⟨u, hu, hzw⟩ =>
        ⟨u⁻¹, by rw [norm_inv, hu, inv_one], fun i => by
          have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
          rw [hzw i, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]⟩
      trans := fun ⟨u, hu, h1⟩ ⟨v, hv, h2⟩ =>
        ⟨v * u, by rw [norm_mul, hv, hu, mul_one], fun i => by
          rw [h2 i, h1 i, mul_assoc]⟩ }

/-- Finite complex projective space `ℂP^n = S^{2n+1} / S¹` with the quotient topology. -/
def CPn (n : ℕ) : Type :=
  Quotient (cpSetoid n)

instance (n : ℕ) : TopologicalSpace (CPn n) :=
  inferInstanceAs (TopologicalSpace (Quotient (cpSetoid n)))

/-- Quotient map `UnitSphereC n → CPn n`. -/
def cpQuot (n : ℕ) : C(UnitSphereC n, CPn n) where
  toFun := Quotient.mk (cpSetoid n)
  continuous_toFun := continuous_quot_mk

/-- Basepoint `[1 : 0 : … : 0] ∈ CPn n`. -/
def cpnBase (n : ℕ) : CPn n :=
  Quotient.mk (cpSetoid n)
    ⟨fun i => if i.1 = 0 then 1 else 0, by
      have h0 : Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0) = {(0 : Fin (n + 1))} := by
        ext i; simp [Fin.ext_iff]
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0)))
        (fun i _ hi => by
          have hne : i.1 ≠ 0 := by simpa using hi
          simp [hne])]
      rw [h0, Finset.sum_singleton]; simp⟩

instance (n : ℕ) : Nonempty (CPn n) := ⟨cpnBase n⟩

instance (n : ℕ) : CompactSpace (CPn n) := by
  rw [← isCompact_univ_iff]
  have hsurj : Set.range (cpQuot n) = Set.univ :=
    Set.range_eq_univ.mpr Quotient.exists_rep
  rw [← hsurj]
  exact isCompact_range (cpQuot n).continuous

/-- Continuous injection `CPn n → (Fin (n + 1) → Fin (n + 1) → ℂ)` via rank-1 Hermitian
projection `[z] ↦ (z_i · conj(z_j))`, proving `T2Space (CPn n)`. -/
def cpProjMatrix (n : ℕ) : C(CPn n, Fin (n + 1) → Fin (n + 1) → ℂ) where
  toFun := Quotient.lift (fun z i j => z.1 i * starRingEnd ℂ (z.1 j)) (by
    intro z w ⟨u, hu, hzw⟩
    funext i j
    dsimp only
    rw [hzw i, hzw j, map_mul]
    have huu : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    symm
    calc u * z.1 i * (starRingEnd ℂ u * starRingEnd ℂ (z.1 j))
        = (u * starRingEnd ℂ u) * (z.1 i * starRingEnd ℂ (z.1 j)) := by ring
      _ = z.1 i * starRingEnd ℂ (z.1 j) := by rw [huu, one_mul])
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    exact ((continuous_apply i).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val))

theorem cpProjMatrix_injective (n : ℕ) : Function.Injective (cpProjMatrix n) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ z =>
    induction y using Quotient.inductionOn with
    | _ w =>
      have hentry : ∀ i j : Fin (n + 1),
          z.1 i * starRingEnd ℂ (z.1 j) = w.1 i * starRingEnd ℂ (w.1 j) :=
        fun i j => congrFun (congrFun hxy i) j
      have hex : ∃ k : Fin (n + 1), z.1 k ≠ 0 := by
        by_contra hall; push_neg at hall
        have hsum : ∑ i : Fin (n + 1), ‖z.1 i‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro i _; simp [hall i]
        rw [z.2] at hsum; exact one_ne_zero hsum
      obtain ⟨k, hzk⟩ := hex
      have hkk : (‖z.1 k‖ ^ 2 : ℂ) = (‖w.1 k‖ ^ 2 : ℂ) := by
        have h1 := hentry k k
        rw [Complex.mul_conj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
        exact_mod_cast h1
      have hnorm_sq : ‖z.1 k‖ ^ 2 = ‖w.1 k‖ ^ 2 := by exact_mod_cast hkk
      have hnorm_eq : ‖w.1 k‖ = ‖z.1 k‖ := by
        nlinarith [norm_nonneg (z.1 k), norm_nonneg (w.1 k)]
      have hwk : w.1 k ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm_eq
        exact hzk (norm_eq_zero.mp hnorm_eq.symm)
      let u : ℂ := w.1 k / z.1 k
      have hu : ‖u‖ = 1 := by
        rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hzk)]
      apply Quotient.sound
      refine ⟨u, hu, fun i => ?_⟩
      have hik := hentry i k
      have hconj_wk : starRingEnd ℂ (w.1 k) ≠ 0 := by
        intro h0; exact hwk ((map_eq_zero (starRingEnd ℂ)).mp h0)
      have hconj_ratio : starRingEnd ℂ (z.1 k) / starRingEnd ℂ (w.1 k) = u := by
        rw [div_eq_div_iff hconj_wk hzk]
        have h1 := hentry k k
        linear_combination h1
      calc w.1 i
          = (w.1 i * starRingEnd ℂ (w.1 k)) / starRingEnd ℂ (w.1 k) := by
              rw [mul_div_cancel_right₀ _ hconj_wk]
        _ = (z.1 i * starRingEnd ℂ (z.1 k)) / starRingEnd ℂ (w.1 k) := by rw [← hik]
        _ = z.1 i * (starRingEnd ℂ (z.1 k) / starRingEnd ℂ (w.1 k)) := by ring
        _ = u * z.1 i := by rw [hconj_ratio]; ring

instance (n : ℕ) : T2Space (CPn n) :=
  T2Space.of_injective_continuous (cpProjMatrix_injective n) (cpProjMatrix n).continuous

/-! ### Canonical inclusions `cpInclLe : C(CPn m, CPn n)` -/

/-- Canonical coordinate-padding inclusion `UnitSphereC m → UnitSphereC n` for `m ≤ n`. -/
def unitSphereCInclLe {m n : ℕ} (h : m ≤ n) : C(UnitSphereC m, UnitSphereC n) where
  toFun z :=
    ⟨fun i => if hi : i.1 < m + 1 then z.1 ⟨i.1, hi⟩ else 0, by
      have hsub : (Finset.univ.filter (fun i : Fin (n + 1) => i.1 < m + 1)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun i _ hi => by
        have hnot : ¬ i.1 < m + 1 := by simpa using hi
        simp [dif_neg hnot])]
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < m + 1),
            ‖if hi : i.1 < m + 1 then z.1 ⟨i.1, hi⟩ else 0‖ ^ 2 =
          ∑ j : Fin (m + 1), ‖z.1 j‖ ^ 2 := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by simp [dif_pos (Finset.mem_filter.mp hi).2])
      rw [hbij, z.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i.1 < m + 1
    · simp only [dif_pos hi]
      exact (continuous_apply (⟨i.1, hi⟩ : Fin (m + 1))).comp continuous_subtype_val
    · simp only [dif_neg hi]
      exact continuous_const

/-- Canonical inclusion `CPn m → CPn n` for `m ≤ n`. -/
def cpInclLe {m n : ℕ} (h : m ≤ n) : C(CPn m, CPn n) where
  toFun := Quotient.lift (fun z => Quotient.mk (cpSetoid n) (unitSphereCInclLe h z))
    (fun z w hrel => by
      rcases hrel with ⟨u, hu, hzw⟩
      refine @Quotient.sound _ (cpSetoid n) _ _ ?_
      exact ⟨u, hu, fun i => by
        change (if hi : i.1 < m + 1 then w.1 ⟨i.1, hi⟩ else 0) =
          u * (if hi : i.1 < m + 1 then z.1 ⟨i.1, hi⟩ else 0)
        split_ifs with hi
        · exact hzw ⟨i.1, hi⟩
        · simp⟩)
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp (unitSphereCInclLe h).continuous)

/-- One-step inclusion `CPn n → CPn (n + 1)`. -/
def cpIncl (n : ℕ) : C(CPn n, CPn (n + 1)) :=
  cpInclLe (Nat.le_succ n)

theorem cpInclLe_refl (n : ℕ) : cpInclLe (le_refl n) = ContinuousMap.id (CPn n) := by
  ext x
  induction x using Quotient.inductionOn with
  | _ z =>
    apply congrArg (Quotient.mk (cpSetoid n))
    apply Subtype.ext; funext i
    simp [unitSphereCInclLe, i.isLt]

theorem cpInclLe_comp {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) :
    (cpInclLe h2).comp (cpInclLe h1) = cpInclLe (h1.trans h2) := by
  ext x
  induction x using Quotient.inductionOn with
  | _ z =>
    apply congrArg (Quotient.mk (cpSetoid k))
    apply Subtype.ext; funext i
    dsimp only [unitSphereCInclLe, ContinuousMap.coe_mk]
    by_cases h1i : i.1 < m + 1
    · have h2i : i.1 < n + 1 := by omega
      simp [dif_pos h1i, dif_pos h2i]
    · by_cases h2i : i.1 < n + 1
      · simp [dif_neg h1i, dif_pos h2i]
      · simp [dif_neg h1i, dif_neg h2i]

theorem cpInclLe_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (cpInclLe h) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ z =>
    induction y using Quotient.inductionOn with
    | _ w =>
      have hrel : (cpSetoid n).r (unitSphereCInclLe h z) (unitSphereCInclLe h w) :=
        Quotient.exact hxy
      rcases hrel with ⟨u, hu, hzw⟩
      apply Quotient.sound
      refine ⟨u, hu, fun i => ?_⟩
      have hi := hzw ⟨i.1, by omega⟩
      dsimp only [unitSphereCInclLe, ContinuousMap.coe_mk] at hi
      simpa [dif_pos i.isLt] using hi

/-! ### Colimit space `CPInf = colim_n CPn n` -/

/-- Direct-limit equivalence relation on `Σ n : ℕ, CPn n`. -/
def cpInfSetoid : Setoid (Σ n : ℕ, CPn n) where
  r p q := ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k),
    cpInclLe hp p.2 = cpInclLe hq q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, h.symm⟩
      trans := by
        rintro p q r ⟨k₁, hp, hq₁, h₁⟩ ⟨k₂, hq₂, hr, h₂⟩
        refine ⟨max k₁ k₂, hp.trans (le_max_left k₁ k₂), hr.trans (le_max_right k₁ k₂), ?_⟩
        calc cpInclLe (hp.trans (le_max_left k₁ k₂)) p.2
            = cpInclLe (le_max_left k₁ k₂) (cpInclLe hp p.2) := by
                rw [← cpInclLe_comp hp (le_max_left k₁ k₂)]; rfl
          _ = cpInclLe (le_max_left k₁ k₂) (cpInclLe hq₁ q.2) := by rw [h₁]
          _ = cpInclLe (hq₁.trans (le_max_left k₁ k₂)) q.2 := by
                rw [← cpInclLe_comp hq₁ (le_max_left k₁ k₂)]; rfl
          _ = cpInclLe (hq₂.trans (le_max_right k₁ k₂)) q.2 := rfl
          _ = cpInclLe (le_max_right k₁ k₂) (cpInclLe hq₂ q.2) := by
                rw [← cpInclLe_comp hq₂ (le_max_right k₁ k₂)]; rfl
          _ = cpInclLe (le_max_right k₁ k₂) (cpInclLe hr r.2) := by rw [h₂]
          _ = cpInclLe (hr.trans (le_max_right k₁ k₂)) r.2 := by
                rw [← cpInclLe_comp hr (le_max_right k₁ k₂)]; rfl }

/-- Infinite complex projective space `ℂP^∞ = colim_n ℂP^n` with the final (quotient) topology. -/
def CPInf : Type :=
  Quotient cpInfSetoid

instance : TopologicalSpace CPInf :=
  inferInstanceAs (TopologicalSpace (Quotient cpInfSetoid))

/-- Canonical inclusion `ι_n : CPn n → CPInf`. -/
def cpToInf (n : ℕ) : C(CPn n, CPInf) where
  toFun x := Quotient.mk cpInfSetoid ⟨n, x⟩
  continuous_toFun := continuous_quot_mk.comp continuous_sigmaMk

theorem cpToInf_comp_cpInclLe {m n : ℕ} (h : m ≤ n) :
    (cpToInf n).comp (cpInclLe h) = cpToInf m := by
  ext x
  exact Quotient.sound ⟨n, le_refl n, h, by rw [cpInclLe_refl]; rfl⟩

theorem cpToInf_comp_cpIncl (n : ℕ) :
    (cpToInf (n + 1)).comp (cpIncl n) = cpToInf n :=
  cpToInf_comp_cpInclLe (Nat.le_succ n)

theorem cpToInf_injective (n : ℕ) : Function.Injective (cpToInf n) := by
  intro x y hxy
  rcases Quotient.exact hxy with ⟨k, h1, h2, hk⟩
  exact cpInclLe_injective h1 hk

theorem isClosed_cpInf_iff (S : Set CPInf) :
    IsClosed S ↔ ∀ m : ℕ, IsClosed (cpToInf m ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_coinduced, isOpen_sigma_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]
  rfl

theorem cpToInf_isClosedMap (n : ℕ) : IsClosedMap (cpToInf n) := by
  intro F hF
  rw [isClosed_cpInf_iff]
  intro m
  by_cases hmn : m ≤ n
  · have hpre : cpToInf m ⁻¹' (cpToInf n '' F) = cpInclLe hmn ⁻¹' F := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have h1 : cpToInf n (cpInclLe hmn x) = cpToInf n y := by
          have := congrArg (fun f : C(CPn m, CPInf) => f x) (cpToInf_comp_cpInclLe hmn)
          exact this.trans hxy.symm
        have h2 : cpInclLe hmn x = y := cpToInf_injective n h1
        simpa [h2] using hy
      · intro hx
        refine ⟨cpInclLe hmn x, hx, ?_⟩
        exact congrArg (fun f : C(CPn m, CPInf) => f x) (cpToInf_comp_cpInclLe hmn)
    rw [hpre]
    exact hF.preimage (cpInclLe hmn).continuous
  · have hnm : n ≤ m := Nat.le_of_not_le hmn
    have hpre : cpToInf m ⁻¹' (cpToInf n '' F) = cpInclLe hnm '' F := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨y, hy, ?_⟩
        apply cpToInf_injective m
        have := congrArg (fun f : C(CPn n, CPInf) => f y) (cpToInf_comp_cpInclLe hnm)
        exact this.trans hxy
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        exact (congrArg (fun f : C(CPn n, CPInf) => f y) (cpToInf_comp_cpInclLe hnm)).symm
    rw [hpre]
    exact (hF.isCompact.image (cpInclLe hnm).continuous).isClosed

theorem cpToInf_isClosedEmbedding (n : ℕ) : Topology.IsClosedEmbedding (cpToInf n) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (cpToInf n).continuous (cpToInf_injective n) (cpToInf_isClosedMap n)

/-! ### Compact subsets and singular simplices factor through a finite stage -/

theorem exists_stage_cpInf (x : CPInf) : ∃ m : ℕ, x ∈ Set.range (cpToInf m) := by
  induction x using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

theorem range_cpToInf_mono {m n : ℕ} (h : m ≤ n) :
    Set.range (cpToInf m) ⊆ Set.range (cpToInf n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨cpInclLe h x, congrArg (fun f : C(CPn m, CPInf) => f x) (cpToInf_comp_cpInclLe h)⟩

/-- Every compact subset of `CPInf` is contained in `Set.range (cpToInf m)` for some `m`. -/
theorem compact_subset_range_cpToInf {K : Set CPInf} (hK : IsCompact K) :
    ∃ m : ℕ, K ⊆ Set.range (cpToInf m) := by
  by_contra hall
  push_neg at hall
  have hall' : ∀ m : ℕ, ∃ x ∈ K, x ∉ Set.range (cpToInf m) :=
    fun m => Set.not_subset.mp (hall m)
  -- Construct strictly rising stages `s k` and points `a k ∈ K \ range (cpToInf (s k))`
  let step : (ℕ × CPInf) → (ℕ × CPInf) := fun p =>
    let m₁ := max (p.1 + 1) (Classical.choose (exists_stage_cpInf p.2))
    let x' := Classical.choose (hall' m₁)
    (m₁, x')
  let x₀ := Classical.choose (hall' 0)
  let seq : ℕ → ℕ × CPInf := Nat.rec (0, x₀) (fun _ p => step p)
  let a : ℕ → CPInf := fun k => (seq k).2
  let s : ℕ → ℕ := fun k => (seq k).1
  have ha_mem : ∀ k : ℕ, a k ∈ K := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hall' 0)).1
    | succ k => exact (Classical.choose_spec (hall' _)).1
  have ha_not : ∀ k : ℕ, a k ∉ Set.range (cpToInf (s k)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hall' 0)).2
    | succ k => exact (Classical.choose_spec (hall' _)).2
  have hs_lt : ∀ k : ℕ, s k < s (k + 1) := by
    intro k
    change (seq k).1 < max ((seq k).1 + 1) _
    omega
  have ha_in_next : ∀ k : ℕ, a k ∈ Set.range (cpToInf (s (k + 1))) := by
    intro k
    have h1 : a k ∈ Set.range (cpToInf (Classical.choose (exists_stage_cpInf (a k)))) :=
      Classical.choose_spec (exists_stage_cpInf (a k))
    exact range_cpToInf_mono (le_max_right ((seq k).1 + 1) _) h1
  have hs_ge : ∀ k : ℕ, k ≤ s k := by
    intro k
    induction k with
    | zero => exact le_refl 0
    | succ k ih => have := hs_lt k; omega
  have hs_mono : ∀ {j k : ℕ}, j ≤ k → s j ≤ s k := by
    intro j k hjk
    induction hjk with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (le_of_lt (hs_lt _))
  have ha_inj : Function.Injective a := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : a j ∈ Set.range (cpToInf (s k)) :=
        range_cpToInf_mono (hs_mono (Nat.succ_le_of_lt hlt)) (ha_in_next j)
      rw [hjk] at h1
      exact ha_not k h1
    · have h1 : a k ∈ Set.range (cpToInf (s j)) :=
        range_cpToInf_mono (hs_mono (Nat.succ_le_of_lt hgt)) (ha_in_next k)
      rw [← hjk] at h1
      exact ha_not j h1
  -- Every subset `T ⊆ Set.range a` is closed in `CPInf`
  have hsub_closed : ∀ T : Set CPInf, T ⊆ Set.range a → IsClosed T := by
    intro T hT
    rw [isClosed_cpInf_iff]
    intro m
    have hfin : (cpToInf m ⁻¹' T).Finite := by
      refine ((Set.finite_Iio (m + 1)).image a).preimage
        (Set.injOn_of_injective (cpToInf_injective m)) |>.subset ?_
      intro x hx
      rcases hT hx with ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      by_contra hge
      simp only [Set.mem_Iio, not_lt] at hge
      have hmk : m ≤ s k := le_trans (by omega : m ≤ k) (hs_ge k)
      have hmem : a k ∈ Set.range (cpToInf (s k)) :=
        range_cpToInf_mono hmk ⟨x, hk.symm⟩
      exact ha_not k hmem
    exact hfin.isClosed
  -- `Set.range a` is a closed subset of compact `K`, hence compact, yet admits an open cover with no finite subcover
  have hS_comp : IsCompact (Set.range a) :=
    hK.of_isClosed_subset (hsub_closed (Set.range a) Set.Subset.rfl) (by rintro _ ⟨k, rfl⟩; exact ha_mem k)
  let U : ℕ → Set CPInf := fun k => (Set.range a \ {a k})ᶜ
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k =>
    (hsub_closed (Set.range a \ {a k}) Set.diff_subset).isOpen_compl
  have hU_cov : Set.range a ⊆ ⋃ k : ℕ, U k := by
    rintro _ ⟨k, rfl⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    intro hmem
    exact hmem.2 rfl
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover U hU_open hU_cov
  -- Pick `N` larger than every element of `t`
  let N : ℕ := t.sup id + 1
  have hN_not : N ∉ t := by
    intro hmem
    have hle : N ≤ t.sup id := Finset.le_sup (f := id) hmem
    omega
  have haN_mem : a N ∈ ⋃ k ∈ t, U k := ht ⟨N, rfl⟩
  rcases Set.mem_iUnion₂.mp haN_mem with ⟨k, hk, hmem⟩
  apply hmem
  refine ⟨⟨N, rfl⟩, ?_⟩
  intro heq
  have hNk : N = k := ha_inj (Set.mem_singleton_iff.mp heq)
  exact hN_not (hNk ▸ hk)

/-- `StdSimplex r` is compact for every `r : ℕ`. -/
theorem compactSpace_stdSimplex (r : ℕ) : CompactSpace (StdSimplex r) := by
  rw [← isCompact_univ_iff]
  have hS : IsCompact { x : Fin (r + 1) → NNReal | ∑ i : Fin (r + 1), x i = 1 } := by
    refine (isCompact_univ_pi fun (_ : Fin (r + 1)) =>
        isCompact_Icc (a := (0 : NNReal)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    · intro x hx i _
      refine ⟨zero_le _, ?_⟩
      calc x i ≤ ∑ j : Fin (r + 1), x j :=
            Finset.single_le_sum (fun j _ => zero_le (x j)) (Finset.mem_univ i)
        _ = 1 := hx
  exact isCompact_iff_isCompact_univ.mp hS

/-- Every singular simplex `σ : Δ^r → CPInf` factors continuously through some `CPn m`. -/
theorem cpInf_simplex_factorization (r : ℕ) (σ : SingSimplex CPInf r) :
    ∃ (m : ℕ) (τ : SingSimplex (CPn m) r), (cpToInf m).comp τ = σ := by
  haveI : CompactSpace (StdSimplex r) := compactSpace_stdSimplex r
  have hK : IsCompact (Set.range σ) := isCompact_range σ.continuous
  obtain ⟨m, hm⟩ := compact_subset_range_cpToInf hK
  let τFun : StdSimplex r → CPn m := fun t => Classical.choose (hm ⟨t, rfl⟩)
  have hτ_eq : ∀ t : StdSimplex r, cpToInf m (τFun t) = σ t :=
    fun t => Classical.choose_spec (hm ⟨t, rfl⟩)
  have hτ_cont : Continuous τFun := by
    rw [(cpToInf_isClosedEmbedding m).isInducing.continuous_iff]
    have hfun : (cpToInf m) ∘ τFun = σ := funext hτ_eq
    rw [hfun]
    exact σ.continuous
  exact ⟨m, ⟨τFun, hτ_cont⟩, by ext t; exact hτ_eq t⟩

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model

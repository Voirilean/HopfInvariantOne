import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Small-Chains Equivalence for a Finite Open Family

For any topological space `X` and finite family of open sets `U : Fin d → Set X`,
proves that the canonical inclusion-induced map
`relFamilyToRelMap X U k : RelSingCohomology X (⋃ i, U i) k →ₗ[ZMod 2] RelFamilyCohomology X U k`
is bijective, using barycentric subdivision and the Lebesgue number lemma.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux

/-! ### Finite open cover Lebesgue number lemma for `subdivIter` -/

private lemma barySubdiv_small_fin_cover {d : ℕ} (n : ℕ) (V : Fin d → Set (StdSimplex n))
    (hV_open : ∀ i, IsOpen (V i)) (hcov : (Set.univ : Set (StdSimplex n)) ⊆ ⋃ i, V i) :
    ∃ k : ℕ, ∀ τ ∈ (subdivIter barySubdiv n k).support, ∃ i : Fin d, Set.range τ ⊆ V i := by
  cases n with
  | zero =>
      refine ⟨0, fun τ _ => ?_⟩
      have h0 : τ (stdVertex 0 0) ∈ ⋃ i, V i := hcov (Set.mem_univ _)
      rcases Set.mem_iUnion.mp h0 with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have huniq : ∀ t : StdSimplex 0, t = stdVertex 0 0 := by
        intro t
        apply Subtype.ext; funext j
        let j' : Fin 1 := j
        have hj : j' = 0 := Fin.ext (by omega)
        change t.1 j' = (stdVertex 0 0).1 j'
        rw [hj]
        have h1' : ∑ l : Fin 1, t.1 l = 1 := t.2
        have h2' : ∑ l : Fin 1, (stdVertex 0 0).1 l = 1 := (stdVertex 0 0).2
        simpa using h1'.trans h2'.symm
      rintro _ ⟨t, rfl⟩
      rwa [huniq t]
  | succ m =>
      haveI : CompactSpace (StdSimplex (m + 1)) := isCompact_stdSimplex (m + 1)
      obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV_open hcov
      have hr_lt : ((m + 1 : ℝ) / (m + 2)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hr_nn : (0 : ℝ) ≤ ((m + 1 : ℝ) / (m + 2)) := by positivity
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend δ hδpos
      have hpow_lt : ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) ^ k < δ := by
        have hcast : ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) = ((m + 1 : ℝ) / (m + 2)) := by
          push_cast; ring
        rw [hcast]
        have habs := hk k le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn k)] at habs
        exact habs
      refine ⟨k, fun τ hτ => ?_⟩
      rcases subdivIter_support_affine (m + 1) k τ hτ with ⟨w, rfl, hw⟩
      let x₀ : StdSimplex (m + 1) := affineSimplex w (stdVertex (m + 1) 0)
      obtain ⟨i, hi⟩ := hleb x₀ (Set.mem_univ x₀)
      refine ⟨i, ?_⟩
      have hrange : Set.range (affineSimplex w) ⊆ Metric.ball x₀ δ := by
        rintro _ ⟨t, rfl⟩
        rw [Metric.mem_ball]
        have hd_nn : 0 ≤ ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) ^ k := by positivity
        exact lt_of_le_of_lt (dist_affineSimplex_le w hd_nn hw t (stdVertex (m + 1) 0)) hpow_lt
      exact hrange.trans hi

/-! ### Generic chain-support preservation under `S_op`, `T_op`, `S_pow`, `D_iter` -/

private def ChainInProp {X : Type*} [TopologicalSpace X] {n : ℕ}
    (P : SingSimplex X n → Prop) (c : SingChain X n) : Prop :=
  ∀ σ ∈ c.support, P σ

private lemma chainInProp_zero {X : Type*} [TopologicalSpace X] {n : ℕ}
    (P : SingSimplex X n → Prop) : ChainInProp P (0 : SingChain X n) := by
  intro σ hσ; simp at hσ

private lemma chainInProp_add {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : SingSimplex X n → Prop} {c₁ c₂ : SingChain X n}
    (h₁ : ChainInProp P c₁) (h₂ : ChainInProp P c₂) : ChainInProp P (c₁ + c₂) := by
  classical
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

private lemma chainInProp_smul {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : SingSimplex X n → Prop} (r : ZMod 2) {c : SingChain X n}
    (h : ChainInProp P c) : ChainInProp P (r • c) :=
  fun σ hσ => h σ (Finsupp.support_smul hσ)

private lemma chainInProp_sum {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : SingSimplex X n → Prop} {ι : Type*} (s : Finset ι) (f : ι → SingChain X n)
    (hf : ∀ a ∈ s, ChainInProp P (f a)) : ChainInProp P (∑ a ∈ s, f a) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simpa using chainInProp_zero P
  · intro a s ha ih hf'
    rw [Finset.sum_insert ha]
    exact chainInProp_add (hf' a (Finset.mem_insert_self a s))
      (ih fun b hb => hf' b (Finset.mem_insert_of_mem hb))

private lemma chainInProp_S_op {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : ∀ {m}, SingSimplex X m → Prop}
    (hP : ∀ {m k} {σ : SingSimplex X k}, P σ → ∀ f : C(StdSimplex m, StdSimplex k), P (σ.comp f))
    {c : SingChain X n} (hc : ChainInProp (P (m := n)) c) :
    ChainInProp (P (m := n)) (S_op X n c) := by
  classical
  have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum, map_sum]
  refine chainInProp_sum _ _ fun σ hσ => ?_
  rw [map_smul]
  refine chainInProp_smul _ ?_
  rw [S_op_single]
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, _, rfl⟩
  exact hP (hc σ hσ) ρ

private lemma chainInProp_T_op {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : ∀ {m}, SingSimplex X m → Prop}
    (hP : ∀ {m k} {σ : SingSimplex X k}, P σ → ∀ f : C(StdSimplex m, StdSimplex k), P (σ.comp f))
    {c : SingChain X n} (hc : ChainInProp (P (m := n)) c) :
    ChainInProp (P (m := n + 1)) (T_op X n c) := by
  classical
  have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum, map_sum]
  refine chainInProp_sum _ _ fun σ hσ => ?_
  rw [map_smul]
  refine chainInProp_smul _ ?_
  rw [T_op_single]
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, _, rfl⟩
  exact hP (hc σ hσ) ρ

private lemma chainInProp_S_pow {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : ∀ {m}, SingSimplex X m → Prop}
    (hP : ∀ {m k} {σ : SingSimplex X k}, P σ → ∀ f : C(StdSimplex m, StdSimplex k), P (σ.comp f))
    (k : ℕ) {c : SingChain X n} (hc : ChainInProp (P (m := n)) c) :
    ChainInProp (P (m := n)) (S_pow X n k c) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact chainInProp_S_op hP ih

private lemma chainInProp_D_iter {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : ∀ {m}, SingSimplex X m → Prop}
    (hP : ∀ {m k} {σ : SingSimplex X k}, P σ → ∀ f : C(StdSimplex m, StdSimplex k), P (σ.comp f))
    (m : ℕ) {c : SingChain X n} (hc : ChainInProp (P (m := n)) c) :
    ChainInProp (P (m := n + 1)) (D_iter X n m c) := by
  induction m with
  | zero => exact chainInProp_zero _
  | succ m ih =>
      exact chainInProp_add ih (chainInProp_T_op hP (chainInProp_S_pow hP m hc))

private lemma chainInProp_D_iter_diff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {P : ∀ {m}, SingSimplex X m → Prop}
    (hP : ∀ {m k} {σ : SingSimplex X k}, P σ → ∀ f : C(StdSimplex m, StdSimplex k), P (σ.comp f))
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {c : SingChain X n}
    (hm₁ : ChainInProp (P (m := n)) (S_pow X n m₁ c)) :
    ChainInProp (P (m := n + 1)) (D_iter X n m₂ c + D_iter X n m₁ c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero =>
      simp only [add_zero]
      have h0 : D_iter X n m₁ c + D_iter X n m₁ c = 0 := by
        ext τ; simp only [Finsupp.add_apply, Finsupp.zero_apply]
        exact CharTwo.add_self_eq_zero _
      rw [h0]
      exact chainInProp_zero _
  | succ k ih =>
      have hstep :
          D_iter X n (m₁ + (k + 1)) c + D_iter X n m₁ c =
            (D_iter X n (m₁ + k) c + D_iter X n m₁ c) +
              T_op X n (S_pow X n (m₁ + k) c) := by
        change (D_iter X n (m₁ + k) c + T_op X n (S_pow X n (m₁ + k) c)) + D_iter X n m₁ c = _
        abel
      rw [hstep]
      refine chainInProp_add ih ?_
      refine chainInProp_T_op (P := P) hP ?_
      rw [S_pow_add]
      exact chainInProp_S_pow (P := P) hP k hm₁

/-! ### Family smallness, `subdivIdx`, `D_multi`, `rho_multi` -/

private def IsFamSmall {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) {n : ℕ} (σ : SingSimplex X n) : Prop :=
  ∃ i : Fin d, Set.range σ ⊆ U i

private lemma isFamSmall_comp {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) {m k : ℕ} {σ : SingSimplex X k}
    (hσ : IsFamSmall U σ) (f : C(StdSimplex m, StdSimplex k)) :
    IsFamSmall U (σ.comp f) := by
  rcases hσ with ⟨i, hi⟩
  exact ⟨i, fun _ ⟨t, ht⟩ => hi ⟨f t, ht⟩⟩

private lemma exists_famSmall_iter {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    (σ : SingSimplex X n) (hσ : Set.range σ ⊆ ⋃ i, U i) :
    ∃ k : ℕ, ChainInProp (IsFamSmall U) (S_pow X n k (Finsupp.single σ 1)) := by
  classical
  have hV_open : ∀ i : Fin d, IsOpen (σ ⁻¹' U i) := fun i => (hU i).preimage σ.continuous
  have hcov : (Set.univ : Set (StdSimplex n)) ⊆ ⋃ i : Fin d, σ ⁻¹' U i := by
    intro t _
    rcases Set.mem_iUnion.mp (hσ ⟨t, rfl⟩) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨k, hk⟩ := barySubdiv_small_fin_cover n (fun i => σ ⁻¹' U i) hV_open hcov
  refine ⟨k, ?_⟩
  rw [S_pow_single]
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
  rcases hk ρ hρ with ⟨i, hi⟩
  exact ⟨i, fun _ ⟨t, ht⟩ => ht ▸ hi ⟨t, rfl⟩⟩

private lemma isFamSmall_zero_of_subset_iUnion {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (σ : SingSimplex X 0) (hσ : Set.range σ ⊆ ⋃ i, U i) :
    IsFamSmall U σ := by
  rcases Set.mem_iUnion.mp (hσ ⟨stdVertex 0 0, rfl⟩) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have huniq : ∀ t : StdSimplex 0, t = stdVertex 0 0 := by
    intro t
    apply Subtype.ext; funext j
    let j' : Fin 1 := j
    have hj : j' = 0 := Fin.ext (by omega)
    change t.1 j' = (stdVertex 0 0).1 j'
    rw [hj]
    have h1' : ∑ l : Fin 1, t.1 l = 1 := t.2
    have h2' : ∑ l : Fin 1, (stdVertex 0 0).1 l = 1 := (stdVertex 0 0).2
    simpa using h1'.trans h2'.symm
  rintro _ ⟨t, rfl⟩
  rwa [huniq t]

private noncomputable def famSubdivIdx0 {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ} (σ : SingSimplex X n) : ℕ :=
  open Classical in
  if h : Set.range σ ⊆ ⋃ i, U i then
    if IsFamSmall U σ then 0 else Nat.find (exists_famSmall_iter U hU σ h)
  else 0

private lemma chainInProp_famSubdivIdx0 {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    (σ : SingSimplex X n) (hσ : Set.range σ ⊆ ⋃ i, U i) :
    ChainInProp (IsFamSmall U) (S_pow X n (famSubdivIdx0 U hU σ) (Finsupp.single σ 1)) := by
  open Classical in
  unfold famSubdivIdx0
  rw [dif_pos hσ]
  split_ifs with hs
  · intro τ hτ
    have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    rwa [heq]
  · exact Nat.find_spec (exists_famSmall_iter U hU σ hσ)

private noncomputable def famSubdivIdx {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∀ {n : ℕ}, SingSimplex X n → ℕ
  | 0, _ => 0
  | n + 1, σ =>
      max (famSubdivIdx0 U hU σ)
        (Finset.univ.sup (fun i : Fin (n + 2) => famSubdivIdx U hU (σ.comp (faceMap i))))

private lemma famSubdivIdx_face_le {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    (σ : SingSimplex X (n + 1)) (i : Fin (n + 2)) :
    famSubdivIdx U hU (σ.comp (faceMap i)) ≤ famSubdivIdx U hU σ :=
  le_trans (Finset.le_sup (f := fun j : Fin (n + 2) =>
      famSubdivIdx U hU (σ.comp (faceMap j))) (Finset.mem_univ i))
    (le_max_right _ _)

private lemma chainInProp_famSubdivIdx {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    (σ : SingSimplex X n) (hσ : Set.range σ ⊆ ⋃ i, U i) :
    ChainInProp (IsFamSmall U) (S_pow X n (famSubdivIdx U hU σ) (Finsupp.single σ 1)) := by
  cases n with
  | zero =>
      intro τ hτ
      have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [heq]
      exact isFamSmall_zero_of_subset_iUnion U σ hσ
  | succ n =>
      have hle : famSubdivIdx0 U hU σ ≤ famSubdivIdx U hU σ := le_max_left _ _
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, S_pow_add]
      exact chainInProp_S_pow (isFamSmall_comp U) k (chainInProp_famSubdivIdx0 U hU σ hσ)

private lemma famSubdivIdx_eq_zero_of_famSmall {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∀ {n : ℕ} {σ : SingSimplex X n}, IsFamSmall U σ → famSubdivIdx U hU σ = 0
  | 0, _, _ => rfl
  | n + 1, σ, hσ => by
      open Classical in
      change max (famSubdivIdx0 U hU σ)
          (Finset.univ.sup (fun i : Fin (n + 2) => famSubdivIdx U hU (σ.comp (faceMap i)))) = 0
      have h0 : famSubdivIdx0 U hU σ = 0 := by
        unfold famSubdivIdx0
        by_cases h1 : Set.range σ ⊆ ⋃ i, U i
        · rw [dif_pos h1, if_pos hσ]
        · rw [dif_neg h1]
      have hsup : Finset.univ.sup
          (fun i : Fin (n + 2) => famSubdivIdx U hU (σ.comp (faceMap i))) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun i _ => ?_
        rw [famSubdivIdx_eq_zero_of_famSmall U hU (isFamSmall_comp U hσ (faceMap i))]
      rw [h0, hsup]
      simp

private noncomputable def D_multi {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X (n + 1) :=
  Finsupp.linearCombination (ZMod 2)
    (fun σ : SingSimplex X n => D_iter X n (famSubdivIdx U hU σ) (Finsupp.single σ 1))

private noncomputable def rho_multi {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∀ n : ℕ, SingChain X n →ₗ[ZMod 2] SingChain X n
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.linearCombination (ZMod 2)
        (fun σ : SingSimplex X (n + 1) =>
          S_pow X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1) +
            D_iter X n (famSubdivIdx U hU σ) (boundary X n (Finsupp.single σ 1)) +
            D_multi U hU n (boundary X n (Finsupp.single σ 1)))

private lemma D_multi_zero {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (c : SingChain X 0) :
    D_multi U hU 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul]
      simp [D_multi, famSubdivIdx, D_iter]

private lemma D_multi_single_of_famSmall {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    {σ : SingSimplex X n} (hσ : IsFamSmall U σ) :
    D_multi U hU n (Finsupp.single σ 1) = 0 := by
  simp [D_multi, famSubdivIdx_eq_zero_of_famSmall U hU hσ, D_iter]

private lemma D_multi_single_subset {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    {A : Set X} {σ : SingSimplex X n} (hσ : Set.range σ ⊆ A) :
    ChainInProp (fun τ : SingSimplex X (n + 1) => Set.range τ ⊆ A)
      (D_multi U hU n (Finsupp.single σ 1)) := by
  simp only [D_multi, Finsupp.linearCombination_single, one_smul]
  refine chainInProp_D_iter (P := fun {m} (τ : SingSimplex X m) => Set.range τ ⊆ A)
    (fun hτ f _ ⟨t, ht⟩ => hτ ⟨f t, ht⟩) (famSubdivIdx U hU σ) ?_
  intro τ hτ
  have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  rwa [heq]

private lemma rho_multi_single_of_famSmall {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    {σ : SingSimplex X n} (hσ : IsFamSmall U σ) :
    rho_multi U hU n (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  cases n with
  | zero => rfl
  | succ n =>
      have hm : famSubdivIdx U hU σ = 0 := famSubdivIdx_eq_zero_of_famSmall U hU hσ
      have hD : D_multi U hU n (boundary X n (Finsupp.single σ 1)) = 0 := by
        rw [boundary_single, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        exact D_multi_single_of_famSmall U hU (isFamSmall_comp U hσ (faceMap i))
      simp only [rho_multi, Finsupp.linearCombination_single, one_smul, hm, S_pow, D_iter,
        LinearMap.id_apply, LinearMap.zero_apply, hD, add_zero]

private lemma boundary_D_multi_succ {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X (n + 1) (D_multi U hU (n + 1) c) + D_multi U hU n (boundary X n c) =
      c + rho_multi U hU (n + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc (boundary X (n + 1) (D_multi U hU (n + 1) c₁) +
              boundary X (n + 1) (D_multi U hU (n + 1) c₂)) +
            (D_multi U hU n (boundary X n c₁) + D_multi U hU n (boundary X n c₂))
          = (boundary X (n + 1) (D_multi U hU (n + 1) c₁) + D_multi U hU n (boundary X n c₁)) +
            (boundary X (n + 1) (D_multi U hU (n + 1) c₂) + D_multi U hU n (boundary X n c₂)) := by abel
        _ = (c₁ + rho_multi U hU (n + 1) c₁) + (c₂ + rho_multi U hU (n + 1) c₂) := by rw [h₁, h₂]
        _ = (c₁ + c₂) + (rho_multi U hU (n + 1) c₁ + rho_multi U hU (n + 1) c₂) := by abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
      congr 1
      have hD : D_multi U hU (n + 1) (Finsupp.single σ 1) =
          D_iter X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1) := by
        simp [D_multi]
      have hR : rho_multi U hU (n + 1) (Finsupp.single σ 1) =
          S_pow X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1) +
            D_iter X n (famSubdivIdx U hU σ) (boundary X n (Finsupp.single σ 1)) +
            D_multi U hU n (boundary X n (Finsupp.single σ 1)) := by
        simp [rho_multi]
      rw [hD, hR]
      have hiter := boundary_D_iter_succ X n (famSubdivIdx U hU σ) (Finsupp.single σ 1)
      ext τ
      have hiterτ := congrFun (congrArg DFunLike.coe hiter) τ
      simp only [Finsupp.add_apply] at hiterτ ⊢
      let a := (boundary X (n + 1) (D_iter X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1))) τ
      let b := (D_iter X n (famSubdivIdx U hU σ) (boundary X n (Finsupp.single σ 1))) τ
      let c := (Finsupp.single σ (1 : ZMod 2)) τ
      let dd := (S_pow X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1)) τ
      let e := (D_multi U hU n (boundary X n (Finsupp.single σ 1))) τ
      change a + e = c + (dd + b + e)
      have hab : a + b = c + dd := hiterτ
      have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
      calc a + e = (a + (b + b)) + e := by rw [hbb, add_zero]
        _ = (a + b) + b + e := by abel
        _ = (c + dd) + b + e := by rw [hab]
        _ = c + (dd + b + e) := by abel

private lemma boundary_rho_multi {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X n (rho_multi U hU (n + 1) c) = rho_multi U hU n (boundary X n c) := by
  have h1 := boundary_D_multi_succ U hU n c
  have hrho : rho_multi U hU (n + 1) c =
      c + boundary X (n + 1) (D_multi U hU (n + 1) c) + D_multi U hU n (boundary X n c) := by
    ext τ
    have h1τ := congrFun (congrArg DFunLike.coe h1) τ
    simp only [Finsupp.add_apply] at h1τ ⊢
    have hself : c τ + c τ = 0 := CharTwo.add_self_eq_zero _
    calc (rho_multi U hU (n + 1) c) τ
        = c τ + (c τ + (rho_multi U hU (n + 1) c) τ) := by rw [← add_assoc, hself, zero_add]
      _ = c τ + ((boundary X (n + 1) (D_multi U hU (n + 1) c)) τ +
            (D_multi U hU n (boundary X n c)) τ) := by rw [← h1τ]
      _ = _ := by abel
  rw [hrho, map_add, map_add, boundary_comp_boundary, add_zero]
  cases n with
  | zero =>
      rw [D_multi_zero, map_zero, add_zero]
      rfl
  | succ k =>
      have h2 := boundary_D_multi_succ U hU k (boundary X (k + 1) c)
      rw [boundary_comp_boundary, map_zero, add_zero] at h2
      rw [h2]
      ext τ
      simp only [Finsupp.add_apply]
      have hself : (boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ = 0 :=
        CharTwo.add_self_eq_zero _
      calc (boundary X (k + 1) c) τ + ((boundary X (k + 1) c) τ +
              (rho_multi U hU (k + 1) (boundary X (k + 1) c)) τ)
          = ((boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ) +
              (rho_multi U hU (k + 1) (boundary X (k + 1) c)) τ := by abel
        _ = (rho_multi U hU (k + 1) (boundary X (k + 1) c)) τ := by rw [hself, zero_add]

private lemma chainInProp_rho_multi_single {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) {n : ℕ}
    (σ : SingSimplex X n) (hσ : Set.range σ ⊆ ⋃ i, U i) :
    ChainInProp (IsFamSmall U) (rho_multi U hU n (Finsupp.single σ 1)) := by
  cases n with
  | zero =>
      intro τ hτ
      have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [heq]
      exact isFamSmall_zero_of_subset_iUnion U σ hσ
  | succ n =>
      have hR : rho_multi U hU (n + 1) (Finsupp.single σ 1) =
          S_pow X (n + 1) (famSubdivIdx U hU σ) (Finsupp.single σ 1) +
            (D_iter X n (famSubdivIdx U hU σ) (boundary X n (Finsupp.single σ 1)) +
              D_multi U hU n (boundary X n (Finsupp.single σ 1))) := by
        simp only [rho_multi, Finsupp.linearCombination_single, one_smul]
        abel
      rw [hR]
      refine chainInProp_add (chainInProp_famSubdivIdx U hU σ hσ) ?_
      rw [boundary_single, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine chainInProp_sum Finset.univ _ fun i _ => ?_
      have hDi : D_multi U hU n (Finsupp.single (σ.comp (faceMap i)) 1) =
          D_iter X n (famSubdivIdx U hU (σ.comp (faceMap i)))
            (Finsupp.single (σ.comp (faceMap i)) 1) := by
        simp [D_multi]
      rw [hDi]
      have hface : Set.range (σ.comp (faceMap i)) ⊆ ⋃ j, U j := by
        rintro _ ⟨t, rfl⟩; exact hσ ⟨faceMap i t, rfl⟩
      exact chainInProp_D_iter_diff (isFamSmall_comp U)
        (famSubdivIdx_face_le U hU σ i)
        (chainInProp_famSubdivIdx U hU (σ.comp (faceMap i)) hface)

/-! ### Cochain pairing and dual inverse to `relFamilyToRelMap` -/

private noncomputable def evalC {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) : SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun σ : SingSimplex X n => φ σ)

@[simp]
private lemma evalC_single {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalC φ (Finsupp.single σ 1) = φ σ := by
  simp [evalC]

private lemma evalC_add_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ ψ : SingCochain X n) (c : SingChain X n) :
    evalC (φ + ψ) c = evalC φ c + evalC ψ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, evalC_single, evalC_single, evalC_single,
        Pi.add_apply, smul_add]

private lemma evalC_smul_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : ZMod 2) (φ : SingCochain X n) (c : SingChain X n) :
    evalC (a • φ) c = a • evalC φ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, evalC_single, evalC_single, Pi.smul_apply]
      simp only [smul_eq_mul]; ring

private lemma evalC_eq_zero_of_support {X : Type*} [TopologicalSpace X] {n : ℕ}
    {φ : SingCochain X n} {c : SingChain X n}
    (h : ∀ σ ∈ c.support, φ σ = 0) : evalC φ c = 0 := by
  simp only [evalC, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [h σ hσ, smul_zero]

private lemma evalC_coboundary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalC (coboundary X n φ) c = evalC φ (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul]
      congr 1
      simp [coboundary, boundary_single, map_sum]

private noncomputable def multiInvCochain {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    RelFamilyCochain X U n →ₗ[ZMod 2] RelSingCochain X (⋃ i, U i) n where
  toFun ψ :=
    ⟨fun σ => evalC ψ.1 (rho_multi U hU n (Finsupp.single σ 1)), fun σ hσ => by
      refine evalC_eq_zero_of_support fun τ hτ => ?_
      rcases chainInProp_rho_multi_single U hU σ hσ τ hτ with ⟨i, hi⟩
      exact ψ.2 i τ hi⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; ext σ
    exact evalC_add_left ψ₁.1 ψ₂.1 _
  map_smul' r ψ := by
    apply Subtype.ext; ext σ
    exact evalC_smul_left r ψ.1 _

private lemma relCoboundary_multiInvCochain {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) (ψ : RelFamilyCochain X U n) :
    relCoboundary X (⋃ i, U i) n (multiInvCochain U hU n ψ) =
      multiInvCochain U hU (n + 1) (relFamilyCoboundary X U n ψ) := by
  apply Subtype.ext; ext σ
  change ∑ i : Fin (n + 2),
      evalC ψ.1 (rho_multi U hU n (Finsupp.single (σ.comp (faceMap i)) 1)) =
    evalC (coboundary X n ψ.1) (rho_multi U hU (n + 1) (Finsupp.single σ 1))
  rw [← map_sum, ← map_sum, ← boundary_single, ← boundary_rho_multi, evalC_coboundary]

private noncomputable def D_dual_rel {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    RelSingCochain X (⋃ i, U i) (n + 1) →ₗ[ZMod 2] RelSingCochain X (⋃ i, U i) n where
  toFun φ :=
    ⟨fun σ => evalC φ.1 (D_multi U hU n (Finsupp.single σ 1)), fun σ hσ => by
      refine evalC_eq_zero_of_support fun τ hτ => ?_
      exact φ.2 τ (D_multi_single_subset U hU hσ τ hτ)⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; ext σ; exact evalC_add_left φ₁.1 φ₂.1 _
  map_smul' r φ := by
    apply Subtype.ext; ext σ; exact evalC_smul_left r φ.1 _

private noncomputable def D_dual_fam {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    RelFamilyCochain X U (n + 1) →ₗ[ZMod 2] RelFamilyCochain X U n where
  toFun ψ :=
    ⟨fun σ => evalC ψ.1 (D_multi U hU n (Finsupp.single σ 1)), fun i σ hσ => by
      dsimp only
      rw [D_multi_single_of_famSmall U hU ⟨i, hσ⟩, map_zero]⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; ext σ; exact evalC_add_left ψ₁.1 ψ₂.1 _
  map_smul' r ψ := by
    apply Subtype.ext; ext σ; exact evalC_smul_left r ψ.1 _

private noncomputable def multiInvCohomology {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∀ k : ℕ, RelFamilyCohomology X U k →ₗ[ZMod 2] RelSingCohomology X (⋃ i, U i) k
  | 0 =>
      { toFun := fun ψ => ⟨multiInvCochain U hU 0 ψ.1, by
          change relCoboundary X (⋃ i, U i) 0 (multiInvCochain U hU 0 ψ.1) = 0
          rw [relCoboundary_multiInvCochain, ψ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
  | k + 1 =>
      Submodule.liftQ (LinearMap.range (relFamilyCoboundaryToKer X U k))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X (⋃ i, U i) k))).comp
          ({ toFun := fun ψ => ⟨multiInvCochain U hU (k + 1) ψ.1, by
              change relCoboundary X (⋃ i, U i) (k + 1) (multiInvCochain U hU (k + 1) ψ.1) = 0
              rw [relCoboundary_multiInvCochain, ψ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
             map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ } :
            LinearMap.ker (relFamilyCoboundary X U (k + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relCoboundary X (⋃ i, U i) (k + 1))))
        (by
          rintro x ⟨β, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨multiInvCochain U hU k β, ?_⟩
          apply Subtype.ext
          exact relCoboundary_multiInvCochain U hU k β)

/-- Main theorem: for any finite family of open sets `U : Fin d → Set X`,
`relFamilyToRelMap X U k` is bijective. -/
theorem relFamilyToRelMap_bijective {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) (hU : ∀ i, IsOpen (U i)) (k : ℕ) :
    Function.Bijective (relFamilyToRelMap X U k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨multiInvCohomology U hU k, ?_, ?_⟩
  · intro x
    cases k with
    | zero =>
        apply Subtype.ext; apply Subtype.ext; ext σ
        change evalC x.1.1 (Finsupp.single σ 1) = x.1.1 σ
        exact evalC_single x.1.1 σ
    | succ n =>
        induction x using Submodule.Quotient.induction_on with
        | _ φ =>
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
            rw [Submodule.Quotient.eq]
            refine ⟨D_dual_rel U hU n φ.1, ?_⟩
            apply Subtype.ext; apply Subtype.ext; ext σ
            have hcoc : coboundary X (n + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
            have hhom := congrArg (evalC φ.1.1) (boundary_D_multi_succ U hU n (Finsupp.single σ 1))
            rw [map_add, map_add, ← evalC_coboundary, hcoc,
              show evalC (0 : SingCochain X (n + 2)) _ = 0 from evalC_eq_zero_of_support (fun _ _ => rfl),
              zero_add, evalC_single, boundary_single, map_sum, map_sum] at hhom
            change (∑ i : Fin (n + 2), evalC φ.1.1 (D_multi U hU n (Finsupp.single (σ.comp (faceMap i)) 1))) =
              evalC φ.1.1 (rho_multi U hU (n + 1) (Finsupp.single σ 1)) - φ.1.1 σ
            rw [CharTwo.sub_eq_add]
            exact hhom.trans (add_comm _ _)
  · intro y
    cases k with
    | zero =>
        apply Subtype.ext; apply Subtype.ext; ext σ
        change evalC y.1.1 (Finsupp.single σ 1) = y.1.1 σ
        exact evalC_single y.1.1 σ
    | succ n =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
            rw [Submodule.Quotient.eq]
            refine ⟨D_dual_fam U hU n ψ.1, ?_⟩
            apply Subtype.ext; apply Subtype.ext; ext σ
            have hcoc : coboundary X (n + 1) ψ.1.1 = 0 := congrArg Subtype.val ψ.2
            have hhom := congrArg (evalC ψ.1.1) (boundary_D_multi_succ U hU n (Finsupp.single σ 1))
            rw [map_add, map_add, ← evalC_coboundary, hcoc,
              show evalC (0 : SingCochain X (n + 2)) _ = 0 from evalC_eq_zero_of_support (fun _ _ => rfl),
              zero_add, evalC_single, boundary_single, map_sum, map_sum] at hhom
            change (∑ i : Fin (n + 2), evalC ψ.1.1 (D_multi U hU n (Finsupp.single (σ.comp (faceMap i)) 1))) =
              evalC ψ.1.1 (rho_multi U hU (n + 1) (Finsupp.single σ 1)) - ψ.1.1 σ
            rw [CharTwo.sub_eq_add]
            exact hhom.trans (add_comm _ _)

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall

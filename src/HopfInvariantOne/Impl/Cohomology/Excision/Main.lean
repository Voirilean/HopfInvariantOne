import HopfInvariantOne.Impl.Cohomology.Excision.Small

namespace HopfInvariantOne.Impl.Cohomology.Excision

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

/-! ### Natural Subdivision `S`, Homotopy `T`, and Iterated Homotopy `D_m` -/

noncomputable def S_op (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X n :=
  subdivOp barySubdiv X n

noncomputable def T_op (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X (n + 1) :=
  Finsupp.linearCombination (ZMod 2)
    (fun σ : SingSimplex X n => mapChain σ (n + 1) (baryHomotopy n))

@[simp]
theorem S_op_single (X : Type*) [TopologicalSpace X] (n : ℕ) (σ : SingSimplex X n) :
    S_op X n (Finsupp.single σ 1) = mapChain σ n (barySubdiv n) := by
  simp [S_op, subdivOp]

@[simp]
theorem T_op_single (X : Type*) [TopologicalSpace X] (n : ℕ) (σ : SingSimplex X n) :
    T_op X n (Finsupp.single σ 1) = mapChain σ (n + 1) (baryHomotopy n) := by
  simp [T_op]

theorem mapChain_S_op {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X n) :
    mapChain f n (S_op X n c) = S_op Y n (mapChain f n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp [S_op_single, mapChain_comp]

theorem boundary_S_op (X : Type*) [TopologicalSpace X] (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X n (S_op X (n + 1) c) = S_op X n (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [S_op_single, ← mapChain_boundary, boundary_barySubdiv, map_sum, boundary_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S_op_single, mapChain_comp]

theorem boundary_T_op_zero (X : Type*) [TopologicalSpace X] (c : SingChain X 0) :
    boundary X 0 (T_op X 0 c) = c + S_op X 0 c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]; abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, ← smul_add]
      congr 1
      rw [T_op_single, ← mapChain_boundary, boundary_baryHomotopy_zero, map_add, mapChain_single,
        S_op_single]
      simp

theorem boundary_T_op_succ (X : Type*) [TopologicalSpace X] (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X (n + 1) (T_op X (n + 1) c) + T_op X n (boundary X n c) = c + S_op X (n + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc (boundary X (n + 1) (T_op X (n + 1) c₁) + boundary X (n + 1) (T_op X (n + 1) c₂)) +
              (T_op X n (boundary X n c₁) + T_op X n (boundary X n c₂))
          = (boundary X (n + 1) (T_op X (n + 1) c₁) + T_op X n (boundary X n c₁)) +
              (boundary X (n + 1) (T_op X (n + 1) c₂) + T_op X n (boundary X n c₂)) := by abel
        _ = (c₁ + S_op X (n + 1) c₁) + (c₂ + S_op X (n + 1) c₂) := by rw [h₁, h₂]
        _ = (c₁ + c₂) + (S_op X (n + 1) c₁ + S_op X (n + 1) c₂) := by abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
      congr 1
      have h := congrArg (mapChain σ (n + 1)) (boundary_baryHomotopy_succ n)
      simp only [map_add, map_sum, mapChain_boundary, mapChain_comp, mapChain_single,
        ContinuousMap.comp_id] at h
      rw [T_op_single, boundary_single, map_sum, S_op_single]
      simpa [T_op_single] using h

noncomputable def S_pow (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ℕ → SingChain X n →ₗ[ZMod 2] SingChain X n
  | 0 => LinearMap.id
  | k + 1 => (S_op X n).comp (S_pow X n k)

theorem S_pow_single (X : Type*) [TopologicalSpace X] (n : ℕ) (k : ℕ) (σ : SingSimplex X n) :
    S_pow X n k (Finsupp.single σ 1) = mapChain σ n (subdivIter barySubdiv n k) := by
  induction k with
  | zero =>
      simp [S_pow, subdivIter]
  | succ k ih =>
      change S_op X n (S_pow X n k (Finsupp.single σ 1)) = _
      rw [ih, ← mapChain_S_op]
      rfl

theorem S_pow_add (X : Type*) [TopologicalSpace X] (n : ℕ) (a b : ℕ) (c : SingChain X n) :
    S_pow X n (a + b) c = S_pow X n b (S_pow X n a c) := by
  induction b with
  | zero => simp [S_pow]
  | succ b ih =>
      change S_op X n (S_pow X n (a + b) c) = S_op X n (S_pow X n b (S_pow X n a c))
      rw [ih]

theorem boundary_S_pow (X : Type*) [TopologicalSpace X] (n : ℕ) (k : ℕ)
    (c : SingChain X (n + 1)) :
    boundary X n (S_pow X (n + 1) k c) = S_pow X n k (boundary X n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change boundary X n (S_op X (n + 1) (S_pow X (n + 1) k c)) =
        S_op X n (S_pow X n k (boundary X n c))
      rw [boundary_S_op, ih]

noncomputable def D_iter (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ℕ → SingChain X n →ₗ[ZMod 2] SingChain X (n + 1)
  | 0 => 0
  | m + 1 => D_iter X n m + (T_op X n).comp (S_pow X n m)

theorem boundary_D_iter_succ (X : Type*) [TopologicalSpace X] (n : ℕ) (m : ℕ)
    (c : SingChain X (n + 1)) :
    boundary X (n + 1) (D_iter X (n + 1) m c) + D_iter X n m (boundary X n c) =
      c + S_pow X (n + 1) m c := by
  induction m with
  | zero =>
      simp only [D_iter, S_pow, LinearMap.zero_apply, LinearMap.id_apply, map_zero, add_zero]
      ext τ
      simp only [Finsupp.zero_apply, Finsupp.add_apply]
      exact (CharTwo.add_self_eq_zero _).symm
  | succ m ih =>
      change boundary X (n + 1) (D_iter X (n + 1) m c + T_op X (n + 1) (S_pow X (n + 1) m c)) +
          (D_iter X n m (boundary X n c) + T_op X n (S_pow X n m (boundary X n c))) =
        c + S_op X (n + 1) (S_pow X (n + 1) m c)
      rw [map_add, ← boundary_S_pow]
      have hT := boundary_T_op_succ X n (S_pow X (n + 1) m c)
      calc (boundary X (n + 1) (D_iter X (n + 1) m c) +
              boundary X (n + 1) (T_op X (n + 1) (S_pow X (n + 1) m c))) +
            (D_iter X n m (boundary X n c) +
              T_op X n (boundary X n (S_pow X (n + 1) m c)))
          = (boundary X (n + 1) (D_iter X (n + 1) m c) + D_iter X n m (boundary X n c)) +
            (boundary X (n + 1) (T_op X (n + 1) (S_pow X (n + 1) m c)) +
              T_op X n (boundary X n (S_pow X (n + 1) m c))) := by abel
        _ = (c + S_pow X (n + 1) m c) +
            (S_pow X (n + 1) m c + S_op X (n + 1) (S_pow X (n + 1) m c)) := by rw [ih, hT]
        _ = c + S_op X (n + 1) (S_pow X (n + 1) m c) := by
            ext τ
            simp only [Finsupp.add_apply]
            have hself : (S_pow X (n + 1) m c) τ + (S_pow X (n + 1) m c) τ = 0 :=
              CharTwo.add_self_eq_zero _
            calc _ = c τ + ((S_pow X (n + 1) m c) τ + (S_pow X (n + 1) m c) τ) +
                      (S_op X (n + 1) (S_pow X (n + 1) m c)) τ := by abel
              _ = c τ + (S_op X (n + 1) (S_pow X (n + 1) m c)) τ := by rw [hself, add_zero]

/-! ### Locality and Small Chains -/

def IsSmallSimplex {X : Type*} [TopologicalSpace X] (U A : Set X) {n : ℕ}
    (σ : SingSimplex X n) : Prop :=
  Set.range σ ⊆ A ∨ Set.range σ ⊆ Uᶜ

def IsSmallChain {X : Type*} [TopologicalSpace X] (U A : Set X) {n : ℕ}
    (c : SingChain X n) : Prop :=
  ∀ σ ∈ c.support, IsSmallSimplex U A σ

private lemma isSmallSimplex_comp {X : Type*} [TopologicalSpace X] {U A : Set X} {n m : ℕ}
    {σ : SingSimplex X n} (hσ : IsSmallSimplex U A σ) (f : C(StdSimplex m, StdSimplex n)) :
    IsSmallSimplex U A (σ.comp f) := by
  rcases hσ with hA | hU
  · left; rintro _ ⟨t, rfl⟩; exact hA ⟨f t, rfl⟩
  · right; rintro _ ⟨t, rfl⟩; exact hU ⟨f t, rfl⟩

private lemma isSmallChain_zero {X : Type*} [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    IsSmallChain U A (0 : SingChain X n) := by
  intro σ hσ; simp at hσ

private lemma isSmallChain_add {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    {c₁ c₂ : SingChain X n} (h₁ : IsSmallChain U A c₁) (h₂ : IsSmallChain U A c₂) :
    IsSmallChain U A (c₁ + c₂) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

private lemma isSmallChain_smul {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    (r : ZMod 2) {c : SingChain X n} (hc : IsSmallChain U A c) :
    IsSmallChain U A (r • c) :=
  fun σ hσ => hc σ (Finsupp.support_smul hσ)

private lemma isSmallChain_sum {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SingChain X n)
    (hf : ∀ i ∈ s, IsSmallChain U A (f i)) :
    IsSmallChain U A (∑ i ∈ s, f i) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hσ) with ⟨i, hi, hσi⟩
  exact hf i hi σ hσi

private lemma isSmallChain_mapChain_of_small {X : Type*} [TopologicalSpace X]
    {U A : Set X} {n m : ℕ} {σ : SingSimplex X n} (hσ : IsSmallSimplex U A σ)
    (c : SingChain (StdSimplex n) m) :
    IsSmallChain U A (mapChain σ m c) := by
  open Classical in
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, _, rfl⟩
  exact isSmallSimplex_comp hσ ρ

private lemma isSmallChain_S_op {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsSmallChain U A c) :
    IsSmallChain U A (S_op X n c) := by
  open Classical in
  have hdef : S_op X n c = c.sum (fun σ r => r • mapChain σ n (barySubdiv n)) := by
    simp [S_op, subdivOp, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isSmallChain_sum c.support _ fun σ hσ =>
    isSmallChain_smul _ (isSmallChain_mapChain_of_small (hc σ hσ) (barySubdiv n))

private lemma isSmallChain_S_pow {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    (k : ℕ) {c : SingChain X n} (hc : IsSmallChain U A c) :
    IsSmallChain U A (S_pow X n k c) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact isSmallChain_S_op ih

private lemma isSmallChain_T_op {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsSmallChain U A c) :
    IsSmallChain U A (T_op X n c) := by
  open Classical in
  have hdef : T_op X n c = c.sum (fun σ r => r • mapChain σ (n + 1) (baryHomotopy n)) := by
    simp [T_op, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isSmallChain_sum c.support _ fun σ hσ =>
    isSmallChain_smul _ (isSmallChain_mapChain_of_small (hc σ hσ) (baryHomotopy n))

private lemma isSmallChain_D_iter_diff {X : Type*} [TopologicalSpace X] {U A : Set X} {n : ℕ}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {c : SingChain X n}
    (hm₁ : IsSmallChain U A (S_pow X n m₁ c)) :
    IsSmallChain U A (D_iter X n m₂ c + D_iter X n m₁ c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero =>
      simp only [add_zero]
      have h0 : D_iter X n m₁ c + D_iter X n m₁ c = 0 := by
        ext τ; simp only [Finsupp.add_apply, Finsupp.zero_apply]
        exact CharTwo.add_self_eq_zero _
      rw [h0]
      exact isSmallChain_zero U A (n + 1)
  | succ k ih =>
      have hstep :
          D_iter X n (m₁ + (k + 1)) c + D_iter X n m₁ c =
            (D_iter X n (m₁ + k) c + D_iter X n m₁ c) +
              T_op X n (S_pow X n (m₁ + k) c) := by
        change (D_iter X n (m₁ + k) c + T_op X n (S_pow X n (m₁ + k) c)) + D_iter X n m₁ c = _
        abel
      rw [hstep]
      refine isSmallChain_add ih ?_
      apply isSmallChain_T_op
      rw [S_pow_add]
      exact isSmallChain_S_pow k hm₁

/-! ### Subdivision Index `subdivIdx`, Homotopy `D_exc`, and Projection `rho_exc` -/

private lemma exists_small_iter {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ} (σ : SingSimplex X n) :
    ∃ k : ℕ, IsSmallChain U A (S_pow X n k (Finsupp.single σ 1)) := by
  open Classical in
  have hV₁ : IsOpen (σ ⁻¹' interior A) := isOpen_interior.preimage σ.continuous
  have hV₂ : IsOpen (σ ⁻¹' (closure U)ᶜ) := isClosed_closure.isOpen_compl.preimage σ.continuous
  have hcov : σ ⁻¹' interior A ∪ σ ⁻¹' (closure U)ᶜ = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases ht : σ t ∈ closure U
    · exact Or.inl (hUA ht)
    · exact Or.inr ht
  obtain ⟨k, hk⟩ := barySubdiv_small_cover n _ _ hV₁ hV₂ hcov
  refine ⟨k, ?_⟩
  rw [S_pow_single]
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
  rcases hk ρ hρ with h1 | h2
  · left
    rintro _ ⟨t, rfl⟩
    exact interior_subset (h1 ⟨t, rfl⟩)
  · right
    rintro _ ⟨t, rfl⟩
    have hnc : σ (ρ t) ∉ closure U := h2 ⟨t, rfl⟩
    exact fun hU => hnc (subset_closure hU)

private lemma isSmallSimplex_zero {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (σ : SingSimplex X 0) :
    IsSmallSimplex U A σ := by
  have huniq : ∀ t : StdSimplex 0, t = stdVertex 0 0 := by
    intro t
    apply Subtype.ext; funext i
    let i' : Fin 1 := i
    have hi : i' = 0 := Fin.ext (by omega)
    change t.1 i' = (stdVertex 0 0).1 i'
    rw [hi]
    have h1' : ∑ j : Fin 1, t.1 j = 1 := t.2
    have h2' : ∑ j : Fin 1, (stdVertex 0 0).1 j = 1 := (stdVertex 0 0).2
    simpa using h1'.trans h2'.symm
  by_cases h : σ (stdVertex 0 0) ∈ closure U
  · left
    rintro _ ⟨t, rfl⟩
    rw [huniq t]
    exact interior_subset (hUA h)
  · right
    rintro _ ⟨t, rfl⟩
    rw [huniq t]
    exact fun hU => h (subset_closure hU)

private noncomputable def subdivIdx0 {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ} (σ : SingSimplex X n) : ℕ :=
  open Classical in
  if IsSmallSimplex U A σ then 0 else Nat.find (exists_small_iter U A hUA σ)

private lemma isSmallChain_subdivIdx0 {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ} (σ : SingSimplex X n) :
    IsSmallChain U A (S_pow X n (subdivIdx0 U A hUA σ) (Finsupp.single σ 1)) := by
  open Classical in
  unfold subdivIdx0
  split_ifs with h
  · intro τ hτ
    have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    rwa [heq]
  · exact Nat.find_spec (exists_small_iter U A hUA σ)

private noncomputable def subdivIdx {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) :
    ∀ {n : ℕ}, SingSimplex X n → ℕ
  | 0, _ => 0
  | n + 1, σ =>
      max (subdivIdx0 U A hUA σ)
        (Finset.univ.sup (fun i : Fin (n + 2) => subdivIdx U A hUA (σ.comp (faceMap i))))

private lemma subdivIdx_face_le {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ}
    (σ : SingSimplex X (n + 1)) (i : Fin (n + 2)) :
    subdivIdx U A hUA (σ.comp (faceMap i)) ≤ subdivIdx U A hUA σ := by
  exact le_trans (Finset.le_sup (f := fun j : Fin (n + 2) =>
      subdivIdx U A hUA (σ.comp (faceMap j))) (Finset.mem_univ i))
    (le_max_right _ _)

private lemma isSmallChain_subdivIdx {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ} (σ : SingSimplex X n) :
    IsSmallChain U A (S_pow X n (subdivIdx U A hUA σ) (Finsupp.single σ 1)) := by
  cases n with
  | zero =>
      intro τ hτ
      have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [heq]
      exact isSmallSimplex_zero U A hUA σ
  | succ n =>
      have hle : subdivIdx0 U A hUA σ ≤ subdivIdx U A hUA σ := le_max_left _ _
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, S_pow_add]
      exact isSmallChain_S_pow k (isSmallChain_subdivIdx0 U A hUA σ)

private lemma subdivIdx_eq_zero_of_small {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) :
    ∀ {n : ℕ} {σ : SingSimplex X n}, IsSmallSimplex U A σ → subdivIdx U A hUA σ = 0
  | 0, _, _ => rfl
  | n + 1, σ, hσ => by
      open Classical in
      change max (subdivIdx0 U A hUA σ)
          (Finset.univ.sup (fun i : Fin (n + 2) => subdivIdx U A hUA (σ.comp (faceMap i)))) = 0
      have h0 : subdivIdx0 U A hUA σ = 0 := if_pos hσ
      have hsup : Finset.univ.sup (fun i : Fin (n + 2) => subdivIdx U A hUA (σ.comp (faceMap i))) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun i _ => ?_
        rw [subdivIdx_eq_zero_of_small U A hUA (isSmallSimplex_comp hσ (faceMap i))]
      rw [h0, hsup]
      simp

private noncomputable def D_exc {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X (n + 1) :=
  Finsupp.linearCombination (ZMod 2)
    (fun σ : SingSimplex X n => D_iter X n (subdivIdx U A hUA σ) (Finsupp.single σ 1))

private noncomputable def rho_exc {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) :
    ∀ n : ℕ, SingChain X n →ₗ[ZMod 2] SingChain X n
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.linearCombination (ZMod 2)
        (fun σ : SingSimplex X (n + 1) =>
          S_pow X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1) +
            D_iter X n (subdivIdx U A hUA σ) (boundary X n (Finsupp.single σ 1)) +
            D_exc U A hUA n (boundary X n (Finsupp.single σ 1)))

private lemma D_exc_zero {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (c : SingChain X 0) :
    D_exc U A hUA 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul]
      simp [D_exc, subdivIdx, D_iter]

private lemma D_exc_single_of_small {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ}
    {σ : SingSimplex X n} (hσ : IsSmallSimplex U A σ) :
    D_exc U A hUA n (Finsupp.single σ 1) = 0 := by
  simp [D_exc, subdivIdx_eq_zero_of_small U A hUA hσ, D_iter]

private lemma rho_exc_single_of_small {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) {n : ℕ}
    {σ : SingSimplex X n} (hσ : IsSmallSimplex U A σ) :
    rho_exc U A hUA n (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  cases n with
  | zero => rfl
  | succ n =>
      have hm : subdivIdx U A hUA σ = 0 := subdivIdx_eq_zero_of_small U A hUA hσ
      have hD : D_exc U A hUA n (boundary X n (Finsupp.single σ 1)) = 0 := by
        rw [boundary_single, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        exact D_exc_single_of_small U A hUA (isSmallSimplex_comp hσ (faceMap i))
      simp only [rho_exc, Finsupp.linearCombination_single, one_smul, hm, S_pow, D_iter,
        LinearMap.id_apply, LinearMap.zero_apply, hD, add_zero]

private lemma boundary_D_exc_succ {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X (n + 1) (D_exc U A hUA (n + 1) c) + D_exc U A hUA n (boundary X n c) =
      c + rho_exc U A hUA (n + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc (boundary X (n + 1) (D_exc U A hUA (n + 1) c₁) +
              boundary X (n + 1) (D_exc U A hUA (n + 1) c₂)) +
            (D_exc U A hUA n (boundary X n c₁) + D_exc U A hUA n (boundary X n c₂))
          = (boundary X (n + 1) (D_exc U A hUA (n + 1) c₁) + D_exc U A hUA n (boundary X n c₁)) +
            (boundary X (n + 1) (D_exc U A hUA (n + 1) c₂) + D_exc U A hUA n (boundary X n c₂)) := by abel
        _ = (c₁ + rho_exc U A hUA (n + 1) c₁) + (c₂ + rho_exc U A hUA (n + 1) c₂) := by rw [h₁, h₂]
        _ = (c₁ + c₂) + (rho_exc U A hUA (n + 1) c₁ + rho_exc U A hUA (n + 1) c₂) := by abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
      congr 1
      have hD : D_exc U A hUA (n + 1) (Finsupp.single σ 1) =
          D_iter X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1) := by
        simp [D_exc]
      have hR : rho_exc U A hUA (n + 1) (Finsupp.single σ 1) =
          S_pow X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1) +
            D_iter X n (subdivIdx U A hUA σ) (boundary X n (Finsupp.single σ 1)) +
            D_exc U A hUA n (boundary X n (Finsupp.single σ 1)) := by
        simp [rho_exc]
      rw [hD, hR]
      have hiter := boundary_D_iter_succ X n (subdivIdx U A hUA σ) (Finsupp.single σ 1)
      ext τ
      have hiterτ := congrFun (congrArg DFunLike.coe hiter) τ
      simp only [Finsupp.add_apply] at hiterτ ⊢
      let a := (boundary X (n + 1) (D_iter X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1))) τ
      let b := (D_iter X n (subdivIdx U A hUA σ) (boundary X n (Finsupp.single σ 1))) τ
      let c := (Finsupp.single σ (1 : ZMod 2)) τ
      let d := (S_pow X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1)) τ
      let e := (D_exc U A hUA n (boundary X n (Finsupp.single σ 1))) τ
      change a + e = c + (d + b + e)
      have hab : a + b = c + d := hiterτ
      have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
      calc a + e = (a + (b + b)) + e := by rw [hbb, add_zero]
        _ = (a + b) + b + e := by abel
        _ = (c + d) + b + e := by rw [hab]
        _ = c + (d + b + e) := by abel

private lemma boundary_rho_exc {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X n (rho_exc U A hUA (n + 1) c) = rho_exc U A hUA n (boundary X n c) := by
  have h1 := boundary_D_exc_succ U A hUA n c
  have hrho : rho_exc U A hUA (n + 1) c =
      c + boundary X (n + 1) (D_exc U A hUA (n + 1) c) + D_exc U A hUA n (boundary X n c) := by
    ext τ
    have h1τ := congrFun (congrArg DFunLike.coe h1) τ
    simp only [Finsupp.add_apply] at h1τ ⊢
    have hself : c τ + c τ = 0 := CharTwo.add_self_eq_zero _
    calc (rho_exc U A hUA (n + 1) c) τ
        = c τ + (c τ + (rho_exc U A hUA (n + 1) c) τ) := by rw [← add_assoc, hself, zero_add]
      _ = c τ + ((boundary X (n + 1) (D_exc U A hUA (n + 1) c)) τ +
            (D_exc U A hUA n (boundary X n c)) τ) := by rw [← h1τ]
      _ = _ := by abel
  rw [hrho, map_add, map_add, boundary_comp_boundary, add_zero]
  cases n with
  | zero =>
      rw [D_exc_zero, map_zero, add_zero]
      rfl
  | succ k =>
      have h2 := boundary_D_exc_succ U A hUA k (boundary X (k + 1) c)
      rw [boundary_comp_boundary, map_zero, add_zero] at h2
      rw [h2]
      ext τ
      simp only [Finsupp.add_apply]
      have hself : (boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ = 0 :=
        CharTwo.add_self_eq_zero _
      calc (boundary X (k + 1) c) τ + ((boundary X (k + 1) c) τ +
              (rho_exc U A hUA (k + 1) (boundary X (k + 1) c)) τ)
          = ((boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ) +
              (rho_exc U A hUA (k + 1) (boundary X (k + 1) c)) τ := by abel
        _ = (rho_exc U A hUA (k + 1) (boundary X (k + 1) c)) τ := by rw [hself, zero_add]

private lemma isSmallChain_rho_exc {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) (c : SingChain X n) :
    IsSmallChain U A (rho_exc U A hUA n c) := by
  cases n with
  | zero =>
      intro σ _
      exact isSmallSimplex_zero U A hUA σ
  | succ n =>
      induction c using Finsupp.induction_linear with
      | h0 => simpa using isSmallChain_zero U A (n + 1)
      | hadd c₁ c₂ h₁ h₂ =>
          rw [map_add]
          exact isSmallChain_add h₁ h₂
      | hsingle σ r =>
          have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
            simp [Finsupp.smul_single]
          rw [h1, map_smul]
          apply isSmallChain_smul
          have hR : rho_exc U A hUA (n + 1) (Finsupp.single σ 1) =
              S_pow X (n + 1) (subdivIdx U A hUA σ) (Finsupp.single σ 1) +
                (D_iter X n (subdivIdx U A hUA σ) (boundary X n (Finsupp.single σ 1)) +
                  D_exc U A hUA n (boundary X n (Finsupp.single σ 1))) := by
            simp only [rho_exc, Finsupp.linearCombination_single, one_smul]
            abel
          rw [hR]
          refine isSmallChain_add (isSmallChain_subdivIdx U A hUA σ) ?_
          rw [boundary_single, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine isSmallChain_sum Finset.univ _ fun i _ => ?_
          have hDi : D_exc U A hUA n (Finsupp.single (σ.comp (faceMap i)) 1) =
              D_iter X n (subdivIdx U A hUA (σ.comp (faceMap i)))
                (Finsupp.single (σ.comp (faceMap i)) 1) := by
            simp [D_exc]
          rw [hDi]
          exact isSmallChain_D_iter_diff (subdivIdx_face_le U A hUA σ i)
            (isSmallChain_subdivIdx U A hUA (σ.comp (faceMap i)))

/-! ### Cochain Pairing and Dual Excision Inverse -/

private noncomputable def evalCochain {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) : SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun σ : SingSimplex X n => φ σ)

@[simp]
private lemma evalCochain_single {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalCochain φ (Finsupp.single σ 1) = φ σ := by
  simp [evalCochain]

private lemma evalCochain_add_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ ψ : SingCochain X n) (c : SingChain X n) :
    evalCochain (φ + ψ) c = evalCochain φ c + evalCochain ψ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, evalCochain_single, evalCochain_single,
        evalCochain_single, Pi.add_apply, smul_add]

private lemma evalCochain_smul_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : ZMod 2) (φ : SingCochain X n) (c : SingChain X n) :
    evalCochain (a • φ) c = a • evalCochain φ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, evalCochain_single, evalCochain_single, Pi.smul_apply]
      simp only [smul_eq_mul]
      ring

private lemma evalCochain_congr_support {X : Type*} [TopologicalSpace X] {n : ℕ}
    {φ ψ : SingCochain X n} {c : SingChain X n}
    (h : ∀ σ ∈ c.support, φ σ = ψ σ) :
    evalCochain φ c = evalCochain ψ c := by
  simp only [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [h σ hσ]

private lemma evalCochain_coboundary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalCochain (coboundary X n φ) c = evalCochain φ (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul]
      congr 1
      simp [coboundary, boundary_single, map_sum]

private noncomputable def liftToCompl {X : Type*} [TopologicalSpace X]
    {U : Set X} {n : ℕ} (σ : SingSimplex X n) (hσ : Set.range σ ⊆ Uᶜ) :
    SingSimplex (↑(Uᶜ : Set X)) n :=
  ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩

private noncomputable def extSmall {X : Type*} [TopologicalSpace X]
    (U A : Set X) (n : ℕ) :
    RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n →ₗ[ZMod 2]
      SingCochain X n where
  toFun ψ σ :=
    open Classical in
    if h : Set.range σ ⊆ Uᶜ then ψ.1 (liftToCompl σ h) else 0
  map_add' ψ₁ ψ₂ := by
    open Classical in
    ext σ; dsimp; split_ifs <;> simp
  map_smul' r ψ := by
    open Classical in
    ext σ; dsimp; split_ifs <;> simp

private lemma extSmall_eq_zero_of_subset_A {X : Type*} [TopologicalSpace X]
    {U A : Set X} {n : ℕ}
    (ψ : RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n)
    {σ : SingSimplex X n} (hA : Set.range σ ⊆ A) :
    extSmall U A n ψ σ = 0 := by
  open Classical in
  dsimp [extSmall]
  split_ifs with hU
  · apply ψ.2
    rintro _ ⟨t, rfl⟩
    exact hA ⟨t, rfl⟩
  · rfl

private lemma extSmall_comp_incl {X : Type*} [TopologicalSpace X]
    {U A : Set X} {n : ℕ}
    (ψ : RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n)
    (τ : SingSimplex (↑(Uᶜ : Set X)) n) :
    extSmall U A n ψ ((subtypeIncl (Uᶜ : Set X)).comp τ) = ψ.1 τ := by
  open Classical in
  have hU : Set.range ((subtypeIncl (Uᶜ : Set X)).comp τ) ⊆ Uᶜ := by
    rintro _ ⟨t, rfl⟩; exact (τ t).2
  change (if h : Set.range ((subtypeIncl (Uᶜ : Set X)).comp τ) ⊆ Uᶜ then
      ψ.1 (liftToCompl ((subtypeIncl (Uᶜ : Set X)).comp τ) h) else 0) = ψ.1 τ
  rw [dif_pos hU]
  congr 1

private lemma coboundary_extSmall_of_small {X : Type*} [TopologicalSpace X]
    {U A : Set X} {n : ℕ}
    (ψ : RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n)
    {σ : SingSimplex X (n + 1)} (hσ : IsSmallSimplex U A σ) :
    coboundary X n (extSmall U A n ψ) σ =
      extSmall U A (n + 1) (relCoboundary (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n ψ) σ := by
  open Classical in
  rcases hσ with hA | hU
  · rw [extSmall_eq_zero_of_subset_A _ hA]
    change ∑ i : Fin (n + 2), extSmall U A n ψ (σ.comp (faceMap i)) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    refine extSmall_eq_zero_of_subset_A ψ ?_
    rintro _ ⟨t, rfl⟩
    exact hA ⟨faceMap i t, rfl⟩
  · change ∑ i : Fin (n + 2), extSmall U A n ψ (σ.comp (faceMap i)) =
      if h : Set.range σ ⊆ Uᶜ then
        ∑ i : Fin (n + 2), ψ.1 ((liftToCompl σ h).comp (faceMap i))
      else 0
    rw [dif_pos hU]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Set.range (σ.comp (faceMap i)) ⊆ Uᶜ := by
      rintro _ ⟨t, rfl⟩; exact hU ⟨faceMap i t, rfl⟩
    change (if h : Set.range (σ.comp (faceMap i)) ⊆ Uᶜ then
        ψ.1 (liftToCompl (σ.comp (faceMap i)) h) else 0) = _
    rw [dif_pos hi]
    congr 1

private lemma extSmall_pullback_of_small {X : Type*} [TopologicalSpace X]
    {U A : Set X} {n : ℕ}
    (φ : RelSingCochain X A n)
    {σ : SingSimplex X n} (hσ : IsSmallSimplex U A σ) :
    extSmall U A n
        ⟨cochainPullback (subtypeIncl (Uᶜ : Set X)) n φ.1, by
          intro τ hτ
          apply φ.2
          rintro _ ⟨t, rfl⟩
          exact hτ ⟨t, rfl⟩⟩ σ = φ.1 σ := by
  open Classical in
  rcases hσ with hA | hU
  · rw [extSmall_eq_zero_of_subset_A _ hA, φ.2 σ hA]
  · dsimp [extSmall, cochainPullback]
    rw [dif_pos hU]
    congr 1

private noncomputable def excInvCochain {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) :
    RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n →ₗ[ZMod 2]
      RelSingCochain X A n where
  toFun ψ :=
    ⟨fun σ => evalCochain (extSmall U A n ψ) (rho_exc U A hUA n (Finsupp.single σ 1)), by
      intro σ hA
      dsimp only
      rw [rho_exc_single_of_small U A hUA (Or.inl hA), evalCochain_single]
      exact extSmall_eq_zero_of_subset_A ψ hA⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; ext σ
    change evalCochain (extSmall U A n (ψ₁ + ψ₂)) _ =
      evalCochain (extSmall U A n ψ₁) _ + evalCochain (extSmall U A n ψ₂) _
    rw [map_add, evalCochain_add_left]
  map_smul' r ψ := by
    apply Subtype.ext; ext σ
    change evalCochain (extSmall U A n (r • ψ)) _ = r • evalCochain (extSmall U A n ψ) _
    rw [map_smul, evalCochain_smul_left]

private lemma relCoboundary_excInvCochain {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ)
    (ψ : RelSingCochain (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n) :
    relCoboundary X A n (excInvCochain U A hUA n ψ) =
      excInvCochain U A hUA (n + 1)
        (relCoboundary (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n ψ) := by
  apply Subtype.ext; ext σ
  change ∑ i : Fin (n + 2),
      evalCochain (extSmall U A n ψ) (rho_exc U A hUA n (Finsupp.single (σ.comp (faceMap i)) 1)) =
    evalCochain (extSmall U A (n + 1) (relCoboundary _ _ n ψ))
      (rho_exc U A hUA (n + 1) (Finsupp.single σ 1))
  rw [← map_sum, ← map_sum, ← boundary_single, ← boundary_rho_exc, ← evalCochain_coboundary]
  refine evalCochain_congr_support fun τ hτ => ?_
  exact coboundary_extSmall_of_small ψ (isSmallChain_rho_exc U A hUA (n + 1) _ τ hτ)

private noncomputable def D_dual {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) :
    RelSingCochain X A (n + 1) →ₗ[ZMod 2] RelSingCochain X A n where
  toFun φ :=
    ⟨fun σ => evalCochain φ.1 (D_exc U A hUA n (Finsupp.single σ 1)), by
      intro σ hA
      dsimp only
      rw [D_exc_single_of_small U A hUA (Or.inl hA), map_zero]⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; ext σ
    change evalCochain (φ₁.1 + φ₂.1) _ = evalCochain φ₁.1 _ + evalCochain φ₂.1 _
    exact evalCochain_add_left _ _ _
  map_smul' r φ := by
    apply Subtype.ext; ext σ
    change evalCochain (r • φ.1) _ = r • evalCochain φ.1 _
    exact evalCochain_smul_left _ _ _

private lemma excInvCochain_pullback_zero {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A)
    (φ : RelSingCochain X A 0) :
    excInvCochain U A hUA 0
      ⟨cochainPullback (subtypeIncl (Uᶜ : Set X)) 0 φ.1, by
        intro τ hτ; apply φ.2; rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩⟩ = φ := by
  apply Subtype.ext; ext σ
  change evalCochain _ (Finsupp.single σ 1) = φ.1 σ
  rw [evalCochain_single]
  exact extSmall_pullback_of_small φ (isSmallSimplex_zero U A hUA σ)

private lemma excInvCochain_pullback_succ {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ)
    (φ : RelSingCochain X A (n + 1)) :
    excInvCochain U A hUA (n + 1)
      ⟨cochainPullback (subtypeIncl (Uᶜ : Set X)) (n + 1) φ.1, by
        intro τ hτ; apply φ.2; rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩⟩ + φ =
      relCoboundary X A n (D_dual U A hUA n φ) +
        D_dual U A hUA (n + 1) (relCoboundary X A (n + 1) φ) := by
  apply Subtype.ext; ext σ
  have h1 :
      evalCochain (extSmall U A (n + 1)
        ⟨cochainPullback (subtypeIncl (Uᶜ : Set X)) (n + 1) φ.1, by
          intro τ hτ; apply φ.2; rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩⟩)
        (rho_exc U A hUA (n + 1) (Finsupp.single σ 1)) =
      evalCochain φ.1 (rho_exc U A hUA (n + 1) (Finsupp.single σ 1)) := by
    refine evalCochain_congr_support fun τ hτ => ?_
    exact extSmall_pullback_of_small φ (isSmallChain_rho_exc U A hUA (n + 1) _ τ hτ)
  have h2 :
      (relCoboundary X A n (D_dual U A hUA n φ)).1 σ =
        evalCochain φ.1 (D_exc U A hUA n (boundary X n (Finsupp.single σ 1))) := by
    change ∑ i : Fin (n + 2), evalCochain φ.1 (D_exc U A hUA n (Finsupp.single (σ.comp (faceMap i)) 1)) = _
    rw [boundary_single, map_sum, map_sum]
  have h3 :
      (D_dual U A hUA (n + 1) (relCoboundary X A (n + 1) φ)).1 σ =
        evalCochain φ.1 (boundary X (n + 1) (D_exc U A hUA (n + 1) (Finsupp.single σ 1))) := by
    change evalCochain (coboundary X (n + 1) φ.1) (D_exc U A hUA (n + 1) (Finsupp.single σ 1)) = _
    exact evalCochain_coboundary φ.1 _
  change evalCochain _ (rho_exc U A hUA (n + 1) (Finsupp.single σ 1)) + φ.1 σ =
    (relCoboundary X A n (D_dual U A hUA n φ)).1 σ +
      (D_dual U A hUA (n + 1) (relCoboundary X A (n + 1) φ)).1 σ
  rw [h1, h2, h3, ← evalCochain_single φ.1 σ, ← map_add, ← map_add,
    add_comm (rho_exc U A hUA (n + 1) (Finsupp.single σ 1)),
    add_comm (D_exc U A hUA n _), boundary_D_exc_succ]

/-! ### Main Excision Theorem (`ExcisionBundle`) -/

private noncomputable def excInvCohomology {X : Type} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) :
    ∀ n : ℕ,
      RelSingCohomology (↑(Uᶜ : Set X)) { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n →ₗ[ZMod 2]
        RelSingCohomology X A n
  | 0 =>
      { toFun := fun ψ => ⟨excInvCochain U A hUA 0 ψ.1, by
          change relCoboundary X A 0 (excInvCochain U A hUA 0 ψ.1) = 0
          rw [relCoboundary_excInvCochain, ψ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer (↑(Uᶜ : Set X))
          { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))).comp
          ({ toFun := fun ψ => ⟨excInvCochain U A hUA (n + 1) ψ.1, by
              change relCoboundary X A (n + 1) (excInvCochain U A hUA (n + 1) ψ.1) = 0
              rw [relCoboundary_excInvCochain, ψ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
             map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ } :
            LinearMap.ker (relCoboundary (↑(Uᶜ : Set X))
              { x : ↑(Uᶜ : Set X) | (x : X) ∈ A } (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relCoboundary X A (n + 1))))
        (by
          rintro x ⟨β, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨excInvCochain U A hUA n β, ?_⟩
          apply Subtype.ext
          exact relCoboundary_excInvCochain U A hUA n β)

theorem bundle : ExcisionBundle where
  excision := by
    intro X _ U A hUA n
    let f := relCohomologyMap (X := ↑(Uᶜ : Set X)) (Y := X)
      (A := { x : ↑(Uᶜ : Set X) | (x : X) ∈ A }) (B := A)
      (subtypeIncl (Uᶜ : Set X)) (fun _ hx => hx) n
    let g := excInvCohomology U A hUA n
    refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
    · intro x
      cases n with
      | zero =>
          apply Subtype.ext
          exact excInvCochain_pullback_zero U A hUA x.1
      | succ n =>
          induction x using Submodule.Quotient.induction_on with
          | _ φ =>
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
              rw [Submodule.Quotient.eq]
              refine ⟨D_dual U A hUA n φ.1, ?_⟩
              apply Subtype.ext
              have hhom := excInvCochain_pullback_succ U A hUA n φ.1
              have hcoc : relCoboundary X A (n + 1) φ.1 = 0 := φ.2
              rw [hcoc, map_zero, add_zero] at hhom
              have hneg : ∀ (a b : RelSingCochain X A (n + 1)), a - b = a + b := by
                intro a b; apply Subtype.ext; ext σ
                change a.1 σ - b.1 σ = a.1 σ + b.1 σ
                exact CharTwo.sub_eq_add _ _
              change relCoboundary X A n (D_dual U A hUA n φ.1) = _ - φ.1
              rw [hneg]
              exact hhom.symm
    · intro y
      cases n with
      | zero =>
          apply Subtype.ext; apply Subtype.ext; ext τ
          change evalCochain (extSmall U A 0 y.1)
            (rho_exc U A hUA 0 (Finsupp.single ((subtypeIncl (Uᶜ : Set X)).comp τ) 1)) = y.1.1 τ
          have hU : IsSmallSimplex U A ((subtypeIncl (Uᶜ : Set X)).comp τ) :=
            Or.inr (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
          rw [rho_exc_single_of_small U A hUA hU, evalCochain_single]
          exact extSmall_comp_incl y.1 τ
      | succ n =>
          induction y using Submodule.Quotient.induction_on with
          | _ ψ =>
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
              congr 1
              apply Subtype.ext; apply Subtype.ext; ext τ
              change evalCochain (extSmall U A (n + 1) ψ.1)
                (rho_exc U A hUA (n + 1) (Finsupp.single ((subtypeIncl (Uᶜ : Set X)).comp τ) 1)) =
                ψ.1.1 τ
              have hU : IsSmallSimplex U A ((subtypeIncl (Uᶜ : Set X)).comp τ) :=
                Or.inr (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
              rw [rho_exc_single_of_small U A hUA hU, evalCochain_single]
              exact extSmall_comp_incl ψ.1 τ

end HopfInvariantOne.Impl.Cohomology.Excision

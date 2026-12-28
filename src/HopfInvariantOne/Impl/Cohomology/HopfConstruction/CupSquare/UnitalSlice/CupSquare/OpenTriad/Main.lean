import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Small-chains isomorphism for open triads (`M3H3C2A`)

Proves `OpenTriadSmallBundle`: for any topological space `X`, open subsets `U, V : Set X`,
and degree `k : ℕ`, the inclusion `C*(X, U ∪ V) ↪ C*(X, U) ∩ C*(X, V)` induces a bijection
`relSumToRelMap X U V k : H^k(X, U ∪ V; ℤ₂) ≃ H^k(C*(X, U) ∩ C*(X, V); ℤ₂)`.

Reuses the barycentric subdivision operators `S_op`, `T_op`, `S_pow`, `D_iter` and
Lebesgue-cover shrinking lemma `barySubdiv_small_cover` from
`HopfInvariantOne.Impl.Cohomology.Excision`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.Excision

/-! ### `(U, V)`-small chains and `W`-supported chains -/

private def IsUVSmallSimplex {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (σ : SingSimplex X n) : Prop :=
  Set.range σ ⊆ U ∨ Set.range σ ⊆ V

private def IsUVSmallChain {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (c : SingChain X n) : Prop :=
  ∀ σ ∈ c.support, IsUVSmallSimplex U V σ

private def IsSubChain {X : Type*} [TopologicalSpace X] (W : Set X) {n : ℕ}
    (c : SingChain X n) : Prop :=
  ∀ σ ∈ c.support, Set.range σ ⊆ W

private lemma isUVSmallSimplex_comp {X : Type*} [TopologicalSpace X] {U V : Set X} {n m : ℕ}
    {σ : SingSimplex X n} (hσ : IsUVSmallSimplex U V σ) (f : C(StdSimplex m, StdSimplex n)) :
    IsUVSmallSimplex U V (σ.comp f) := by
  rcases hσ with hU | hV
  · left; rintro _ ⟨t, rfl⟩; exact hU ⟨f t, rfl⟩
  · right; rintro _ ⟨t, rfl⟩; exact hV ⟨f t, rfl⟩

private lemma isUVSmallChain_zero {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    IsUVSmallChain U V (0 : SingChain X n) := by
  intro σ hσ; simp at hσ

private lemma isUVSmallChain_add {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {c₁ c₂ : SingChain X n} (h₁ : IsUVSmallChain U V c₁) (h₂ : IsUVSmallChain U V c₂) :
    IsUVSmallChain U V (c₁ + c₂) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

private lemma isUVSmallChain_smul {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (r : ZMod 2) {c : SingChain X n} (hc : IsUVSmallChain U V c) :
    IsUVSmallChain U V (r • c) :=
  fun σ hσ => hc σ (Finsupp.support_smul hσ)

private lemma isUVSmallChain_sum {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SingChain X n)
    (hf : ∀ i ∈ s, IsUVSmallChain U V (f i)) :
    IsUVSmallChain U V (∑ i ∈ s, f i) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hσ) with ⟨i, hi, hσi⟩
  exact hf i hi σ hσi

private lemma isUVSmallChain_mapChain {X : Type*} [TopologicalSpace X]
    {U V : Set X} {n m : ℕ} {σ : SingSimplex X n} (hσ : IsUVSmallSimplex U V σ)
    (c : SingChain (StdSimplex n) m) :
    IsUVSmallChain U V (mapChain σ m c) := by
  open Classical in
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, _, rfl⟩
  exact isUVSmallSimplex_comp hσ ρ

private lemma isUVSmallChain_S_op {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsUVSmallChain U V c) :
    IsUVSmallChain U V (S_op X n c) := by
  open Classical in
  have hdef : S_op X n c = c.sum (fun σ r => r • mapChain σ n (barySubdiv n)) := by
    simp [S_op, subdivOp, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isUVSmallChain_sum c.support _ fun σ hσ =>
    isUVSmallChain_smul _ (isUVSmallChain_mapChain (hc σ hσ) (barySubdiv n))

private lemma isUVSmallChain_S_pow {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (k : ℕ) {c : SingChain X n} (hc : IsUVSmallChain U V c) :
    IsUVSmallChain U V (S_pow X n k c) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact isUVSmallChain_S_op ih

private lemma isUVSmallChain_T_op {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsUVSmallChain U V c) :
    IsUVSmallChain U V (T_op X n c) := by
  open Classical in
  have hdef : T_op X n c = c.sum (fun σ r => r • mapChain σ (n + 1) (baryHomotopy n)) := by
    simp [T_op, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isUVSmallChain_sum c.support _ fun σ hσ =>
    isUVSmallChain_smul _ (isUVSmallChain_mapChain (hc σ hσ) (baryHomotopy n))

private lemma isUVSmallChain_D_iter_diff {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {c : SingChain X n}
    (hm₁ : IsUVSmallChain U V (S_pow X n m₁ c)) :
    IsUVSmallChain U V (D_iter X n m₂ c + D_iter X n m₁ c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero =>
      simp only [add_zero]
      have h0 : D_iter X n m₁ c + D_iter X n m₁ c = 0 := by
        ext τ; simp only [Finsupp.add_apply, Finsupp.zero_apply]
        exact CharTwo.add_self_eq_zero _
      rw [h0]
      exact isUVSmallChain_zero U V (n + 1)
  | succ k ih =>
      have hstep :
          D_iter X n (m₁ + (k + 1)) c + D_iter X n m₁ c =
            (D_iter X n (m₁ + k) c + D_iter X n m₁ c) +
              T_op X n (S_pow X n (m₁ + k) c) := by
        change (D_iter X n (m₁ + k) c + T_op X n (S_pow X n (m₁ + k) c)) + D_iter X n m₁ c = _
        abel
      rw [hstep]
      refine isUVSmallChain_add ih ?_
      apply isUVSmallChain_T_op
      rw [S_pow_add]
      exact isUVSmallChain_S_pow k hm₁

private lemma isSubChain_zero {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ) :
    IsSubChain W (0 : SingChain X n) := by
  intro σ hσ; simp at hσ

private lemma isSubChain_add {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    {c₁ c₂ : SingChain X n} (h₁ : IsSubChain W c₁) (h₂ : IsSubChain W c₂) :
    IsSubChain W (c₁ + c₂) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

private lemma isSubChain_smul {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    (r : ZMod 2) {c : SingChain X n} (hc : IsSubChain W c) :
    IsSubChain W (r • c) :=
  fun σ hσ => hc σ (Finsupp.support_smul hσ)

private lemma isSubChain_sum {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SingChain X n)
    (hf : ∀ i ∈ s, IsSubChain W (f i)) :
    IsSubChain W (∑ i ∈ s, f i) := by
  open Classical in
  intro σ hσ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hσ) with ⟨i, hi, hσi⟩
  exact hf i hi σ hσi

private lemma isSubChain_mapChain {X : Type*} [TopologicalSpace X]
    {W : Set X} {n m : ℕ} {σ : SingSimplex X n} (hσ : Set.range σ ⊆ W)
    (c : SingChain (StdSimplex n) m) :
    IsSubChain W (mapChain σ m c) := by
  open Classical in
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, _, rfl⟩
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨ρ t, rfl⟩

private lemma isSubChain_S_op {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsSubChain W c) :
    IsSubChain W (S_op X n c) := by
  open Classical in
  have hdef : S_op X n c = c.sum (fun σ r => r • mapChain σ n (barySubdiv n)) := by
    simp [S_op, subdivOp, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isSubChain_sum c.support _ fun σ hσ =>
    isSubChain_smul _ (isSubChain_mapChain (hc σ hσ) (barySubdiv n))

private lemma isSubChain_S_pow {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    (k : ℕ) {c : SingChain X n} (hc : IsSubChain W c) :
    IsSubChain W (S_pow X n k c) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact isSubChain_S_op ih

private lemma isSubChain_T_op {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    {c : SingChain X n} (hc : IsSubChain W c) :
    IsSubChain W (T_op X n c) := by
  open Classical in
  have hdef : T_op X n c = c.sum (fun σ r => r • mapChain σ (n + 1) (baryHomotopy n)) := by
    simp [T_op, Finsupp.linearCombination_apply]
  rw [hdef]
  exact isSubChain_sum c.support _ fun σ hσ =>
    isSubChain_smul _ (isSubChain_mapChain (hc σ hσ) (baryHomotopy n))

private lemma isSubChain_D_iter {X : Type*} [TopologicalSpace X] {W : Set X} {n : ℕ}
    (m : ℕ) {c : SingChain X n} (hc : IsSubChain W c) :
    IsSubChain W (D_iter X n m c) := by
  induction m with
  | zero => exact isSubChain_zero W (n + 1)
  | succ m ih =>
      exact isSubChain_add ih (isSubChain_T_op (isSubChain_S_pow m hc))

/-! ### Subdivision index `triadIdx`, homotopy `D_triad`, and projection `rho_triad` -/

private lemma exists_uvSmall_iter {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} (σ : SingSimplex X n) (hσ : Set.range σ ⊆ U ∪ V) :
    ∃ k : ℕ, IsUVSmallChain U V (S_pow X n k (Finsupp.single σ 1)) := by
  open Classical in
  have hV₁ : IsOpen (σ ⁻¹' U) := hU.preimage σ.continuous
  have hV₂ : IsOpen (σ ⁻¹' V) := hV.preimage σ.continuous
  have hcov : σ ⁻¹' U ∪ σ ⁻¹' V = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hσ ⟨t, rfl⟩
  obtain ⟨k, hk⟩ := barySubdiv_small_cover n _ _ hV₁ hV₂ hcov
  refine ⟨k, ?_⟩
  rw [S_pow_single]
  intro τ hτ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
  rcases hk ρ hρ with h1 | h2
  · left; rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩
  · right; rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩

private lemma isUVSmallSimplex_zero {X : Type*} [TopologicalSpace X]
    {U V : Set X} (σ : SingSimplex X 0) (hσ : Set.range σ ⊆ U ∪ V) :
    IsUVSmallSimplex U V σ := by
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
  rcases hσ ⟨stdVertex 0 0, rfl⟩ with hU | hV
  · left; rintro _ ⟨t, rfl⟩; rwa [huniq t]
  · right; rintro _ ⟨t, rfl⟩; rwa [huniq t]

private noncomputable def triadIdx0 {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ} (σ : SingSimplex X n) : ℕ :=
  open Classical in
  if IsUVSmallSimplex U V σ then 0
  else if h : Set.range σ ⊆ U ∪ V then Nat.find (exists_uvSmall_iter hU hV σ h)
  else 0

private lemma isUVSmallChain_triadIdx0 {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} (σ : SingSimplex X n) (hσ : Set.range σ ⊆ U ∪ V) :
    IsUVSmallChain U V (S_pow X n (triadIdx0 hU hV σ) (Finsupp.single σ 1)) := by
  open Classical in
  unfold triadIdx0
  by_cases h1 : IsUVSmallSimplex U V σ
  · rw [if_pos h1]
    intro τ hτ
    have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    rwa [heq]
  · rw [if_neg h1, dif_pos hσ]
    exact Nat.find_spec (exists_uvSmall_iter hU hV σ hσ)

private noncomputable def triadIdx {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ {n : ℕ}, SingSimplex X n → ℕ
  | 0, _ => 0
  | n + 1, σ =>
      max (triadIdx0 hU hV σ)
        (Finset.univ.sup (fun i : Fin (n + 2) => triadIdx hU hV (σ.comp (faceMap i))))

private lemma triadIdx_face_le {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (σ : SingSimplex X (n + 1)) (i : Fin (n + 2)) :
    triadIdx hU hV (σ.comp (faceMap i)) ≤ triadIdx hU hV σ :=
  le_trans
    (Finset.le_sup (f := fun j : Fin (n + 2) => triadIdx hU hV (σ.comp (faceMap j)))
      (Finset.mem_univ i))
    (le_max_right _ _)

private lemma isUVSmallChain_triadIdx {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} (σ : SingSimplex X n) (hσ : Set.range σ ⊆ U ∪ V) :
    IsUVSmallChain U V (S_pow X n (triadIdx hU hV σ) (Finsupp.single σ 1)) := by
  cases n with
  | zero =>
      intro τ hτ
      have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [heq]
      exact isUVSmallSimplex_zero σ hσ
  | succ n =>
      have hle : triadIdx0 hU hV σ ≤ triadIdx hU hV σ := le_max_left _ _
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, S_pow_add]
      exact isUVSmallChain_S_pow k (isUVSmallChain_triadIdx0 hU hV σ hσ)

private lemma triadIdx_eq_zero_of_uvSmall {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ {n : ℕ} {σ : SingSimplex X n}, IsUVSmallSimplex U V σ → triadIdx hU hV σ = 0
  | 0, _, _ => rfl
  | n + 1, σ, hσ => by
      open Classical in
      change max (triadIdx0 hU hV σ)
          (Finset.univ.sup (fun i : Fin (n + 2) => triadIdx hU hV (σ.comp (faceMap i)))) = 0
      have h0 : triadIdx0 hU hV σ = 0 := if_pos hσ
      have hsup : Finset.univ.sup
          (fun i : Fin (n + 2) => triadIdx hU hV (σ.comp (faceMap i))) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun i _ => ?_
        rw [triadIdx_eq_zero_of_uvSmall hU hV (isUVSmallSimplex_comp hσ (faceMap i))]
      rw [h0, hsup]
      simp

private noncomputable def D_triad {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X (n + 1) :=
  Finsupp.linearCombination (ZMod 2)
    (fun σ : SingSimplex X n => D_iter X n (triadIdx hU hV σ) (Finsupp.single σ 1))

private noncomputable def rho_triad {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ n : ℕ, SingChain X n →ₗ[ZMod 2] SingChain X n
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.linearCombination (ZMod 2)
        (fun σ : SingSimplex X (n + 1) =>
          S_pow X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1) +
            D_iter X n (triadIdx hU hV σ) (boundary X n (Finsupp.single σ 1)) +
            D_triad hU hV n (boundary X n (Finsupp.single σ 1)))

private lemma D_triad_zero {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (c : SingChain X 0) :
    D_triad hU hV 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul]
      simp [D_triad, triadIdx, D_iter]

private lemma D_triad_single_of_uvSmall {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    {σ : SingSimplex X n} (hσ : IsUVSmallSimplex U V σ) :
    D_triad hU hV n (Finsupp.single σ 1) = 0 := by
  simp [D_triad, triadIdx_eq_zero_of_uvSmall hU hV hσ, D_iter]

private lemma boundary_D_triad_succ {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X (n + 1) (D_triad hU hV (n + 1) c) + D_triad hU hV n (boundary X n c) =
      c + rho_triad hU hV (n + 1) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc (boundary X (n + 1) (D_triad hU hV (n + 1) c₁) +
              boundary X (n + 1) (D_triad hU hV (n + 1) c₂)) +
            (D_triad hU hV n (boundary X n c₁) + D_triad hU hV n (boundary X n c₂))
          = (boundary X (n + 1) (D_triad hU hV (n + 1) c₁) + D_triad hU hV n (boundary X n c₁)) +
            (boundary X (n + 1) (D_triad hU hV (n + 1) c₂) + D_triad hU hV n (boundary X n c₂)) := by
              abel
        _ = (c₁ + rho_triad hU hV (n + 1) c₁) + (c₂ + rho_triad hU hV (n + 1) c₂) := by rw [h₁, h₂]
        _ = (c₁ + c₂) + (rho_triad hU hV (n + 1) c₁ + rho_triad hU hV (n + 1) c₂) := by abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
      congr 1
      have hD : D_triad hU hV (n + 1) (Finsupp.single σ 1) =
          D_iter X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1) := by
        simp [D_triad]
      have hR : rho_triad hU hV (n + 1) (Finsupp.single σ 1) =
          S_pow X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1) +
            D_iter X n (triadIdx hU hV σ) (boundary X n (Finsupp.single σ 1)) +
            D_triad hU hV n (boundary X n (Finsupp.single σ 1)) := by
        simp [rho_triad]
      rw [hD, hR]
      have hiter := boundary_D_iter_succ X n (triadIdx hU hV σ) (Finsupp.single σ 1)
      ext τ
      have hiterτ := congrFun (congrArg DFunLike.coe hiter) τ
      simp only [Finsupp.add_apply] at hiterτ ⊢
      let a := (boundary X (n + 1) (D_iter X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1))) τ
      let b := (D_iter X n (triadIdx hU hV σ) (boundary X n (Finsupp.single σ 1))) τ
      let c₀ := (Finsupp.single σ (1 : ZMod 2)) τ
      let d := (S_pow X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1)) τ
      let e := (D_triad hU hV n (boundary X n (Finsupp.single σ 1))) τ
      change a + e = c₀ + (d + b + e)
      have hab : a + b = c₀ + d := hiterτ
      have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
      calc a + e = (a + (b + b)) + e := by rw [hbb, add_zero]
        _ = (a + b) + b + e := by abel
        _ = (c₀ + d) + b + e := by rw [hab]
        _ = c₀ + (d + b + e) := by abel

private lemma boundary_rho_triad {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary X n (rho_triad hU hV (n + 1) c) = rho_triad hU hV n (boundary X n c) := by
  have h1 := boundary_D_triad_succ hU hV n c
  have hrho : rho_triad hU hV (n + 1) c =
      c + boundary X (n + 1) (D_triad hU hV (n + 1) c) + D_triad hU hV n (boundary X n c) := by
    ext τ
    have h1τ := congrFun (congrArg DFunLike.coe h1) τ
    simp only [Finsupp.add_apply] at h1τ ⊢
    have hself : c τ + c τ = 0 := CharTwo.add_self_eq_zero _
    calc (rho_triad hU hV (n + 1) c) τ
        = c τ + (c τ + (rho_triad hU hV (n + 1) c) τ) := by rw [← add_assoc, hself, zero_add]
      _ = c τ + ((boundary X (n + 1) (D_triad hU hV (n + 1) c)) τ +
            (D_triad hU hV n (boundary X n c)) τ) := by rw [← h1τ]
      _ = _ := by abel
  rw [hrho, map_add, map_add, boundary_comp_boundary, add_zero]
  cases n with
  | zero =>
      rw [D_triad_zero, map_zero, add_zero]
      rfl
  | succ k =>
      have h2 := boundary_D_triad_succ hU hV k (boundary X (k + 1) c)
      rw [boundary_comp_boundary, map_zero, add_zero] at h2
      rw [h2]
      ext τ
      simp only [Finsupp.add_apply]
      have hself : (boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ = 0 :=
        CharTwo.add_self_eq_zero _
      calc (boundary X (k + 1) c) τ + ((boundary X (k + 1) c) τ +
              (rho_triad hU hV (k + 1) (boundary X (k + 1) c)) τ)
          = ((boundary X (k + 1) c) τ + (boundary X (k + 1) c) τ) +
              (rho_triad hU hV (k + 1) (boundary X (k + 1) c)) τ := by abel
        _ = (rho_triad hU hV (k + 1) (boundary X (k + 1) c)) τ := by rw [hself, zero_add]

private lemma isUVSmallChain_rho_triad_single {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (σ : SingSimplex X n) (hσ : Set.range σ ⊆ U ∪ V) :
    IsUVSmallChain U V (rho_triad hU hV n (Finsupp.single σ 1)) := by
  cases n with
  | zero =>
      intro τ hτ
      have heq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [heq]
      exact isUVSmallSimplex_zero σ hσ
  | succ n =>
      have hR : rho_triad hU hV (n + 1) (Finsupp.single σ 1) =
          S_pow X (n + 1) (triadIdx hU hV σ) (Finsupp.single σ 1) +
            (D_iter X n (triadIdx hU hV σ) (boundary X n (Finsupp.single σ 1)) +
              D_triad hU hV n (boundary X n (Finsupp.single σ 1))) := by
        simp only [rho_triad, Finsupp.linearCombination_single, one_smul]
        abel
      rw [hR]
      refine isUVSmallChain_add (isUVSmallChain_triadIdx hU hV σ hσ) ?_
      rw [boundary_single, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine isUVSmallChain_sum Finset.univ _ fun i _ => ?_
      have hDi : D_triad hU hV n (Finsupp.single (σ.comp (faceMap i)) 1) =
          D_iter X n (triadIdx hU hV (σ.comp (faceMap i)))
            (Finsupp.single (σ.comp (faceMap i)) 1) := by
        simp [D_triad]
      rw [hDi]
      have hface : Set.range (σ.comp (faceMap i)) ⊆ U ∪ V := by
        rintro _ ⟨t, rfl⟩; exact hσ ⟨faceMap i t, rfl⟩
      exact isUVSmallChain_D_iter_diff (triadIdx_face_le hU hV σ i)
        (isUVSmallChain_triadIdx hU hV (σ.comp (faceMap i)) hface)

/-! ### Cochain pairing and dual homotopy inverse -/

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

private lemma evalCochain_eq_zero_of_support {X : Type*} [TopologicalSpace X] {n : ℕ}
    {φ : SingCochain X n} {c : SingChain X n}
    (h : ∀ σ ∈ c.support, φ σ = 0) :
    evalCochain φ c = 0 := by
  simp only [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [h σ hσ, smul_zero]

private lemma evalCochain_zero_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : SingChain X n) : evalCochain (0 : SingCochain X n) c = 0 :=
  evalCochain_eq_zero_of_support fun _ _ => rfl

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

private noncomputable def triadInvCochain {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    RelSumCochain X U V n →ₗ[ZMod 2] RelSingCochain X (U ∪ V) n where
  toFun ψ :=
    ⟨fun σ => evalCochain ψ.1 (rho_triad hU hV n (Finsupp.single σ 1)), by
      intro σ hσ
      refine evalCochain_eq_zero_of_support fun τ hτ => ?_
      rcases isUVSmallChain_rho_triad_single hU hV σ hσ τ hτ with hτU | hτV
      · exact ψ.2.1 τ hτU
      · exact ψ.2.2 τ hτV⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; ext σ
    exact evalCochain_add_left ψ₁.1 ψ₂.1 _
  map_smul' r ψ := by
    apply Subtype.ext; ext σ
    exact evalCochain_smul_left r ψ.1 _

private lemma relCoboundary_triadInvCochain {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (ψ : RelSumCochain X U V n) :
    relCoboundary X (U ∪ V) n (triadInvCochain hU hV n ψ) =
      triadInvCochain hU hV (n + 1) (relSumCoboundary X U V n ψ) := by
  apply Subtype.ext; ext σ
  change ∑ i : Fin (n + 2),
      evalCochain ψ.1 (rho_triad hU hV n (Finsupp.single (σ.comp (faceMap i)) 1)) =
    evalCochain (coboundary X n ψ.1) (rho_triad hU hV (n + 1) (Finsupp.single σ 1))
  rw [← map_sum, ← map_sum, ← boundary_single, ← boundary_rho_triad, ← evalCochain_coboundary]

private noncomputable def D_dual_rel {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    RelSingCochain X (U ∪ V) (n + 1) →ₗ[ZMod 2] RelSingCochain X (U ∪ V) n where
  toFun φ :=
    ⟨fun σ => evalCochain φ.1 (D_triad hU hV n (Finsupp.single σ 1)), by
      intro σ hσ
      refine evalCochain_eq_zero_of_support fun τ hτ => ?_
      have hD : D_triad hU hV n (Finsupp.single σ 1) =
          D_iter X n (triadIdx hU hV σ) (Finsupp.single σ 1) := by
        simp [D_triad]
      rw [hD] at hτ
      have hsingle : IsSubChain (U ∪ V) (Finsupp.single σ (1 : ZMod 2)) := by
        intro ρ hρ
        have heq : ρ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hρ)
        rwa [heq]
      exact φ.2 τ (isSubChain_D_iter (triadIdx hU hV σ) hsingle τ hτ)⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; ext σ
    exact evalCochain_add_left φ₁.1 φ₂.1 _
  map_smul' r φ := by
    apply Subtype.ext; ext σ
    exact evalCochain_smul_left r φ.1 _

private noncomputable def D_dual_sum {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    RelSumCochain X U V (n + 1) →ₗ[ZMod 2] RelSumCochain X U V n where
  toFun ψ :=
    ⟨fun σ => evalCochain ψ.1 (D_triad hU hV n (Finsupp.single σ 1)),
      ⟨fun σ hσU => by
        dsimp only
        rw [D_triad_single_of_uvSmall hU hV (Or.inl hσU), map_zero],
       fun σ hσV => by
        dsimp only
        rw [D_triad_single_of_uvSmall hU hV (Or.inr hσV), map_zero]⟩⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext; ext σ
    exact evalCochain_add_left ψ₁.1 ψ₂.1 _
  map_smul' r ψ := by
    apply Subtype.ext; ext σ
    exact evalCochain_smul_left r ψ.1 _

private lemma triad_homotopy_pointwise {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (φ : SingCochain X (n + 1)) (σ : SingSimplex X (n + 1)) :
    evalCochain φ (rho_triad hU hV (n + 1) (Finsupp.single σ 1)) + φ σ =
      (∑ i : Fin (n + 2), evalCochain φ (D_triad hU hV n (Finsupp.single (σ.comp (faceMap i)) 1))) +
        evalCochain (coboundary X (n + 1) φ) (D_triad hU hV (n + 1) (Finsupp.single σ 1)) := by
  rw [← map_sum, ← map_sum, ← boundary_single, evalCochain_coboundary,
    ← evalCochain_single φ σ, ← map_add, ← map_add,
    add_comm (rho_triad hU hV (n + 1) (Finsupp.single σ 1)),
    add_comm (D_triad hU hV n _), boundary_D_triad_succ]

private noncomputable def triadInvCohomology {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ k : ℕ, RelSumCohomology X U V k →ₗ[ZMod 2] RelSingCohomology X (U ∪ V) k
  | 0 =>
      { toFun := fun ψ => ⟨triadInvCochain hU hV 0 ψ.1, by
          change relCoboundary X (U ∪ V) 0 (triadInvCochain hU hV 0 ψ.1) = 0
          have h : relSumCoboundary X U V 0 ψ.1 = 0 := LinearMap.mem_ker.mp ψ.2
          rw [relCoboundary_triadInvCochain, h, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relSumCoboundaryToKer X U V n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X (U ∪ V) n))).comp
          ({ toFun := fun ψ => ⟨triadInvCochain hU hV (n + 1) ψ.1, by
              change relCoboundary X (U ∪ V) (n + 1) (triadInvCochain hU hV (n + 1) ψ.1) = 0
              have h : relSumCoboundary X U V (n + 1) ψ.1 = 0 := LinearMap.mem_ker.mp ψ.2
              rw [relCoboundary_triadInvCochain, h, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
             map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ } :
            LinearMap.ker (relSumCoboundary X U V (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relCoboundary X (U ∪ V) (n + 1))))
        (by
          rintro x ⟨β, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨triadInvCochain hU hV n β, ?_⟩
          apply Subtype.ext
          exact relCoboundary_triadInvCochain hU hV n β)

theorem openTriadSmall : OpenTriadSmallBundle where
  bijective_relSumToRel := by
    intro X _ U V hU hV k
    refine Function.bijective_iff_has_inverse.mpr ⟨triadInvCohomology hU hV k, ?_, ?_⟩
    · intro x
      cases k with
      | zero =>
          apply Subtype.ext; apply Subtype.ext; ext σ
          exact evalCochain_single x.1.1 σ
      | succ n =>
          induction x using Submodule.Quotient.induction_on with
          | _ φ =>
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
              rw [Submodule.Quotient.eq]
              refine ⟨D_dual_rel hU hV n φ.1, ?_⟩
              apply Subtype.ext; apply Subtype.ext; ext σ
              have hcoc : coboundary X (n + 1) φ.1.1 = 0 :=
                congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
              have hpt := triad_homotopy_pointwise hU hV n φ.1.1 σ
              rw [hcoc, evalCochain_zero_left, add_zero] at hpt
              change (∑ i : Fin (n + 2),
                  evalCochain φ.1.1 (D_triad hU hV n (Finsupp.single (σ.comp (faceMap i)) 1))) =
                evalCochain φ.1.1 (rho_triad hU hV (n + 1) (Finsupp.single σ 1)) - φ.1.1 σ
              rw [CharTwo.sub_eq_add]
              exact hpt.symm
    · intro y
      cases k with
      | zero =>
          apply Subtype.ext; apply Subtype.ext; ext σ
          exact evalCochain_single y.1.1 σ
      | succ n =>
          induction y using Submodule.Quotient.induction_on with
          | _ ψ =>
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
              rw [Submodule.Quotient.eq]
              refine ⟨D_dual_sum hU hV n ψ.1, ?_⟩
              apply Subtype.ext; apply Subtype.ext; ext σ
              have hcoc : coboundary X (n + 1) ψ.1.1 = 0 :=
                congrArg Subtype.val (LinearMap.mem_ker.mp ψ.2)
              have hpt := triad_homotopy_pointwise hU hV n ψ.1.1 σ
              rw [hcoc, evalCochain_zero_left, add_zero] at hpt
              change (∑ i : Fin (n + 2),
                  evalCochain ψ.1.1 (D_triad hU hV n (Finsupp.single (σ.comp (faceMap i)) 1))) =
                evalCochain ψ.1.1 (rho_triad hU hV (n + 1) (Finsupp.single σ 1)) - ψ.1.1 σ
              rw [CharTwo.sub_eq_add]
              exact hpt.symm

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad

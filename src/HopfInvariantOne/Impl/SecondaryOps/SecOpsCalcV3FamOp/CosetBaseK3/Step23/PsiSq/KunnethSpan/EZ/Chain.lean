import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Mod-2 Singular Chains and Tensor Chain Complex

Defines `SingChain X n`, `boundary`, `evalCochain`, `aug`, `TensorChain X Y n`,
`pureTensor`, `tensorChainMap`, `tensorBoundary`, naturality, and `∂^⊗ ∘ ∂^⊗ = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

lemma add_self_eq_zero_mod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h : (2 : ZMod 2) • x = 0 := by rw [h2, zero_smul]
  rwa [two_smul] at h

/-- Mod-2 singular `n`-chains on `X`. -/
abbrev SingChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  SingSimplex X n →₀ ZMod 2

/-- Induced map on mod-2 singular `n`-chains. -/
noncomputable def chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingChain X n →ₗ[ZMod 2] SingChain Y n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun σ : SingSimplex X n => f.comp σ)

@[simp] lemma chainMap_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : SingSimplex X n) (r : ZMod 2) :
    chainMap f n (Finsupp.single σ r) = Finsupp.single (f.comp σ) r := by
  simp [chainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma chainMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    chainMap (g.comp f) n = (chainMap g n).comp (chainMap f n) := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp [ContinuousMap.comp_assoc]

lemma chainMap_id {X : Type} [TopologicalSpace X] (n : ℕ) :
    chainMap (ContinuousMap.id X) n = LinearMap.id := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp

/-- Cast a singular simplex along a degree equality `m = n`. -/
noncomputable def simplexCast {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (σ : SingSimplex X m) : SingSimplex X n :=
  σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm)))

@[simp] lemma simplexCast_rfl {X : Type} [TopologicalSpace X] {m : ℕ} (σ : SingSimplex X m) :
    simplexCast rfl σ = σ := by
  ext t
  change σ ((SimplexCategory.toTop.map (eqToHom rfl)) t) = σ t
  rw [eqToHom_refl, SimplexCategory.toTop.map_id]
  rfl

@[simp] lemma simplexCast_trans {X : Type} [TopologicalSpace X] {k m n : ℕ}
    (h1 : m = n) (h2 : k = m) (σ : SingSimplex X k) :
    simplexCast h1 (simplexCast h2 σ) = simplexCast (h2.trans h1) σ := by
  subst h1; subst h2; simp

lemma simplexCast_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (σ : SingSimplex X m) :
    f.comp (simplexCast h σ) = simplexCast h (f.comp σ) := by
  subst h; simp

/-- Mod-2 singular boundary `∂_n : C_{n+1}(X; ℤ₂) → C_n(X; ℤ₂)`. -/
noncomputable def boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ZMod 2] SingChain X n :=
  Finsupp.linearCombination (ZMod 2) (fun σ : SingSimplex X (n + 1) =>
    ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2))

@[simp] lemma boundary_single {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : SingSimplex X (n + 1)) :
    boundary X n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2) := by
  simp [boundary]

lemma boundary_chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X (n + 1)) :
    boundary Y n (chainMap f (n + 1) c) = chainMap f n (boundary X n c) := by
  suffices (boundary Y n).comp (chainMap f (n + 1)) = (chainMap f n).comp (boundary X n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp [map_sum, ContinuousMap.comp_assoc]

/-- Evaluation of a singular `n`-cochain on a singular `n`-chain. -/
noncomputable def evalCochain {X : Type} [TopologicalSpace X] (n : ℕ) :
    SingCochain X n →ₗ[ZMod 2] (SingChain X n →ₗ[ZMod 2] ZMod 2) where
  toFun φ := Finsupp.linearCombination (ZMod 2) φ
  map_add' _ _ := by apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp
  map_smul' _ _ := by apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp

@[simp] lemma evalCochain_single {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalCochain n φ (Finsupp.single σ 1) = φ σ := by
  simp [evalCochain]

lemma evalCochain_coboundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalCochain (n + 1) (coboundary X n φ) c = evalCochain n φ (boundary X n c) := by
  suffices evalCochain (n + 1) (coboundary X n φ) = (evalCochain n φ).comp (boundary X n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp [coboundary, map_sum]

lemma boundary_comp_boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    (boundary X n).comp (boundary X (n + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; apply Finsupp.ext; intro τ
  have h : evalCochain n (fun s => if s = τ then (1 : ZMod 2) else 0)
      (boundary X n (boundary X (n + 1) (Finsupp.single σ 1))) = 0 := by
    rw [← evalCochain_coboundary, ← evalCochain_coboundary]
    have h0 := LinearMap.congr_fun (coboundary_comp_coboundary X n)
      (fun s => if s = τ then (1 : ZMod 2) else 0)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [h0, map_zero, LinearMap.zero_apply]
  have hval : ∀ c : SingChain X n,
      evalCochain n (fun s => if s = τ then (1 : ZMod 2) else 0) c = c τ := by
    intro c
    change Finsupp.linearCombination (ZMod 2) (fun s => if s = τ then (1 : ZMod 2) else 0) c = c τ
    rw [Finsupp.linearCombination_apply]
    by_cases hτ : τ ∈ c.support
    · simp [Finsupp.sum_ite_eq', hτ]
    · simp [Finsupp.sum_ite_eq', hτ, Finsupp.not_mem_support_iff.mp hτ]
  simpa [hval] using h

@[simp] lemma boundary_boundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (c : SingChain X (n + 2)) :
    boundary X n (boundary X (n + 1) c) = 0 := by
  simpa using LinearMap.congr_fun (boundary_comp_boundary X n) c

/-- Augmentation `ε : C_0(X; ℤ₂) → ℤ₂`. -/
noncomputable def aug (X : Type) [TopologicalSpace X] : SingChain X 0 →ₗ[ZMod 2] ZMod 2 :=
  evalCochain 0 (fun _ => 1)

@[simp] lemma aug_single {X : Type} [TopologicalSpace X] (σ : SingSimplex X 0) :
    aug X (Finsupp.single σ 1) = 1 := by simp [aug]

lemma aug_chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SingChain X 0) : aug Y (chainMap f 0 c) = aug X c := by
  suffices (aug Y).comp (chainMap f 0) = aug X by exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp

lemma aug_boundary {X : Type} [TopologicalSpace X] (c : SingChain X 1) :
    aug X (boundary X 0 c) = 0 := by
  suffices (aug X).comp (boundary X 0) = 0 by exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp [Fin.sum_univ_two, CharTwo.add_self_eq_zero]

/-! ### Concrete tensor chain complex `TensorChain X Y n` -/

/-- Basis index for `(C_*(X) ⊗ C_*(Y))_n`. -/
abbrev TensorSimplex (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) : Type :=
  Σ (p : Fin (n + 1)), SingSimplex X p.1 × SingSimplex Y (n - p.1)

/-- Concrete mod-2 tensor product chain group `(C_*(X) ⊗ C_*(Y))_n`. -/
abbrev TensorChain (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) : Type :=
  TensorSimplex X Y n →₀ ZMod 2

/-- Pure tensor `c₁ ⊗ c₂` in `TensorChain X Y n` (for `p + q = n`). -/
noncomputable def pureTensor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] TensorChain X Y n :=
  Finsupp.linearCombination (ZMod 2) fun τ : SingSimplex X p =>
    Finsupp.linearCombination (ZMod 2) fun η : SingSimplex Y q =>
      Finsupp.single
        (⟨⟨p, by omega⟩, (τ, simplexCast (by omega : q = n - p) η)⟩ : TensorSimplex X Y n)
        (1 : ZMod 2)

@[simp] lemma pureTensor_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (τ : SingSimplex X p) (η : SingSimplex Y q) :
    pureTensor hpq (Finsupp.single τ 1) (Finsupp.single η 1) =
      Finsupp.single ⟨⟨p, by omega⟩, (τ, simplexCast (by omega : q = n - p) η)⟩ (1 : ZMod 2) := by
  simp [pureTensor]

lemma pureTensor_cast_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q₁ q₂ n : ℕ} (h : q₁ = q₂) (hpq₂ : p + q₂ = n)
    (c₁ : SingChain X p) (η : SingSimplex Y q₁) :
    pureTensor hpq₂ c₁ (Finsupp.single (simplexCast h η) 1) =
      pureTensor (h ▸ hpq₂) c₁ (Finsupp.single η 1) := by
  subst h; simp

/-- Induced map on `TensorChain` from a pair of continuous maps. -/
noncomputable def tensorChainMap {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] TensorChain X' Y' n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun s : TensorSimplex X Y n => ⟨s.1, (f.comp s.2.1, g.comp s.2.2)⟩)

@[simp] lemma tensorChainMap_single {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (s : TensorSimplex X Y n) (r : ZMod 2) :
    tensorChainMap f g n (Finsupp.single s r) =
      Finsupp.single ⟨s.1, (f.comp s.2.1, g.comp s.2.2)⟩ r := by
  simp [tensorChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma tensorChainMap_pureTensor {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) {p q n : ℕ} (hpq : p + q = n)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorChainMap f g n (pureTensor hpq c₁ c₂) =
      pureTensor hpq (chainMap f p c₁) (chainMap g q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply, chainMap_single, pureTensor_single,
        tensorChainMap_single, simplexCast_comp]

/-- Mod-2 tensor boundary `∂^⊗_n : TensorChain X Y (n + 1) → TensorChain X Y n`. -/
noncomputable def tensorBoundary (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    TensorChain X Y (n + 1) →ₗ[ZMod 2] TensorChain X Y n :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y (n + 1) =>
    (match hp : s.1.1 with
      | 0 => 0
      | p' + 1 =>
        pureTensor (by omega : p' + (n + 1 - s.1.1) = n)
          (boundary X p' (Finsupp.single (simplexCast hp s.2.1) 1))
          (Finsupp.single s.2.2 1)) +
    (match hq : n + 1 - s.1.1 with
      | 0 => 0
      | q' + 1 =>
        pureTensor (by omega : s.1.1 + q' = n)
          (Finsupp.single s.2.1 1)
          (boundary Y q' (Finsupp.single (simplexCast hq s.2.2) 1)))

lemma tensorBoundary_pureTensor_zero_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (c₁ : SingChain X 0) (c₂ : SingChain Y (n + 1)) :
    tensorBoundary X Y n (pureTensor (Nat.zero_add (n + 1)) c₁ c₂) =
      pureTensor (Nat.zero_add n) c₁ (boundary Y n c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1; congr 1
      rw [pureTensor_single]
      simp [tensorBoundary]

lemma tensorBoundary_pureTensor_succ_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (c₁ : SingChain X (n + 1)) (c₂ : SingChain Y 0) :
    tensorBoundary X Y n (pureTensor (Nat.add_zero (n + 1)) c₁ c₂) =
      pureTensor (Nat.add_zero n) (boundary X n c₁) c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1; congr 1
      rw [pureTensor_single]
      simp [tensorBoundary]
      split
      · rfl
      · omega

lemma tensorBoundary_pureTensor_succ_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : (p + 1) + (q + 1) = n + 1)
    (c₁ : SingChain X (p + 1)) (c₂ : SingChain Y (q + 1)) :
    tensorBoundary X Y n (pureTensor hpq c₁ c₂) =
      pureTensor (by omega : p + (q + 1) = n) (boundary X p c₁) c₂ +
      pureTensor (by omega : (p + 1) + q = n) c₁ (boundary Y q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]; abel
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply, smul_add]
      rw [← smul_add, ← smul_add]
      congr 1; congr 1
      rw [pureTensor_single]
      simp only [tensorBoundary, Finsupp.linearCombination_single, one_smul]
      split
      · rename_i h0; omega
      · rename_i q' hq'
        have hqq : q' = q := by omega
        subst hqq
        congr 1
        · simp only [simplexCast_rfl]
          exact pureTensor_cast_right (by omega : q' + 1 = n + 1 - (p + 1)) _ _ _
        · simp only [simplexCast_trans, simplexCast_rfl]

lemma tensorBoundary_tensorChainMap_pureTensor {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) {p q n : ℕ} (hpq : p + q = n + 1)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorBoundary X' Y' n (tensorChainMap f g (n + 1) (pureTensor hpq c₁ c₂)) =
      tensorChainMap f g n (tensorBoundary X Y n (pureTensor hpq c₁ c₂)) := by
  rw [tensorChainMap_pureTensor]
  cases p with
  | zero =>
    have hq : q = n + 1 := by omega
    subst hq; simp [tensorBoundary_pureTensor_zero_succ, tensorChainMap_pureTensor, boundary_chainMap]
  | succ p' =>
    cases q with
    | zero =>
      have hp' : p' = n := by omega
      subst hp'; simp [tensorBoundary_pureTensor_succ_zero, tensorChainMap_pureTensor, boundary_chainMap]
    | succ q' =>
      simp [tensorBoundary_pureTensor_succ_succ, tensorChainMap_pureTensor, boundary_chainMap]

lemma tensorBoundary_tensorChainMap {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (c : TensorChain X Y (n + 1)) :
    tensorBoundary X' Y' n (tensorChainMap f g (n + 1) c) =
      tensorChainMap f g n (tensorBoundary X Y n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle s r =>
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]; simp only [map_smul]; congr 1
    have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (n + 1)) (1 : ZMod 2) =
        pureTensor (by omega : p + (n + 1 - p) = n + 1)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt]; exact tensorBoundary_tensorChainMap_pureTensor f g _ _ _

lemma tensorBoundary_tensorBoundary_pureTensor {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ} (hpq : p + q = n + 2)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorBoundary X Y n (tensorBoundary X Y (n + 1) (pureTensor hpq c₁ c₂)) = 0 := by
  cases p with
  | zero =>
    have hq : q = n + 2 := by omega
    subst hq; simp [tensorBoundary_pureTensor_zero_succ]
  | succ p' =>
    cases q with
    | zero =>
      have hp' : p' = n + 1 := by omega
      subst hp'; simp [tensorBoundary_pureTensor_succ_zero]
    | succ q' =>
      rw [tensorBoundary_pureTensor_succ_succ, map_add]
      cases p' with
      | zero =>
        cases q' with
        | zero =>
          have hn : n = 0 := by omega
          subst hn
          rw [tensorBoundary_pureTensor_zero_succ, tensorBoundary_pureTensor_succ_zero]
          exact add_self_eq_zero_mod2 _
        | succ q'' =>
          have hn : n = q'' + 1 := by omega
          subst hn
          rw [tensorBoundary_pureTensor_zero_succ, tensorBoundary_pureTensor_succ_succ]
          simp only [boundary_boundary, map_zero, add_zero]
          exact add_self_eq_zero_mod2 _
      | succ p'' =>
        cases q' with
        | zero =>
          have hn : n = p'' + 1 := by omega
          subst hn
          rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_succ_zero]
          simp only [boundary_boundary, map_zero, LinearMap.zero_apply, zero_add]
          exact add_self_eq_zero_mod2 _
        | succ q'' =>
          rw [tensorBoundary_pureTensor_succ_succ, tensorBoundary_pureTensor_succ_succ]
          simp only [boundary_boundary, map_zero, LinearMap.zero_apply, zero_add, add_zero]
          exact add_self_eq_zero_mod2 _

lemma tensorBoundary_comp_tensorBoundary (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) :
    (tensorBoundary X Y n).comp (tensorBoundary X Y (n + 1)) = 0 := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  have hpt : Finsupp.single (⟨⟨p, hp⟩, (τ, η)⟩ : TensorSimplex X Y (n + 2)) (1 : ZMod 2) =
      pureTensor (by omega : p + (n + 2 - p) = n + 2)
        (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
  rw [hpt]; exact tensorBoundary_tensorBoundary_pureTensor _ _ _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

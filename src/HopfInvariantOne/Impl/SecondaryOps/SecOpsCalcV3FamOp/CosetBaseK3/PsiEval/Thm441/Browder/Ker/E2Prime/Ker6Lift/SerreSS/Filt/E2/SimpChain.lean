import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.FiberEdge

/-!
# Simplicial Mod-2 Chains and Tensor Product Chain Complex

Defines product simplicial sets `simpProd`, simplicial mod-2 chain complexes `SimpChain`,
and tensor product chain complexes `SimpTensorChain` with their boundary operators and functoriality.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup

/-! ## Section 1: Product of Simplicial Sets -/

/-- Cartesian product of simplicial sets. -/
def simpProd (S T : SimpSet) : SimpSet where
  obj n := S.obj n × T.obj n
  map f x := (S.map f x.1, T.map f x.2)
  map_id x := Prod.ext (S.map_id x.1) (T.map_id x.2)
  map_comp f g x := Prod.ext (S.map_comp f g x.1) (T.map_comp f g x.2)

/-- First projection `S × T → S`. -/
def simpProdFst (S T : SimpSet) : SimpMap (simpProd S T) S where
  toFun _ x := x.1
  naturality _ _ := rfl

/-- Second projection `S × T → T`. -/
def simpProdSnd (S T : SimpSet) : SimpMap (simpProd S T) T where
  toFun _ x := x.2
  naturality _ _ := rfl

/-- Functorial product of simplicial maps `f × g : S × T → S' × T'`. -/
def simpProdMap {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T') :
    SimpMap (simpProd S T) (simpProd S' T') where
  toFun n x := (f.toFun n x.1, g.toFun n x.2)
  naturality α x := Prod.ext (f.naturality α x.1) (g.naturality α x.2)

/-- Composition of simplicial maps. -/
def simpMapComp' {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) : SimpMap S U where
  toFun n x := g.toFun n (f.toFun n x)
  naturality α x := by dsimp only; rw [f.naturality, g.naturality]

/-! ## Section 2: Simplicial Mod-2 Chain Complex -/

/-- Simplicial mod-2 `n`-chains on a simplicial set `S`. -/
abbrev SimpChain (S : SimpSet) (n : ℕ) : Type := S.obj n →₀ ZMod 2

/-- Cast a simplex along a degree equality. -/
def simpSimplexCast {S : SimpSet} {m n : ℕ} (h : m = n) (σ : S.obj m) : S.obj n :=
  h ▸ σ

@[simp] lemma simpSimplexCast_rfl {S : SimpSet} {n : ℕ} (σ : S.obj n) :
    simpSimplexCast rfl σ = σ := rfl

@[simp] lemma simpSimplexCast_trans {S : SimpSet} {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (σ : S.obj a) :
    simpSimplexCast h2 (simpSimplexCast h1 σ) = simpSimplexCast (h1.trans h2) σ := by
  subst h1; subst h2; rfl

/-- Induced chain map `f_* : C_n(S) →ₗ C_n(T)`. -/
noncomputable def simpChainMap {S T : SimpSet} (f : SimpMap S T) (n : ℕ) :
    SimpChain S n →ₗ[ZMod 2] SimpChain T n :=
  Finsupp.linearCombination (ZMod 2) fun σ => Finsupp.single (f.toFun n σ) (1 : ZMod 2)

@[simp] lemma simpChainMap_single {S T : SimpSet} (f : SimpMap S T) (n : ℕ) (σ : S.obj n) :
    simpChainMap f n (Finsupp.single σ 1) = Finsupp.single (f.toFun n σ) 1 := by
  simp [simpChainMap]

lemma simpChainMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) (n : ℕ) :
    (simpChainMap g n).comp (simpChainMap f n) = simpChainMap (simpMapComp' g f) n := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp [simpMapComp']

/-- Mod-2 simplicial boundary operator `∂_n : C_{n+1}(S) →ₗ C_n(S)`. -/
noncomputable def simpBoundary (S : SimpSet) (n : ℕ) :
    SimpChain S (n + 1) →ₗ[ZMod 2] SimpChain S n :=
  Finsupp.linearCombination (ZMod 2) fun σ =>
    ∑ i : Fin (n + 2), Finsupp.single (S.map (SimplexCategory.δ i) σ) (1 : ZMod 2)

@[simp] lemma simpBoundary_single (S : SimpSet) (n : ℕ) (σ : S.obj (n + 1)) :
    simpBoundary S n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), Finsupp.single (S.map (SimplexCategory.δ i) σ) (1 : ZMod 2) := by
  simp [simpBoundary]

lemma simpBoundary_chainMap {S T : SimpSet} (f : SimpMap S T) (n : ℕ) (c : SimpChain S (n + 1)) :
    simpBoundary T n (simpChainMap f (n + 1) c) = simpChainMap f n (simpBoundary S n c) := by
  suffices (simpBoundary T n).comp (simpChainMap f (n + 1)) =
      (simpChainMap f n).comp (simpBoundary S n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpChainMap_single, simpBoundary_single,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [f.naturality]

/-- Evaluate a simplicial `n`-cochain on an `n`-chain. -/
noncomputable def evalSimpCochain {S : SimpSet} (n : ℕ) (φ : SimpCochain S n) :
    SimpChain S n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp] lemma evalSimpCochain_single {S : SimpSet} (n : ℕ) (φ : SimpCochain S n) (σ : S.obj n) :
    evalSimpCochain n φ (Finsupp.single σ 1) = φ σ := by
  simp [evalSimpCochain]

lemma evalSimpCochain_coboundary {S : SimpSet} (n : ℕ) (φ : SimpCochain S n)
    (c : SimpChain S (n + 1)) :
    evalSimpCochain (n + 1) (simpCoboundary S n φ) c = evalSimpCochain n φ (simpBoundary S n c) := by
  suffices evalSimpCochain (n + 1) (simpCoboundary S n φ) =
      (evalSimpCochain n φ).comp (simpBoundary S n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp [evalSimpCochain, simpCoboundary, simpBoundary]

lemma evalSimpCochain_pullback {S T : SimpSet} (f : SimpMap S T) (n : ℕ)
    (φ : SimpCochain T n) (c : SimpChain S n) :
    evalSimpCochain n (simpCochainPullback f n φ) c = evalSimpCochain n φ (simpChainMap f n c) := by
  suffices evalSimpCochain n (simpCochainPullback f n φ) =
      (evalSimpCochain n φ).comp (simpChainMap f n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp [simpCochainPullback]

lemma evalSimpCochain_delta {S : SimpSet} {n : ℕ} (τ : S.obj n) (c : SimpChain S n) :
    evalSimpCochain n (fun σ => if σ = τ then (1 : ZMod 2) else 0) c = c τ := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp
    rw [h1, map_smul, evalSimpCochain_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]

lemma simpBoundary_boundary (S : SimpSet) (n : ℕ) (c : SimpChain S (n + 2)) :
    simpBoundary S n (simpBoundary S (n + 1) c) = 0 := by
  ext τ
  rw [← evalSimpCochain_delta τ, ← evalSimpCochain_coboundary, ← evalSimpCochain_coboundary]
  have h0 : simpCoboundary S (n + 1) (simpCoboundary S n (fun σ => if σ = τ then 1 else 0)) = 0 :=
    LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S n) _
  rw [h0]; simp [evalSimpCochain]

/-- Augmentation `ε : C_0(S) →ₗ ZMod 2`. -/
noncomputable def simpAug (S : SimpSet) : SimpChain S 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ => (1 : ZMod 2))

@[simp] lemma simpAug_single (S : SimpSet) (σ : S.obj 0) :
    simpAug S (Finsupp.single σ 1) = 1 := by simp [simpAug]

lemma simpAug_boundary (S : SimpSet) (c : SimpChain S 1) :
    simpAug S (simpBoundary S 0 c) = 0 := by
  suffices (simpAug S).comp (simpBoundary S 0) = 0 by exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp [simpBoundary_single, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

/-! ## Section 3: Tensor Product Chain Complex -/

/-- Basis index for `(C_*(S) ⊗ C_*(T))_n`. -/
abbrev SimpTensorSimplex (S T : SimpSet) (n : ℕ) : Type :=
  Σ p : Fin (n + 1), S.obj p.1 × T.obj (n - p.1)

/-- Degree-`n` tensor product chain module `(C_*(S) ⊗ C_*(T))_n`. -/
abbrev SimpTensorChain (S T : SimpSet) (n : ℕ) : Type :=
  SimpTensorSimplex S T n →₀ ZMod 2

/-- Pure tensor `c₁ ⊗ c₂` in `SimpTensorChain S T n`. -/
noncomputable def simpPureTensor {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n) :
    SimpChain S p →ₗ[ZMod 2] SimpChain T q →ₗ[ZMod 2] SimpTensorChain S T n :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun r => r • (Finsupp.linearCombination (ZMod 2) fun τ =>
        Finsupp.single (⟨⟨p, by omega⟩, (σ, simpSimplexCast (by omega : q = n - p) τ)⟩ :
          SimpTensorSimplex S T n) (1 : ZMod 2))
      map_add' := fun r₁ r₂ => by ext; simp [add_smul]
      map_smul' := fun a r => by ext; simp [mul_smul] }

@[simp] lemma simpPureTensor_single {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (σ : S.obj p) (τ : T.obj q) :
    simpPureTensor hpq (Finsupp.single σ 1) (Finsupp.single τ 1) =
      Finsupp.single (⟨⟨p, by omega⟩, (σ, simpSimplexCast (by omega : q = n - p) τ)⟩ :
        SimpTensorSimplex S T n) 1 := by
  simp [simpPureTensor]

/-- Induced map `f_* ⊗ g_*` on tensor chains. -/
noncomputable def simpTensorChainMap {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    (n : ℕ) : SimpTensorChain S T n →ₗ[ZMod 2] SimpTensorChain S' T' n :=
  Finsupp.linearCombination (ZMod 2) fun s =>
    Finsupp.single (⟨s.1, (f.toFun s.1.1 s.2.1, g.toFun (n - s.1.1) s.2.2)⟩ :
      SimpTensorSimplex S' T' n) 1

@[simp] lemma simpTensorChainMap_single {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    (n : ℕ) (s : SimpTensorSimplex S T n) :
    simpTensorChainMap f g n (Finsupp.single s 1) =
      Finsupp.single ⟨s.1, (f.toFun s.1.1 s.2.1, g.toFun (n - s.1.1) s.2.2)⟩ 1 := by
  simp [simpTensorChainMap]

lemma simpTensorChainMap_pureTensor {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    {p q n : ℕ} (hpq : p + q = n) (c₁ : SimpChain S p) (c₂ : SimpChain T q) :
    simpTensorChainMap f g n (simpPureTensor hpq c₁ c₂) =
      simpPureTensor hpq (simpChainMap f p c₁) (simpChainMap g q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by simp
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, simpTensorChainMap_single,
        simpChainMap_single]
      congr 2
      have hq : n - p = q := by omega
      subst hq; rfl

/-- Mod-2 boundary operator `∂^⊗_n : (C_*(S) ⊗ C_*(T))_{n+1} →ₗ (C_*(S) ⊗ C_*(T))_n`. -/
noncomputable def simpTensorBoundary (S T : SimpSet) (n : ℕ) :
    SimpTensorChain S T (n + 1) →ₗ[ZMod 2] SimpTensorChain S T n :=
  Finsupp.linearCombination (ZMod 2) fun s =>
    (match hp : s.1.1 with
     | 0 => 0
     | p' + 1 => simpPureTensor (by omega : p' + (n + 1 - (p' + 1)) = n)
         (simpBoundary S p' (Finsupp.single (simpSimplexCast hp s.2.1) 1))
         (Finsupp.single (simpSimplexCast (by omega : n + 1 - s.1.1 = n + 1 - (p' + 1)) s.2.2) 1)) +
    (match hq : n + 1 - s.1.1 with
     | 0 => 0
     | q' + 1 => simpPureTensor (by omega : s.1.1 + q' = n)
         (Finsupp.single s.2.1 1)
         (simpBoundary T q' (Finsupp.single (simpSimplexCast hq s.2.2) 1)))

lemma simpTensorBoundary_pureTensor_zero_succ (S T : SimpSet) {n : ℕ}
    (c₁ : SimpChain S 0) (c₂ : SimpChain T (n + 1)) :
    simpTensorBoundary S T n (simpPureTensor (Nat.zero_add (n + 1)) c₁ c₂) =
      simpPureTensor (Nat.zero_add n) c₁ (simpBoundary T n c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by simp
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single]
      congr 2; simp [simpTensorBoundary]

lemma simpTensorBoundary_pureTensor_succ_zero (S T : SimpSet) {n : ℕ}
    (c₁ : SimpChain S (n + 1)) (c₂ : SimpChain T 0) :
    simpTensorBoundary S T n (simpPureTensor (Nat.add_zero (n + 1)) c₁ c₂) =
      simpPureTensor (Nat.add_zero n) (simpBoundary S n c₁) c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by simp
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single]
      congr 2
      simp only [simpTensorBoundary, Finsupp.linearCombination_single, one_smul]
      split
      · simp [simpSimplexCast_trans]
      · omega

lemma simpTensorBoundary_pureTensor_succ_succ (S T : SimpSet) {p q n : ℕ}
    (hpq : (p + 1) + (q + 1) = n + 1) (c₁ : SimpChain S (p + 1)) (c₂ : SimpChain T (q + 1)) :
    simpTensorBoundary S T n (simpPureTensor hpq c₁ c₂) =
      simpPureTensor (by omega : p + (q + 1) = n) (simpBoundary S p c₁) c₂ +
      simpPureTensor (by omega : (p + 1) + q = n) c₁ (simpBoundary T q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]; abel
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by simp
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, ← smul_add]
      congr 2
      simp only [simpTensorBoundary, Finsupp.linearCombination_single, one_smul]
      congr 1
      · simp [simpSimplexCast_trans]
      · split
        · omega
        · next q' hq' =>
          have hq : q' = q := by omega
          subst hq
          simp [simpSimplexCast_trans]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

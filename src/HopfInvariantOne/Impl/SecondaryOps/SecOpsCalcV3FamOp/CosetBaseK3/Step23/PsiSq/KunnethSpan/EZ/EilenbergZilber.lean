import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.AW
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Cone

/-!
# Acyclic-Models Eilenberg–Zilber Chain Map and Homotopy

Constructs:
1. Natural chain map `ezMap X Y n : TensorChain X Y n →ₗ[ZMod 2] SingChain (X × Y) n`
   satisfying `∂ ∘ ezMap = ezMap ∘ ∂^⊗`.
2. Natural chain homotopy `hMap X Y n : SingChain (X × Y) n →ₗ[ZMod 2] SingChain (X × Y) (n + 1)`
   satisfying `∂ h_n + h_{n-1} ∂ = id + ezMap ∘ awMap`.
3. Cohomological consequence: every cocycle `φ` on `X × Y` is cohomologous to `awPullback n Ψ`
   for the tensor cocycle `Ψ = (evalCochain n φ).comp (ezMap X Y n)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

lemma stdSimplex_zero_eq_vtx0 (t : StdSimplex 0) : t = vtx0 0 := by
  refine Subtype.ext <| funext fun i => ?_
  fin_cases i
  have h : ∑ j : Fin 1, t.1 j = 1 := t.2
  simp [Fin.sum_univ_one] at h
  simp [vtx0, h]

/-! ### Eilenberg–Zilber chain map `ezMap` -/

/-- Build a natural linear map `TensorChain X Y n → SingChain (X × Y) n` from universal models. -/
noncomputable def ezMapOfUniv {n : ℕ}
    (u : ∀ (p q : ℕ), p + q = n → SingChain (StdSimplex p × StdSimplex q) n)
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TensorChain X Y n →ₗ[ZMod 2] SingChain (X × Y) n :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    chainMap (ContinuousMap.prodMap s.2.1 s.2.2) n (u s.1.1 (n - s.1.1) (by omega))

lemma ezMapOfUniv_natural {n : ℕ}
    (u : ∀ (p q : ℕ), p + q = n → SingChain (StdSimplex p × StdSimplex q) n)
    {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (c : TensorChain X Y n) :
    ezMapOfUniv u X' Y' (tensorChainMap f g n c) =
      chainMap (ContinuousMap.prodMap f g) n (ezMapOfUniv u X Y c) := by
  suffices (ezMapOfUniv u X' Y').comp (tensorChainMap f g n) =
      (chainMap (ContinuousMap.prodMap f g) n).comp (ezMapOfUniv u X Y) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tensorChainMap_single, ezMapOfUniv,
    Finsupp.linearCombination_single, one_smul]
  rw [← LinearMap.comp_apply, ← chainMap_comp]
  congr 1

/-- Universal Eilenberg–Zilber chains `ezUniv n p q hpq ∈ C_n(Δ^p × Δ^q; ℤ₂)`. -/
noncomputable def ezUniv : ∀ (n p q : ℕ), p + q = n → SingChain (StdSimplex p × StdSimplex q) n
  | 0, p, q, _ =>
    Finsupp.single (ContinuousMap.const (StdSimplex 0) (prodBasepoint p q)) (1 : ZMod 2)
  | n + 1, p, q, hpq =>
    coneOp (prodBasepoint p q) n
      (ezMapOfUniv (ezUniv n) (StdSimplex p) (StdSimplex q)
        (tensorBoundary (StdSimplex p) (StdSimplex q) n
          (pureTensor hpq (Finsupp.single (ContinuousMap.id _) 1)
            (Finsupp.single (ContinuousMap.id _) 1))))

/-- Eilenberg–Zilber chain map `EZ_n : (C_*(X) ⊗ C_*(Y))_n → C_n(X × Y; ℤ₂)`. -/
noncomputable def ezMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    TensorChain X Y n →ₗ[ZMod 2] SingChain (X × Y) n :=
  ezMapOfUniv (ezUniv n) X Y

lemma ezMap_natural {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (c : TensorChain X Y n) :
    ezMap X' Y' n (tensorChainMap f g n c) =
      chainMap (ContinuousMap.prodMap f g) n (ezMap X Y n c) :=
  ezMapOfUniv_natural (ezUniv n) f g c

lemma ezMap_zero_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : TensorSimplex X Y 0) :
    ezMap X Y 0 (Finsupp.single s 1) =
      Finsupp.single (ContinuousMap.prodMk
        (simplexCast (by omega : s.1.1 = 0) s.2.1)
        (simplexCast (by omega : 0 - s.1.1 = 0) s.2.2)) (1 : ZMod 2) := by
  rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
  have hp0 : p = 0 := by omega
  subst hp0
  simp only [ezMap, ezMapOfUniv, Finsupp.linearCombination_single, one_smul, ezUniv,
    chainMap_single, simplexCast_rfl]
  congr 1
  ext t
  · change τ (vtx0 0) = τ t; rw [stdSimplex_zero_eq_vtx0 t]
  · change η (vtx0 0) = η t; rw [stdSimplex_zero_eq_vtx0 t]

lemma aug_ezMap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : TensorChain X Y 0) :
    aug (X × Y) (ezMap X Y 0 c) = Finsupp.linearCombination (ZMod 2) (fun _ => (1 : ZMod 2)) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle s r =>
    rw [← Finsupp.smul_single_one s r]
    simp only [map_smul, ezMap_zero_single, aug_single, Finsupp.linearCombination_single, one_smul]

lemma boundary_ezUniv_zero {p q : ℕ} (hpq : p + q = 1) :
    boundary (StdSimplex p × StdSimplex q) 0 (ezUniv 1 p q hpq) =
      ezMap (StdSimplex p) (StdSimplex q) 0
        (tensorBoundary (StdSimplex p) (StdSimplex q) 0
          (pureTensor hpq (Finsupp.single (ContinuousMap.id _) 1)
            (Finsupp.single (ContinuousMap.id _) 1))) := by
  unfold ezUniv
  rw [boundary_coneOp_zero]
  suffices haug : aug (StdSimplex p × StdSimplex q)
      (ezMap (StdSimplex p) (StdSimplex q) 0
        (tensorBoundary (StdSimplex p) (StdSimplex q) 0
          (pureTensor hpq (Finsupp.single (ContinuousMap.id _) 1)
            (Finsupp.single (ContinuousMap.id _) 1)))) = 0 by
    change ezMap (StdSimplex p) (StdSimplex q) 0 _ +
      (aug (StdSimplex p × StdSimplex q) (ezMap (StdSimplex p) (StdSimplex q) 0 _)) • _ = _
    rw [haug, zero_smul, add_zero]
  rw [aug_ezMap_zero]
  cases p with
  | zero =>
    have hq : q = 1 := by omega
    subst hq
    rw [tensorBoundary_pureTensor_zero_succ]
    simp [boundary_single, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  | succ p' =>
    have hp' : p' = 0 := by omega
    have hq : q = 0 := by omega
    subst hp'; subst hq
    rw [tensorBoundary_pureTensor_succ_zero]
    simp [boundary_single, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

lemma boundary_ezMap : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : TensorChain X Y (n + 1)),
    boundary (X × Y) n (ezMap X Y (n + 1) c) = ezMap X Y n (tensorBoundary X Y n c)
  | 0, X, Y, _, _, c => by
    suffices (boundary (X × Y) 0).comp (ezMap X Y 1) = (ezMap X Y 0).comp (tensorBoundary X Y 0) by
      exact LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ezMap, ezMapOfUniv,
      Finsupp.linearCombination_single, one_smul]
    rw [boundary_chainMap, boundary_ezUniv_zero]
    change chainMap (ContinuousMap.prodMap τ η) 0 (ezMap _ _ 0 _) = _
    rw [← ezMap_natural, ← tensorBoundary_tensorChainMap, tensorChainMap_pureTensor]
    simp only [chainMap_single, ContinuousMap.comp_id]
    congr 2
    rw [pureTensor_single]; simp
  | m + 1, X, Y, _, _, c => by
    suffices (boundary (X × Y) (m + 1)).comp (ezMap X Y (m + 2)) =
        (ezMap X Y (m + 1)).comp (tensorBoundary X Y (m + 1)) by
      exact LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ezMap, ezMapOfUniv,
      Finsupp.linearCombination_single, one_smul]
    rw [boundary_chainMap]
    have hcycle : boundary (StdSimplex p × StdSimplex (m + 2 - p)) m
        (ezMap (StdSimplex p) (StdSimplex (m + 2 - p)) (m + 1)
          (tensorBoundary (StdSimplex p) (StdSimplex (m + 2 - p)) (m + 1)
            (pureTensor (by omega : p + (m + 2 - p) = m + 2)
              (Finsupp.single (ContinuousMap.id _) 1)
              (Finsupp.single (ContinuousMap.id _) 1)))) = 0 := by
      rw [boundary_ezMap m]
      have h0 := LinearMap.congr_fun
        (tensorBoundary_comp_tensorBoundary (StdSimplex p) (StdSimplex (m + 2 - p)) m)
        (pureTensor (by omega : p + (m + 2 - p) = m + 2)
          (Finsupp.single (ContinuousMap.id _) 1)
          (Finsupp.single (ContinuousMap.id _) 1))
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      rw [h0, map_zero]
    have huniv : boundary (StdSimplex p × StdSimplex (m + 2 - p)) (m + 1)
        (ezUniv (m + 2) p (m + 2 - p) (by omega)) =
        ezMap (StdSimplex p) (StdSimplex (m + 2 - p)) (m + 1)
          (tensorBoundary (StdSimplex p) (StdSimplex (m + 2 - p)) (m + 1)
            (pureTensor (by omega : p + (m + 2 - p) = m + 2)
              (Finsupp.single (ContinuousMap.id _) 1)
              (Finsupp.single (ContinuousMap.id _) 1))) := by
      unfold ezUniv
      rw [boundary_coneOp_succ]
      change _ + coneOp _ m (boundary _ m (ezMap _ _ (m + 1) _)) = _
      rw [hcycle, map_zero, add_zero]
      rfl
    rw [huniv]
    change chainMap (ContinuousMap.prodMap τ η) (m + 1) (ezMap _ _ (m + 1) _) = _
    rw [← ezMap_natural, ← tensorBoundary_tensorChainMap, tensorChainMap_pureTensor]
    simp only [chainMap_single, ContinuousMap.comp_id]
    congr 2
    rw [pureTensor_single]; simp

/-! ### Chain homotopy `hMap` between `id` and `ezMap ∘ awMap` -/

/-- Universal diagonal simplex `Δ^n → Δ^n × Δ^n`. -/
def diagSimplex (n : ℕ) : SingSimplex (StdSimplex n × StdSimplex n) n :=
  ContinuousMap.prodMk (ContinuousMap.id (StdSimplex n)) (ContinuousMap.id (StdSimplex n))

/-- Build a natural homotopy map `SingChain (X × Y) n → SingChain (X × Y) (n + 1)` from a model chain. -/
noncomputable def hMapOfUniv {n : ℕ} (v : SingChain (StdSimplex n × StdSimplex n) (n + 1))
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    SingChain (X × Y) n →ₗ[ZMod 2] SingChain (X × Y) (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun σ : SingSimplex (X × Y) n =>
    chainMap (ContinuousMap.prodMap (ContinuousMap.fst.comp σ) (ContinuousMap.snd.comp σ)) (n + 1) v

lemma hMapOfUniv_natural {n : ℕ} (v : SingChain (StdSimplex n × StdSimplex n) (n + 1))
    {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (c : SingChain (X × Y) n) :
    hMapOfUniv v X' Y' (chainMap (ContinuousMap.prodMap f g) n c) =
      chainMap (ContinuousMap.prodMap f g) (n + 1) (hMapOfUniv v X Y c) := by
  suffices (hMapOfUniv v X' Y').comp (chainMap (ContinuousMap.prodMap f g) n) =
      (chainMap (ContinuousMap.prodMap f g) (n + 1)).comp (hMapOfUniv v X Y) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chainMap_single, hMapOfUniv,
    Finsupp.linearCombination_single, one_smul]
  rw [← LinearMap.comp_apply, ← chainMap_comp]
  congr 1

/-- Universal homotopy chain `hUniv n ∈ C_{n+1}(Δ^n × Δ^n; ℤ₂)`. -/
noncomputable def hUniv : ∀ (n : ℕ), SingChain (StdSimplex n × StdSimplex n) (n + 1)
  | 0 => 0
  | n + 1 =>
    coneOp (prodBasepoint (n + 1) (n + 1)) (n + 1)
      (Finsupp.single (diagSimplex (n + 1)) 1 +
        ezMap (StdSimplex (n + 1)) (StdSimplex (n + 1)) (n + 1)
          (awMap (StdSimplex (n + 1)) (StdSimplex (n + 1)) (n + 1)
            (Finsupp.single (diagSimplex (n + 1)) 1)) +
        hMapOfUniv (hUniv n) (StdSimplex (n + 1)) (StdSimplex (n + 1))
          (boundary (StdSimplex (n + 1) × StdSimplex (n + 1)) n
            (Finsupp.single (diagSimplex (n + 1)) 1)))

/-- Natural chain homotopy `hMap X Y n : C_n(X × Y; ℤ₂) → C_{n+1}(X × Y; ℤ₂)`. -/
noncomputable def hMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    SingChain (X × Y) n →ₗ[ZMod 2] SingChain (X × Y) (n + 1) :=
  hMapOfUniv (hUniv n) X Y

lemma hMap_natural {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (c : SingChain (X × Y) n) :
    hMap X' Y' n (chainMap (ContinuousMap.prodMap f g) n c) =
      chainMap (ContinuousMap.prodMap f g) (n + 1) (hMap X Y n c) :=
  hMapOfUniv_natural (hUniv n) f g c

lemma ezMap_awMap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : SingChain (X × Y) 0) :
    ezMap X Y 0 (awMap X Y 0 c) = c := by
  suffices (ezMap X Y 0).comp (awMap X Y 0) = LinearMap.id by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, awMap_single,
    awSimplex, pureTensor_single]
  change ezMap X Y 0 (∑ x : Fin 1, _) = _
  rw [Fin.sum_univ_one, ezMap_zero_single]
  simp only [Fin.val_zero, Nat.sub_zero, simplexCast_rfl]
  congr 1
  refine ContinuousMap.ext fun t => Prod.ext ?_ ?_
  · change (σ (frontFaceMap 0 0 t)).1 = (σ t).1
    rw [stdSimplex_zero_eq_vtx0 (frontFaceMap 0 0 t), stdSimplex_zero_eq_vtx0 t]
  · change (σ (backFaceMap 0 0 t)).2 = (σ t).2
    rw [stdSimplex_zero_eq_vtx0 (backFaceMap 0 0 t), stdSimplex_zero_eq_vtx0 t]

lemma boundary_hMap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : SingChain (X × Y) 0) :
    boundary (X × Y) 0 (hMap X Y 0 c) = c + ezMap X Y 0 (awMap X Y 0 c) := by
  rw [ezMap_awMap_zero, add_self_eq_zero_mod2]
  have hh : hMap X Y 0 = 0 := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp [hMap, hMapOfUniv, hUniv]
  rw [hh, LinearMap.zero_apply, map_zero]

lemma boundary_hMap_succ : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : SingChain (X × Y) (n + 1)),
    boundary (X × Y) (n + 1) (hMap X Y (n + 1) c) + hMap X Y n (boundary (X × Y) n c) =
      c + ezMap X Y (n + 1) (awMap X Y (n + 1) c)
  | n, X, Y, _, _, c => by
    suffices ((boundary (X × Y) (n + 1)).comp (hMap X Y (n + 1))) +
        ((hMap X Y n).comp (boundary (X × Y) n)) =
        LinearMap.id + (ezMap X Y (n + 1)).comp (awMap X Y (n + 1)) by
      exact LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    let f := ContinuousMap.prodMap (ContinuousMap.fst.comp σ) (ContinuousMap.snd.comp σ)
    have hσ : σ = f.comp (diagSimplex (n + 1)) := by ext t <;> rfl
    have hcycle : boundary (StdSimplex (n + 1) × StdSimplex (n + 1)) n
        (Finsupp.single (diagSimplex (n + 1)) 1 +
          ezMap _ _ (n + 1) (awMap _ _ (n + 1) (Finsupp.single (diagSimplex (n + 1)) 1)) +
          hMap _ _ n (boundary _ n (Finsupp.single (diagSimplex (n + 1)) 1))) = 0 := by
      simp only [map_add, boundary_ezMap, tensorBoundary_awMap]
      cases n with
      | zero =>
        rw [boundary_hMap_zero]
        have h1 : ∀ a b : SingChain (StdSimplex 1 × StdSimplex 1) 0,
            a + b + (a + b) = 0 := fun a b => add_self_eq_zero_mod2 (a + b)
        exact h1 _ _
      | succ m =>
        have ih := boundary_hMap_succ m
          (boundary (StdSimplex (m + 2) × StdSimplex (m + 2)) (m + 1)
            (Finsupp.single (diagSimplex (m + 2)) 1))
        simp only [boundary_boundary, map_zero, add_zero] at ih
        rw [ih]
        exact add_self_eq_zero_mod2 _
    have huniv : boundary (StdSimplex (n + 1) × StdSimplex (n + 1)) (n + 1) (hUniv (n + 1)) =
        Finsupp.single (diagSimplex (n + 1)) 1 +
          ezMap _ _ (n + 1) (awMap _ _ (n + 1) (Finsupp.single (diagSimplex (n + 1)) 1)) +
          hMap _ _ n (boundary _ n (Finsupp.single (diagSimplex (n + 1)) 1)) := by
      unfold hUniv
      rw [boundary_coneOp_succ]
      change Finsupp.single (diagSimplex (n + 1)) 1 +
          ezMap _ _ (n + 1) (awMap _ _ (n + 1) (Finsupp.single (diagSimplex (n + 1)) 1)) +
          hMap _ _ n (boundary _ n (Finsupp.single (diagSimplex (n + 1)) 1)) +
        coneOp _ n (boundary _ n
          (Finsupp.single (diagSimplex (n + 1)) 1 +
            ezMap _ _ (n + 1) (awMap _ _ (n + 1) (Finsupp.single (diagSimplex (n + 1)) 1)) +
            hMap _ _ n (boundary _ n (Finsupp.single (diagSimplex (n + 1)) 1)))) = _
      rw [hcycle, map_zero, add_zero]
    have hhf : hMap X Y (n + 1) (Finsupp.single σ 1) = chainMap f (n + 1 + 1) (hUniv (n + 1)) := by
      simp [hMap, hMapOfUniv, f]
    have hL : boundary (X × Y) (n + 1) (hMap X Y (n + 1) (Finsupp.single σ 1)) =
        Finsupp.single σ 1 + ezMap X Y (n + 1) (awMap X Y (n + 1) (Finsupp.single σ 1)) +
        hMap X Y n (boundary (X × Y) n (Finsupp.single σ 1)) := by
      rw [hhf, boundary_chainMap, huniv, map_add, map_add, chainMap_single, ← hσ]
      rw [← ezMap_natural, ← awMap_chainMap, chainMap_single, ← hσ]
      rw [← hMap_natural, ← boundary_chainMap, chainMap_single, ← hσ]
    rw [hL, add_assoc, add_self_eq_zero_mod2, add_zero]

/-! ### Cohomological reduction to `awPullback` -/

/-- Every singular cocycle `φ` on `X × Y` is cohomologous to `awPullback n ((evalCochain n φ).comp (ezMap X Y n))`. -/
lemma cohomologous_awPullback_ezMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (φ : LinearMap.ker (coboundary (X × Y) n)) :
    let Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2 := (evalCochain n φ.1).comp (ezMap X Y n)
    (Ψ.comp (tensorBoundary X Y n) = 0) ∧
    (toCohomologyClass n φ =
      toCohomologyClass n ⟨awPullback n Ψ, by
        change coboundary (X × Y) n (awPullback n Ψ) = 0
        rw [coboundary_awPullback]
        have hcoc : Ψ.comp (tensorBoundary X Y n) = 0 := by
          ext c
          simp only [Ψ, LinearMap.comp_apply, LinearMap.zero_apply, ← boundary_ezMap,
            ← evalCochain_coboundary]
          have hφ : coboundary (X × Y) n φ.1 = 0 := φ.2
          rw [hφ, map_zero, LinearMap.zero_apply]
        rw [hcoc, awPullback_zero]⟩) := by
  intro Ψ
  have hcoc : Ψ.comp (tensorBoundary X Y n) = 0 := by
    ext c
    simp only [Ψ, LinearMap.comp_apply, LinearMap.zero_apply, ← boundary_ezMap,
      ← evalCochain_coboundary]
    have hφ : coboundary (X × Y) n φ.1 = 0 := φ.2
    rw [hφ, map_zero, LinearMap.zero_apply]
  refine ⟨hcoc, ?_⟩
  cases n with
  | zero =>
    congr 1
    apply Subtype.ext
    ext σ
    simp only [awPullback, Ψ, LinearMap.comp_apply, ezMap_awMap_zero, evalCochain_single]
  | succ m =>
    change Submodule.Quotient.mk φ = Submodule.Quotient.mk ⟨awPullback (m + 1) Ψ, _⟩
    rw [Submodule.Quotient.eq]
    refine ⟨fun τ => evalCochain (m + 1) φ.1 (hMap X Y m (Finsupp.single τ 1)), ?_⟩
    apply Subtype.ext
    ext σ
    change ∑ i : Fin (m + 2), evalCochain (m + 1) φ.1 (hMap X Y m (Finsupp.single (σ.comp (faceMap i)) 1)) =
      φ.1 σ - evalCochain (m + 1) φ.1 (ezMap X Y (m + 1) (awMap X Y (m + 1) (Finsupp.single σ 1)))
    have hsum : ∑ i : Fin (m + 2), evalCochain (m + 1) φ.1 (hMap X Y m (Finsupp.single (σ.comp (faceMap i)) 1)) =
        evalCochain (m + 1) φ.1 (hMap X Y m (boundary (X × Y) m (Finsupp.single σ 1))) := by
      simp [boundary_single, map_sum]
    rw [hsum]
    have hhom := congrArg (evalCochain (m + 1) φ.1) (boundary_hMap_succ m (Finsupp.single σ 1))
    simp only [map_add, evalCochain_single] at hhom
    have h0 : evalCochain (m + 1) φ.1 (boundary (X × Y) (m + 1) (hMap X Y (m + 1) (Finsupp.single σ 1))) = 0 := by
      rw [← evalCochain_coboundary]
      have hφ : coboundary (X × Y) (m + 1) φ.1 = 0 := φ.2
      rw [hφ, map_zero, LinearMap.zero_apply]
    rw [h0, zero_add] at hhom
    rw [hhom, sub_eq_add_neg, CharTwo.neg_eq]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

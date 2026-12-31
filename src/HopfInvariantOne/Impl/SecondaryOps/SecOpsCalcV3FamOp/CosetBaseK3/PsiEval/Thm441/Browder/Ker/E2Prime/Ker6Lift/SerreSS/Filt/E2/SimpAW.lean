import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.SimpChain

/-!
# Simplicial Alexander–Whitney Chain Map and Tensor Cochain Evaluation

Proves naturality of `simpTensorBoundary`, defines `simpTensorEval` and `simpAW`,
and proves `simpAW_natural`, `simpAWPullback_tensorEval`, and `simpAW_boundary`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup

private lemma simpTensorBoundary_chainMap_pure {S T S' T' : SimpSet}
    (f : SimpMap S S') (g : SimpMap T T') {p q n : ℕ} (hpq : p + q = n + 1)
    (c₁ : SimpChain S p) (c₂ : SimpChain T q) :
    simpTensorBoundary S' T' n (simpTensorChainMap f g (n + 1) (simpPureTensor hpq c₁ c₂)) =
      simpTensorChainMap f g n (simpTensorBoundary S T n (simpPureTensor hpq c₁ c₂)) := by
  rw [simpTensorChainMap_pureTensor]
  cases p with
  | zero =>
    have hq : q = n + 1 := by omega
    subst hq
    rw [simpTensorBoundary_pureTensor_zero_succ, simpTensorBoundary_pureTensor_zero_succ,
      simpTensorChainMap_pureTensor, simpBoundary_chainMap]
  | succ p' =>
    cases q with
    | zero =>
      have hpn : p' = n := by omega
      subst hpn
      rw [simpTensorBoundary_pureTensor_succ_zero, simpTensorBoundary_pureTensor_succ_zero,
        simpTensorChainMap_pureTensor, simpBoundary_chainMap]
    | succ q' =>
      rw [simpTensorBoundary_pureTensor_succ_succ, simpTensorBoundary_pureTensor_succ_succ,
        map_add, simpTensorChainMap_pureTensor, simpTensorChainMap_pureTensor,
        simpBoundary_chainMap, simpBoundary_chainMap]

lemma simpTensorBoundary_chainMap {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    (n : ℕ) (c : SimpTensorChain S T (n + 1)) :
    simpTensorBoundary S' T' n (simpTensorChainMap f g (n + 1) c) =
      simpTensorChainMap f g n (simpTensorBoundary S T n c) := by
  suffices (simpTensorBoundary S' T' n).comp (simpTensorChainMap f g (n + 1)) =
      (simpTensorChainMap f g n).comp (simpTensorBoundary S T n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
  have hpt : Finsupp.single (⟨⟨p, hp⟩, (σ, τ)⟩ : SimpTensorSimplex S T (n + 1)) (1 : ZMod 2) =
      simpPureTensor (by omega : p + (n + 1 - p) = n + 1)
        (Finsupp.single σ 1) (Finsupp.single τ 1) := by simp
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [hpt]
  exact simpTensorBoundary_chainMap_pure f g (by omega) _ _

/-- Evaluate `(φ, ψ)` on `SimpTensorChain S T n`. -/
noncomputable def simpTensorEval {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (φ : SimpCochain S p) (ψ : SimpCochain T q) : SimpTensorChain S T n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun s =>
    if h : s.1.1 = p then
      φ (simpSimplexCast h s.2.1) * ψ (simpSimplexCast (by omega : n - s.1.1 = q) s.2.2)
    else 0

lemma simpTensorEval_pureTensor_eq {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (φ : SimpCochain S p) (ψ : SimpCochain T q) (c₁ : SimpChain S p) (c₂ : SimpChain T q) :
    simpTensorEval hpq φ ψ (simpPureTensor hpq c₁ c₂) =
      evalSimpCochain p φ c₁ * evalSimpCochain q ψ c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_mul]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb, mul_add]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by simp
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, evalSimpCochain_single,
        smul_eq_mul, simpTensorEval, Finsupp.linearCombination_single, one_smul, dite_true,
        simpSimplexCast_rfl, simpSimplexCast_trans]
      ring

lemma simpTensorEval_pureTensor_ne {S T : SimpSet} {p q p' q' n : ℕ} (hpq : p + q = n)
    (hpq' : p' + q' = n) (hne : p' ≠ p) (φ : SimpCochain S p) (ψ : SimpCochain T q)
    (c₁ : SimpChain S p') (c₂ : SimpChain T q') :
    simpTensorEval hpq φ ψ (simpPureTensor hpq' c₁ c₂) = 0 := by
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
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, simpTensorEval,
        Finsupp.linearCombination_single, one_smul, hne, dite_false, smul_zero]

private lemma simpTensorEval_boundary_pure {S T : SimpSet} {p q p' q' n : ℕ}
    (hpq : p + q = n) (hpq' : p' + q' = n + 1)
    (φ : SimpCochain S p) (ψ : SimpCochain T q) (c₁ : SimpChain S p') (c₂ : SimpChain T q') :
    simpTensorEval hpq φ ψ (simpTensorBoundary S T n (simpPureTensor hpq' c₁ c₂)) =
      simpTensorEval (by omega : (p + 1) + q = n + 1) (simpCoboundary S p φ) ψ (simpPureTensor hpq' c₁ c₂) +
      simpTensorEval (by omega : p + (q + 1) = n + 1) φ (simpCoboundary T q ψ) (simpPureTensor hpq' c₁ c₂) := by
  cases p' with
  | zero =>
    have hq' : q' = n + 1 := by omega
    subst hq'
    rw [simpTensorBoundary_pureTensor_zero_succ,
      simpTensorEval_pureTensor_ne (by omega) (Nat.zero_add (n + 1)) (by omega), zero_add]
    by_cases hp0 : p = 0
    · subst hp0
      have hqn : q = n := by omega
      subst hqn
      rw [simpTensorEval_pureTensor_eq, simpTensorEval_pureTensor_eq, evalSimpCochain_coboundary]
    · rw [simpTensorEval_pureTensor_ne hpq (Nat.zero_add n) (Ne.symm hp0),
        simpTensorEval_pureTensor_ne (by omega) (Nat.zero_add (n + 1)) (Ne.symm hp0)]
  | succ p'' =>
    cases q' with
    | zero =>
      have hpn : p'' = n := by omega
      subst hpn
      rw [simpTensorBoundary_pureTensor_succ_zero,
        simpTensorEval_pureTensor_ne (by omega : p + (q + 1) = p'' + 1)
          (Nat.add_zero (p'' + 1)) (by omega : p'' + 1 ≠ p), add_zero]
      by_cases hpeq : p = p''
      · subst hpeq
        have hq0 : q = 0 := by omega
        subst hq0
        rw [simpTensorEval_pureTensor_eq, simpTensorEval_pureTensor_eq, evalSimpCochain_coboundary]
      · rw [simpTensorEval_pureTensor_ne hpq (Nat.add_zero p'') (Ne.symm hpeq),
          simpTensorEval_pureTensor_ne (by omega) (Nat.add_zero (p'' + 1)) (by omega)]
    | succ q'' =>
      rw [simpTensorBoundary_pureTensor_succ_succ, map_add]; congr 1
      · by_cases hpp : p'' = p
        · subst hpp
          have hqq : q'' + 1 = q := by omega
          subst hqq
          rw [simpTensorEval_pureTensor_eq, simpTensorEval_pureTensor_eq, evalSimpCochain_coboundary]
        · rw [simpTensorEval_pureTensor_ne hpq (by omega) hpp,
            simpTensorEval_pureTensor_ne (by omega) hpq' (by omega)]
      · by_cases hpp : p'' + 1 = p
        · subst hpp
          have hqq : q'' = q := by omega
          subst hqq
          rw [simpTensorEval_pureTensor_eq, simpTensorEval_pureTensor_eq, evalSimpCochain_coboundary]
        · rw [simpTensorEval_pureTensor_ne hpq (by omega) hpp,
            simpTensorEval_pureTensor_ne (by omega) hpq' hpp]

lemma simpTensorEval_boundary {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (φ : SimpCochain S p) (ψ : SimpCochain T q) (c : SimpTensorChain S T (n + 1)) :
    simpTensorEval hpq φ ψ (simpTensorBoundary S T n c) =
      simpTensorEval (by omega : (p + 1) + q = n + 1) (simpCoboundary S p φ) ψ c +
      simpTensorEval (by omega : p + (q + 1) = n + 1) φ (simpCoboundary T q ψ) c := by
  suffices (simpTensorEval hpq φ ψ).comp (simpTensorBoundary S T n) =
      simpTensorEval (by omega : (p + 1) + q = n + 1) (simpCoboundary S p φ) ψ +
      simpTensorEval (by omega : p + (q + 1) = n + 1) φ (simpCoboundary T q ψ) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p', hp'⟩, ⟨σ, τ⟩⟩
  have hpt : Finsupp.single (⟨⟨p', hp'⟩, (σ, τ)⟩ : SimpTensorSimplex S T (n + 1)) (1 : ZMod 2) =
      simpPureTensor (by omega : p' + (n + 1 - p') = n + 1)
        (Finsupp.single σ 1) (Finsupp.single τ 1) := by simp
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply]
  rw [hpt]
  exact simpTensorEval_boundary_pure hpq (by omega) φ ψ _ _

lemma simpTensorEval_delta {S T : SimpSet} {n : ℕ} (s : SimpTensorSimplex S T n)
    (c : SimpTensorChain S T n) :
    simpTensorEval (by omega : s.1.1 + (n - s.1.1) = n)
      (fun a => if a = s.2.1 then (1 : ZMod 2) else 0)
      (fun b => if b = s.2.2 then (1 : ZMod 2) else 0) c = c s := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t r =>
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩; rcases t with ⟨⟨p', hp'⟩, ⟨σ', τ'⟩⟩
    have h1 : Finsupp.single (⟨⟨p', hp'⟩, (σ', τ')⟩ : SimpTensorSimplex S T n) r =
        r • Finsupp.single ⟨⟨p', hp'⟩, (σ', τ')⟩ (1 : ZMod 2) := by simp
    rw [h1]; simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; congr 1
    simp only [simpTensorEval, Finsupp.linearCombination_single, one_smul]
    by_cases hpp : p' = p
    · subst hpp; simp only [dite_true, simpSimplexCast_rfl, Finsupp.single_apply]
      by_cases hσ : σ' = σ
      · subst hσ; by_cases hτ : τ' = τ <;> simp [hτ, eq_comm]
      · simp [hσ, eq_comm]
    · simp only [hpp, dite_false, Finsupp.single_apply]
      have hne : (⟨⟨p', hp'⟩, (σ', τ')⟩ : SimpTensorSimplex S T n) ≠ ⟨⟨p, hp⟩, (σ, τ)⟩ :=
        fun h => hpp (congrArg (fun x => x.1.1) h)
      simp [hne]

/-- Alexander–Whitney chain map `AW_n : C_n(S × T) →ₗ (C_*(S) ⊗ C_*(T))_n`. -/
noncomputable def simpAW (S T : SimpSet) (n : ℕ) :
    SimpChain (simpProd S T) n →ₗ[ZMod 2] SimpTensorChain S T n :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ p : Fin (n + 1),
      simpPureTensor (by omega : p.1 + (n - p.1) = n)
        (Finsupp.single (S.map (frontSimplexHom p.1 (n - p.1))
          (simpSimplexCast (by omega : n = p.1 + (n - p.1)) x.1)) 1)
        (Finsupp.single (T.map (backSimplexHom p.1 (n - p.1))
          (simpSimplexCast (by omega : n = p.1 + (n - p.1)) x.2)) 1)

lemma simpAW_natural {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T') (n : ℕ)
    (c : SimpChain (simpProd S T) n) :
    simpAW S' T' n (simpChainMap (simpProdMap f g) n c) =
      simpTensorChainMap f g n (simpAW S T n c) := by
  suffices (simpAW S' T' n).comp (simpChainMap (simpProdMap f g) n) =
      (simpTensorChainMap f g n).comp (simpAW S T n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpChainMap_single, simpAW,
    Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [simpTensorChainMap_pureTensor, simpChainMap_single, simpChainMap_single]
  have hcastF : ∀ {a b : ℕ} (h : a = b) (s : S.obj a),
      f.toFun b (simpSimplexCast h s) = simpSimplexCast h (f.toFun a s) := by
    intro a b h s; subst h; rfl
  have hcastG : ∀ {a b : ℕ} (h : a = b) (s : T.obj a),
      g.toFun b (simpSimplexCast h s) = simpSimplexCast h (g.toFun a s) := by
    intro a b h s; subst h; rfl
  dsimp only [simpProdMap]
  rw [← hcastF, ← hcastG, ← f.naturality, ← g.naturality]

/-- Pullback of a tensor cochain along `simpAW`. -/
noncomputable def simpAWPullback {S T : SimpSet} (n : ℕ)
    (Ψ : SimpTensorChain S T n →ₗ[ZMod 2] ZMod 2) : SimpCochain (simpProd S T) n :=
  fun x => Ψ (simpAW S T n (Finsupp.single x 1))

lemma evalSimpCochain_simpAWPullback {S T : SimpSet} (n : ℕ)
    (Ψ : SimpTensorChain S T n →ₗ[ZMod 2] ZMod 2) (u : SimpChain (simpProd S T) n) :
    evalSimpCochain n (simpAWPullback n Ψ) u = Ψ (simpAW S T n u) := by
  suffices evalSimpCochain n (simpAWPullback n Ψ) = Ψ.comp (simpAW S T n) by
    exact LinearMap.congr_fun this u
  apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
  simp [simpAWPullback]

lemma simpAWPullback_tensorEval {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (φ : SimpCochain S p) (ψ : SimpCochain T q) :
    simpAWPullback n (simpTensorEval hpq φ ψ) =
      simpCochainCast hpq (simpCupCochain (simpProd S T) p q
        (simpCochainPullback (simpProdFst S T) p φ)
        (simpCochainPullback (simpProdSnd S T) q ψ)) := by
  subst hpq; funext x
  simp only [simpAWPullback, simpAW, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p + q + 1))]
  · have hsub : p + q - p = q := by omega
    have h1 : simpTensorEval rfl φ ψ
        (simpPureTensor (by omega : p + (p + q - p) = p + q)
          (Finsupp.single (S.map (frontSimplexHom p (p + q - p))
            (simpSimplexCast (by omega : p + q = p + (p + q - p)) x.1)) 1)
          (Finsupp.single (T.map (backSimplexHom p (p + q - p))
            (simpSimplexCast (by omega : p + q = p + (p + q - p)) x.2)) 1)) =
        φ (S.map (frontSimplexHom p q) x.1) * ψ (T.map (backSimplexHom p q) x.2) := by
      generalize hk : p + q - p = k at hsub ⊢
      subst hsub
      rw [simpTensorEval_pureTensor_eq, evalSimpCochain_single, evalSimpCochain_single]
      rfl
    exact h1.trans (by simp [simpCochainCast, simpCupCochain, simpCochainPullback, simpProdFst, simpProdSnd, simpProd, S.map_id, T.map_id])
  · intro r _ hr
    exact simpTensorEval_pureTensor_ne rfl (by omega : r.1 + (p + q - r.1) = p + q)
      (fun h => hr (Fin.ext h)) φ ψ _ _
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma simpTensorChain_eq_of_eval {S T : SimpSet} {n : ℕ}
    {x y : SimpTensorChain S T n}
    (h : ∀ (p q : ℕ) (hpq : p + q = n) (φ : SimpCochain S p) (ψ : SimpCochain T q),
      simpTensorEval hpq φ ψ x = simpTensorEval hpq φ ψ y) : x = y := by
  apply Finsupp.ext; intro s
  rw [← simpTensorEval_delta s x, ← simpTensorEval_delta s y]
  exact h s.1.1 (n - s.1.1) (by omega) _ _

lemma simpAW_boundary (S T : SimpSet) (n : ℕ) (c : SimpChain (simpProd S T) (n + 1)) :
    simpTensorBoundary S T n (simpAW S T (n + 1) c) =
      simpAW S T n (simpBoundary (simpProd S T) n c) := by
  apply simpTensorChain_eq_of_eval
  intro p q hpq φ ψ
  rw [simpTensorEval_boundary hpq φ ψ,
    ← evalSimpCochain_simpAWPullback, ← evalSimpCochain_simpAWPullback,
    ← evalSimpCochain_simpAWPullback, ← evalSimpCochain_coboundary]
  have heval_add : ∀ (f g : SimpCochain (simpProd S T) (n + 1)),
      evalSimpCochain (n + 1) f c + evalSimpCochain (n + 1) g c =
        evalSimpCochain (n + 1) (f + g) c := by
    intro f g
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add]; rw [← ha, ← hb]; abel
    | hsingle x r =>
      have h1 : Finsupp.single x r = r • Finsupp.single x (1 : ZMod 2) := by simp
      rw [h1]; simp only [map_smul, evalSimpCochain_single, Pi.add_apply, smul_add]
  rw [heval_add]
  apply congrArg (fun g => evalSimpCochain (n + 1) g c)
  clear c heval_add
  rw [simpAWPullback_tensorEval hpq, simpAWPullback_tensorEval (by omega),
    simpAWPullback_tensorEval (by omega)]
  have hcast : ∀ {a b : ℕ} (h : a = b) (f : SimpCochain (simpProd S T) a),
      simpCoboundary (simpProd S T) b (simpCochainCast h f) =
        simpCochainCast (congrArg (· + 1) h) (simpCoboundary (simpProd S T) a f) := by
    intro a b h f; subst h; funext x
    simp [simpCochainCast, simpCoboundary, (simpProd S T).map_id]
  rw [hcast hpq, simpCoboundary_simpCupCochain, ← simpCoboundary_pullback, ← simpCoboundary_pullback]
  have hcc : ∀ {a b : ℕ} (h : a = b) (f g : SimpCochain (simpProd S T) a),
      simpCochainCast h (f + g) = simpCochainCast h f + simpCochainCast h g := by
    intro a b h f g; subst h; funext x; rfl
  have hcc2 : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (h3 : a = c)
      (f : SimpCochain (simpProd S T) a),
      simpCochainCast h2 (simpCochainCast h1 f) = simpCochainCast h3 f := by
    intro a b c h1 h2 h3 f; subst h1; subst h2; funext x
    simp [simpCochainCast, (simpProd S T).map_id]
  rw [hcc]
  congr 1
  exact (hcc2 _ _ _ _).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

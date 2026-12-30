import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Chain

/-!
# Alexander–Whitney Chain Map and Cross-Product Alignment

Defines `tensorEval`, the Alexander–Whitney chain map `awMap X Y n`, its naturality,
the chain-map identity `∂^⊗ ∘ awMap = awMap ∘ ∂` (proved cleanly by duality from
`coboundary_cupCochain`), and its pullback `awPullback` onto `SingCochain (X × Y) n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-! ### Tensor cochain evaluation `tensorEval` -/

/-- Evaluate a pair of cochains `(φ, ψ)` of degrees `p, q` (`p + q = n`) on `TensorChain X Y n`. -/
noncomputable def tensorEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (φ : SingCochain X p) (ψ : SingCochain Y q) :
    TensorChain X Y n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun s : TensorSimplex X Y n =>
    if h : s.1.1 = p then
      φ (simplexCast h s.2.1) * ψ (simplexCast (by omega : n - s.1.1 = q) s.2.2)
    else 0

lemma tensorEval_pureTensor_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (φ : SingCochain X p) (ψ : SingCochain Y q)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    tensorEval hpq φ ψ (pureTensor hpq c₁ c₂) =
      evalCochain p φ c₁ * evalCochain q ψ c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_mul]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb, mul_add]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply, pureTensor_single, evalCochain_single,
        smul_eq_mul]
      simp only [tensorEval, Finsupp.linearCombination_single, one_smul, dite_true,
        simplexCast_rfl, simplexCast_trans]
      ring

lemma tensorEval_pureTensor_ne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' n : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n) (hne : p' ≠ p)
    (φ : SingCochain X p) (ψ : SingCochain Y q)
    (c₁ : SingChain X p') (c₂ : SingChain Y q') :
    tensorEval hpq φ ψ (pureTensor hpq' c₁ c₂) = 0 := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle τ r =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hsingle η s =>
      rw [← Finsupp.smul_single_one τ r, ← Finsupp.smul_single_one η s]
      simp only [map_smul, LinearMap.smul_apply, pureTensor_single, tensorEval,
        Finsupp.linearCombination_single, one_smul, hne, dite_false, smul_zero]

lemma tensorEval_tensorBoundary_pureTensor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' n : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n + 1)
    (φ : SingCochain X p) (ψ : SingCochain Y q)
    (c₁ : SingChain X p') (c₂ : SingChain Y q') :
    tensorEval hpq φ ψ (tensorBoundary X Y n (pureTensor hpq' c₁ c₂)) =
      tensorEval (by omega : (p + 1) + q = n + 1) (coboundary X p φ) ψ (pureTensor hpq' c₁ c₂) +
      tensorEval (by omega : p + (q + 1) = n + 1) φ (coboundary Y q ψ) (pureTensor hpq' c₁ c₂) := by
  cases p' with
  | zero =>
    have hq' : q' = n + 1 := by omega
    subst hq'
    rw [tensorBoundary_pureTensor_zero_succ]
    rw [tensorEval_pureTensor_ne (by omega) (Nat.zero_add (n + 1)) (by omega)]
    rw [zero_add]
    by_cases hp0 : p = 0
    · subst hp0
      have hqn : q = n := by omega
      subst hqn
      rw [tensorEval_pureTensor_eq, tensorEval_pureTensor_eq, evalCochain_coboundary]
    · rw [tensorEval_pureTensor_ne hpq (Nat.zero_add n) (Ne.symm hp0)]
      rw [tensorEval_pureTensor_ne (by omega) (Nat.zero_add (n + 1)) (Ne.symm hp0)]
  | succ p'' =>
    cases q' with
    | zero =>
      have hp'' : p'' = n := by omega
      subst hp''
      rw [tensorBoundary_pureTensor_succ_zero]
      rw [tensorEval_pureTensor_ne (by omega : p + (q + 1) = p'' + 1) (Nat.add_zero (p'' + 1)) (by omega)]
      rw [add_zero]
      by_cases hpn : p = p''
      · subst hpn
        have hq0 : q = 0 := by omega
        subst hq0
        rw [tensorEval_pureTensor_eq, tensorEval_pureTensor_eq, evalCochain_coboundary]
      · rw [tensorEval_pureTensor_ne hpq (Nat.add_zero p'') (Ne.symm hpn)]
        rw [tensorEval_pureTensor_ne (by omega) (Nat.add_zero (p'' + 1)) (by omega)]
    | succ q'' =>
      rw [tensorBoundary_pureTensor_succ_succ, map_add]
      congr 1
      · by_cases hpp : p'' = p
        · subst hpp
          have hqq : q'' + 1 = q := by omega
          subst hqq
          rw [tensorEval_pureTensor_eq, tensorEval_pureTensor_eq, evalCochain_coboundary]
        · rw [tensorEval_pureTensor_ne hpq (by omega) hpp]
          rw [tensorEval_pureTensor_ne (by omega) hpq' (by omega)]
      · by_cases hpp : p'' + 1 = p
        · subst hpp
          have hqq : q'' = q := by omega
          subst hqq
          rw [tensorEval_pureTensor_eq, tensorEval_pureTensor_eq, evalCochain_coboundary]
        · rw [tensorEval_pureTensor_ne hpq (by omega) hpp]
          rw [tensorEval_pureTensor_ne (by omega) hpq' hpp]

lemma tensorEval_tensorBoundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (φ : SingCochain X p) (ψ : SingCochain Y q)
    (c : TensorChain X Y (n + 1)) :
    tensorEval hpq φ ψ (tensorBoundary X Y n c) =
      tensorEval (by omega : (p + 1) + q = n + 1) (coboundary X p φ) ψ c +
      tensorEval (by omega : p + (q + 1) = n + 1) φ (coboundary Y q ψ) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle s r =>
    rcases s with ⟨⟨p', hp'⟩, ⟨τ, η⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, smul_eq_mul, ← mul_add]
    congr 1
    have hpt : Finsupp.single (⟨⟨p', hp'⟩, (τ, η)⟩ : TensorSimplex X Y (n + 1)) (1 : ZMod 2) =
        pureTensor (by omega : p' + (n + 1 - p') = n + 1)
          (Finsupp.single τ 1) (Finsupp.single η 1) := by rw [pureTensor_single]; simp
    rw [hpt]
    exact tensorEval_tensorBoundary_pureTensor hpq _ φ ψ _ _

lemma tensorEval_delta {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (s : TensorSimplex X Y n) (c : TensorChain X Y n) :
    letI := Classical.decEq (SingSimplex X s.1.1)
    letI := Classical.decEq (SingSimplex Y (n - s.1.1))
    tensorEval (by omega : s.1.1 + (n - s.1.1) = n)
      (fun a => if a = s.2.1 then (1 : ZMod 2) else 0)
      (fun b => if b = s.2.2 then (1 : ZMod 2) else 0) c = c s := by
  classical
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t r =>
    rcases s with ⟨⟨p, hp⟩, ⟨τ, η⟩⟩
    rcases t with ⟨⟨p', hp'⟩, ⟨τ', η'⟩⟩
    rw [← Finsupp.smul_single_one _ r]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    simp only [tensorEval, Finsupp.linearCombination_single, one_smul]
    by_cases hpp : p' = p
    · subst hpp
      simp only [dite_true, simplexCast_rfl, Finsupp.single_apply]
      by_cases hτ : τ' = τ
      · subst hτ
        by_cases hη : η' = η
        · subst hη; simp
        · simp [hη, Ne.symm hη]
      · simp [hτ, Ne.symm hτ]
    · simp only [hpp, dite_false, Finsupp.single_apply]
      have hne : (⟨⟨p', hp'⟩, (τ', η')⟩ : TensorSimplex X Y n) ≠ ⟨⟨p, hp⟩, (τ, η)⟩ := by
        intro heq
        exact hpp (congrArg (fun x => x.1.1) heq)
      simp [hne]

/-! ### Alexander–Whitney chain map `awMap` -/

/-- Alexander–Whitney image of a single singular `n`-simplex in `X × Y`. -/
noncomputable def awSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (σ : SingSimplex (X × Y) n) : TensorChain X Y n :=
  ∑ p : Fin (n + 1),
    pureTensor (by omega : p.1 + (n - p.1) = n)
      (Finsupp.single ((ContinuousMap.fst.comp (simplexCast (by omega : n = p.1 + (n - p.1)) σ)).comp
        (frontFaceMap p.1 (n - p.1))) 1)
      (Finsupp.single ((ContinuousMap.snd.comp (simplexCast (by omega : n = p.1 + (n - p.1)) σ)).comp
        (backFaceMap p.1 (n - p.1))) 1)

/-- Alexander–Whitney chain map `AW_n : C_n(X × Y; ℤ₂) → (C_*(X) ⊗ C_*(Y))_n`. -/
noncomputable def awMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    SingChain (X × Y) n →ₗ[ZMod 2] TensorChain X Y n :=
  Finsupp.linearCombination (ZMod 2) (awSimplex (X := X) (Y := Y) (n := n))

@[simp] lemma awMap_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (σ : SingSimplex (X × Y) n) :
    awMap X Y n (Finsupp.single σ 1) = awSimplex σ := by
  simp [awMap]

lemma awMap_chainMap {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (c : SingChain (X × Y) n) :
    awMap X' Y' n (chainMap (ContinuousMap.prodMap f g) n c) =
      tensorChainMap f g n (awMap X Y n c) := by
  suffices (awMap X' Y' n).comp (chainMap (ContinuousMap.prodMap f g) n) =
      (tensorChainMap f g n).comp (awMap X Y n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chainMap_single, awMap_single,
    awSimplex, map_sum, tensorChainMap_pureTensor, simplexCast_comp]
  apply Finset.sum_congr rfl
  intro p _
  congr 1

lemma tensorEval_awMap_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (φ : SingCochain X p) (ψ : SingCochain Y q)
    (σ : SingSimplex (X × Y) n) :
    tensorEval hpq φ ψ (awMap X Y n (Finsupp.single σ 1)) =
      cochainCast hpq (cupCochain p q (cochainPullback ContinuousMap.fst p φ)
        (cochainPullback ContinuousMap.snd q ψ)) σ := by
  subst hpq
  simp only [awMap_single, awSimplex, map_sum]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p + q + 1))]
  · have hpt : ∀ (q' : ℕ) (hq' : q' = q),
        pureTensor (by omega : p + q' = p + q)
          (Finsupp.single ((ContinuousMap.fst.comp (simplexCast (by omega : p + q = p + q') σ)).comp
            (frontFaceMap p q')) 1)
          (Finsupp.single ((ContinuousMap.snd.comp (simplexCast (by omega : p + q = p + q') σ)).comp
            (backFaceMap p q')) 1) =
        pureTensor rfl
          (Finsupp.single ((ContinuousMap.fst.comp σ).comp (frontFaceMap p q)) 1)
          (Finsupp.single ((ContinuousMap.snd.comp σ).comp (backFaceMap p q)) 1) := by
      intro q' hq'; subst hq'; simp
    rw [hpt (p + q - p) (by omega), tensorEval_pureTensor_eq, evalCochain_single, evalCochain_single]
    simp [cochainCast, cupCochain, cochainPullback, ContinuousMap.comp_assoc]
  · intro b _ hne
    exact tensorEval_pureTensor_ne rfl _ (fun h => hne (Fin.ext h)) φ ψ _ _
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tensorBoundary_awMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (c : SingChain (X × Y) (n + 1)) :
    tensorBoundary X Y n (awMap X Y (n + 1) c) = awMap X Y n (boundary (X × Y) n c) := by
  suffices (tensorBoundary X Y n).comp (awMap X Y (n + 1)) =
      (awMap X Y n).comp (boundary (X × Y) n) by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  apply Finsupp.ext; intro s
  classical
  let φ : SingCochain X s.1.1 := fun a => if a = s.2.1 then 1 else 0
  let ψ : SingCochain Y (n - s.1.1) := fun b => if b = s.2.2 then 1 else 0
  have hL := tensorEval_delta s (tensorBoundary X Y n (awMap X Y (n + 1) (Finsupp.single σ 1)))
  have hR := tensorEval_delta s (awMap X Y n (boundary (X × Y) n (Finsupp.single σ 1)))
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← hL, ← hR]
  rw [tensorEval_tensorBoundary]
  rw [tensorEval_awMap_single, tensorEval_awMap_single]
  have hR' :
      tensorEval (by omega : s.1.1 + (n - s.1.1) = n) φ ψ
        (awMap X Y n (boundary (X × Y) n (Finsupp.single σ 1))) =
      evalCochain n (cochainCast (by omega : s.1.1 + (n - s.1.1) = n)
        (cupCochain s.1.1 (n - s.1.1) (cochainPullback ContinuousMap.fst s.1.1 φ)
          (cochainPullback ContinuousMap.snd (n - s.1.1) ψ)))
        (boundary (X × Y) n (Finsupp.single σ 1)) := by
    simp only [boundary_single, map_sum, tensorEval_awMap_single, evalCochain_single]
  rw [hR', ← evalCochain_coboundary, evalCochain_single]
  have hcup : ∀ {p q : ℕ} (hpq : p + q = n) (φ' : SingCochain X p) (ψ' : SingCochain Y q),
      cochainCast (by omega : (p + 1) + q = n + 1)
        (cupCochain (p + 1) q (cochainPullback ContinuousMap.fst (p + 1) (coboundary X p φ'))
          (cochainPullback ContinuousMap.snd q ψ')) σ +
      cochainCast (by omega : p + (q + 1) = n + 1)
        (cupCochain p (q + 1) (cochainPullback ContinuousMap.fst p φ')
          (cochainPullback ContinuousMap.snd (q + 1) (coboundary Y q ψ'))) σ =
      coboundary (X × Y) n
        (cochainCast hpq (cupCochain p q (cochainPullback ContinuousMap.fst p φ')
          (cochainPullback ContinuousMap.snd q ψ'))) σ := by
    intro p q hpq φ' ψ'; subst hpq
    simp only [cochainCast, LinearEquiv.refl_apply, coboundary_cupCochain, Pi.add_apply,
      coboundary_pullback]
    rfl
  exact hcup (by omega) φ ψ

/-! ### Pullback of tensor cochains via `awMap` -/

/-- Pull back a linear functional on `TensorChain X Y n` to a singular `n`-cochain on `X × Y`. -/
noncomputable def awPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) : SingCochain (X × Y) n :=
  fun σ => Ψ (awMap X Y n (Finsupp.single σ 1))

lemma coboundary_awPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (Ψ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) :
    coboundary (X × Y) n (awPullback n Ψ) =
      awPullback (n + 1) (Ψ.comp (tensorBoundary X Y n)) := by
  ext σ
  simp only [awPullback, LinearMap.comp_apply, tensorBoundary_awMap, coboundary,
    LinearMap.coe_mk, AddHom.coe_mk, boundary_single, map_sum]

lemma awPullback_tensorEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n) (φ : SingCochain X p) (ψ : SingCochain Y q) :
    awPullback n (tensorEval hpq φ ψ) =
      cochainCast hpq (cupCochain p q (cochainPullback ContinuousMap.fst p φ)
        (cochainPullback ContinuousMap.snd q ψ)) := by
  ext σ
  exact tensorEval_awMap_single hpq φ ψ σ

lemma awPullback_add {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (Ψ₁ Ψ₂ : TensorChain X Y n →ₗ[ZMod 2] ZMod 2) :
    awPullback n (Ψ₁ + Ψ₂) = awPullback n Ψ₁ + awPullback n Ψ₂ := by
  ext σ; rfl

lemma awPullback_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    awPullback (X := X) (Y := Y) n 0 = 0 := by
  ext σ; rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

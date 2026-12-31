import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.SimpCone

/-!
# Simplicial Eilenberg–Zilber Chain Homotopy Equivalence

Constructs via acyclic models:
- `simpEZ`: natural chain map `(C_*(S) ⊗ C_*(T))_n →ₗ C_n(S × T)`
- `simpH`: natural chain homotopy `∂ H + H ∂ = id + EZ ∘ AW` on `C_*(S × T)`
- `simpK`: natural chain homotopy `∂^⊗ K + K ∂^⊗ = id + AW ∘ EZ` on `C_*(S) ⊗ C_*(T)`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

/-- Eilenberg–Zilber chain map `EZ_n : (C_*(S) ⊗ C_*(T))_n →ₗ C_n(S × T)`. -/
noncomputable def simpEZ (S T : SimpSet) :
    (n : ℕ) → SimpTensorChain S T n →ₗ[ZMod 2] SimpChain (simpProd S T) n
  | 0 => Finsupp.linearCombination (ZMod 2) fun s =>
      Finsupp.single (simpSimplexCast (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp s.1.2)) s.2.1,
        simpSimplexCast (by omega : 0 - s.1.1 = 0) s.2.2) 1
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun s =>
      let p := s.1.1; let q := n + 1 - p
      let m : SimpTensorChain (stdSimp p) (stdSimp q) (n + 1) :=
        simpPureTensor (by omega : p + q = n + 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk q)) 1)
      simpChainMap (simpProdMap (simpYoneda s.2.1) (simpYoneda s.2.2)) (n + 1)
        (simpProdCone p q n (simpEZ (stdSimp p) (stdSimp q) n
          (simpTensorBoundary (stdSimp p) (stdSimp q) n m)))

private lemma simpEZ_succ_single (S T : SimpSet) (n : ℕ) (s : SimpTensorSimplex S T (n + 1)) :
    simpEZ S T (n + 1) (Finsupp.single s 1) =
      simpChainMap (simpProdMap (simpYoneda s.2.1) (simpYoneda s.2.2)) (n + 1)
        (simpProdCone s.1.1 (n + 1 - s.1.1) n (simpEZ (stdSimp s.1.1) (stdSimp (n + 1 - s.1.1)) n
          (simpTensorBoundary (stdSimp s.1.1) (stdSimp (n + 1 - s.1.1)) n
            (simpPureTensor (by omega : s.1.1 + (n + 1 - s.1.1) = n + 1)
              (Finsupp.single (𝟙 (SimplexCategory.mk s.1.1)) 1)
              (Finsupp.single (𝟙 (SimplexCategory.mk (n + 1 - s.1.1))) 1))))) := by
  simp [simpEZ]

lemma simpEZ_natural {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T') (n : ℕ)
    (c : SimpTensorChain S T n) :
    simpEZ S' T' n (simpTensorChainMap f g n c) =
      simpChainMap (simpProdMap f g) n (simpEZ S T n c) := by
  suffices (simpEZ S' T' n).comp (simpTensorChainMap f g n) =
      (simpChainMap (simpProdMap f g) n).comp (simpEZ S T n) from LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  cases n with
  | zero =>
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
    have hp0 : p = 0 := by omega
    subst hp0
    simp [simpEZ, simpTensorChainMap, simpProdMap, simpSimplexCast_rfl]
  | succ n =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpTensorChainMap,
      Finsupp.linearCombination_single, one_smul]
    rw [simpEZ_succ_single, simpEZ_succ_single]
    exact (simpChainMap_prodYoneda_comp f g s.2.1 s.2.2 _).symm

private lemma simpAug_simpEZ_zero (S T : SimpSet) (c₁ : SimpChain S 0) (c₂ : SimpChain T 0) :
    simpAug (simpProd S T) (simpEZ S T 0 (simpPureTensor (Nat.zero_add 0) c₁ c₂)) =
      simpAug S c₁ * simpAug T c₂ := by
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
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, simpEZ,
        Finsupp.linearCombination_single, one_smul, simpAug_single, smul_eq_mul, mul_one]
      ring

private lemma simpTensorChainMap_yoneda_id {S T : SimpSet} {p q n : ℕ} (hpq : p + q = n)
    (σ : S.obj p) (τ : T.obj q) :
    simpTensorChainMap (simpYoneda σ) (simpYoneda τ) n
      (simpPureTensor hpq (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
        (Finsupp.single (𝟙 (SimplexCategory.mk q)) 1)) =
      simpPureTensor hpq (Finsupp.single σ 1) (Finsupp.single τ 1) := by
  rw [simpTensorChainMap_pureTensor, simpChainMap_single, simpChainMap_single]
  simp [simpYoneda, S.map_id, T.map_id]

lemma simpBoundary_simpEZ (S T : SimpSet) (n : ℕ) (c : SimpTensorChain S T (n + 1)) :
    simpBoundary (simpProd S T) n (simpEZ S T (n + 1) c) =
      simpEZ S T n (simpTensorBoundary S T n c) := by
  induction n generalizing S T with
  | zero =>
    suffices (simpBoundary (simpProd S T) 0).comp (simpEZ S T 1) =
        (simpEZ S T 0).comp (simpTensorBoundary S T 0) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [simpEZ_succ_single, simpBoundary_chainMap, simpBoundary_simpProdCone_zero]
    have haug : simpAug (simpProd (stdSimp p) (stdSimp (1 - p)))
        (simpEZ (stdSimp p) (stdSimp (1 - p)) 0
          (simpTensorBoundary (stdSimp p) (stdSimp (1 - p)) 0
            (simpPureTensor (by omega : p + (1 - p) = 1)
              (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
              (Finsupp.single (𝟙 (SimplexCategory.mk (1 - p))) 1)))) = 0 := by
      have hp01 : p = 0 ∨ p = 1 := by omega
      rcases hp01 with rfl | rfl
      · rw [simpTensorBoundary_pureTensor_zero_succ, simpAug_simpEZ_zero, simpAug_boundary, mul_zero]
      · rw [simpTensorBoundary_pureTensor_succ_zero, simpAug_simpEZ_zero, simpAug_boundary, zero_mul]
    rw [haug, zero_smul, add_zero, ← simpEZ_natural, ← simpTensorBoundary_chainMap,
      simpTensorChainMap_yoneda_id]
    simp
  | succ n ih =>
    suffices (simpBoundary (simpProd S T) (n + 1)).comp (simpEZ S T (n + 2)) =
        (simpEZ S T (n + 1)).comp (simpTensorBoundary S T (n + 1)) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [simpEZ_succ_single, simpBoundary_chainMap]
    set m : SimpTensorChain (stdSimp p) (stdSimp (n + 2 - p)) (n + 2) :=
      simpPureTensor (by omega : p + (n + 2 - p) = n + 2)
        (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
        (Finsupp.single (𝟙 (SimplexCategory.mk (n + 2 - p))) 1)
    have hcone := simpBoundary_simpProdCone_succ p (n + 2 - p) n
      (simpEZ (stdSimp p) (stdSimp (n + 2 - p)) (n + 1)
        (simpTensorBoundary (stdSimp p) (stdSimp (n + 2 - p)) (n + 1) m))
    rw [ih, simpTensorBoundary_boundary, map_zero, map_zero, add_zero] at hcone
    rw [hcone, ← simpEZ_natural, ← simpTensorBoundary_chainMap, simpTensorChainMap_yoneda_id]
    simp

/-- Chain homotopy `H_n : C_n(S × T) →ₗ C_{n+1}(S × T)` for `id + EZ ∘ AW`. -/
noncomputable def simpH (S T : SimpSet) :
    (n : ℕ) → SimpChain (simpProd S T) n →ₗ[ZMod 2] SimpChain (simpProd S T) (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun x =>
      let m : SimpChain (simpProd (stdSimp (n + 1)) (stdSimp (n + 1))) (n + 1) :=
        Finsupp.single (𝟙 (SimplexCategory.mk (n + 1)), 𝟙 (SimplexCategory.mk (n + 1))) 1
      simpChainMap (simpProdMap (simpYoneda x.1) (simpYoneda x.2)) (n + 2)
        (simpProdCone (n + 1) (n + 1) (n + 1)
          (m + simpEZ _ _ (n + 1) (simpAW _ _ (n + 1) m) + simpH _ _ n (simpBoundary _ n m)))

private lemma simpH_succ_single (S T : SimpSet) (n : ℕ) (x : (simpProd S T).obj (n + 1)) :
    simpH S T (n + 1) (Finsupp.single x 1) =
      let m : SimpChain (simpProd (stdSimp (n + 1)) (stdSimp (n + 1))) (n + 1) :=
        Finsupp.single (𝟙 (SimplexCategory.mk (n + 1)), 𝟙 (SimplexCategory.mk (n + 1))) 1
      simpChainMap (simpProdMap (simpYoneda x.1) (simpYoneda x.2)) (n + 2)
        (simpProdCone (n + 1) (n + 1) (n + 1)
          (m + simpEZ _ _ (n + 1) (simpAW _ _ (n + 1) m) + simpH _ _ n (simpBoundary _ n m))) := by
  simp [simpH]

lemma simpH_natural {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T') (n : ℕ)
    (c : SimpChain (simpProd S T) n) :
    simpH S' T' n (simpChainMap (simpProdMap f g) n c) =
      simpChainMap (simpProdMap f g) (n + 1) (simpH S T n c) := by
  cases n with
  | zero => simp [simpH]
  | succ n =>
    suffices (simpH S' T' (n + 1)).comp (simpChainMap (simpProdMap f g) (n + 1)) =
        (simpChainMap (simpProdMap f g) (n + 2)).comp (simpH S T (n + 1)) from
      LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpChainMap_single]
    rw [simpH_succ_single, simpH_succ_single]
    exact (simpChainMap_prodYoneda_comp f g x.1 x.2 _).symm

lemma simpEZ_simpAW_zero (S T : SimpSet) (c : SimpChain (simpProd S T) 0) :
    simpEZ S T 0 (simpAW S T 0 c) = c := by
  suffices (simpEZ S T 0).comp (simpAW S T 0) = LinearMap.id from LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, simpAW, simpEZ,
    Finsupp.linearCombination_single, one_smul, simpPureTensor_single]
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have hf : frontSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by ext i; fin_cases i; rfl
  have hb : backSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, Nat.sub_zero, simpSimplexCast_rfl, Finsupp.linearCombination_single,
    one_smul, hf, hb, S.map_id, T.map_id]; rfl

private lemma chain_add_self {S : SimpSet} {n : ℕ} (u : SimpChain S n) : u + u = 0 := by
  ext x; exact CharTwo.add_self_eq_zero (u x)

lemma simpH_homotopy_succ (S T : SimpSet) (n : ℕ) (c : SimpChain (simpProd S T) (n + 1)) :
    simpBoundary (simpProd S T) (n + 1) (simpH S T (n + 1) c) +
      simpH S T n (simpBoundary (simpProd S T) n c) =
      c + simpEZ S T (n + 1) (simpAW S T (n + 1) c) := by
  induction n generalizing S T with
  | zero =>
    suffices (simpBoundary (simpProd S T) 1).comp (simpH S T 1) +
        (simpH S T 0).comp (simpBoundary (simpProd S T) 0) =
        LinearMap.id + (simpEZ S T 1).comp (simpAW S T 1) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    rw [simpH_succ_single, simpBoundary_chainMap]
    simp only [simpH, LinearMap.zero_apply, add_zero]
    set m : SimpChain (simpProd (stdSimp 1) (stdSimp 1)) 1 :=
      Finsupp.single (𝟙 (SimplexCategory.mk 1), 𝟙 (SimplexCategory.mk 1)) 1
    have hcone := simpBoundary_simpProdCone_succ 1 1 0 (m + simpEZ _ _ 1 (simpAW _ _ 1 m))
    have hbd0 : simpBoundary _ 0 (m + simpEZ _ _ 1 (simpAW _ _ 1 m)) = 0 := by
      rw [map_add, simpBoundary_simpEZ, simpAW_boundary, simpEZ_simpAW_zero, chain_add_self]
    rw [hbd0, map_zero, add_zero] at hcone
    rw [hcone, map_add, ← simpEZ_natural, ← simpAW_natural, simpChainMap_single]
    simp [simpProdMap, simpYoneda, S.map_id, T.map_id]
  | succ n ih =>
    suffices (simpBoundary (simpProd S T) (n + 2)).comp (simpH S T (n + 2)) +
        (simpH S T (n + 1)).comp (simpBoundary (simpProd S T) (n + 1)) =
        LinearMap.id + (simpEZ S T (n + 2)).comp (simpAW S T (n + 2)) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    rw [simpH_succ_single, simpBoundary_chainMap]
    set m : SimpChain (simpProd (stdSimp (n + 2)) (stdSimp (n + 2))) (n + 2) :=
      Finsupp.single (𝟙 (SimplexCategory.mk (n + 2)), 𝟙 (SimplexCategory.mk (n + 2))) 1
    set u := m + simpEZ _ _ (n + 2) (simpAW _ _ (n + 2) m) + simpH _ _ (n + 1) (simpBoundary _ (n + 1) m)
    have hcone := simpBoundary_simpProdCone_succ (n + 2) (n + 2) (n + 1) u
    have hdu : simpBoundary _ (n + 1) u = 0 := by
      simp only [u, map_add, simpBoundary_simpEZ, simpAW_boundary]
      have hih := ih (stdSimp (n + 2)) (stdSimp (n + 2)) (simpBoundary _ (n + 1) m)
      rw [simpBoundary_boundary, map_zero, add_zero] at hih
      rw [hih, chain_add_self]
    rw [hdu, map_zero, add_zero] at hcone
    rw [hcone]
    simp only [u, m, map_add, ← simpEZ_natural, ← simpAW_natural, ← simpH_natural,
      ← simpBoundary_chainMap, simpChainMap_single]
    have hm : (simpProdMap (simpYoneda x.1) (simpYoneda x.2)).toFun (n + 2)
        (𝟙 (SimplexCategory.mk (n + 2)), 𝟙 (SimplexCategory.mk (n + 2))) = x := by
      simp [simpProdMap, simpYoneda, S.map_id, T.map_id]
    rw [hm, add_assoc, chain_add_self, add_zero]

/-- Chain homotopy `K_n : (C_*(S) ⊗ C_*(T))_n →ₗ (C_*(S) ⊗ C_*(T))_{n+1}` for `id + AW ∘ EZ`. -/
noncomputable def simpK (S T : SimpSet) :
    (n : ℕ) → SimpTensorChain S T n →ₗ[ZMod 2] SimpTensorChain S T (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun s =>
      let p := s.1.1; let q := n + 1 - p
      let m : SimpTensorChain (stdSimp p) (stdSimp q) (n + 1) :=
        simpPureTensor (by omega : p + q = n + 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk q)) 1)
      simpTensorChainMap (simpYoneda s.2.1) (simpYoneda s.2.2) (n + 2)
        (simpTensorCone p q (n + 1)
          (m + simpAW _ _ (n + 1) (simpEZ _ _ (n + 1) m) + simpK _ _ n (simpTensorBoundary _ _ n m)))

private lemma simpK_succ_single (S T : SimpSet) (n : ℕ) (s : SimpTensorSimplex S T (n + 1)) :
    simpK S T (n + 1) (Finsupp.single s 1) =
      let p := s.1.1; let q := n + 1 - p
      let m : SimpTensorChain (stdSimp p) (stdSimp q) (n + 1) :=
        simpPureTensor (by omega : p + q = n + 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
          (Finsupp.single (𝟙 (SimplexCategory.mk q)) 1)
      simpTensorChainMap (simpYoneda s.2.1) (simpYoneda s.2.2) (n + 2)
        (simpTensorCone p q (n + 1)
          (m + simpAW _ _ (n + 1) (simpEZ _ _ (n + 1) m) +
            simpK _ _ n (simpTensorBoundary _ _ n m))) := by
  simp [simpK]

lemma simpK_natural {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T') (n : ℕ)
    (c : SimpTensorChain S T n) :
    simpK S' T' n (simpTensorChainMap f g n c) =
      simpTensorChainMap f g (n + 1) (simpK S T n c) := by
  cases n with
  | zero => simp [simpK]
  | succ n =>
    suffices (simpK S' T' (n + 1)).comp (simpTensorChainMap f g (n + 1)) =
        (simpTensorChainMap f g (n + 2)).comp (simpK S T (n + 1)) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpTensorChainMap,
      Finsupp.linearCombination_single, one_smul]
    rw [simpK_succ_single, simpK_succ_single]
    exact (simpTensorChainMap_yoneda_comp f g s.2.1 s.2.2 _).symm

lemma simpAW_simpEZ_zero (S T : SimpSet) (c : SimpTensorChain S T 0) :
    simpAW S T 0 (simpEZ S T 0 c) = c := by
  suffices (simpAW S T 0).comp (simpEZ S T 0) = LinearMap.id from LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
  have hp0 : p = 0 := by omega
  subst hp0
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, simpEZ, simpAW,
    Finsupp.linearCombination_single, one_smul, simpSimplexCast_rfl]
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have hf : frontSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by ext i; fin_cases i; rfl
  have hb : backSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, Nat.sub_zero, simpSimplexCast_rfl, simpPureTensor_single,
    hf, hb, S.map_id, T.map_id]

private lemma tensorChain_add_self {S T : SimpSet} {n : ℕ} (u : SimpTensorChain S T n) :
    u + u = 0 := by
  ext s; exact CharTwo.add_self_eq_zero (u s)

lemma simpK_homotopy_succ (S T : SimpSet) (n : ℕ) (c : SimpTensorChain S T (n + 1)) :
    simpTensorBoundary S T (n + 1) (simpK S T (n + 1) c) +
      simpK S T n (simpTensorBoundary S T n c) =
      c + simpAW S T (n + 1) (simpEZ S T (n + 1) c) := by
  induction n generalizing S T with
  | zero =>
    suffices (simpTensorBoundary S T 1).comp (simpK S T 1) +
        (simpK S T 0).comp (simpTensorBoundary S T 0) =
        LinearMap.id + (simpAW S T 1).comp (simpEZ S T 1) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    rw [simpK_succ_single, simpTensorBoundary_chainMap]
    simp only [simpK, LinearMap.zero_apply, add_zero]
    set m : SimpTensorChain (stdSimp p) (stdSimp (1 - p)) 1 :=
      simpPureTensor (by omega : p + (1 - p) = 1)
        (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
        (Finsupp.single (𝟙 (SimplexCategory.mk (1 - p))) 1)
    have hcone := simpTensorBoundary_simpTensorCone_succ p (1 - p) 0 (m + simpAW _ _ 1 (simpEZ _ _ 1 m))
    have hbd0 : simpTensorBoundary _ _ 0 (m + simpAW _ _ 1 (simpEZ _ _ 1 m)) = 0 := by
      rw [map_add, simpAW_boundary, simpBoundary_simpEZ, simpAW_simpEZ_zero, tensorChain_add_self]
    rw [hbd0, map_zero, add_zero] at hcone
    rw [hcone, map_add, ← simpAW_natural, ← simpEZ_natural, simpTensorChainMap_yoneda_id]
    simp
  | succ n ih =>
    suffices (simpTensorBoundary S T (n + 2)).comp (simpK S T (n + 2)) +
        (simpK S T (n + 1)).comp (simpTensorBoundary S T (n + 1)) =
        LinearMap.id + (simpAW S T (n + 2)).comp (simpEZ S T (n + 2)) from LinearMap.congr_fun this c
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    rcases s with ⟨⟨p, hp⟩, ⟨σ, τ⟩⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    rw [simpK_succ_single, simpTensorBoundary_chainMap]
    set m : SimpTensorChain (stdSimp p) (stdSimp (n + 2 - p)) (n + 2) :=
      simpPureTensor (by omega : p + (n + 2 - p) = n + 2)
        (Finsupp.single (𝟙 (SimplexCategory.mk p)) 1)
        (Finsupp.single (𝟙 (SimplexCategory.mk (n + 2 - p))) 1)
    set u := m + simpAW _ _ (n + 2) (simpEZ _ _ (n + 2) m) +
      simpK _ _ (n + 1) (simpTensorBoundary _ _ (n + 1) m)
    have hcone := simpTensorBoundary_simpTensorCone_succ p (n + 2 - p) (n + 1) u
    have hdu : simpTensorBoundary _ _ (n + 1) u = 0 := by
      simp only [u, map_add, simpAW_boundary, simpBoundary_simpEZ]
      have hih := ih (stdSimp p) (stdSimp (n + 2 - p)) (simpTensorBoundary _ _ (n + 1) m)
      rw [simpTensorBoundary_boundary, map_zero, add_zero] at hih
      rw [hih, tensorChain_add_self]
    rw [hdu, map_zero, add_zero] at hcone
    rw [hcone]
    simp only [u, m, map_add, ← simpAW_natural, ← simpEZ_natural, ← simpK_natural,
      ← simpTensorBoundary_chainMap, simpTensorChainMap_yoneda_id]
    have hs : simpPureTensor (by omega : p + (n + 2 - p) = n + 2)
        (Finsupp.single σ 1) (Finsupp.single τ 1) =
        Finsupp.single (⟨⟨p, hp⟩, (σ, τ)⟩ : SimpTensorSimplex S T (n + 2)) 1 := by simp
    rw [hs, add_assoc, tensorChain_add_self, add_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

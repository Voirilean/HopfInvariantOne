import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.SimpAW
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.Model

/-!
# Contracting Cones on Standard Simplices and Products

Provides `simpYoneda`, `stdConeChain`, `simpProdCone`, `simpTensorBoundary_boundary`,
and `simpTensorCone` for the acyclic-models Eilenberg–Zilber construction.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

/-- Yoneda simplicial map `Δ^n → S` classifying `σ : S.obj n`. -/
def simpYoneda {S : SimpSet} {n : ℕ} (σ : S.obj n) : SimpMap (stdSimp n) S where
  toFun _ α := S.map α σ
  naturality f α := S.map_comp f α σ

lemma simpChainMap_prodYoneda_comp {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    {p q k : ℕ} (σ : S.obj p) (τ : T.obj q) (c : SimpChain (simpProd (stdSimp p) (stdSimp q)) k) :
    simpChainMap (simpProdMap f g) k (simpChainMap (simpProdMap (simpYoneda σ) (simpYoneda τ)) k c) =
      simpChainMap (simpProdMap (simpYoneda (f.toFun p σ)) (simpYoneda (g.toFun q τ))) k c := by
  suffices (simpChainMap (simpProdMap f g) k).comp
      (simpChainMap (simpProdMap (simpYoneda σ) (simpYoneda τ)) k) =
      simpChainMap (simpProdMap (simpYoneda (f.toFun p σ)) (simpYoneda (g.toFun q τ))) k by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
  simp [simpProdMap, simpYoneda, f.naturality, g.naturality]

lemma simpTensorChainMap_yoneda_comp {S T S' T' : SimpSet} (f : SimpMap S S') (g : SimpMap T T')
    {p q k : ℕ} (σ : S.obj p) (τ : T.obj q) (c : SimpTensorChain (stdSimp p) (stdSimp q) k) :
    simpTensorChainMap f g k (simpTensorChainMap (simpYoneda σ) (simpYoneda τ) k c) =
      simpTensorChainMap (simpYoneda (f.toFun p σ)) (simpYoneda (g.toFun q τ)) k c := by
  suffices (simpTensorChainMap f g k).comp (simpTensorChainMap (simpYoneda σ) (simpYoneda τ) k) =
      simpTensorChainMap (simpYoneda (f.toFun p σ)) (simpYoneda (g.toFun q τ)) k by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp [simpTensorChainMap, simpYoneda, f.naturality, g.naturality]

/-- Vertex `0` of `Δ^p`. -/
def stdSimpVtx0 (p : ℕ) : (stdSimp p).obj 0 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Cone morphism on `Δ^p`: prepend vertex `0` to `α : Δ^k → Δ^p`. -/
def stdConeHom {p k : ℕ} (α : (stdSimp p).obj k) : (stdSimp p).obj (k + 1) :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases (0 : Fin (p + 1)) (fun i => α.toOrderHom i), by
      intro a b
      refine Fin.cases (fun _ => Fin.zero_le _) (fun i => ?_) a
      refine Fin.cases (fun hab => False.elim (Nat.not_succ_le_zero i.1 hab)) (fun j hab => ?_) b
      exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)⟩

lemma δ_zero_comp_stdConeHom {p k : ℕ} (α : (stdSimp p).obj k) :
    SimplexCategory.δ (0 : Fin (k + 2)) ≫ stdConeHom α = α := by
  ext i; simp [stdConeHom, SimplexCategory.δ]

lemma δ_one_comp_stdConeHom_zero {p : ℕ} (α : (stdSimp p).obj 0) :
    SimplexCategory.δ (1 : Fin 2) ≫ stdConeHom α = stdSimpVtx0 p := by
  ext i; fin_cases i; simp [stdConeHom, stdSimpVtx0, SimplexCategory.δ]

lemma δ_succ_comp_stdConeHom {p k : ℕ} (j : Fin (k + 2)) (α : (stdSimp p).obj (k + 1)) :
    SimplexCategory.δ j.succ ≫ stdConeHom α = stdConeHom (SimplexCategory.δ j ≫ α) := by
  ext i
  refine Fin.cases ?_ (fun r => ?_) i
  · simp [stdConeHom, SimplexCategory.δ, Fin.succ_succAbove_zero]
  · simp [stdConeHom, SimplexCategory.δ, Fin.succ_succAbove_succ]

/-- Contracting cone on `C_*(Δ^p)`. -/
noncomputable def stdConeChain (p k : ℕ) :
    SimpChain (stdSimp p) k →ₗ[ZMod 2] SimpChain (stdSimp p) (k + 1) :=
  Finsupp.linearCombination (ZMod 2) fun α => Finsupp.single (stdConeHom α) 1

lemma simpBoundary_stdConeChain_zero (p : ℕ) (c : SimpChain (stdSimp p) 0) :
    simpBoundary (stdSimp p) 0 (stdConeChain p 0 c) =
      c + simpAug (stdSimp p) c • Finsupp.single (stdSimpVtx0 p) 1 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]; abel
  | hsingle α r =>
    have h1 : Finsupp.single α r = r • Finsupp.single α (1 : ZMod 2) := by simp
    rw [h1]; simp only [map_smul, simpAug_single, smul_eq_mul, mul_one, ← smul_add]; congr 1
    simp only [stdConeChain, Finsupp.linearCombination_single, one_smul, simpBoundary_single]
    rw [Fin.sum_univ_two]
    dsimp only [stdSimp]
    rw [δ_zero_comp_stdConeHom, δ_one_comp_stdConeHom_zero]

lemma simpBoundary_stdConeChain_succ (p k : ℕ) (c : SimpChain (stdSimp p) (k + 1)) :
    simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) c) +
      stdConeChain p k (simpBoundary (stdSimp p) k c) = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add]
    calc _ = (simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) a) +
              stdConeChain p k (simpBoundary (stdSimp p) k a)) +
             (simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) b) +
              stdConeChain p k (simpBoundary (stdSimp p) k b)) := by abel
      _ = a + b := by rw [ha, hb]
  | hsingle α r =>
    have h1 : Finsupp.single α r = r • Finsupp.single α (1 : ZMod 2) := by simp
    rw [h1]; simp only [map_smul, ← smul_add]; congr 1
    simp only [stdConeChain, Finsupp.linearCombination_single, one_smul, simpBoundary_single, map_sum]
    rw [Fin.sum_univ_succ]
    dsimp only [stdSimp]
    simp only [δ_zero_comp_stdConeHom, δ_succ_comp_stdConeHom, add_assoc]
    have hcancel : ∀ x : SimpChain (stdSimp p) (k + 1), x + x = 0 := fun x => by
      ext σ; exact CharTwo.add_self_eq_zero (x σ)
    rw [hcancel, add_zero]

/-- Contracting cone on `C_*(Δ^p × Δ^q)`. -/
noncomputable def simpProdCone (p q k : ℕ) :
    SimpChain (simpProd (stdSimp p) (stdSimp q)) k →ₗ[ZMod 2]
      SimpChain (simpProd (stdSimp p) (stdSimp q)) (k + 1) :=
  Finsupp.linearCombination (ZMod 2) fun x => Finsupp.single (stdConeHom x.1, stdConeHom x.2) 1

lemma simpBoundary_simpProdCone_zero (p q : ℕ) (c : SimpChain (simpProd (stdSimp p) (stdSimp q)) 0) :
    simpBoundary (simpProd (stdSimp p) (stdSimp q)) 0 (simpProdCone p q 0 c) =
      c + simpAug (simpProd (stdSimp p) (stdSimp q)) c •
        Finsupp.single (stdSimpVtx0 p, stdSimpVtx0 q) 1 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]; abel
  | hsingle x r =>
    have h1 : Finsupp.single x r = r • Finsupp.single x (1 : ZMod 2) := by simp
    rw [h1]; simp only [map_smul, simpAug_single, smul_eq_mul, mul_one, ← smul_add]; congr 1
    simp only [simpProdCone, Finsupp.linearCombination_single, one_smul, simpBoundary_single]
    rw [Fin.sum_univ_two]
    dsimp only [simpProd, stdSimp]
    rw [δ_zero_comp_stdConeHom, δ_zero_comp_stdConeHom,
      δ_one_comp_stdConeHom_zero, δ_one_comp_stdConeHom_zero]; rfl

lemma simpBoundary_simpProdCone_succ (p q k : ℕ)
    (c : SimpChain (simpProd (stdSimp p) (stdSimp q)) (k + 1)) :
    simpBoundary (simpProd (stdSimp p) (stdSimp q)) (k + 1) (simpProdCone p q (k + 1) c) +
      simpProdCone p q k (simpBoundary (simpProd (stdSimp p) (stdSimp q)) k c) = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add]
    calc _ = (simpBoundary _ (k + 1) (simpProdCone p q (k + 1) a) +
              simpProdCone p q k (simpBoundary _ k a)) +
             (simpBoundary _ (k + 1) (simpProdCone p q (k + 1) b) +
              simpProdCone p q k (simpBoundary _ k b)) := by abel
      _ = a + b := by rw [ha, hb]
  | hsingle x r =>
    have h1 : Finsupp.single x r = r • Finsupp.single x (1 : ZMod 2) := by simp
    rw [h1]; simp only [map_smul, ← smul_add]; congr 1
    simp only [simpProdCone, Finsupp.linearCombination_single, one_smul, simpBoundary_single, map_sum]
    rw [Fin.sum_univ_succ]
    dsimp only [simpProd, stdSimp]
    simp only [δ_zero_comp_stdConeHom, δ_succ_comp_stdConeHom, add_assoc]
    have hcancel : ∀ u : SimpChain (simpProd (stdSimp p) (stdSimp q)) (k + 1), u + u = 0 := fun u => by
      ext y; exact CharTwo.add_self_eq_zero (u y)
    rw [hcancel, add_zero]; rfl

lemma simpTensorBoundary_boundary (S T : SimpSet) (n : ℕ) (c : SimpTensorChain S T (n + 2)) :
    simpTensorBoundary S T n (simpTensorBoundary S T (n + 1) c) = 0 := by
  apply Finsupp.ext; intro s
  rw [← simpTensorEval_delta s, Finsupp.zero_apply]
  set φ : SimpCochain S s.1.1 := fun a => if a = s.2.1 then 1 else 0
  set ψ : SimpCochain T (n - s.1.1) := fun b => if b = s.2.2 then 1 else 0
  have hpq : s.1.1 + (n - s.1.1) = n := by omega
  rw [simpTensorEval_boundary hpq φ ψ, simpTensorEval_boundary (by omega),
    simpTensorEval_boundary (by omega)]
  have h01 : simpCoboundary S (s.1.1 + 1) (simpCoboundary S s.1.1 φ) = 0 :=
    LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S s.1.1) φ
  have h02 : simpCoboundary T (n - s.1.1 + 1) (simpCoboundary T (n - s.1.1) ψ) = 0 :=
    LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary T (n - s.1.1)) ψ
  rw [h01, h02]
  have hzeroL : simpTensorEval (by omega : s.1.1 + 1 + 1 + (n - s.1.1) = n + 2) (0 : SimpCochain S _) ψ c = 0 := by
    simp [simpTensorEval, Finsupp.linearCombination_apply]
  have hzeroR : simpTensorEval (by omega : s.1.1 + (n - s.1.1 + 1 + 1) = n + 2) φ (0 : SimpCochain T _) c = 0 := by
    simp [simpTensorEval, Finsupp.linearCombination_apply]
  rw [hzeroL, hzeroR, zero_add, add_zero]
  exact CharTwo.add_self_eq_zero _

/-- Algebraic contracting cone on `C_*(Δ^p) ⊗ C_*(Δ^q)`. -/
noncomputable def simpTensorCone (p q n : ℕ) :
    SimpTensorChain (stdSimp p) (stdSimp q) n →ₗ[ZMod 2]
      SimpTensorChain (stdSimp p) (stdSimp q) (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun s =>
    match h : s.1.1 with
    | 0 =>
      simpPureTensor (by omega : 1 + (n - s.1.1) = n + 1)
        (Finsupp.single (stdConeHom (simpSimplexCast h s.2.1)) 1) (Finsupp.single s.2.2 1) +
      simpPureTensor (by omega : 0 + (n - s.1.1 + 1) = n + 1)
        (Finsupp.single (stdSimpVtx0 p) 1) (Finsupp.single (stdConeHom s.2.2) 1)
    | a + 1 =>
      simpPureTensor (by omega : (a + 2) + (n - s.1.1) = n + 1)
        (Finsupp.single (stdConeHom (simpSimplexCast h s.2.1)) 1) (Finsupp.single s.2.2 1)

lemma simpTensorCone_pureTensor_zero (p q : ℕ) {b n : ℕ} (hb : 0 + b = n)
    (c₁ : SimpChain (stdSimp p) 0) (c₂ : SimpChain (stdSimp q) b) :
    simpTensorCone p q n (simpPureTensor hb c₁ c₂) =
      simpPureTensor (by omega : 1 + b = n + 1) (stdConeChain p 0 c₁) c₂ +
      simpAug (stdSimp p) c₁ • simpPureTensor (by omega : 0 + (b + 1) = n + 1)
        (Finsupp.single (stdSimpVtx0 p) 1) (stdConeChain q b c₂) := by
  have hbn : b = n := by omega
  subst hbn
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]; abel
  | hsingle α r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb, smul_add]; abel
    | hsingle β r₂ =>
      have h1 : Finsupp.single α r₁ = r₁ • Finsupp.single α (1 : ZMod 2) := by simp
      have h2 : Finsupp.single β r₂ = r₂ • Finsupp.single β (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, simpTensorCone,
        Finsupp.linearCombination_single, one_smul, stdConeChain, simpAug_single, smul_eq_mul,
        mul_one, ← smul_add]
      simp [simpSimplexCast_rfl, mul_comm]

lemma simpTensorCone_pureTensor_succ (p q a b n : ℕ) (hab : (a + 1) + b = n)
    (c₁ : SimpChain (stdSimp p) (a + 1)) (c₂ : SimpChain (stdSimp q) b) :
    simpTensorCone p q n (simpPureTensor hab c₁ c₂) =
      simpPureTensor (by omega : (a + 2) + b = n + 1) (stdConeChain p (a + 1) c₁) c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd u v hu hv => simp [hu, hv]
  | hsingle α r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd u v hu hv => simp [hu, hv]
    | hsingle β r₂ =>
      have h1 : Finsupp.single α r₁ = r₁ • Finsupp.single α (1 : ZMod 2) := by simp
      have h2 : Finsupp.single β r₂ = r₂ • Finsupp.single β (1 : ZMod 2) := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, simpPureTensor_single, simpTensorCone,
        Finsupp.linearCombination_single, one_smul, stdConeChain]
      simp [simpSimplexCast_rfl, simpSimplexCast_trans]

private lemma stdConeChain_boundary_eq (p k : ℕ) (c : SimpChain (stdSimp p) (k + 1)) :
    simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) c) =
      c + stdConeChain p k (simpBoundary (stdSimp p) k c) := by
  have h0 : ∀ u : SimpChain (stdSimp p) (k + 1), u + u = 0 := fun u => by
    ext x; exact CharTwo.add_self_eq_zero (u x)
  calc simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) c)
      = simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) c) +
        (stdConeChain p k (simpBoundary (stdSimp p) k c) +
          stdConeChain p k (simpBoundary (stdSimp p) k c)) := by rw [h0, add_zero]
    _ = (simpBoundary (stdSimp p) (k + 1) (stdConeChain p (k + 1) c) +
          stdConeChain p k (simpBoundary (stdSimp p) k c)) +
        stdConeChain p k (simpBoundary (stdSimp p) k c) := by abel
    _ = c + stdConeChain p k (simpBoundary (stdSimp p) k c) := by rw [simpBoundary_stdConeChain_succ]

lemma simpTensorBoundary_simpTensorCone_succ (p q n : ℕ)
    (c : SimpTensorChain (stdSimp p) (stdSimp q) (n + 1)) :
    simpTensorBoundary (stdSimp p) (stdSimp q) (n + 1) (simpTensorCone p q (n + 1) c) +
      simpTensorCone p q n (simpTensorBoundary (stdSimp p) (stdSimp q) n c) = c := by
  suffices (simpTensorBoundary (stdSimp p) (stdSimp q) (n + 1)).comp (simpTensorCone p q (n + 1)) +
      (simpTensorCone p q n).comp (simpTensorBoundary (stdSimp p) (stdSimp q) n) = LinearMap.id by
    exact LinearMap.congr_fun this c
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨a, ha⟩, ⟨α, β⟩⟩
  have hab : a + (n + 1 - a) = n + 1 := by omega
  have hpt : Finsupp.single (⟨⟨a, ha⟩, (α, β)⟩ : SimpTensorSimplex (stdSimp p) (stdSimp q) (n + 1)) (1 : ZMod 2) =
      simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) := by simp
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  rw [hpt]
  clear hpt
  generalize hb_eq : n + 1 - a = b at β hab ⊢
  have hcancel : ∀ u : SimpTensorChain (stdSimp p) (stdSimp q) (n + 1), u + u = 0 := fun u => by
    ext x; exact CharTwo.add_self_eq_zero (u x)
  cases a with
  | zero =>
    have hb : b = n + 1 := by omega
    subst hb
    rw [simpTensorCone_pureTensor_zero, map_add, map_smul,
      simpTensorBoundary_pureTensor_succ_succ, simpTensorBoundary_pureTensor_zero_succ,
      simpBoundary_stdConeChain_zero, simpTensorBoundary_pureTensor_zero_succ,
      simpTensorCone_pureTensor_zero, stdConeChain_boundary_eq,
      map_add, LinearMap.add_apply, map_add, smul_add, map_smul, LinearMap.smul_apply]
    set t1 := simpAug (stdSimp p) (Finsupp.single α 1) •
      simpPureTensor (Nat.zero_add (n + 1)) (Finsupp.single (stdSimpVtx0 p) 1) (Finsupp.single β 1)
    set t2 := simpPureTensor (by omega : 1 + n = n + 1) (stdConeChain p 0 (Finsupp.single α 1))
      (simpBoundary (stdSimp q) n (Finsupp.single β 1))
    set t3 := simpAug (stdSimp p) (Finsupp.single α 1) •
      simpPureTensor (Nat.zero_add (n + 1)) (Finsupp.single (stdSimpVtx0 p) 1)
        (stdConeChain q n (simpBoundary (stdSimp q) n (Finsupp.single β 1)))
    calc _ = simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) +
        ((t1 + t1) + ((t2 + t2) + (t3 + t3))) := by abel
      _ = _ := by rw [hcancel, hcancel, hcancel, add_zero, add_zero, add_zero]
  | succ a' =>
    have hbd1 := stdConeChain_boundary_eq p a' (Finsupp.single α 1)
    cases b with
    | zero =>
      have han : a' = n := by omega
      subst han
      rw [simpTensorCone_pureTensor_succ, simpTensorBoundary_pureTensor_succ_zero, hbd1,
        map_add, LinearMap.add_apply, simpTensorBoundary_pureTensor_succ_zero]
      cases a' with
      | zero =>
        rw [simpTensorCone_pureTensor_zero, simpAug_boundary, zero_smul, add_zero]
        set t1 := simpPureTensor (by omega : 1 + 0 = 1)
          (stdConeChain p 0 (simpBoundary (stdSimp p) 0 (Finsupp.single α 1))) (Finsupp.single β 1)
        calc _ = simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) + (t1 + t1) := by abel
          _ = _ := by rw [hcancel, add_zero]
      | succ a'' =>
        rw [simpTensorCone_pureTensor_succ]
        set t1 := simpPureTensor (by omega : (a'' + 2) + 0 = a'' + 2)
          (stdConeChain p (a'' + 1) (simpBoundary (stdSimp p) (a'' + 1) (Finsupp.single α 1))) (Finsupp.single β 1)
        calc _ = simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) + (t1 + t1) := by abel
          _ = _ := by rw [hcancel, add_zero]
    | succ b' =>
      rw [simpTensorCone_pureTensor_succ, simpTensorBoundary_pureTensor_succ_succ, hbd1,
        map_add, LinearMap.add_apply, simpTensorBoundary_pureTensor_succ_succ, map_add,
        simpTensorCone_pureTensor_succ]
      cases a' with
      | zero =>
        rw [simpTensorCone_pureTensor_zero, simpAug_boundary, zero_smul, add_zero]
        set t1 := simpPureTensor (by omega : 1 + (b' + 1) = n + 1)
          (stdConeChain p 0 (simpBoundary (stdSimp p) 0 (Finsupp.single α 1))) (Finsupp.single β 1)
        set t2 := simpPureTensor (by omega : 2 + b' = n + 1)
          (stdConeChain p 1 (Finsupp.single α 1)) (simpBoundary (stdSimp q) b' (Finsupp.single β 1))
        calc _ = simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) +
            ((t1 + t1) + (t2 + t2)) := by abel
          _ = _ := by rw [hcancel, hcancel, add_zero, add_zero]
      | succ a'' =>
        rw [simpTensorCone_pureTensor_succ]
        set t1 := simpPureTensor (by omega : (a'' + 2) + (b' + 1) = n + 1)
          (stdConeChain p (a'' + 1) (simpBoundary (stdSimp p) (a'' + 1) (Finsupp.single α 1))) (Finsupp.single β 1)
        set t2 := simpPureTensor (by omega : (a'' + 3) + b' = n + 1)
          (stdConeChain p (a'' + 2) (Finsupp.single α 1)) (simpBoundary (stdSimp q) b' (Finsupp.single β 1))
        calc _ = simpPureTensor hab (Finsupp.single α 1) (Finsupp.single β 1) +
            ((t1 + t1) + (t2 + t2)) := by abel
          _ = _ := by rw [hcancel, hcancel, add_zero, add_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

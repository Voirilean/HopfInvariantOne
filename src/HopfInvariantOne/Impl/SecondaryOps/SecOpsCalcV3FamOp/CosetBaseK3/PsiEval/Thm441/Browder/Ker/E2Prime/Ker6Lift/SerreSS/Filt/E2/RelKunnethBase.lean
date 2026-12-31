import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.SimpEZ
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.RedSplit

/-!
# Relative Cochain Lifting and Reduced Tensor Slices for `(Δ^p, ∂Δ^p) × F`

Defines `IsRelCochain`, `VanishesOnNone`, `TensorVanishesOnNone`, `liftRelCochain`,
and proves naturality-based vanishing preservation and `tensorSlice` cocycle identities.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

/-- A cochain on `Δ^p × F` is relative to `∂Δ^p × F` if it vanishes whenever the first
coordinate is not surjective. -/
def IsRelCochain (p : ℕ) (F : SimpSet) (n : ℕ)
    (w : SimpCochain (simpProd (stdSimp p) F) n) : Prop :=
  ∀ (α : (stdSimp p).obj n) (τ : F.obj n), ¬ Function.Surjective α.toOrderHom → w (α, τ) = 0

/-- A cochain on `(Δ^p / ∂Δ^p) × F` vanishes on `none` in the first factor. -/
def VanishesOnNone (p : ℕ) (F : SimpSet) (n : ℕ)
    (u : SimpCochain (simpProd (stdSimpQuot p) F) n) : Prop :=
  ∀ τ : F.obj n, u (none, τ) = 0

/-- A tensor cochain on `C_*(Δ^p / ∂Δ^p) ⊗ C_*(F)` vanishes on `none` in the first factor. -/
def TensorVanishesOnNone (p : ℕ) (F : SimpSet) (n : ℕ)
    (Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ s : SimpTensorSimplex (stdSimpQuot p) F n, s.2.1 = none → Ψ (Finsupp.single s 1) = 0

def relSimpMapId (S : SimpSet) : SimpMap S S where
  toFun _ x := x
  naturality _ _ := rfl

def ptSimplex (n : ℕ) : (stdSimp 0).obj n :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl 0⟩

/-- Lift a relative cochain on `Δ^p × F` to `(Δ^p / ∂Δ^p) × F`. -/
noncomputable def liftRelCochain (p : ℕ) (F : SimpSet) (n : ℕ)
    (w : SimpCochain (simpProd (stdSimp p) F) n) :
    SimpCochain (simpProd (stdSimpQuot p) F) n
  | (none, _) => 0
  | (some α, τ) => w (α.1, τ)

lemma pullback_liftRelCochain {p : ℕ} {F : SimpSet} {n : ℕ}
    {w : SimpCochain (simpProd (stdSimp p) F) n} (hw : IsRelCochain p F n w) :
    simpCochainPullback (simpProdMap (stdSimpQuotProj p) (relSimpMapId F)) n
      (liftRelCochain p F n w) = w := by
  funext ⟨α, τ⟩
  change liftRelCochain p F n w ((stdSimpQuotProj p).toFun n α, τ) = w (α, τ)
  simp only [stdSimpQuotProj]
  split_ifs with h
  · rfl
  · exact (hw α τ h).symm

lemma coboundary_liftRelCochain {p : ℕ} {F : SimpSet} {n : ℕ}
    {w : SimpCochain (simpProd (stdSimp p) F) n} (hw : IsRelCochain p F n w) :
    simpCoboundary (simpProd (stdSimpQuot p) F) n (liftRelCochain p F n w) =
      liftRelCochain p F (n + 1) (simpCoboundary (simpProd (stdSimp p) F) n w) := by
  funext ⟨σ, τ⟩
  cases σ with
  | none =>
    change ∑ i : Fin (n + 2), liftRelCochain p F n w ((stdSimpQuot p).map (SimplexCategory.δ i) none, _) = 0
    exact Finset.sum_eq_zero fun i _ => rfl
  | some α =>
    change ∑ i : Fin (n + 2), liftRelCochain p F n w ((stdSimpQuot p).map (SimplexCategory.δ i) (some α), _) =
      ∑ i : Fin (n + 2), w ((stdSimp p).map (SimplexCategory.δ i) α.1, F.map (SimplexCategory.δ i) τ)
    refine Finset.sum_congr rfl fun i _ => ?_
    change liftRelCochain p F n w (if h : Function.Surjective (SimplexCategory.δ i ≫ α.1).toOrderHom
      then some ⟨_, h⟩ else none, _) = _
    split_ifs with h
    · rfl
    · exact (hw _ _ h).symm

lemma isRelCochain_pullback_quot {p : ℕ} {F : SimpSet} {n : ℕ}
    {u : SimpCochain (simpProd (stdSimpQuot p) F) n} (hu : VanishesOnNone p F n u) :
    IsRelCochain p F n (simpCochainPullback (simpProdMap (stdSimpQuotProj p) (relSimpMapId F)) n u) := by
  intro α τ hns
  change u ((stdSimpQuotProj p).toFun n α, τ) = 0
  simp only [stdSimpQuotProj, hns, dite_false]
  exact hu τ

lemma eq_of_vanishesOnNone_pullback {p : ℕ} {F : SimpSet} {n : ℕ}
    {u v : SimpCochain (simpProd (stdSimpQuot p) F) n}
    (hu : VanishesOnNone p F n u) (hv : VanishesOnNone p F n v)
    (heq : simpCochainPullback (simpProdMap (stdSimpQuotProj p) (relSimpMapId F)) n u =
      simpCochainPullback (simpProdMap (stdSimpQuotProj p) (relSimpMapId F)) n v) : u = v := by
  funext ⟨σ, τ⟩
  cases σ with
  | none => exact (hu τ).trans (hv τ).symm
  | some α =>
    have h := congrFun heq (α.1, τ)
    change u ((stdSimpQuotProj p).toFun n α.1, τ) = v ((stdSimpQuotProj p).toFun n α.1, τ) at h
    simp only [stdSimpQuotProj, dif_pos α.2] at h
    exact h

lemma eval_map_pt_eq_zero {p : ℕ} {F : SimpSet} {n : ℕ}
    {u : SimpCochain (simpProd (stdSimpQuot p) F) n} (hu : VanishesOnNone p F n u)
    (c : SimpChain (simpProd (stdSimp 0) F) n) :
    evalSimpCochain n u (simpChainMap (simpProdMap (stdSimpQuotPt p) (relSimpMapId F)) n c) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle x r =>
    have h1 : Finsupp.single x r = r • Finsupp.single x (1 : ZMod 2) := by simp
    rw [h1, map_smul, map_smul, simpChainMap_single, evalSimpCochain_single]
    change r • u (none, x.2) = 0
    rw [hu x.2, smul_zero]

lemma tensor_eval_map_pt_eq_zero {p : ℕ} {F : SimpSet} {n : ℕ}
    {Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2}
    (hΨ : TensorVanishesOnNone p F n Ψ)
    (c : SimpTensorChain (stdSimp 0) F n) :
    Ψ (simpTensorChainMap (stdSimpQuotPt p) (relSimpMapId F) n c) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle s r =>
    have h1 : Finsupp.single s r = r • Finsupp.single s (1 : ZMod 2) := by simp
    rw [h1, map_smul, map_smul]
    simp only [simpTensorChainMap, Finsupp.linearCombination_single, one_smul]
    rw [hΨ _ rfl, smul_zero]

lemma vanishesOnNone_H {p : ℕ} {F : SimpSet} {n : ℕ}
    {u : SimpCochain (simpProd (stdSimpQuot p) F) (n + 1)} (hu : VanishesOnNone p F (n + 1) u) :
    VanishesOnNone p F n (fun x => evalSimpCochain (n + 1) u (simpH (stdSimpQuot p) F n (Finsupp.single x 1))) := by
  intro τ
  dsimp only
  have hs : Finsupp.single ((none : (stdSimpQuot p).obj n), τ) (1 : ZMod 2) =
      simpChainMap (simpProdMap (stdSimpQuotPt p) (relSimpMapId F)) n (Finsupp.single (ptSimplex n, τ) 1) := by
    rw [simpChainMap_single]; rfl
  rw [hs, simpH_natural]
  exact eval_map_pt_eq_zero hu _

lemma tensorVanishesOnNone_EZ {p : ℕ} {F : SimpSet} {n : ℕ}
    {u : SimpCochain (simpProd (stdSimpQuot p) F) n} (hu : VanishesOnNone p F n u) :
    TensorVanishesOnNone p F n ((evalSimpCochain n u).comp (simpEZ (stdSimpQuot p) F n)) := by
  rintro ⟨⟨a, ha⟩, ⟨σ, τ⟩⟩ hσ
  dsimp only at hσ; subst hσ
  have hs : Finsupp.single (⟨⟨a, ha⟩, (none, τ)⟩ : SimpTensorSimplex (stdSimpQuot p) F n) (1 : ZMod 2) =
      simpTensorChainMap (stdSimpQuotPt p) (relSimpMapId F) n
        (Finsupp.single (⟨⟨a, ha⟩, (ptSimplex a, τ)⟩ : SimpTensorSimplex (stdSimp 0) F n) 1) := by
    simp [simpTensorChainMap, stdSimpQuotPt, relSimpMapId]
  rw [LinearMap.comp_apply, hs, simpEZ_natural]
  exact eval_map_pt_eq_zero hu _

lemma vanishesOnNone_AWPullback {p : ℕ} {F : SimpSet} {n : ℕ}
    {Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2}
    (hΨ : TensorVanishesOnNone p F n Ψ) :
    VanishesOnNone p F n (simpAWPullback n Ψ) := by
  intro τ
  have hs : Finsupp.single ((none : (stdSimpQuot p).obj n), τ) (1 : ZMod 2) =
      simpChainMap (simpProdMap (stdSimpQuotPt p) (relSimpMapId F)) n (Finsupp.single (ptSimplex n, τ) 1) := by
    rw [simpChainMap_single]; rfl
  change Ψ (simpAW (stdSimpQuot p) F n (Finsupp.single (none, τ) 1)) = 0
  rw [hs, simpAW_natural]
  exact tensor_eval_map_pt_eq_zero hΨ _

lemma tensorVanishesOnNone_K {p : ℕ} {F : SimpSet} {n : ℕ}
    {Ψ : SimpTensorChain (stdSimpQuot p) F (n + 1) →ₗ[ZMod 2] ZMod 2}
    (hΨ : TensorVanishesOnNone p F (n + 1) Ψ) :
    TensorVanishesOnNone p F n (Ψ.comp (simpK (stdSimpQuot p) F n)) := by
  rintro ⟨⟨a, ha⟩, ⟨σ, τ⟩⟩ hσ
  dsimp only at hσ; subst hσ
  have hs : Finsupp.single (⟨⟨a, ha⟩, (none, τ)⟩ : SimpTensorSimplex (stdSimpQuot p) F n) (1 : ZMod 2) =
      simpTensorChainMap (stdSimpQuotPt p) (relSimpMapId F) n
        (Finsupp.single (⟨⟨a, ha⟩, (ptSimplex a, τ)⟩ : SimpTensorSimplex (stdSimp 0) F n) 1) := by
    simp [simpTensorChainMap, stdSimpQuotPt, relSimpMapId]
  rw [LinearMap.comp_apply, hs, simpK_natural]
  exact tensor_eval_map_pt_eq_zero hΨ _

lemma tensorVanishesOnNone_eval_delta (p' q : ℕ) (F : SimpSet) (c : SimpCochain F q) :
    TensorVanishesOnNone (p' + 1) F (p' + 1 + q)
      (simpTensorEval (rfl : p' + 1 + q = p' + 1 + q) (deltaIdQuot (p' + 1)) c) := by
  rintro ⟨⟨a, ha⟩, ⟨σ, τ⟩⟩ hσ
  dsimp only at hσ; subst hσ
  simp only [simpTensorEval, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · subst h; simp [deltaIdQuot, idQuot]
  · rfl

/-- Slice of a reduced tensor cochain at bidegree `(a, n - a)`. -/
noncomputable def tensorSlice {p n : ℕ} {F : SimpSet}
    (Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2)
    (hΨ : TensorVanishesOnNone p F n Ψ)
    (a : ℕ) (ha : a ≤ n) (τ : F.obj (n - a)) : RedSimpCochain p a :=
  ⟨fun σ => Ψ (Finsupp.single ⟨⟨a, Nat.lt_succ_of_le ha⟩, (σ, τ)⟩ 1),
   hΨ ⟨⟨a, Nat.lt_succ_of_le ha⟩, (none, τ)⟩ rfl⟩

lemma tensorBoundary_single_succ_zero {S T : SimpSet} {n : ℕ}
    (σ : S.obj (n + 1)) (τ : T.obj 0) :
    simpTensorBoundary S T n (Finsupp.single (⟨⟨n + 1, by omega⟩, (σ, simpSimplexCast (by omega : 0 = n + 1 - (n + 1)) τ)⟩ : SimpTensorSimplex S T (n + 1)) 1) =
      ∑ i : Fin (n + 2), Finsupp.single (⟨⟨n, by omega⟩, (S.map (SimplexCategory.δ i) σ, simpSimplexCast (by omega : 0 = n - n) τ)⟩ : SimpTensorSimplex S T n) 1 := by
  have hpt : Finsupp.single (⟨⟨n + 1, by omega⟩, (σ, simpSimplexCast (by omega : 0 = n + 1 - (n + 1)) τ)⟩ : SimpTensorSimplex S T (n + 1)) (1 : ZMod 2) =
      simpPureTensor (Nat.add_zero (n + 1)) (Finsupp.single σ 1) (Finsupp.single τ 1) := by simp
  rw [hpt, simpTensorBoundary_pureTensor_succ_zero]
  simp only [simpBoundary_single, map_sum, LinearMap.sum_apply, simpPureTensor_single]

lemma tensorBoundary_single_succ_succ {S T : SimpSet} {a b n : ℕ} (hab : (a + 1) + (b + 1) = n + 1)
    (σ : S.obj (a + 1)) (τ : T.obj (b + 1)) :
    simpTensorBoundary S T n (Finsupp.single (⟨⟨a + 1, by omega⟩, (σ, simpSimplexCast (by omega : b + 1 = n + 1 - (a + 1)) τ)⟩ : SimpTensorSimplex S T (n + 1)) 1) =
      (∑ i : Fin (a + 2), Finsupp.single (⟨⟨a, by omega⟩, (S.map (SimplexCategory.δ i) σ, simpSimplexCast (by omega : b + 1 = n - a) τ)⟩ : SimpTensorSimplex S T n) 1) +
      (∑ j : Fin (b + 2), Finsupp.single (⟨⟨a + 1, by omega⟩, (σ, simpSimplexCast (by omega : b = n - (a + 1)) (T.map (SimplexCategory.δ j) τ))⟩ : SimpTensorSimplex S T n) 1) := by
  have hpt : Finsupp.single (⟨⟨a + 1, by omega⟩, (σ, simpSimplexCast (by omega : b + 1 = n + 1 - (a + 1)) τ)⟩ : SimpTensorSimplex S T (n + 1)) (1 : ZMod 2) =
      simpPureTensor hab (Finsupp.single σ 1) (Finsupp.single τ 1) := by simp
  rw [hpt, simpTensorBoundary_pureTensor_succ_succ]
  simp only [simpBoundary_single, map_sum, LinearMap.sum_apply, simpPureTensor_single]

lemma tensorSlice_cocycle_eq {p n : ℕ} {F : SimpSet}
    {Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2}
    (hΨ : TensorVanishesOnNone p F n Ψ)
    (hΨz : ∀ c, Ψ (simpTensorBoundary (stdSimpQuot p) F n c) = 0)
    {a b : ℕ} (hab : a + (b + 1) = n) (τ : F.obj (b + 1)) :
    redDiff p a (tensorSlice Ψ hΨ a (by omega) (simpSimplexCast (by omega : b + 1 = n - a) τ)) =
      ∑ j : Fin (b + 2),
        tensorSlice Ψ hΨ (a + 1) (by omega) (simpSimplexCast (by omega : b = n - (a + 1))
          (F.map (SimplexCategory.δ j) τ)) := by
  apply Subtype.ext; funext σ
  have hab' : (a + 1) + (b + 1) = n + 1 := by omega
  have hz := hΨz (Finsupp.single ⟨⟨a + 1, by omega⟩,
    (σ, simpSimplexCast (by omega : b + 1 = n + 1 - (a + 1)) τ)⟩ 1)
  rw [tensorBoundary_single_succ_succ hab', map_add, map_sum, map_sum] at hz
  have h1 : (redDiff p a (tensorSlice Ψ hΨ a (by omega) (simpSimplexCast (by omega : b + 1 = n - a) τ))).1 σ =
      ∑ i : Fin (a + 2), Ψ (Finsupp.single ⟨⟨a, by omega⟩,
        ((stdSimpQuot p).map (SimplexCategory.δ i) σ, simpSimplexCast (by omega : b + 1 = n - a) τ)⟩ 1) := rfl
  have h2 : (∑ j : Fin (b + 2), tensorSlice Ψ hΨ (a + 1) (by omega)
      (simpSimplexCast (by omega : b = n - (a + 1)) (F.map (SimplexCategory.δ j) τ))).1 σ =
      ∑ j : Fin (b + 2), Ψ (Finsupp.single ⟨⟨a + 1, by omega⟩,
        (σ, simpSimplexCast (by omega : b = n - (a + 1)) (F.map (SimplexCategory.δ j) τ))⟩ 1) := by
    simp [Finset.sum_apply, tensorSlice]
  rw [h1, h2]
  have hadd := congrArg (· + ∑ j : Fin (b + 2), Ψ (Finsupp.single ⟨⟨a + 1, by omega⟩,
    (σ, simpSimplexCast (by omega : b = n - (a + 1)) (F.map (SimplexCategory.δ j) τ))⟩ 1)) hz
  simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd
  exact hadd

lemma tensorSlice_cocycle_top {p n : ℕ} {F : SimpSet}
    {Ψ : SimpTensorChain (stdSimpQuot p) F n →ₗ[ZMod 2] ZMod 2}
    (hΨ : TensorVanishesOnNone p F n Ψ)
    (hΨz : ∀ c, Ψ (simpTensorBoundary (stdSimpQuot p) F n c) = 0)
    (τ : F.obj (n - n)) :
    redDiff p n (tensorSlice Ψ hΨ n le_rfl τ) = 0 := by
  apply Subtype.ext; funext σ
  have hz := hΨz (Finsupp.single ⟨⟨n + 1, by omega⟩,
    (σ, simpSimplexCast (by omega : 0 = n + 1 - (n + 1)) (simpSimplexCast (by omega : n - n = 0) τ))⟩ 1)
  rw [tensorBoundary_single_succ_zero, map_sum] at hz
  simpa [redDiff, tensorSlice, simpCoboundary, simpSimplexCast_trans] using hz

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

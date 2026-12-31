import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.E2Triv

/-!
# Auxiliary Lemmas for `E_2^{m, n}` Tensor Spanning

Provides `filtPageCast_mk`, `cochainCastDGA_eq_simpCochainCast`, `deltaIdSimp_cocycle`,
`isRelCochain_cup_delta`, `finite_simpCohomology_em2`, `normCochain_pullback_mem_filt`,
and the base-degree-0 spanning case `pullbackE2_span_zero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

lemma filtPageCast_mk (A : BoundedFilteredMod2DGA) {r p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (z : filtZ A r p₁ q₁) :
    filtPageCast A hp hq (mkFiltPage A r p₁ q₁ z) =
      mkFiltPage A r p₂ q₂ ⟨cochainCastDGA A (by rw [hp, hq]) z.1,
        by subst hp; subst hq; exact z.2.1,
        by subst hp; subst hq; exact z.2.2⟩ := by
  subst hp; subst hq; rfl

lemma cochainCastDGA_eq_simpCochainCast (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    {a b : ℕ} (h : a = b) (x : SimpCochain (emPathPullbackSimp φ) a) :
    cochainCastDGA (emPathPullbackDGA φ) h x = simpCochainCast h x := by
  subst h; funext s; simp [cochainCastDGA, simpCochainCast, (emPathPullbackSimp φ).map_id]

lemma deltaIdSimp_cocycle (p : ℕ) :
    simpCoboundary (stdSimp p) p (deltaIdSimp p) = 0 := by
  have h1 : simpCochainPullback (stdSimpQuotProj p) p (deltaIdQuot p) = deltaIdSimp p :=
    funext (deltaIdQuot_proj p)
  rw [← h1, simpCoboundary_pullback, deltaIdQuot_cocycle, map_zero]

lemma isRelCochain_cup_delta (p' n' : ℕ) (F : SimpSet) (b : SimpCochain F n') :
    IsRelCochain (p' + 1) F (p' + (n' + 1))
      (simpCochainCast (by omega : (p' + 1) + n' = p' + (n' + 1))
        (simpCupCochain (simpProd (stdSimp (p' + 1)) F) (p' + 1) n'
          (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) F) (p' + 1) (deltaIdSimp (p' + 1)))
          (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) F) n' b))) := by
  intro α f hns
  have hne : Specs.SingularCohomology.frontSimplexHom (p' + 1) n' ≫
      (eqToHom (congrArg SimplexCategory.mk (by omega : (p' + 1) + n' = p' + (n' + 1))) ≫ α) ≠
      𝟙 (SimplexCategory.mk (p' + 1)) := by
    intro hid
    apply hns; intro y
    have h1 := congrArg (fun u : SimplexCategory.mk (p' + 1) ⟶ SimplexCategory.mk (p' + 1) => u.toOrderHom y) hid
    exact ⟨(Specs.SingularCohomology.frontSimplexHom (p' + 1) n' ≫
      eqToHom (congrArg SimplexCategory.mk (by omega : (p' + 1) + n' = p' + (n' + 1)))).toOrderHom y, h1⟩
  change deltaIdSimp (p' + 1) (Specs.SingularCohomology.frontSimplexHom (p' + 1) n' ≫
    (eqToHom (congrArg SimplexCategory.mk (by omega : (p' + 1) + n' = p' + (n' + 1))) ≫ α)) * _ = 0
  rw [deltaIdSimp, if_neg hne, zero_mul]

lemma simpCoboundary_cast {S : SimpSet} {a b : ℕ} (h : a = b) (x : SimpCochain S a) :
    simpCoboundary S b (simpCochainCast h x) =
      simpCochainCast (congrArg (· + 1) h) (simpCoboundary S a x) := by
  subst h; funext s; simp [simpCochainCast, S.map_id]

lemma finite_simpCohomology_em2 (n : ℕ) :
    Finite (SimpCohomology (emSimpSet 2) n) := by
  haveI : Finite (SimplexCategory.mk 2 ⟶ SimplexCategory.mk n) :=
    Finite.of_injective (fun f => (f.toOrderHom : Fin 3 → Fin (n + 1)))
      (fun _ _ h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h))
  haveI : Finite ((emSimpSet 2).obj n) :=
    Finite.of_injective (fun x : (emSimpSet 2).obj n => x.1) (fun _ _ h => Subtype.ext h)
  haveI : Finite (SimpCochain (emSimpSet 2) n) := Pi.finite
  haveI : Finite (LinearMap.ker (simpCoboundary (emSimpSet 2) n)) := Subtype.finite
  cases n with
  | zero => exact ‹Finite (LinearMap.ker (simpCoboundary (emSimpSet 2) 0))›
  | succ _ => exact Quotient.finite _

lemma normCochain_pullback_mem_filt (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    {p : ℕ} (a : NormSimpCochain (emSimpSet 2) p) :
    simpCochainPullback (emPathPullbackProj φ) p a.1 ∈ skelFilt (emPathPullbackProj φ) p p := by
  cases p with
  | zero => trivial
  | succ p' =>
    intro σ ⟨k, α, τ, hk, hτ⟩
    change a.1 ((emPathPullbackProj φ).toFun (p' + 1) σ) = 0
    rw [← hτ]; exact a.2 _ ⟨k, α, τ, by omega, rfl⟩

lemma pullbackE2_span_zero (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
    (n : ℕ) (x : filtPage (emPathPullbackDGA φ) 2 0 n) :
    x ∈ Submodule.span (ZMod 2)
      { z | ∃ (b : SingCohomology (emSpace 2) 0) (f : SingCohomology (emSpace 2) n),
        z = filtPageCast (emPathPullbackDGA φ) (Nat.add_zero 0) (Nat.zero_add n)
          (e2Mul (emPathPullbackDGA φ) 0 0 0 n (pullbackE2Base φ 0 b) (pullbackE2Fiber φ hφ0 n f)) } := by
  obtain ⟨f, hf⟩ := pullbackE2Fiber_surj φ hφ0 n x
  let one_n : NormSimpCochain (emSimpSet 2) 0 :=
    ⟨fun _ => 1, by rintro _ ⟨k, _, _, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)⟩
  let one_z : LinearMap.ker (normSimpCoboundary (emSimpSet 2) 0) :=
    ⟨one_n, Subtype.ext (funext fun _ => by
      change ∑ _ : Fin 2, (1 : ZMod 2) = 0; decide)⟩
  let b : SingCohomology (emSpace 2) 0 :=
    (geomRealUnitCohomEquiv (emSimpSet 2) 0).symm
      (simpToCohomologyClass (emSimpSet 2) 0 ⟨one_z.1.1, congrArg Subtype.val one_z.2⟩)
  have hb : mkFiltPage (emPathPullbackDGA φ) 2 0 0 (pullbackBaseZ2 φ 0 one_z) = pullbackE2Base φ 0 b :=
    pullbackE2Base_canon φ 0 b one_z ((geomRealUnitCohomEquiv (emSimpSet 2) 0).apply_symm_apply _)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (pullbackE2Fiber φ hφ0 n f)
  apply Submodule.subset_span
  refine ⟨b, f, ?_⟩
  rw [← hf, ← hb, ← hy]
  change mkFiltPage (emPathPullbackDGA φ) 2 0 n y =
    filtPageCast (emPathPullbackDGA φ) (Nat.add_zero 0) (Nat.zero_add n)
      (mkFiltPage (emPathPullbackDGA φ) 2 (0 + 0) (0 + n)
        (filtZ2Mul (emPathPullbackDGA φ) 0 0 0 n (pullbackBaseZ2 φ 0 one_z) y))
  rw [filtPageCast_mk]
  congr 1; apply Subtype.ext; funext σ
  have hcast : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (g : SimpCochain (emPathPullbackSimp φ) a),
      cochainCastDGA (emPathPullbackDGA φ) h2 (cochainCastDGA (emPathPullbackDGA φ) h1 g) =
        simpCochainCast (h1.trans h2) g := by
    intro a b c h1 h2 g; subst h1; subst h2; funext s; simp [cochainCastDGA, simpCochainCast, (emPathPullbackSimp φ).map_id]
  change y.1 σ = (cochainCastDGA (emPathPullbackDGA φ) (by omega)
    (cochainCastDGA (emPathPullbackDGA φ) (by omega)
      (simpCup (emPathPullbackSimp φ) (0 + 0) (0 + n) (fun _ => 1) y.1))) σ
  rw [hcast]
  change y.1 σ = 1 * y.1 ((emPathPullbackSimp φ).map
    (Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.backSimplexHom 0 (0 + n))
    ((emPathPullbackSimp φ).map (eqToHom (congrArg SimplexCategory.mk (by omega : (0 + 0) + (0 + n) = 0 + n))) σ))
  rw [← (emPathPullbackSimp φ).map_comp]
  have hback : Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.backSimplexHom 0 (0 + n) ≫
      eqToHom (congrArg SimplexCategory.mk (by omega : (0 + 0) + (0 + n) = 0 + n)) =
      𝟙 (SimplexCategory.mk (0 + n)) := by
    have heq : ∀ {a b : ℕ} (h : a = b) (i : Fin (a + 1)),
        ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom i).1 = i.1 := by
      intro a b h i; subst h; rfl
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; apply Fin.ext
    simpa [Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.backSimplexHom] using
      heq (by omega : (0 + 0) + (0 + n) = 0 + n) ⟨j.1, by have hj : j.1 < (0 + n) + 1 := j.2; omega⟩
  rw [hback, (emPathPullbackSimp φ).map_id, one_mul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

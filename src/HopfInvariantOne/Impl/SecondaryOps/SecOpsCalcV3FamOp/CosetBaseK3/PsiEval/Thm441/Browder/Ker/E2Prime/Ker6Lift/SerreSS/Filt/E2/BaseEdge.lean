import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Prism
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-!
# Base Edge Homomorphism and Abutment Properties for `emPathPullbackDGA φ`

Constructs `pullbackCohomIso` and `pullbackE2Base`, and proves `pullback_filt_top_mem_im_proj`,
`pullbackE2Base_inj`, `pullbackE2Base_mul`, and `pullbackE2Base_canon`.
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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

lemma simpCup_eq_simpCupCochain (S : SimpSet) (m k : ℕ)
    (x : SimpCochain S m) (y : SimpCochain S k) :
    simpCup S m k x y = simpCupCochain S m k x y :=
  rfl

/-- Linear equivalence `SimpCohomology (emPathPullbackSimp φ) n ≃ₗ dgaCohom (emPathPullbackDGA φ) n`. -/
def simpToDgaCohom (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    ∀ n : ℕ, SimpCohomology (emPathPullbackSimp φ) n ≃ₗ[ZMod 2] dgaCohom (emPathPullbackDGA φ) n
  | 0 => LinearEquiv.refl (ZMod 2) (LinearMap.ker (simpCoboundary (emPathPullbackSimp φ) 0))
  | m + 1 => LinearEquiv.refl (ZMod 2)
      (LinearMap.ker (simpCoboundary (emPathPullbackSimp φ) (m + 1)) ⧸
        LinearMap.range (simpCoboundaryToKer (emPathPullbackSimp φ) m))

/-- Total cohomology isomorphism `H^n(|emPathPullbackSimp φ|) ≃ₗ H^n(emPathPullbackDGA φ)`. -/
noncomputable def pullbackCohomIso (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (n : ℕ) :
    SingCohomology (GeomReal (emPathPullbackSimp φ)) n ≃ₗ[ZMod 2]
      dgaCohom (emPathPullbackDGA φ) n :=
  (geomRealUnitCohomEquiv (emPathPullbackSimp φ) n).trans (simpToDgaCohom φ n)

lemma pullback_filt_top_mem_im_proj (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (n : ℕ)
    (c : SingCohomology (GeomReal (emPathPullbackSimp φ)) n)
    (hc : pullbackCohomIso φ n c ∈ dgaFiltCohom (emPathPullbackDGA φ) n n) :
    ∃ w : SingCohomology (emSpace 2) n,
      c = cohomologyMap (geomRealMap (emPathPullbackProj φ)) n w := by
  rcases hc with ⟨θ, hθ_filt, hθ_eq⟩
  have hconst : ∀ σ₁ σ₂ : (emPathPullbackSimp φ).obj n,
      (emPathPullbackProj φ).toFun n σ₁ = (emPathPullbackProj φ).toFun n σ₂ →
      θ.1 σ₁ = θ.1 σ₂ :=
    pullback_prism_fiber_const φ n θ.1 hθ_filt (fun τ _ => by
      have h0 : simpCoboundary (emPathPullbackSimp φ) n θ.1 = 0 := θ.2
      rw [h0]; rfl)
  let ψ : SimpCochain (emSimpSet 2) n := fun τ => θ.1 (pullbackConeSec φ n τ)
  have hpull : simpCochainPullback (emPathPullbackProj φ) n ψ = θ.1 := by
    ext σ; exact hconst _ _ (emPathPullbackProj_pullbackConeSec φ n _)
  have hψ_coc : simpCoboundary (emSimpSet 2) n ψ = 0 := by
    ext ρ
    have h1 := congrFun (simpCoboundary_pullback (emPathPullbackProj φ) n ψ)
      (pullbackConeSec φ (n + 1) ρ)
    have hθ0 : simpCoboundary (emPathPullbackSimp φ) n θ.1 = 0 := θ.2
    rw [hpull, hθ0] at h1
    simpa [simpCochainPullback, emPathPullbackProj_pullbackConeSec] using h1.symm
  let w : SingCohomology (emSpace 2) n :=
    (geomRealUnitCohomEquiv (emSimpSet 2) n).symm (simpToCohomologyClass (emSimpSet 2) n ⟨ψ, hψ_coc⟩)
  refine ⟨w, (geomRealUnitCohomEquiv (emPathPullbackSimp φ) n).injective ?_⟩
  change geomRealUnitCohom (emPathPullbackSimp φ) n c =
    geomRealUnitCohom (emPathPullbackSimp φ) n (cohomologyMap (geomRealMap (emPathPullbackProj φ)) n w)
  rw [geomRealUnitCohom_natural]
  have hw : geomRealUnitCohom (emSimpSet 2) n w =
      simpToCohomologyClass (emSimpSet 2) n ⟨ψ, hψ_coc⟩ :=
    (geomRealUnitCohomEquiv (emSimpSet 2) n).apply_symm_apply _
  rw [hw]
  cases n with
  | zero =>
    have h0 : θ = geomRealUnitCohom (emPathPullbackSimp φ) 0 c := hθ_eq
    rw [← h0]; exact Subtype.ext hpull.symm
  | succ n' =>
    have h0 : Submodule.Quotient.mk θ = geomRealUnitCohom (emPathPullbackSimp φ) (n' + 1) c := hθ_eq
    rw [← h0]
    change Submodule.Quotient.mk θ = Submodule.Quotient.mk ⟨simpCochainPullback _ _ ψ, _⟩
    congr 1; exact Subtype.ext hpull.symm

/-- Normalized cohomology equivalence `H^m_norm(S) ≃ₗ H^m_simp(S)`. -/
noncomputable def normCohomEquiv (S : SimpSet) (m : ℕ) :
    NormSimpCohomology S m ≃ₗ[ZMod 2] SimpCohomology S m :=
  LinearEquiv.ofBijective (normToSimpCohom S m) (normSimpCohomIso S m)

private def pullbackBaseZ2Linear (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ) :
    LinearMap.ker (normSimpCoboundary (emSimpSet 2) m) →ₗ[ZMod 2]
      filtZ (emPathPullbackDGA φ) 2 m 0 where
  toFun := pullbackBaseZ2 φ m
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

private lemma pullbackBaseZ2_coboundary_mem_denom (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (m : ℕ) (η : NormSimpCochain (emSimpSet 2) m) :
    pullbackBaseZ2 φ (m + 1) (normSimpCoboundaryToKer (emSimpSet 2) m η) ∈
      filtDenom (emPathPullbackDGA φ) 2 (m + 1) 0 := by
  apply Submodule.mem_sup_right
  refine ⟨(pullbackBaseZ2 φ (m + 1) (normSimpCoboundaryToKer (emSimpSet 2) m η)).2.1,
    fun h0 => by omega, fun k hk => ?_⟩
  have hkm : k = m := by omega
  subst hkm
  refine ⟨simpCochainPullback (emPathPullbackProj φ) k η.1, ?_, ?_⟩
  · cases k with
    | zero => trivial
    | succ k' =>
      intro σ ⟨r, α, τ', hr, hτ⟩
      change η.1 ((emPathPullbackProj φ).toFun (k' + 1) σ) = 0
      rw [← hτ]
      exact η.2 _ ⟨r, α, τ', by omega, rfl⟩
  · change simpCoboundary (emPathPullbackSimp φ) k
      (simpCochainPullback (emPathPullbackProj φ) k η.1) =
      simpCochainPullback (emPathPullbackProj φ) (k + 1) (simpCoboundary (emSimpSet 2) k η.1)
    exact simpCoboundary_pullback (emPathPullbackProj φ) k η.1

/-- Map `H^m_norm(emSimpSet 2) →ₗ E_2^{m, 0}(emPathPullbackDGA φ)` induced by `pullbackBaseZ2`. -/
def normToE2Base (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    ∀ m : ℕ, NormSimpCohomology (emSimpSet 2) m →ₗ[ZMod 2] filtPage (emPathPullbackDGA φ) 2 m 0
  | 0 => (mkFiltPage (emPathPullbackDGA φ) 2 0 0).comp (pullbackBaseZ2Linear φ 0)
  | m + 1 =>
    Submodule.liftQ (LinearMap.range (normSimpCoboundaryToKer (emSimpSet 2) m))
      ((mkFiltPage (emPathPullbackDGA φ) 2 (m + 1) 0).comp (pullbackBaseZ2Linear φ (m + 1)))
      (by
        rintro z ⟨η, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (pullbackBaseZ2_coboundary_mem_denom φ m η))

/-- Canonical base edge homomorphism `H^m(emSpace 2) →ₗ E_2^{m, 0}(emPathPullbackDGA φ)`. -/
noncomputable def pullbackE2Base (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ) :
    SingCohomology (emSpace 2) m →ₗ[ZMod 2] filtPage (emPathPullbackDGA φ) 2 m 0 :=
  (normToE2Base φ m).comp
    ((normCohomEquiv (emSimpSet 2) m).symm.toLinearMap.comp (geomRealUnitCohom (emSimpSet 2) m))

lemma pullbackE2Base_canon (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (b : SingCohomology (emSpace 2) m)
    (z : LinearMap.ker (normSimpCoboundary (emSimpSet 2) m))
    (hz : geomRealUnitCohom (emSimpSet 2) m b =
      simpToCohomologyClass (emSimpSet 2) m ⟨z.1.1, congrArg Subtype.val z.2⟩) :
    mkFiltPage (emPathPullbackDGA φ) 2 m 0 (pullbackBaseZ2 φ m z) = pullbackE2Base φ m b := by
  let zclass : NormSimpCohomology (emSimpSet 2) m :=
    match m, z with
    | 0, z => z
    | _ + 1, z => Submodule.Quotient.mk z
  have hnorm : normToSimpCohom (emSimpSet 2) m zclass =
      geomRealUnitCohom (emSimpSet 2) m b := by
    rw [hz]; cases m <;> rfl
  have hsymm : (normCohomEquiv (emSimpSet 2) m).symm (geomRealUnitCohom (emSimpSet 2) m b) =
      zclass := by
    rw [← hnorm]; exact (normCohomEquiv (emSimpSet 2) m).symm_apply_apply zclass
  change mkFiltPage (emPathPullbackDGA φ) 2 m 0 (pullbackBaseZ2 φ m z) =
    normToE2Base φ m ((normCohomEquiv (emSimpSet 2) m).symm (geomRealUnitCohom (emSimpSet 2) m b))
  rw [hsymm]
  cases m <;> rfl

lemma pullbackE2Base_inj (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ) :
    Function.Injective (pullbackE2Base φ m) := by
  suffices h : Function.Injective (normToE2Base φ m) by
    intro b₁ b₂ hb
    apply (geomRealUnitCohomEquiv (emSimpSet 2) m).injective
    exact (normCohomEquiv (emSimpSet 2) m).symm.injective (h hb)
  rw [injective_iff_map_eq_zero]
  intro u hu
  cases m with
  | zero =>
    have h0 : pullbackBaseZ2 φ 0 u ∈ filtDenom (emPathPullbackDGA φ) 2 0 0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hu
    rcases Submodule.mem_sup.mp h0 with ⟨a, ha, b, hb, hab⟩
    rw [(emPathPullbackDGA φ).filt_bounded 1 0 (by omega), Submodule.mem_bot] at ha
    have hb0 : b = 0 := hb.2.1 rfl
    have hz0 : simpCochainPullback (emPathPullbackProj φ) 0 u.1.1 = 0 :=
      hab.symm.trans (by rw [ha, hb0]; exact add_zero _)
    apply Subtype.ext; apply Subtype.ext; ext τ
    exact congrFun hz0 (pullbackConeSec φ 0 τ)
  | succ m' =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have h0 : pullbackBaseZ2 φ (m' + 1) z ∈ filtDenom (emPathPullbackDGA φ) 2 (m' + 1) 0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hu
    rcases Submodule.mem_sup.mp h0 with ⟨a, ha, b, hb, hab⟩
    rw [(emPathPullbackDGA φ).filt_bounded (m' + 2) (m' + 1) (by omega), Submodule.mem_bot] at ha
    have hbeq : b = simpCochainPullback (emPathPullbackProj φ) (m' + 1) z.1.1 := by
      have : a + b = (pullbackBaseZ2 φ (m' + 1) z).1 := hab
      rw [ha, zero_add] at this
      exact this
    obtain ⟨w, hw_filt, hdw⟩ := hb.2.2 m' rfl
    have hdw' : simpCoboundary (emPathPullbackSimp φ) m' w =
        simpCochainPullback (emPathPullbackProj φ) (m' + 1) z.1.1 := hdw.trans hbeq
    have hconst : ∀ σ₁ σ₂ : (emPathPullbackSimp φ).obj m',
        (emPathPullbackProj φ).toFun m' σ₁ = (emPathPullbackProj φ).toFun m' σ₂ →
        w σ₁ = w σ₂ :=
      pullback_prism_fiber_const φ m' w hw_filt (fun τ hdeg => by
        rw [hdw']; exact z.1.2 _ hdeg)
    let η : SimpCochain (emSimpSet 2) m' := fun τ => w (pullbackConeSec φ m' τ)
    have hη_norm : η ∈ NormSimpCochain (emSimpSet 2) m' := by
      cases m' with
      | zero => rintro _ ⟨k, _, _, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
      | succ m'' =>
        rintro _ ⟨r, α, τ', hr, rfl⟩
        exact hw_filt (pullbackConeSec φ (m'' + 1) _) ⟨r, α, τ', by omega, rfl⟩
    have hpull : simpCochainPullback (emPathPullbackProj φ) m' η = w := by
      ext σ; exact hconst _ _ (emPathPullbackProj_pullbackConeSec φ m' _)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨η, hη_norm⟩, Subtype.ext (Subtype.ext ?_)⟩
    ext τ
    have h1 := congrFun (simpCoboundary_pullback (emPathPullbackProj φ) m' η)
      (pullbackConeSec φ (m' + 1) τ)
    rw [hpull, hdw'] at h1
    exact h1.symm

lemma norm_simpCup_mem (S : SimpSet) {m₁ m₂ : ℕ}
    (z₁ : NormSimpCochain S m₁) (z₂ : NormSimpCochain S m₂) :
    simpCup S m₁ m₂ z₁.1 z₂.1 ∈ NormSimpCochain S (m₁ + m₂) := by
  have h1 : z₁.1 ∈ skelFilt (simpMapId S) m₁ m₁ := by
    cases m₁ with
    | zero => trivial
    | succ k =>
      intro σ ⟨r, α, τ', hr, hτ⟩
      change z₁.1 ((simpMapId S).toFun (k + 1) σ) = 0
      rw [← hτ]; exact z₁.2 _ ⟨r, α, τ', by omega, rfl⟩
  have h2 : z₂.1 ∈ skelFilt (simpMapId S) m₂ m₂ := by
    cases m₂ with
    | zero => trivial
    | succ k =>
      intro σ ⟨r, α, τ', hr, hτ⟩
      change z₂.1 ((simpMapId S).toFun (k + 1) σ) = 0
      rw [← hτ]; exact z₂.2 _ ⟨r, α, τ', by omega, rfl⟩
  have h12 : simpCup S m₁ m₂ z₁.1 z₂.1 ∈ skelFilt (simpMapId S) (m₁ + m₂) (m₁ + m₂) :=
    (simpSkelFiltDGA (simpMapId S)).mul_filt m₁ m₂ m₁ m₂ z₁.1 z₂.1 h1 h2
  have hsub : ∀ {n : ℕ} (c : SimpCochain S n),
      c ∈ skelFilt (simpMapId S) n n → c ∈ NormSimpCochain S n := by
    intro n c hc
    cases n with
    | zero => rintro _ ⟨r, _, _, hr, _⟩; exact False.elim (Nat.not_lt_zero r hr)
    | succ k => rintro _ ⟨r, α, τ', hr, rfl⟩; exact hc _ ⟨r, α, τ', by omega, rfl⟩
  exact hsub _ h12

lemma pullbackE2Base_mul (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m₁ m₂ : ℕ)
    (b₁ : SingCohomology (emSpace 2) m₁) (b₂ : SingCohomology (emSpace 2) m₂) :
    pullbackE2Base φ (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) =
      e2Mul (emPathPullbackDGA φ) m₁ 0 m₂ 0
        (pullbackE2Base φ m₁ b₁) (pullbackE2Base φ m₂ b₂) := by
  have hrep : ∀ (k : ℕ) (b : SingCohomology (emSpace 2) k),
      ∃ z : LinearMap.ker (normSimpCoboundary (emSimpSet 2) k),
        geomRealUnitCohom (emSimpSet 2) k b =
          simpToCohomologyClass (emSimpSet 2) k ⟨z.1.1, congrArg Subtype.val z.2⟩ := by
    intro k b
    let u := (normCohomEquiv (emSimpSet 2) k).symm (geomRealUnitCohom (emSimpSet 2) k b)
    have hu : normToSimpCohom (emSimpSet 2) k u = geomRealUnitCohom (emSimpSet 2) k b :=
      (normCohomEquiv (emSimpSet 2) k).apply_symm_apply _
    cases k with
    | zero => exact ⟨u, hu.symm⟩
    | succ k' =>
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ u
      rw [← hz] at hu
      exact ⟨z, hu.symm⟩
  obtain ⟨z₁, hz₁⟩ := hrep m₁ b₁
  obtain ⟨z₂, hz₂⟩ := hrep m₂ b₂
  rw [← pullbackE2Base_canon φ m₁ b₁ z₁ hz₁, ← pullbackE2Base_canon φ m₂ b₂ z₂ hz₂]
  let z12_val : SimpCochain (emSimpSet 2) (m₁ + m₂) := simpCup (emSimpSet 2) m₁ m₂ z₁.1.1 z₂.1.1
  have hz12_norm : z12_val ∈ NormSimpCochain (emSimpSet 2) (m₁ + m₂) :=
    norm_simpCup_mem (emSimpSet 2) z₁.1 z₂.1
  have hz12_coc : normSimpCoboundary (emSimpSet 2) (m₁ + m₂) ⟨z12_val, hz12_norm⟩ = 0 := by
    apply Subtype.ext
    change simpCoboundary (emSimpSet 2) (m₁ + m₂) (simpCup (emSimpSet 2) m₁ m₂ z₁.1.1 z₂.1.1) = 0
    have hd1 : simpCoboundary (emSimpSet 2) m₁ z₁.1.1 = 0 := congrArg Subtype.val z₁.2
    have hd2 : simpCoboundary (emSimpSet 2) m₂ z₂.1.1 = 0 := congrArg Subtype.val z₂.2
    rw [simpCup_eq_simpCupCochain, simpCoboundary_simpCupCochain, hd1, hd2,
      map_zero, LinearMap.zero_apply, map_zero, map_zero, add_zero]
  let z12 : LinearMap.ker (normSimpCoboundary (emSimpSet 2) (m₁ + m₂)) :=
    ⟨⟨z12_val, hz12_norm⟩, hz12_coc⟩
  have hz12_eq : geomRealUnitCohom (emSimpSet 2) (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) =
      simpToCohomologyClass (emSimpSet 2) (m₁ + m₂) ⟨z12.1.1, congrArg Subtype.val z12.2⟩ := by
    rw [geomRealUnitCohom_cupProduct, hz₁, hz₂, simpCupProduct_toCohomologyClass]
    congr 1
  rw [← pullbackE2Base_canon φ (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) z12 hz12_eq]
  change mkFiltPage (emPathPullbackDGA φ) 2 (m₁ + m₂) 0 (pullbackBaseZ2 φ (m₁ + m₂) z12) =
    mkFiltPage (emPathPullbackDGA φ) 2 (m₁ + m₂) 0
      (filtZ2Mul (emPathPullbackDGA φ) m₁ 0 m₂ 0 (pullbackBaseZ2 φ m₁ z₁) (pullbackBaseZ2 φ m₂ z₂))
  congr 1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

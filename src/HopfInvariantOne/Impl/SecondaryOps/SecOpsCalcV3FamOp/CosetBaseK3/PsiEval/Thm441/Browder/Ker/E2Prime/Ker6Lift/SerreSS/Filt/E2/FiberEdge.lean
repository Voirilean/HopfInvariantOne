import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.BaseEdge

/-!
# Fiber Edge Homomorphism and `F^1` Kernel Property for `emPathPullbackDGA φ`

Uses the 1-reducedness of `emSimpSet 2` (`skelFilt p 2 = skelFilt p 1`) to prove
`pullback_ker_incl_mem_filt1` and construct the canonical fiber edge `pullbackE2Fiber`
together with `pullbackE2Fiber_mul`, `pullbackE2Fiber_canon`, and `pullbackE2Fiber_surj`.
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

/-! ## Section 1: 1-Reducedness of `emSimpSet 2` -/

lemma emSimpSet2_obj_le_one {k : ℕ} (hk : k ≤ 1) (τ : (emSimpSet 2).obj k) :
    τ = zeroEMSimplex 2 k := by
  apply Subtype.ext; funext α
  apply τ.2.1
  intro hinj
  have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hcard
  change 3 ≤ k + 1 at hcard
  omega

lemma inSkel_emSimpSet2_one_iff {m : ℕ} (τ : (emSimpSet 2).obj m) :
    InSkel (emSimpSet 2) 1 τ ↔ τ = zeroEMSimplex 2 m :=
  ⟨fun ⟨_, _, τ', hk, h⟩ => by rw [← h, emSimpSet2_obj_le_one hk τ']; exact Subtype.ext (funext fun _ => rfl),
   fun h => ⟨0, SimplexCategory.const (SimplexCategory.mk m) (SimplexCategory.mk 0) 0,
     zeroEMSimplex 2 0, Nat.zero_le 1, h ▸ Subtype.ext (funext fun _ => rfl)⟩⟩

lemma inSkel_emSimpSet2_zero_iff {m : ℕ} (τ : (emSimpSet 2).obj m) :
    InSkel (emSimpSet 2) 0 τ ↔ τ = zeroEMSimplex 2 m :=
  ⟨fun ⟨_, _, τ', hk, h⟩ => by rw [← h, emSimpSet2_obj_le_one (by omega) τ']; exact Subtype.ext (funext fun _ => rfl),
   fun h => ⟨0, SimplexCategory.const (SimplexCategory.mk m) (SimplexCategory.mk 0) 0,
     zeroEMSimplex 2 0, le_rfl, h ▸ Subtype.ext (funext fun _ => rfl)⟩⟩

lemma skelFilt_two_eq_one (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ) :
    skelFilt (emPathPullbackProj φ) 2 m = skelFilt (emPathPullbackProj φ) 1 m := by
  ext ψ
  change (∀ σ, InSkel (emSimpSet 2) 1 _ → ψ σ = 0) ↔ (∀ σ, InSkel (emSimpSet 2) 0 _ → ψ σ = 0)
  simp only [inSkel_emSimpSet2_one_iff, inSkel_emSimpSet2_zero_iff]

lemma fiber_simplex_of_proj_zero (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) {m : ℕ}
    (σ : (emPathPullbackSimp φ).obj m) (h0 : σ.1.1 = zeroEMSimplex 2 m) :
    ∃ c : (emSimpSet 2).obj m, (emPathPullbackFiberIncl φ hφ0).toFun m c = σ := by
  refine ⟨⟨σ.1.2.1, σ.1.2.2, fun γ => ?_⟩, Subtype.ext (Prod.ext h0.symm (Subtype.ext (funext fun _ => rfl)))⟩
  have h := congrFun (congrArg Subtype.val σ.2) γ; rw [h0, hφ0 m] at h; exact h.symm

lemma mem_skelFilt_one_iff (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) {m : ℕ}
    (ψ : SimpCochain (emPathPullbackSimp φ) m) :
    ψ ∈ skelFilt (emPathPullbackProj φ) 1 m ↔
      simpCochainPullback (emPathPullbackFiberIncl φ hφ0) m ψ = 0 :=
  ⟨fun hψ => funext fun _ => hψ _ ((inSkel_emSimpSet2_zero_iff _).mpr rfl),
   fun h0 σ hσ => by
     obtain ⟨c, rfl⟩ := fiber_simplex_of_proj_zero φ hφ0 σ ((inSkel_emSimpSet2_zero_iff _).mp hσ)
     exact congrFun h0 c⟩

/-- Extend a cochain on the fiber `emSimpSet 2` by zero outside the fiber of `emPathPullbackSimp φ`. -/
noncomputable def extendFiberCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (m : ℕ)
    (η : SimpCochain (emSimpSet 2) m) : SimpCochain (emPathPullbackSimp φ) m :=
  fun σ =>
    if h : σ.1.1 = zeroEMSimplex 2 m then
      η ⟨σ.1.2.1, σ.1.2.2, fun γ => by
        have h1 := congrFun (congrArg Subtype.val σ.2) γ
        rw [h, hφ0 m] at h1; exact h1.symm⟩
    else 0

lemma pullback_extendFiberCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (m : ℕ)
    (η : SimpCochain (emSimpSet 2) m) :
    simpCochainPullback (emPathPullbackFiberIncl φ hφ0) m (extendFiberCochain φ hφ0 m η) = η := by
  ext c; change (if h : zeroEMSimplex 2 m = zeroEMSimplex 2 m then η _ else 0) = η c; rw [dif_pos rfl]; rfl

/-! ## Section 2: `ker_incl_mem_filt1` -/

private lemma cochainCastDGA_cancel (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) {a b : ℕ}
    (h1 : a = b) (h2 : b = a) (x : (emPathPullbackDGA φ).cochain a) :
    cochainCastDGA (emPathPullbackDGA φ) h2 (cochainCastDGA (emPathPullbackDGA φ) h1 x) = x := by
  subst h1; rfl

lemma pullback_ker_incl_mem_filt1 (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ)
    (c : SingCohomology (GeomReal (emPathPullbackSimp φ)) n)
    (hc : cohomologyMap (geomRealMap (emPathPullbackFiberIncl φ hφ0)) n c = 0) :
    pullbackCohomIso φ n c ∈ dgaFiltCohom (emPathPullbackDGA φ) 1 n := by
  have hsimp : simpCohomologyMap (emPathPullbackFiberIncl φ hφ0) n
      (geomRealUnitCohom (emPathPullbackSimp φ) n c) = 0 := by
    rw [← geomRealUnitCohom_natural, hc, map_zero]
  cases n with
  | zero =>
    refine ⟨geomRealUnitCohom (emPathPullbackSimp φ) 0 c, ?_, rfl⟩
    exact (mem_skelFilt_one_iff φ hφ0 _).mpr (congrArg Subtype.val hsimp)
  | succ n' =>
    obtain ⟨θ, hθ⟩ := Submodule.Quotient.mk_surjective _
      (geomRealUnitCohom (emPathPullbackSimp φ) (n' + 1) c)
    rw [← hθ] at hsimp
    obtain ⟨η, hη⟩ := (Submodule.Quotient.mk_eq_zero _).mp hsimp
    have hη' : simpCoboundary (emSimpSet 2) n' η =
        simpCochainPullback (emPathPullbackFiberIncl φ hφ0) (n' + 1) θ.1 :=
      congrArg Subtype.val hη
    let η' : SimpCochain (emPathPullbackSimp φ) n' := extendFiberCochain φ hφ0 n' η
    have hdd : simpCoboundary (emPathPullbackSimp φ) (n' + 1)
        (simpCoboundary (emPathPullbackSimp φ) n' η') = 0 :=
      LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emPathPullbackSimp φ) n') η'
    let θ' : LinearMap.ker ((emPathPullbackDGA φ).d (n' + 1)) :=
      ⟨θ.1 + simpCoboundary (emPathPullbackSimp φ) n' η', by
        change simpCoboundary (emPathPullbackSimp φ) (n' + 1) _ = 0
        rw [map_add, θ.2, hdd, add_zero]⟩
    refine ⟨θ', ?_, ?_⟩
    · change θ'.1 ∈ skelFilt (emPathPullbackProj φ) 1 (n' + 1)
      rw [mem_skelFilt_one_iff φ hφ0]
      change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) (n' + 1)
          (θ.1 + simpCoboundary (emPathPullbackSimp φ) n' η') = 0
      rw [map_add, ← simpCoboundary_pullback, pullback_extendFiberCochain, hη']
      funext s; exact CharTwo.add_self_eq_zero _
    · change Submodule.Quotient.mk θ' = geomRealUnitCohom (emPathPullbackSimp φ) (n' + 1) c
      rw [← hθ, Submodule.Quotient.eq]
      refine ⟨η', Subtype.ext ?_⟩
      change simpCoboundary (emPathPullbackSimp φ) n' η' =
        (θ.1 + simpCoboundary (emPathPullbackSimp φ) n' η') - θ.1
      abel

/-! ## Section 3: Fiber Edge Homomorphism `pullbackE2Fiber` -/

private def fiberRestrictLinear (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    filtZ (emPathPullbackDGA φ) 2 0 n →ₗ[ZMod 2] LinearMap.ker (simpCoboundary (emSimpSet 2) n) where
  toFun := fiberRestrictCocycle φ hφ0 n
  map_add' x₁ x₂ := Subtype.ext (by
    change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
        (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (x₁.1 + x₂.1)) = _
    rw [map_add, map_add]; rfl)
  map_smul' r x := Subtype.ext (by
    change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
        (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (r • x.1)) = _
    rw [map_smul, map_smul]; rfl)

/-- Fiber restriction map `E_2^{0, n}(emPathPullbackDGA φ) →ₗ SimpCohomology (emSimpSet 2) n`. -/
def e2FiberToSimp (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    filtPage (emPathPullbackDGA φ) 2 0 n →ₗ[ZMod 2] SimpCohomology (emSimpSet 2) n :=
  Submodule.liftQ (filtDenom (emPathPullbackDGA φ) 2 0 n)
    ((simpToCohomologyClass (emSimpSet 2) n).comp (fiberRestrictLinear φ hφ0 n))
    (by
      intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      have hu0 : simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
          (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) u) = 0 :=
        (mem_skelFilt_one_iff φ hφ0 _).mp
          (cochainCastDGA_mem_filt (emPathPullbackDGA φ) (Nat.zero_add n) hu)
      have hv_eq : (fiberRestrictCocycle φ hφ0 n x).1 =
          simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
            (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) v) := by
        change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
            (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) x.1) = _
        have hx' : x.1 = u + v := huv.symm
        rw [hx', map_add, map_add, hu0, zero_add]
      cases n with
      | zero =>
        have hv0 : v = 0 := hv.2.1 rfl
        apply Subtype.ext
        change (fiberRestrictCocycle φ hφ0 0 x).1 = 0
        rw [hv_eq, hv0, map_zero, map_zero]
      | succ n' =>
        obtain ⟨z, _, hdz⟩ := hv.2.2 n' (by omega)
        change Submodule.Quotient.mk (fiberRestrictCocycle φ hφ0 (n' + 1) x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n' z, Subtype.ext ?_⟩
        change simpCoboundary (emSimpSet 2) n'
            (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n' z) =
          (fiberRestrictCocycle φ hφ0 (n' + 1) x).1
        rw [hv_eq, ← hdz, simpCoboundary_pullback, cochainCastDGA_cancel]; rfl)

lemma e2FiberToSimp_bijective (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    Function.Bijective (e2FiberToSimp φ hφ0 n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.mk_eq_zero]
    cases n with
    | zero =>
      apply Submodule.mem_sup_left
      exact (mem_skelFilt_one_iff φ hφ0 x.1).mpr (congrArg Subtype.val hy)
    | succ n' =>
      obtain ⟨η, hη⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
      have hη' : simpCoboundary (emSimpSet 2) n' η = (fiberRestrictCocycle φ hφ0 (n' + 1) x).1 :=
        congrArg Subtype.val hη
      let η' : SimpCochain (emPathPullbackSimp φ) n' := extendFiberCochain φ hφ0 n' η
      let v : (emPathPullbackDGA φ).cochain (0 + (n' + 1)) :=
        cochainCastDGA (emPathPullbackDGA φ) (by omega : n' + 1 = 0 + (n' + 1))
          (simpCoboundary (emPathPullbackSimp φ) n' η')
      let u : (emPathPullbackDGA φ).cochain (0 + (n' + 1)) := x.1 + v
      have huv : u + v = x.1 := by
        change (x.1 + v) + v = x.1
        funext s; change (x.1 s + v s) + v s = x.1 s
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      change x.1 ∈ (emPathPullbackDGA φ).filt 1 (0 + (n' + 1)) ⊔
        filtB (emPathPullbackDGA φ) 2 0 (n' + 1)
      rw [← huv]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_left
        have hu1 : cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add (n' + 1)) u ∈
            skelFilt (emPathPullbackProj φ) 1 (n' + 1) := by
          rw [mem_skelFilt_one_iff φ hφ0]
          change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) (n' + 1)
              (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add (n' + 1)) (x.1 + v)) = 0
          rw [map_add, map_add]
          have hv_pull : simpCochainPullback (emPathPullbackFiberIncl φ hφ0) (n' + 1)
              (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add (n' + 1)) v) =
              simpCoboundary (emSimpSet 2) n' η := by
            rw [show cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add (n' + 1)) v =
                simpCoboundary (emPathPullbackSimp φ) n' η' from
              cochainCastDGA_cancel φ _ _ _]
            rw [← simpCoboundary_pullback, pullback_extendFiberCochain]
          rw [hv_pull, hη']
          funext s; exact CharTwo.add_self_eq_zero _
        have hu2 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) (Nat.zero_add (n' + 1)).symm hu1
        rwa [cochainCastDGA_cancel] at hu2
      · apply Submodule.mem_sup_right
        refine ⟨trivial, fun h0 => by omega, fun m hm => ?_⟩
        have hmn : m = n' := by omega
        subst hmn
        exact ⟨η', trivial, rfl⟩
  · intro y
    have hy : ∃ c : LinearMap.ker (simpCoboundary (emSimpSet 2) n),
        simpToCohomologyClass (emSimpSet 2) n c = y := by
      cases n with | zero => exact ⟨y, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ y
    rcases hy with ⟨c, rfl⟩
    let x_val : (emPathPullbackDGA φ).cochain (0 + n) :=
      cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n).symm (extendFiberCochain φ hφ0 n c.1)
    have hx_d : (emPathPullbackDGA φ).d (0 + n) x_val ∈
        (emPathPullbackDGA φ).filt (0 + 2) ((0 + n) + 1) := by
      change (emPathPullbackDGA φ).d (0 + n) x_val ∈ skelFilt (emPathPullbackProj φ) 2 ((0 + n) + 1)
      rw [skelFilt_two_eq_one]
      have h1 : simpCoboundary (emPathPullbackSimp φ) n (extendFiberCochain φ hφ0 n c.1) ∈
          skelFilt (emPathPullbackProj φ) 1 (n + 1) := by
        rw [mem_skelFilt_one_iff φ hφ0, ← simpCoboundary_pullback, pullback_extendFiberCochain]
        exact c.2
      have h2 := cochainCastDGA_mem_filt (emPathPullbackDGA φ)
        (congrArg (· + 1) (Nat.zero_add n).symm) h1
      simpa only [x_val, d_cochainCastDGA] using h2
    refine ⟨mkFiltPage (emPathPullbackDGA φ) 2 0 n ⟨x_val, trivial, hx_d⟩, ?_⟩
    change simpToCohomologyClass (emSimpSet 2) n (fiberRestrictCocycle φ hφ0 n ⟨x_val, trivial, hx_d⟩) = _
    congr 1; apply Subtype.ext
    change simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
        (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) x_val) = c.1
    rw [cochainCastDGA_cancel, pullback_extendFiberCochain]

/-- Canonical fiber edge homomorphism `H^n(emSpace 2) →ₗ E_2^{0, n}(emPathPullbackDGA φ)`. -/
noncomputable def pullbackE2Fiber (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    SingCohomology (emSpace 2) n →ₗ[ZMod 2] filtPage (emPathPullbackDGA φ) 2 0 n :=
  (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n) (e2FiberToSimp_bijective φ hφ0 n)).symm.toLinearMap.comp
    (geomRealUnitCohom (emSimpSet 2) n)

lemma pullbackE2Fiber_canon (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ)
    (f : SingCohomology (emSpace 2) n) (x : filtZ (emPathPullbackDGA φ) 2 0 n)
    (hf : geomRealUnitCohom (emSimpSet 2) n f =
      simpToCohomologyClass (emSimpSet 2) n (fiberRestrictCocycle φ hφ0 n x)) :
    mkFiltPage (emPathPullbackDGA φ) 2 0 n x = pullbackE2Fiber φ hφ0 n f := by
  apply (e2FiberToSimp_bijective φ hφ0 n).1
  have h1 : e2FiberToSimp φ hφ0 n (pullbackE2Fiber φ hφ0 n f) = geomRealUnitCohom (emSimpSet 2) n f :=
    (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n) (e2FiberToSimp_bijective φ hφ0 n)).apply_symm_apply _
  rw [h1, hf]; rfl

lemma pullbackE2Fiber_surj (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    Function.Surjective (pullbackE2Fiber φ hφ0 n) :=
  (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n) (e2FiberToSimp_bijective φ hφ0 n)).symm.surjective.comp
    (geomRealUnitCohomEquiv (emSimpSet 2) n).surjective

lemma pullbackE2Fiber_mul (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n₁ n₂ : ℕ)
    (f₁ : SingCohomology (emSpace 2) n₁) (f₂ : SingCohomology (emSpace 2) n₂) :
    pullbackE2Fiber φ hφ0 (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) =
      e2Mul (emPathPullbackDGA φ) 0 n₁ 0 n₂
        (pullbackE2Fiber φ hφ0 n₁ f₁) (pullbackE2Fiber φ hφ0 n₂ f₂) := by
  obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective _ (pullbackE2Fiber φ hφ0 n₁ f₁)
  obtain ⟨x₂, hx₂⟩ := Submodule.Quotient.mk_surjective _ (pullbackE2Fiber φ hφ0 n₂ f₂)
  rw [← hx₁, ← hx₂]
  have hf₁ : geomRealUnitCohom (emSimpSet 2) n₁ f₁ =
      simpToCohomologyClass (emSimpSet 2) n₁ (fiberRestrictCocycle φ hφ0 n₁ x₁) := by
    have h := congrArg (e2FiberToSimp φ hφ0 n₁) hx₁
    rw [show e2FiberToSimp φ hφ0 n₁ (pullbackE2Fiber φ hφ0 n₁ f₁) = geomRealUnitCohom (emSimpSet 2) n₁ f₁ from
      (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n₁) (e2FiberToSimp_bijective φ hφ0 n₁)).apply_symm_apply _] at h
    exact h.symm
  have hf₂ : geomRealUnitCohom (emSimpSet 2) n₂ f₂ =
      simpToCohomologyClass (emSimpSet 2) n₂ (fiberRestrictCocycle φ hφ0 n₂ x₂) := by
    have h := congrArg (e2FiberToSimp φ hφ0 n₂) hx₂
    rw [show e2FiberToSimp φ hφ0 n₂ (pullbackE2Fiber φ hφ0 n₂ f₂) = geomRealUnitCohom (emSimpSet 2) n₂ f₂ from
      (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n₂) (e2FiberToSimp_bijective φ hφ0 n₂)).apply_symm_apply _] at h
    exact h.symm
  symm
  apply pullbackE2Fiber_canon φ hφ0 (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂)
    (filtZ2Mul (emPathPullbackDGA φ) 0 n₁ 0 n₂ x₁ x₂)
  rw [geomRealUnitCohom_cupProduct, hf₁, hf₂, simpCupProduct_toCohomologyClass]
  congr 1; apply Subtype.ext
  change simpCupCochain (emSimpSet 2) n₁ n₂
      (fiberRestrictCocycle φ hφ0 n₁ x₁).1 (fiberRestrictCocycle φ hφ0 n₂ x₂).1 = _
  rw [← simpCup_eq_simpCupCochain]
  have hcast2 : ∀ {a₁ b₁ a₂ b₂ c : ℕ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
      (h12 : a₁ + a₂ = c) (hc : c = b₁ + b₂)
      (g₁ : SimpCochain (emPathPullbackSimp φ) a₁) (g₂ : SimpCochain (emPathPullbackSimp φ) a₂)
      (s : (emPathPullbackSimp φ).obj (b₁ + b₂)),
      cochainCastDGA (emPathPullbackDGA φ) hc
        (cochainCastDGA (emPathPullbackDGA φ) h12 (simpCup (emPathPullbackSimp φ) a₁ a₂ g₁ g₂)) s =
      simpCup (emPathPullbackSimp φ) b₁ b₂
        (cochainCastDGA (emPathPullbackDGA φ) h₁ g₁)
        (cochainCastDGA (emPathPullbackDGA φ) h₂ g₂) s := by
    intro a₁ b₁ a₂ b₂ c h₁ h₂ h12 hc g₁ g₂ s; subst h₁; subst h₂; subst hc; rfl
  funext σ
  change simpCup (emSimpSet 2) n₁ n₂
      (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n₁
        (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₁) x₁.1))
      (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n₂
        (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₂) x₂.1)) σ =
    cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add (n₁ + n₂))
      (cochainCastDGA (emPathPullbackDGA φ) (by omega)
        (simpCup (emPathPullbackSimp φ) (0 + n₁) (0 + n₂) x₁.1 x₂.1))
      ((emPathPullbackFiberIncl φ hφ0).toFun (n₁ + n₂) σ)
  rw [hcast2 (Nat.zero_add n₁) (Nat.zero_add n₂)]
  change cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₁) x₁.1
        ((emPathPullbackFiberIncl φ hφ0).toFun n₁ ((emSimpSet 2).map _ σ)) *
      cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₂) x₂.1
        ((emPathPullbackFiberIncl φ hφ0).toFun n₂ ((emSimpSet 2).map _ σ)) =
    cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₁) x₁.1
        ((emPathPullbackSimp φ).map _ ((emPathPullbackFiberIncl φ hφ0).toFun (n₁ + n₂) σ)) *
      cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n₂) x₂.1
        ((emPathPullbackSimp φ).map _ ((emPathPullbackFiberIncl φ hφ0).toFun (n₁ + n₂) σ))
  rw [(emPathPullbackFiberIncl φ hφ0).naturality, (emPathPullbackFiberIncl φ hφ0).naturality]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

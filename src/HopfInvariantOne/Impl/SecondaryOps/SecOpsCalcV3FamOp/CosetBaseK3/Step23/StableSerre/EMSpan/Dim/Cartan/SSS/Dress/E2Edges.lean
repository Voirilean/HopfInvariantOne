import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.E1Page
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.Next

/-!
# Base and Fiber Edge Homomorphisms into `E_2`

Constructs the base edge homomorphism `edgeBaseSimp` and fiber edge homomorphism `edgeFiberSimp`
into `(dressDGA n).E 2`, proves they preserve `1` and cup products, computes the `E_1`-page
product formulas `e1Equiv_base_mul_fiber` and `e1Equiv_fiber_mul_base`, and proves that the base
and fiber edges commute on `E_2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open scoped DirectSum Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

/-- Simplicial unit `1 ∈ SimpCohomology S 0`. -/
def simpCohomologyOne (S : SimpSet) : SimpCohomology S 0 :=
  ⟨fun _ => (1 : ZMod 2), by
    ext σ
    change ∑ _ : Fin 2, (1 : ZMod 2) = 0
    rw [Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero 1⟩

lemma geomRealUnitCohom_cohomologyOne (S : SimpSet) :
    geomRealUnitCohom S 0 (cohomologyOne (GeomReal S)) = simpCohomologyOne S := rfl

/-- Piece-level surjectivity of `nextE r`. -/
lemma nextE_surj_piece (D : BigradedDGA) (r p q : ℕ) (y : D.E (r + 1))
    (hy : y ∈ D.E_piece (r + 1) p q) :
    ∃ x : { u : D.E r // D.dE r u = 0 }, x.1 ∈ D.E_piece r p q ∧ D.nextE r x = y := by
  rcases hy with ⟨v, rfl⟩
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    have hdz : D.dE r (D.ofEpq r p q (D.mkEpq r p q
        ⟨z.1, D.Z_succ_le_Z r p q z.2⟩)) = 0 := by
      rw [D.dE_of_mk]
      split_ifs with h
      · refine (congrArg (D.ofEpq r _ _) ?_).trans (map_zero _)
        rw [D.mkEpq_eq_zero]
        refine Submodule.mem_sup_left ⟨D.d_mem_Z h (D.Z_succ_le_Z r p q z.2), ?_⟩
        exact D.F_antitone (by omega) z.2.2
      · rfl
    exact ⟨⟨D.ofEpq r p q (D.mkEpq r p q ⟨z.1, D.Z_succ_le_Z r p q z.2⟩), hdz⟩,
      ⟨_, rfl⟩, D.nextE_of_mk r p q z hdz⟩

private lemma nextE_smul_zmod2 (D : BigradedDGA) (r : ℕ) (c : ZMod 2)
    (x : { u : D.E r // D.dE r u = 0 }) :
    D.nextE r ⟨c • x.1, by rw [map_smul, x.2, smul_zero]⟩ = c • D.nextE r x := by
  fin_cases c
  · change D.nextE r ⟨(0 : ZMod 2) • x.1, _⟩ = (0 : ZMod 2) • D.nextE r x
    have h0 : (⟨(0 : ZMod 2) • x.1, by rw [map_smul, x.2, smul_zero]⟩ :
        { u : D.E r // D.dE r u = 0 }) = ⟨0, map_zero _⟩ := Subtype.ext (zero_smul _ _)
    rw [h0, D.nextE_zero, zero_smul]
  · change D.nextE r ⟨(1 : ZMod 2) • x.1, _⟩ = (1 : ZMod 2) • D.nextE r x
    have h1 : (⟨(1 : ZMod 2) • x.1, by rw [map_smul, x.2, smul_zero]⟩ :
        { u : D.E r // D.dE r u = 0 }) = x := Subtype.ext (one_smul _ _)
    rw [h1, one_smul]

private lemma simpMap_eq_of_toFun {S T : SimpSet} {f g : SimpMap S T}
    (h : ∀ m x, f.toFun m x = g.toFun m x) : f = g := by
  cases f; cases g; simp only [SimpMap.mk.injEq]; funext m x; exact h m x

private lemma dressOf_mem_F {n k p q : ℕ} (h : k ≤ p) (f : DressCochain n p q) :
    dressOf n p q f ∈ (dressDGA n).F k := by
  intro p' q' hp'
  rw [(dressDGA n).comp_of_mem p' q' (⟨f, rfl⟩ : dressOf n p q f ∈ (dressDGA n).piece p q)]
  rw [if_neg (fun heq => by cases heq; omega)]

private lemma dressOf_mem_Z1' {n p q : ℕ}
    (f : LinearMap.ker (simpCoboundary (dressColSimpSet n p) q)) :
    dressOf n p q f.1 ∈ (dressDGA n).Z 1 p q := by
  refine ⟨⟨dressOf_mem_F (le_refl p) f.1, ?_⟩, ?_⟩
  · intro p' q' hne
    rw [(dressDGA n).comp_of_mem p' q' (⟨f.1, rfl⟩ : dressOf n p q f.1 ∈ (dressDGA n).piece p q)]
    rw [if_neg (fun heq => by cases heq; exact hne rfl)]
  · change dressDh n (dressOf n p q f.1) + dressDv n (dressOf n p q f.1) ∈ (dressDGA n).F (p + 1)
    rw [dressDv_of, f.2, map_zero, add_zero, dressDh_of]
    exact dressOf_mem_F (le_refl (p + 1)) _

/-- Vertex `0` inclusion `Δ[0] → Δ[p]`. -/
private def frontZeroHom (p : ℕ) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk p :=
  SimplexCategory.Hom.mk ⟨fun _ => ⟨0, Nat.zero_lt_succ p⟩, fun _ _ _ => le_refl _⟩

private lemma dressOf_mem_Z1_vertical_cocycle {n p q : ℕ} {f : DressCochain n p q}
    (hz : dressOf n p q f ∈ (dressDGA n).Z 1 p q) :
    simpCoboundary (dressColSimpSet n p) q f = 0 := by
  have h := hz.2 p (q + 1) (Nat.lt_succ_self p)
  change (dressDGA n).comp p (q + 1) (dressDh n (dressOf n p q f) + dressDv n (dressOf n p q f)) = 0 at h
  rw [map_add, dressDh_of, dressDv_of,
    (dressDGA n).comp_of_mem p (q + 1) (⟨_, rfl⟩ : dressOf n (p + 1) q _ ∈ (dressDGA n).piece (p + 1) q),
    if_neg (by intro heq; cases heq), zero_add,
    (dressDGA n).comp_of_mem p (q + 1) (⟨_, rfl⟩ : dressOf n p (q + 1) _ ∈ (dressDGA n).piece p (q + 1)),
    if_pos rfl] at h
  have h1 := congrArg (fun u : (dressDGA n).T => dressCoord u p (q + 1)) h
  simpa only [dressCoord_dressOf_same, dressCoord_zero] using h1

private lemma simpToCohomologyClass_smul (S : SimpSet) (q : ℕ) (c : ZMod 2)
    (φ : LinearMap.ker (simpCoboundary S q)) :
    simpToCohomologyClass S q (c • φ) = c • simpToCohomologyClass S q φ := by
  cases q <;> rfl

/-! ### Base cocycle lift and `edgeBaseSimp` -/

private lemma basePullback_dv_zero {n p : ℕ} (α : SimpCochain (emSimpSet (n + 1)) p) :
    simpCoboundary (dressColSimpSet n p) 0 (fun x : DressObj n p 0 => α x.base) = 0 := by
  ext x
  change ∑ i : Fin 2, α (dressMapV (SimplexCategory.δ i) x).base = 0
  rw [Fin.sum_univ_two]
  exact CharTwo.add_self_eq_zero (α x.base)

/-- Lift of a base `p`-cochain to `E_1^{p,0}`. -/
noncomputable def baseCochainToE1 (n p : ℕ) :
    SimpCochain (emSimpSet (n + 1)) p →ₗ[ZMod 2] (dressDGA n).E 1 where
  toFun α := (dressDGA n).ofEpq 1 p 0
    (colCohomToEpq1 n p 0 ⟨fun x => α x.base, basePullback_dv_zero α⟩)
  map_add' α₁ α₂ := by
    rw [← map_add, ← map_add]; congr 2
  map_smul' r α := by
    simp only [RingHom.id_apply, ← map_smul]; congr 2

private lemma baseCochainToE1_dE (n p : ℕ) (α : SimpCochain (emSimpSet (n + 1)) p) :
    (dressDGA n).dE 1 (baseCochainToE1 n p α) =
      baseCochainToE1 n (p + 1) (simpCoboundary (emSimpSet (n + 1)) p α) := by
  change (dressDGA n).dE 1 ((dressDGA n).ofEpq 1 p 0
      ((dressDGA n).mkEpq 1 p 0 ⟨dressOf n p 0 (fun x => α x.base), _⟩)) = _
  rw [(dressDGA n).dE_of_mk, dif_pos (by omega)]
  change (dressDGA n).ofEpq 1 (p + 1) 0 ((dressDGA n).mkEpq 1 (p + 1) 0 _) =
    (dressDGA n).ofEpq 1 (p + 1) 0 ((dressDGA n).mkEpq 1 (p + 1) 0 _)
  congr 1; congr 1; apply Subtype.ext
  change dressDh n (dressOf n p 0 (fun x => α x.base)) +
      dressDv n (dressOf n p 0 (fun x => α x.base)) =
    dressOf n (p + 1) 0 (fun x => simpCoboundary (emSimpSet (n + 1)) p α x.base)
  rw [dressDv_of, basePullback_dv_zero α, map_zero, add_zero, dressDh_of]
  rfl

lemma baseCocycle_dE_zero (n p : ℕ) (φ : LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) p)) :
    (dressDGA n).dE 1 (baseCochainToE1 n p φ.1) = 0 := by
  rw [baseCochainToE1_dE, φ.2, map_zero]

/-- Base edge homomorphism `edgeBaseSimp : SimpCohomology (emSimpSet (n + 1)) p →ₗ[ZMod 2] E 2`. -/
noncomputable def edgeBaseSimp (n : ℕ) :
    ∀ p : ℕ, SimpCohomology (emSimpSet (n + 1)) p →ₗ[ZMod 2] (dressDGA n).E 2
  | 0 =>
    { toFun := fun φ => (dressDGA n).nextE 1 ⟨baseCochainToE1 n 0 φ.1, baseCocycle_dE_zero n 0 φ⟩
      map_add' := fun φ₁ φ₂ => by
        dsimp only
        rw [← (dressDGA n).nextE_add 1]
        congr 1; apply Subtype.ext; exact map_add (baseCochainToE1 n 0) φ₁.1 φ₂.1
      map_smul' := fun r φ => by
        dsimp only [RingHom.id_apply]
        rw [← nextE_smul_zmod2]
        congr 1; apply Subtype.ext; exact map_smul (baseCochainToE1 n 0) r φ.1 }
  | p + 1 =>
    Submodule.liftQ (LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) p))
      { toFun := fun φ => (dressDGA n).nextE 1
          ⟨baseCochainToE1 n (p + 1) φ.1, baseCocycle_dE_zero n (p + 1) φ⟩
        map_add' := fun φ₁ φ₂ => by
          dsimp only
          rw [← (dressDGA n).nextE_add 1]
          congr 1; apply Subtype.ext; exact map_add (baseCochainToE1 n (p + 1)) φ₁.1 φ₂.1
        map_smul' := fun r φ => by
          dsimp only [RingHom.id_apply]
          rw [← nextE_smul_zmod2]
          congr 1; apply Subtype.ext; exact map_smul (baseCochainToE1 n (p + 1)) r φ.1 }
      (fun φ hφ => by
        rcases hφ with ⟨α, hα⟩
        have hα' : simpCoboundary (emSimpSet (n + 1)) p α = φ.1 := congrArg Subtype.val hα
        change (dressDGA n).nextE 1 ⟨baseCochainToE1 n (p + 1) φ.1, baseCocycle_dE_zero n (p + 1) φ⟩ = 0
        rw [(dressDGA n).nextE_ker]
        exact ⟨baseCochainToE1 n p α, by rw [baseCochainToE1_dE, hα']⟩)

lemma edgeBaseSimp_toCohomologyClass (n p : ℕ)
    (φ : LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) p)) :
    edgeBaseSimp n p (simpToCohomologyClass (emSimpSet (n + 1)) p φ) =
      (dressDGA n).nextE 1 ⟨baseCochainToE1 n p φ.1, baseCocycle_dE_zero n p φ⟩ := by
  cases p <;> rfl

lemma edgeBaseSimp_mem (n p : ℕ) (b : SimpCohomology (emSimpSet (n + 1)) p) :
    edgeBaseSimp n p b ∈ (dressDGA n).E_piece 2 p 0 := by
  have hb : ∃ φ, simpToCohomologyClass (emSimpSet (n + 1)) p φ = b := by
    cases p with
    | zero => exact ⟨b, rfl⟩
    | succ p' => exact Submodule.Quotient.mk_surjective _ b
  rcases hb with ⟨φ, rfl⟩
  rw [edgeBaseSimp_toCohomologyClass]
  exact (dressDGA n).nextE_mem 1 p 0 _ ⟨_, rfl⟩

lemma edgeBaseSimp_one (n : ℕ) :
    edgeBaseSimp n 0 (simpCohomologyOne (emSimpSet (n + 1))) = (dressDGA n).oneE 2 := by
  have h1 : baseCochainToE1 n 0 (simpCohomologyOne (emSimpSet (n + 1))).1 = (dressDGA n).oneE 1 := rfl
  change (dressDGA n).nextE 1 ⟨baseCochainToE1 n 0 (simpCohomologyOne (emSimpSet (n + 1))).1, _⟩ = _
  have hsub : (⟨baseCochainToE1 n 0 (simpCohomologyOne (emSimpSet (n + 1))).1,
      baseCocycle_dE_zero n 0 (simpCohomologyOne (emSimpSet (n + 1)))⟩ :
      { u : (dressDGA n).E 1 // (dressDGA n).dE 1 u = 0 }) = ⟨(dressDGA n).oneE 1, by
        rw [← h1]; exact baseCocycle_dE_zero n 0 _⟩ := Subtype.ext h1
  rw [hsub]
  exact (dressDGA n).nextE_one 1

lemma edgeBaseSimp_mul (n p₁ p₂ : ℕ)
    (b₁ : SimpCohomology (emSimpSet (n + 1)) p₁) (b₂ : SimpCohomology (emSimpSet (n + 1)) p₂) :
    edgeBaseSimp n (p₁ + p₂) (simpCupProduct (emSimpSet (n + 1)) p₁ p₂ b₁ b₂) =
      (dressDGA n).mulE 2 (edgeBaseSimp n p₁ b₁) (edgeBaseSimp n p₂ b₂) := by
  have hb₁ : ∃ φ₁, simpToCohomologyClass (emSimpSet (n + 1)) p₁ φ₁ = b₁ := by
    cases p₁ with | zero => exact ⟨b₁, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ b₁
  have hb₂ : ∃ φ₂, simpToCohomologyClass (emSimpSet (n + 1)) p₂ φ₂ = b₂ := by
    cases p₂ with | zero => exact ⟨b₂, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ b₂
  rcases hb₁ with ⟨φ₁, rfl⟩
  rcases hb₂ with ⟨φ₂, rfl⟩
  rw [simpCupProduct_toCohomologyClass, edgeBaseSimp_toCohomologyClass,
    edgeBaseSimp_toCohomologyClass, edgeBaseSimp_toCohomologyClass, ← (dressDGA n).nextE_mul 1]
  congr 1; apply Subtype.ext
  change baseCochainToE1 n (p₁ + p₂) (simpCupCochain (emSimpSet (n + 1)) p₁ p₂ φ₁.1 φ₂.1) =
    (dressDGA n).mulE 1 (baseCochainToE1 n p₁ φ₁.1) (baseCochainToE1 n p₂ φ₂.1)
  symm
  dsimp only [baseCochainToE1, LinearMap.coe_mk, AddHom.coe_mk, colCohomToEpq1]
  rw [(dressDGA n).mulE_of_mk 1]
  congr 1; congr 1; apply Subtype.ext
  change dressMul n (dressOf n p₁ 0 (fun x => φ₁.1 x.base)) (dressOf n p₂ 0 (fun x => φ₂.1 x.base)) = _
  rw [dressMul_of]
  rfl

/-! ### Fiber lift and `edgeFiberSimp` -/

/-- Projection from column `p = 0` of the Dress bisimplicial set to the fiber `emSimpSet n`. -/
def dressCol0Eval0 (n : ℕ) : SimpMap (dressColSimpSet n 0) (emSimpSet n) where
  toFun q x := (dressColFiberEval0 n 0 x.base).toFun q ⟨x, rfl⟩
  naturality g x := (dressColFiberEval0 n 0 x.base).naturality g ⟨x, rfl⟩

/-- Lift of a fiber cohomology class to `E_1^{0,q}`. -/
noncomputable def fiberLift_E1 (n q : ℕ) :
    SimpCohomology (emSimpSet n) q →ₗ[ZMod 2] (dressDGA n).E 1 :=
  ((dressDGA n).ofEpq 1 0 q).comp
    ((colCohomToEpq1 n 0 q).comp (simpCohomologyMap (dressCol0Eval0 n) q))

lemma e1Equiv_fiberLift_E1 (n q : ℕ) (hn : 1 ≤ n) (f : SimpCohomology (emSimpSet n) q)
    (σ : (emSimpSet (n + 1)).obj 0) :
    e1Equiv n 0 q hn ((fiberLift_E1 n q f) (0, q)) σ = f := by
  have hcoord : (fiberLift_E1 n q f) (0, q) =
      colCohomToEpq1 n 0 q (simpCohomologyMap (dressCol0Eval0 n) q f) :=
    (dressDGA n).ofEpq_apply_same 1 0 q _
  rw [hcoord]
  change colCohomToFibers n 0 q
      (epq1ToColCohom n 0 q (colCohomToEpq1 n 0 q (simpCohomologyMap (dressCol0Eval0 n) q f))) σ = f
  have hinv1 : epq1ToColCohom n 0 q (colCohomToEpq1 n 0 q (simpCohomologyMap (dressCol0Eval0 n) q f)) =
      simpCohomologyMap (dressCol0Eval0 n) q f :=
    (epq1EquivColCohom n 0 q).apply_symm_apply _
  rw [hinv1]
  dsimp only [colCohomToFibers, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomp : simpMapComp (dressCol0Eval0 n) (dressColFiberToCol n 0 σ) = dressColFiberEval0 n 0 σ := by
    apply simpMap_eq_of_toFun; intro m x; rcases x with ⟨x, hx⟩; subst hx; rfl
  have hinner : simpCohomologyMap (dressColFiberToCol n 0 σ) q
      (simpCohomologyMap (dressCol0Eval0 n) q f) =
      simpCohomologyMap (dressColFiberEval0 n 0 σ) q f := by
    rw [← LinearMap.comp_apply, ← simpCohomologyMap_comp, hcomp]
  rw [hinner]
  have hinv2 := LinearMap.congr_fun (dressColFiberEval0_incl_cohom (q := q) hn σ) f
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hinv2

lemma fiberLift_E1_dE_zero (n q : ℕ) (hn : 1 ≤ n) (f : SimpCohomology (emSimpSet n) q) :
    (dressDGA n).dE 1 (fiberLift_E1 n q f) = 0 := by
  dsimp only [fiberLift_E1, LinearMap.comp_apply]
  rw [(dressDGA n).dE_ofEpq]
  dsimp only [BigradedDGA.dEpq]
  rw [dif_pos (by omega), LinearMap.comp_apply]
  have h0 : (dressDGA n).dEpqRaw 1 0 q (by omega)
      (colCohomToEpq1 n 0 q (simpCohomologyMap (dressCol0Eval0 n) q f)) = 0 := by
    apply (e1Equiv n 1 q hn).injective
    rw [LinearEquiv.map_zero]; funext τ
    rw [e1Equiv_dEpqRaw]
    have hconst : ∀ i : Fin 2,
        e1Equiv n 0 q hn (colCohomToEpq1 n 0 q (simpCohomologyMap (dressCol0Eval0 n) q f))
          ((emSimpSet (n + 1)).map (SimplexCategory.δ i) τ) = f := by
      intro i
      have h := e1Equiv_fiberLift_E1 n q hn f ((emSimpSet (n + 1)).map (SimplexCategory.δ i) τ)
      dsimp only [fiberLift_E1, LinearMap.comp_apply] at h
      rwa [(dressDGA n).ofEpq_apply_same 1 0 q _] at h
    rw [Fin.sum_univ_two, hconst 0, hconst 1]
    have h2 : (1 + 1 : ZMod 2) • f = (0 : ZMod 2) • f := by congr 1
    simpa [add_smul] using h2
  rw [h0, map_zero]

/-- Fiber edge homomorphism `edgeFiberSimp : SimpCohomology (emSimpSet n) q →ₗ[ZMod 2] E 2`. -/
noncomputable def edgeFiberSimp (n q : ℕ) (hn : 1 ≤ n) :
    SimpCohomology (emSimpSet n) q →ₗ[ZMod 2] (dressDGA n).E 2 where
  toFun f := (dressDGA n).nextE 1 ⟨fiberLift_E1 n q f, fiberLift_E1_dE_zero n q hn f⟩
  map_add' f₁ f₂ := by
    dsimp only
    rw [← (dressDGA n).nextE_add 1]
    congr 1; apply Subtype.ext; exact map_add (fiberLift_E1 n q) f₁ f₂
  map_smul' r f := by
    dsimp only [RingHom.id_apply]
    rw [← nextE_smul_zmod2]
    congr 1; apply Subtype.ext; exact map_smul (fiberLift_E1 n q) r f

lemma edgeFiberSimp_mem (n q : ℕ) (hn : 1 ≤ n) (f : SimpCohomology (emSimpSet n) q) :
    edgeFiberSimp n q hn f ∈ (dressDGA n).E_piece 2 0 q :=
  (dressDGA n).nextE_mem 1 0 q ⟨fiberLift_E1 n q f, fiberLift_E1_dE_zero n q hn f⟩ ⟨_, rfl⟩

lemma edgeFiberSimp_one (n : ℕ) (hn : 1 ≤ n) :
    edgeFiberSimp n 0 hn (simpCohomologyOne (emSimpSet n)) = (dressDGA n).oneE 2 := by
  have h1 : fiberLift_E1 n 0 (simpCohomologyOne (emSimpSet n)) = (dressDGA n).oneE 1 := rfl
  change (dressDGA n).nextE 1 ⟨fiberLift_E1 n 0 (simpCohomologyOne (emSimpSet n)), _⟩ = _
  have hsub : (⟨fiberLift_E1 n 0 (simpCohomologyOne (emSimpSet n)),
      fiberLift_E1_dE_zero n 0 hn _⟩ :
      { u : (dressDGA n).E 1 // (dressDGA n).dE 1 u = 0 }) = ⟨(dressDGA n).oneE 1, by
        rw [← h1]; exact fiberLift_E1_dE_zero n 0 hn _⟩ := Subtype.ext h1
  rw [hsub]
  exact (dressDGA n).nextE_one 1

lemma edgeFiberSimp_mul (n q₁ q₂ : ℕ) (hn : 1 ≤ n)
    (f₁ : SimpCohomology (emSimpSet n) q₁) (f₂ : SimpCohomology (emSimpSet n) q₂) :
    edgeFiberSimp n (q₁ + q₂) hn (simpCupProduct (emSimpSet n) q₁ q₂ f₁ f₂) =
      (dressDGA n).mulE 2 (edgeFiberSimp n q₁ hn f₁) (edgeFiberSimp n q₂ hn f₂) := by
  have hf₁ : ∃ ψ₁, simpToCohomologyClass (emSimpSet n) q₁ ψ₁ = f₁ := by
    cases q₁ with | zero => exact ⟨f₁, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ f₁
  have hf₂ : ∃ ψ₂, simpToCohomologyClass (emSimpSet n) q₂ ψ₂ = f₂ := by
    cases q₂ with | zero => exact ⟨f₂, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ f₂
  rcases hf₁ with ⟨ψ₁, rfl⟩
  rcases hf₂ with ⟨ψ₂, rfl⟩
  rw [simpCupProduct_toCohomologyClass]
  dsimp only [edgeFiberSimp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← (dressDGA n).nextE_mul 1]
  congr 1; apply Subtype.ext
  have hpull_eq : ∀ (q : ℕ) (ψ : LinearMap.ker (simpCoboundary (emSimpSet n) q)),
      simpCohomologyMap (dressCol0Eval0 n) q (simpToCohomologyClass (emSimpSet n) q ψ) =
        simpToCohomologyClass (dressColSimpSet n 0) q
          ⟨simpCochainPullback (dressCol0Eval0 n) q ψ.1, by
            change simpCoboundary _ q _ = 0
            rw [simpCoboundary_pullback]
            exact congrArg (simpCochainPullback _ (q + 1)) ψ.2⟩ := by
    intro q ψ; cases q <;> rfl
  dsimp only [fiberLift_E1, LinearMap.comp_apply]
  rw [hpull_eq, hpull_eq, hpull_eq, colCohomToEpq1_toCohomologyClass,
    colCohomToEpq1_toCohomologyClass, colCohomToEpq1_toCohomologyClass, (dressDGA n).mulE_of_mk 1]
  congr 1; congr 1; apply Subtype.ext
  change dressOf n 0 (q₁ + q₂) _ = dressMul n (dressOf n 0 q₁ _) (dressOf n 0 q₂ _)
  rw [dressMul_of]; congr 1; ext x
  have hH1 : frontSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by
    ext i; fin_cases i; rfl
  have hH2 : backSimplexHom 0 0 = 𝟙 (SimplexCategory.mk 0) := by
    ext i; fin_cases i; rfl
  dsimp only [dressCup, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hH1, hH2, dressMapH_id, dressMapH_id]
  change (simpCupCochain (emSimpSet n) q₁ q₂ ψ₁.1 ψ₂.1) ((dressCol0Eval0 n).toFun (q₁ + q₂) x) = _
  dsimp only [simpCupCochain, LinearMap.coe_mk, AddHom.coe_mk, simpCochainPullback]
  rw [← (dressCol0Eval0 n).naturality (frontSimplexHom q₁ q₂) x,
    ← (dressCol0Eval0 n).naturality (backSimplexHom q₁ q₂) x]
  rfl

/-! ### Product formula on `E_1` and commutativity of base & fiber edges -/

private lemma dressMul_base_fiber (n p q : ℕ)
    (α : SimpCochain (emSimpSet (n + 1)) p) (ψ : SimpCochain (emSimpSet n) q) :
    dressMul n (dressOf n p 0 (fun x => α x.base))
        (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ)) =
      dressOf n p q (fun x => α x.base *
        ψ ((dressCol0Eval0 n).toFun q (dressMapH (backSimplexHom p 0) x))) := by
  rw [dressMul_of]
  have hcast : ∀ (q' : ℕ) (hq : q' = q)
      (vF : SimplexCategory.mk 0 ⟶ SimplexCategory.mk q')
      (vB : SimplexCategory.mk q ⟶ SimplexCategory.mk q')
      (hvB : ∀ (i : Fin (q + 1)), (vB.toOrderHom i).1 = i.1),
      dressOf n (p + 0) q' (fun x : DressObj n (p + 0) q' =>
        α (dressMapH (frontSimplexHom p 0) (dressMapV vF x)).base *
        ψ ((dressCol0Eval0 n).toFun q (dressMapH (backSimplexHom p 0) (dressMapV vB x)))) =
      dressOf n p q (fun x => α x.base *
        ψ ((dressCol0Eval0 n).toFun q (dressMapH (backSimplexHom p 0) x))) := by
    intro q' hq vF vB hvB; subst hq
    congr 1; funext x
    have hfp : frontSimplexHom p 0 = 𝟙 (SimplexCategory.mk p) := by ext i; rfl
    have hvB_id : vB = 𝟙 (SimplexCategory.mk q') := by
      apply SimplexCategory.Hom.ext; ext i; exact hvB i
    rw [hfp, dressMapH_id, hvB_id, dressMapV_id]; rfl
  exact hcast (0 + q) (zero_add q) (frontSimplexHom 0 q) (backSimplexHom 0 q)
    (fun i => by simp [backSimplexHom])

private lemma dressMul_fiber_base (n p q : ℕ)
    (α : SimpCochain (emSimpSet (n + 1)) p) (ψ : SimpCochain (emSimpSet n) q) :
    dressMul n (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ))
        (dressOf n p 0 (fun x => α x.base)) =
      dressOf n p q (fun x => α x.base *
        ψ ((dressCol0Eval0 n).toFun q (dressMapH (frontZeroHom p) x))) := by
  rw [dressMul_of]
  have hcast : ∀ (p' : ℕ) (hp : p' = p)
      (hF : SimplexCategory.mk 0 ⟶ SimplexCategory.mk p')
      (hB : SimplexCategory.mk p ⟶ SimplexCategory.mk p')
      (hhF : ∀ (i : Fin 1), (hF.toOrderHom i).1 = 0)
      (hhB : ∀ (i : Fin (p + 1)), (hB.toOrderHom i).1 = i.1),
      dressOf n p' (q + 0) (fun x : DressObj n p' (q + 0) =>
        ψ ((dressCol0Eval0 n).toFun q (dressMapH hF (dressMapV (frontSimplexHom q 0) x))) *
        α (dressMapH hB (dressMapV (backSimplexHom q 0) x)).base) =
      dressOf n p q (fun x => α x.base *
        ψ ((dressCol0Eval0 n).toFun q (dressMapH (frontZeroHom p) x))) := by
    intro p' hp hF hB hhF hhB; subst hp
    congr 1; funext x
    have hfq : frontSimplexHom q 0 = 𝟙 (SimplexCategory.mk q) := by ext i; rfl
    have hhF_eq : hF = frontZeroHom p' := by
      apply SimplexCategory.Hom.ext; ext i; exact hhF i
    have hhB_id : hB = 𝟙 (SimplexCategory.mk p') := by
      apply SimplexCategory.Hom.ext; ext i; exact hhB i
    rw [hfq, dressMapV_id, hhF_eq, hhB_id, dressMapH_id, mul_comm]; rfl
  exact hcast (0 + p) (zero_add p) (frontSimplexHom 0 p) (backSimplexHom 0 p)
    (fun i => by fin_cases i; rfl) (fun i => by simp [backSimplexHom])

lemma e1Equiv_base_mul_fiber (n p q : ℕ) (hn : 1 ≤ n)
    (α : SimpCochain (emSimpSet (n + 1)) p) (f : SimpCohomology (emSimpSet n) q)
    (σ : (emSimpSet (n + 1)).obj p) :
    e1Equiv n p q hn (((dressDGA n).mulE 1 (baseCochainToE1 n p α) (fiberLift_E1 n q f)) (p, q)) σ =
      α σ • f := by
  have hf : ∃ ψ, simpToCohomologyClass (emSimpSet n) q ψ = f := by
    cases q with | zero => exact ⟨f, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ f
  rcases hf with ⟨ψ, rfl⟩
  have hpull_eq : simpCohomologyMap (dressCol0Eval0 n) q (simpToCohomologyClass (emSimpSet n) q ψ) =
      simpToCohomologyClass (dressColSimpSet n 0) q
        ⟨simpCochainPullback (dressCol0Eval0 n) q ψ.1, by
          change simpCoboundary _ q _ = 0
          rw [simpCoboundary_pullback]
          exact congrArg (simpCochainPullback _ (q + 1)) ψ.2⟩ := by
    cases q <;> rfl
  let f : DressCochain n p q := fun x =>
    α x.base * ψ.1 ((dressCol0Eval0 n).toFun q (dressMapH (backSimplexHom p 0) x))
  have h1 : dressMul n (dressOf n p 0 (fun x => α x.base))
      (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ.1)) = dressOf n p q f :=
    dressMul_base_fiber n p q α ψ.1
  have hz : dressOf n p q f ∈ (dressDGA n).Z 1 p q := by
    have h := (dressDGA n).Z_mul_Z
      (dressOf_mem_Z1' ⟨fun x => α x.base, basePullback_dv_zero α⟩)
      (dressOf_mem_Z1' ⟨simpCochainPullback (dressCol0Eval0 n) q ψ.1, by
        change simpCoboundary _ q _ = 0
        rw [simpCoboundary_pullback]
        exact congrArg (simpCochainPullback _ (q + 1)) ψ.2⟩)
    rw [add_zero, zero_add] at h
    change dressMul n (dressOf n p 0 (fun x => α x.base))
      (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ.1)) ∈ _ at h
    rwa [h1] at h
  have hmul : (dressDGA n).mulE 1 (baseCochainToE1 n p α)
      (fiberLift_E1 n q (simpToCohomologyClass (emSimpSet n) q ψ)) =
      (dressDGA n).ofEpq 1 p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩) := by
    dsimp only [baseCochainToE1, fiberLift_E1, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [hpull_eq, colCohomToEpq1_toCohomologyClass]
    change (dressDGA n).mulE 1
      ((dressDGA n).ofEpq 1 p 0 ((dressDGA n).mkEpq 1 p 0 _))
      ((dressDGA n).ofEpq 1 0 q ((dressDGA n).mkEpq 1 0 q _)) = _
    rw [(dressDGA n).mulE_of_mk 1]
    exact (dressDGA n).ofEpq_mkEpq_cast (add_zero p) (zero_add q) _ _ h1
  rw [hmul, (dressDGA n).ofEpq_apply_same]
  have hf_coc : simpCoboundary (dressColSimpSet n p) q f = 0 :=
    dressOf_mem_Z1_vertical_cocycle hz
  have hcoord_eq : dressCoord (dressOf n p q f) p q = f := dressCoord_dressOf_same n p q f
  have hclass_eq : epq1ToColCohom n p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩) =
      simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩ := by
    change simpToCohomologyClass (dressColSimpSet n p) q ⟨dressCoord (dressOf n p q f) p q, _⟩ = _
    congr 1; exact Subtype.ext hcoord_eq
  change colCohomToFibers n p q (epq1ToColCohom n p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩)) σ = _
  rw [hclass_eq]
  dsimp only [colCohomToFibers, LinearMap.coe_mk, AddHom.coe_mk]
  have hfib_eq : simpCohomologyMap (dressColFiberToCol n p σ) q
      (simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩) =
      α σ • simpCohomologyMap (dressColFiberMapH (backSimplexHom p 0) σ) q
        (simpCohomologyMap (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (backSimplexHom p 0) σ)) q
          (simpToCohomologyClass (emSimpSet n) q ψ)) := by
    let φcomp : SimpMap (dressColFiber n p σ) (emSimpSet n) :=
      simpMapComp (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (backSimplexHom p 0) σ))
        (dressColFiberMapH (backSimplexHom p 0) σ)
    have hcomp_eq : simpCohomologyMap (dressColFiberMapH (backSimplexHom p 0) σ) q
        (simpCohomologyMap (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (backSimplexHom p 0) σ)) q
          (simpToCohomologyClass (emSimpSet n) q ψ)) =
        simpCohomologyMap φcomp q (simpToCohomologyClass (emSimpSet n) q ψ) := by
      rw [← LinearMap.comp_apply, ← simpCohomologyMap_comp]; rfl
    rw [hcomp_eq]
    have hstep : simpCohomologyMap φcomp q (simpToCohomologyClass (emSimpSet n) q ψ) =
        simpToCohomologyClass (dressColFiber n p σ) q
          ⟨simpCochainPullback φcomp q ψ.1, by
            change simpCoboundary (dressColFiber n p σ) q (simpCochainPullback φcomp q ψ.1) = 0
            rw [simpCoboundary_pullback]
            exact congrArg (simpCochainPullback φcomp (q + 1)) ψ.2⟩ := by
      cases q <;> rfl
    rw [hstep, ← simpToCohomologyClass_smul]
    have hleft : simpCohomologyMap (dressColFiberToCol n p σ) q
        (simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩) =
        simpToCohomologyClass (dressColFiber n p σ) q
          ⟨simpCochainPullback (dressColFiberToCol n p σ) q f, by
            change simpCoboundary (dressColFiber n p σ) q (simpCochainPullback (dressColFiberToCol n p σ) q f) = 0
            rw [simpCoboundary_pullback, hf_coc, map_zero]⟩ := by
      cases q <;> rfl
    rw [hleft]
    congr 1; apply Subtype.ext; ext x
    change α x.1.base * _ = α σ * _
    rw [x.2]; rfl
  rw [hfib_eq, map_smul]
  congr 1
  have hmapH := LinearMap.congr_fun (dressColFiberMapH_eval0_cohom hn (backSimplexHom p 0) σ q)
    (simpToCohomologyClass (emSimpSet n) q ψ)
  rw [LinearMap.comp_apply] at hmapH
  rw [hmapH]
  have hinv := LinearMap.congr_fun (dressColFiberEval0_incl_cohom (q := q) hn σ)
    (simpToCohomologyClass (emSimpSet n) q ψ)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hinv

lemma e1Equiv_fiber_mul_base (n p q : ℕ) (hn : 1 ≤ n)
    (α : SimpCochain (emSimpSet (n + 1)) p) (f : SimpCohomology (emSimpSet n) q)
    (σ : (emSimpSet (n + 1)).obj p) :
    e1Equiv n p q hn (((dressDGA n).mulE 1 (fiberLift_E1 n q f) (baseCochainToE1 n p α)) (p, q)) σ =
      α σ • f := by
  have hf : ∃ ψ, simpToCohomologyClass (emSimpSet n) q ψ = f := by
    cases q with | zero => exact ⟨f, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ f
  rcases hf with ⟨ψ, rfl⟩
  have hpull_eq : simpCohomologyMap (dressCol0Eval0 n) q (simpToCohomologyClass (emSimpSet n) q ψ) =
      simpToCohomologyClass (dressColSimpSet n 0) q
        ⟨simpCochainPullback (dressCol0Eval0 n) q ψ.1, by
          change simpCoboundary _ q _ = 0
          rw [simpCoboundary_pullback]
          exact congrArg (simpCochainPullback _ (q + 1)) ψ.2⟩ := by
    cases q <;> rfl
  let f : DressCochain n p q := fun x =>
    α x.base * ψ.1 ((dressCol0Eval0 n).toFun q (dressMapH (frontZeroHom p) x))
  have h1 : dressMul n (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ.1))
      (dressOf n p 0 (fun x => α x.base)) = dressOf n p q f :=
    dressMul_fiber_base n p q α ψ.1
  have hz : dressOf n p q f ∈ (dressDGA n).Z 1 p q := by
    have h := (dressDGA n).Z_mul_Z
      (dressOf_mem_Z1' ⟨simpCochainPullback (dressCol0Eval0 n) q ψ.1, by
        change simpCoboundary _ q _ = 0
        rw [simpCoboundary_pullback]
        exact congrArg (simpCochainPullback _ (q + 1)) ψ.2⟩)
      (dressOf_mem_Z1' ⟨fun x => α x.base, basePullback_dv_zero α⟩)
    rw [zero_add, add_zero] at h
    change dressMul n (dressOf n 0 q (simpCochainPullback (dressCol0Eval0 n) q ψ.1))
      (dressOf n p 0 (fun x => α x.base)) ∈ _ at h
    rwa [h1] at h
  have hmul : (dressDGA n).mulE 1 (fiberLift_E1 n q (simpToCohomologyClass (emSimpSet n) q ψ))
      (baseCochainToE1 n p α) =
      (dressDGA n).ofEpq 1 p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩) := by
    dsimp only [baseCochainToE1, fiberLift_E1, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [hpull_eq, colCohomToEpq1_toCohomologyClass]
    change (dressDGA n).mulE 1
      ((dressDGA n).ofEpq 1 0 q ((dressDGA n).mkEpq 1 0 q _))
      ((dressDGA n).ofEpq 1 p 0 ((dressDGA n).mkEpq 1 p 0 _)) = _
    rw [(dressDGA n).mulE_of_mk 1]
    exact (dressDGA n).ofEpq_mkEpq_cast (zero_add p) (add_zero q) _ _ h1
  rw [hmul, (dressDGA n).ofEpq_apply_same]
  have hf_coc : simpCoboundary (dressColSimpSet n p) q f = 0 :=
    dressOf_mem_Z1_vertical_cocycle hz
  have hcoord_eq : dressCoord (dressOf n p q f) p q = f := dressCoord_dressOf_same n p q f
  have hclass_eq : epq1ToColCohom n p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩) =
      simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩ := by
    change simpToCohomologyClass (dressColSimpSet n p) q ⟨dressCoord (dressOf n p q f) p q, _⟩ = _
    congr 1; exact Subtype.ext hcoord_eq
  change colCohomToFibers n p q (epq1ToColCohom n p q ((dressDGA n).mkEpq 1 p q ⟨dressOf n p q f, hz⟩)) σ = _
  rw [hclass_eq]
  dsimp only [colCohomToFibers, LinearMap.coe_mk, AddHom.coe_mk]
  have hfib_eq : simpCohomologyMap (dressColFiberToCol n p σ) q
      (simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩) =
      α σ • simpCohomologyMap (dressColFiberMapH (frontZeroHom p) σ) q
        (simpCohomologyMap (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (frontZeroHom p) σ)) q
          (simpToCohomologyClass (emSimpSet n) q ψ)) := by
    let φcomp : SimpMap (dressColFiber n p σ) (emSimpSet n) :=
      simpMapComp (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (frontZeroHom p) σ))
        (dressColFiberMapH (frontZeroHom p) σ)
    have hcomp_eq : simpCohomologyMap (dressColFiberMapH (frontZeroHom p) σ) q
        (simpCohomologyMap (dressColFiberEval0 n 0 ((emSimpSet (n + 1)).map (frontZeroHom p) σ)) q
          (simpToCohomologyClass (emSimpSet n) q ψ)) =
        simpCohomologyMap φcomp q (simpToCohomologyClass (emSimpSet n) q ψ) := by
      rw [← LinearMap.comp_apply, ← simpCohomologyMap_comp]
    rw [hcomp_eq]
    have hstep : simpCohomologyMap φcomp q (simpToCohomologyClass (emSimpSet n) q ψ) =
        simpToCohomologyClass (dressColFiber n p σ) q
          ⟨simpCochainPullback φcomp q ψ.1, by
            change simpCoboundary (dressColFiber n p σ) q (simpCochainPullback φcomp q ψ.1) = 0
            rw [simpCoboundary_pullback]
            exact congrArg (simpCochainPullback φcomp (q + 1)) ψ.2⟩ := by
      cases q <;> rfl
    rw [hstep, ← simpToCohomologyClass_smul]
    have hleft : simpCohomologyMap (dressColFiberToCol n p σ) q
        (simpToCohomologyClass (dressColSimpSet n p) q ⟨f, hf_coc⟩) =
        simpToCohomologyClass (dressColFiber n p σ) q
          ⟨simpCochainPullback (dressColFiberToCol n p σ) q f, by
            change simpCoboundary (dressColFiber n p σ) q (simpCochainPullback (dressColFiberToCol n p σ) q f) = 0
            rw [simpCoboundary_pullback, hf_coc, map_zero]⟩ := by
      cases q <;> rfl
    rw [hleft]
    congr 1; apply Subtype.ext; ext x
    change α x.1.base * _ = α σ * _
    rw [x.2]; rfl
  rw [hfib_eq, map_smul]
  congr 1
  have hmapH := LinearMap.congr_fun (dressColFiberMapH_eval0_cohom hn (frontZeroHom p) σ q)
    (simpToCohomologyClass (emSimpSet n) q ψ)
  rw [LinearMap.comp_apply] at hmapH
  rw [hmapH]
  have hinv := LinearMap.congr_fun (dressColFiberEval0_incl_cohom (q := q) hn σ)
    (simpToCohomologyClass (emSimpSet n) q ψ)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hinv

lemma edgeBaseSimp_mul_edgeFiberSimp_comm (n p q : ℕ) (hn : 1 ≤ n)
    (b : SimpCohomology (emSimpSet (n + 1)) p) (f : SimpCohomology (emSimpSet n) q) :
    (dressDGA n).mulE 2 (edgeBaseSimp n p b) (edgeFiberSimp n q hn f) =
      (dressDGA n).mulE 2 (edgeFiberSimp n q hn f) (edgeBaseSimp n p b) := by
  have hb : ∃ φ, simpToCohomologyClass (emSimpSet (n + 1)) p φ = b := by
    cases p with | zero => exact ⟨b, rfl⟩ | succ _ => exact Submodule.Quotient.mk_surjective _ b
  rcases hb with ⟨φ, rfl⟩
  rw [edgeBaseSimp_toCohomologyClass]
  let xB : { u : (dressDGA n).E 1 // (dressDGA n).dE 1 u = 0 } :=
    ⟨baseCochainToE1 n p φ.1, baseCocycle_dE_zero n p φ⟩
  let xF : { u : (dressDGA n).E 1 // (dressDGA n).dE 1 u = 0 } :=
    ⟨fiberLift_E1 n q f, fiberLift_E1_dE_zero n q hn f⟩
  change (dressDGA n).mulE 2 ((dressDGA n).nextE 1 xB) ((dressDGA n).nextE 1 xF) =
    (dressDGA n).mulE 2 ((dressDGA n).nextE 1 xF) ((dressDGA n).nextE 1 xB)
  rw [← (dressDGA n).nextE_mul 1 xB xF, ← (dressDGA n).nextE_mul 1 xF xB]
  congr 1; apply Subtype.ext
  change (dressDGA n).mulE 1 (baseCochainToE1 n p φ.1) (fiberLift_E1 n q f) =
    (dressDGA n).mulE 1 (fiberLift_E1 n q f) (baseCochainToE1 n p φ.1)
  have hL : (dressDGA n).mulE 1 (baseCochainToE1 n p φ.1) (fiberLift_E1 n q f) ∈
      (dressDGA n).E_piece 1 p q := by
    simpa only [add_zero, zero_add] using
      (dressDGA n).mulE_mem 1 (p₁ := p) (q₁ := 0) (p₂ := 0) (q₂ := q) ⟨_, rfl⟩ ⟨_, rfl⟩
  have hR : (dressDGA n).mulE 1 (fiberLift_E1 n q f) (baseCochainToE1 n p φ.1) ∈
      (dressDGA n).E_piece 1 p q := by
    simpa only [add_zero, zero_add] using
      (dressDGA n).mulE_mem 1 (p₁ := 0) (q₁ := q) (p₂ := p) (q₂ := 0) ⟨_, rfl⟩ ⟨_, rfl⟩
  rcases hL with ⟨vL, hvL⟩
  rcases hR with ⟨vR, hvR⟩
  rw [← hvL, ← hvR]
  congr 1
  apply (e1Equiv n p q hn).injective
  funext σ
  have hvL' : ((dressDGA n).mulE 1 (baseCochainToE1 n p φ.1) (fiberLift_E1 n q f)) (p, q) = vL := by
    rw [← hvL, (dressDGA n).ofEpq_apply_same]
  have hvR' : ((dressDGA n).mulE 1 (fiberLift_E1 n q f) (baseCochainToE1 n p φ.1)) (p, q) = vR := by
    rw [← hvR, (dressDGA n).ofEpq_apply_same]
  rw [← hvL', ← hvR', e1Equiv_base_mul_fiber, e1Equiv_fiber_mul_base]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

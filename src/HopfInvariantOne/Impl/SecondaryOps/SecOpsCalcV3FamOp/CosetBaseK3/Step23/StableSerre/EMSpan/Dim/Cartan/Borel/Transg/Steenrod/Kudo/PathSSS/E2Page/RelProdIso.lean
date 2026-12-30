import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdHorn
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-!
# Relative Product Cohomology Isomorphism `H^q(F) ≃ H^{p+q}(Δ^p × F, ∂Δ^p × F)`

Constructs the connecting isomorphism `hornConnect : RelProdCohom F p k →ₗ RelProdCohom F (p+1) (k+1)`
and proves `relProdCupCohom_bijective (F : SimpSet) (p q : ℕ)` by induction on `p`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdHorn

private lemma mod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc x + x = (2 : ZMod 2) • x := (two_smul (ZMod 2) x).symm
    _ = 0 := by rw [h2, zero_smul]

private lemma mod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg]; congr 1
  exact neg_eq_iff_add_eq_zero.mpr (mod2_add_self y)

/-! ### Part 1: Degree cast on `RelProdCohom` -/

/-- Degree cast `RelProdCohom F p k₁ ≃ₗ RelProdCohom F p k₂` along `h : k₁ = k₂`. -/
def relProdCohomCast {F : SimpSet} {p k₁ k₂ : ℕ} (h : k₁ = k₂) :
    RelProdCohom F p k₁ ≃ₗ[ZMod 2] RelProdCohom F p k₂ := by
  subst h; exact LinearEquiv.refl _ _

private lemma relProdToCohomClass_cast {F : SimpSet} {p k₁ k₂ : ℕ} (h : k₁ = k₂)
    (c₁ : LinearMap.ker (relProdCoboundary F p k₁))
    (c₂ : LinearMap.ker (relProdCoboundary F p k₂))
    (heq : (h ▸ c₁.1.1 : SimpCochain (simpProd (stdSimp p) F) k₂) = c₂.1.1) :
    relProdCohomCast h (relProdToCohomClass F p k₁ c₁) = relProdToCohomClass F p k₂ c₂ := by
  subst h; simp only [relProdCohomCast, LinearEquiv.refl_apply]
  congr 1; exact Subtype.ext (Subtype.ext heq)

/-! ### Part 2: Connecting isomorphism `RelProdCohom F p k ≃ RelProdCohom F (p+1) (k+1)` -/

/-- View a horn cochain in `ker (hornToRel)` as a `RelProdCochain F (p + 1) k` (definitionally same carrier). -/
private def hornUnRel {F : SimpSet} {p k : ℕ} (φ : HornProdCochain F p k)
    (h0 : hornToRel F p k φ = 0) : RelProdCochain F (p + 1) k :=
  ⟨φ.1, by
    rcases mem_rel_of_hornToRel_eq_zero φ h0 with ⟨ψ, hψ⟩
    have : ψ.1 = φ.1 := congrArg Subtype.val hψ
    rw [← this]; exact ψ.2⟩

/-- Cocycle-level connecting map: lifts `c ∈ ker d_{Rel(p)}^k` via `hornLift` and takes `d_Horn`. -/
noncomputable def hornConnectKer (F : SimpSet) (p k : ℕ) :
    LinearMap.ker (relProdCoboundary F p k) →ₗ[ZMod 2]
      LinearMap.ker (relProdCoboundary F (p + 1) (k + 1)) where
  toFun c :=
    ⟨hornUnRel (hornProdCoboundary F p k (hornLift F p k c.1)) (by
        rw [hornToRel_coboundary, hornToRel_hornLift, LinearMap.mem_ker.mp c.2]),
     LinearMap.mem_ker.mpr (Subtype.ext (by
        exact congrArg (fun f => f (hornLift F p k c.1).1)
          (simpCoboundary_comp_simpCoboundary (simpProd (stdSimp (p + 1)) F) k)))⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply Subtype.ext
    change (hornProdCoboundary F p k (hornLift F p k (c₁.1 + c₂.1))).1 =
      (hornProdCoboundary F p k (hornLift F p k c₁.1)).1 +
      (hornProdCoboundary F p k (hornLift F p k c₂.1)).1
    rw [map_add, map_add]; rfl
  map_smul' r c := by
    apply Subtype.ext; apply Subtype.ext
    change (hornProdCoboundary F p k (hornLift F p k (r • c.1))).1 =
      r • (hornProdCoboundary F p k (hornLift F p k c.1)).1
    rw [map_smul, map_smul]; rfl

/-- Connecting map on cohomology `RelProdCohom F p k →ₗ RelProdCohom F (p + 1) (k + 1)`. -/
noncomputable def hornConnect (F : SimpSet) (p : ℕ) :
    ∀ k : ℕ, RelProdCohom F p k →ₗ[ZMod 2] RelProdCohom F (p + 1) (k + 1)
  | 0 => (relProdToCohomClass F (p + 1) 1).comp (hornConnectKer F p 0)
  | k + 1 =>
    Submodule.liftQ (LinearMap.range (relProdCoboundaryToKer F p k))
      ((relProdToCohomClass F (p + 1) (k + 2)).comp (hornConnectKer F p (k + 1)))
      (by
        rintro _ ⟨η, rfl⟩
        change Submodule.Quotient.mk _ = (0 : RelProdCohom F (p + 1) (k + 2))
        rw [Submodule.Quotient.mk_eq_zero]
        have hdiff0 : hornToRel F p (k + 1)
            (hornLift F p (k + 1) (relProdCoboundary F p k η) +
              hornProdCoboundary F p k (hornLift F p k η)) = 0 := by
          rw [map_add, hornToRel_hornLift, hornToRel_coboundary, hornToRel_hornLift]
          exact mod2_add_self _
        let b := hornUnRel _ hdiff0
        refine ⟨b, Subtype.ext (Subtype.ext ?_)⟩
        change (hornProdCoboundary F p (k + 1)
            (hornLift F p (k + 1) (relProdCoboundary F p k η) +
              hornProdCoboundary F p k (hornLift F p k η))).1 =
          (hornProdCoboundary F p (k + 1) (hornLift F p (k + 1) (relProdCoboundary F p k η))).1
        rw [map_add, hornProdCoboundary_comp_eq_zero, add_zero])

lemma hornConnect_toClass (F : SimpSet) (p k : ℕ)
    (c : LinearMap.ker (relProdCoboundary F p k)) :
    hornConnect F p k (relProdToCohomClass F p k c) =
      relProdToCohomClass F (p + 1) (k + 1) (hornConnectKer F p k c) := by
  cases k <;> rfl

lemma hornConnect_bijective (F : SimpSet) (p k : ℕ) :
    Function.Bijective (hornConnect F p k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    cases k with
    | zero =>
      change Submodule.Quotient.mk (hornConnectKer F p 0 x) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨b, hb⟩
      have hcoc : hornProdCoboundary F p 0 (hornLift F p 0 x.1 + relToHorn F p 0 b) = 0 := by
        rw [map_add, relToHorn_coboundary]
        have hbe : relToHorn F p 1 (relProdCoboundary F (p + 1) 0 b) =
            hornProdCoboundary F p 0 (hornLift F p 0 x.1) :=
          Subtype.ext (congrArg (fun u : LinearMap.ker (relProdCoboundary F (p + 1) 1) => u.1.1) hb)
        rw [hbe]; exact mod2_add_self _
      have hzero : hornLift F p 0 x.1 + relToHorn F p 0 b = 0 := by
        rw [← hornPrism_coboundary_zero F p (hornLift F p 0 x.1 + relToHorn F p 0 b), hcoc, map_zero]
      apply Subtype.ext
      have := congrArg (hornToRel F p 0) hzero
      rw [map_add, hornToRel_hornLift, hornToRel_relToHorn, add_zero, map_zero] at this
      exact this
    | succ k =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [show (Submodule.Quotient.mk c : RelProdCohom F p (k + 1)) =
        relProdToCohomClass F p (k + 1) c from rfl, hornConnect_toClass] at hx
      change Submodule.Quotient.mk (hornConnectKer F p (k + 1) c) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨b, hb⟩
      have hcoc : hornProdCoboundary F p (k + 1)
          (hornLift F p (k + 1) c.1 + relToHorn F p (k + 1) b) = 0 := by
        rw [map_add, relToHorn_coboundary]
        have hbe : relToHorn F p (k + 2) (relProdCoboundary F (p + 1) (k + 1) b) =
            hornProdCoboundary F p (k + 1) (hornLift F p (k + 1) c.1) :=
          Subtype.ext (congrArg (fun u : LinearMap.ker (relProdCoboundary F (p + 1) (k + 2)) => u.1.1) hb)
        rw [hbe]; exact mod2_add_self _
      have hex : hornProdCoboundary F p k
          (hornPrism F p k (hornLift F p (k + 1) c.1 + relToHorn F p (k + 1) b)) =
          hornLift F p (k + 1) c.1 + relToHorn F p (k + 1) b := by
        have h := hornPrism_homotopy_succ F p k (hornLift F p (k + 1) c.1 + relToHorn F p (k + 1) b)
        rw [hcoc, map_zero, add_zero] at h; exact h
      change Submodule.Quotient.mk c = (0 : RelProdCohom F p (k + 1))
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨hornToRel F p k (hornPrism F p k (hornLift F p (k + 1) c.1 + relToHorn F p (k + 1) b)),
        Subtype.ext ?_⟩
      change relProdCoboundary F p k _ = c.1
      rw [← hornToRel_coboundary, hex, map_add, hornToRel_hornLift, hornToRel_relToHorn, add_zero]
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hzcoc : hornProdCoboundary F p (k + 1) (relToHorn F p (k + 1) z.1) = 0 := by
      rw [relToHorn_coboundary, LinearMap.mem_ker.mp z.2, map_zero]
    let w := hornPrism F p k (relToHorn F p (k + 1) z.1)
    have hdw : hornProdCoboundary F p k w = relToHorn F p (k + 1) z.1 := by
      have h := hornPrism_homotopy_succ F p k (relToHorn F p (k + 1) z.1)
      rw [hzcoc, map_zero, add_zero] at h; exact h
    let c : LinearMap.ker (relProdCoboundary F p k) :=
      ⟨hornToRel F p k w, LinearMap.mem_ker.mpr (by
        rw [← hornToRel_coboundary, hdw, hornToRel_relToHorn])⟩
    refine ⟨relProdToCohomClass F p k c, ?_⟩
    rw [hornConnect_toClass]
    change Submodule.Quotient.mk (hornConnectKer F p k c) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have hdiff0 : hornToRel F p k (hornLift F p k c.1 + w) = 0 := by
      rw [map_add, hornToRel_hornLift]; exact mod2_add_self _
    let b := hornUnRel _ hdiff0
    refine ⟨b, Subtype.ext (Subtype.ext ?_)⟩
    change (hornProdCoboundary F p k (hornLift F p k c.1 + w)).1 =
      (hornConnectKer F p k c - z).1.1
    rw [map_add, hdw]
    change (hornProdCoboundary F p k (hornLift F p k c.1)).1 + z.1.1 =
      (hornConnectKer F p k c).1.1 - z.1.1
    rw [mod2_sub_eq_add]; rfl

/-! ### Part 3: Base case `p = 0` and compatibility with `relProdCupCohom` -/

private def constZeroHom (k : ℕ) : SimplexCategory.mk k ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private def backZeroInv (q : ℕ) : SimplexCategory.mk (0 + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.Hom.mk ⟨fun a => ⟨a.1, by
    have := a.isLt; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩, fun _ _ h => h⟩

private lemma backZero_comp_inv (q : ℕ) :
    backSimplexHom 0 q ≫ backZeroInv q = 𝟙 (SimplexCategory.mk q) := by
  apply SimplexCategory.Hom.ext; ext a; simp [backSimplexHom, backZeroInv]

private lemma inv_comp_backZero (q : ℕ) :
    backZeroInv q ≫ backSimplexHom 0 q = 𝟙 (SimplexCategory.mk (0 + q)) := by
  apply SimplexCategory.Hom.ext; ext a; simp [backSimplexHom, backZeroInv]

private lemma hom_to_zero_eq {k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk 0) :
    α = constZeroHom k := by
  apply SimplexCategory.Hom.ext; ext a
  exact congrArg Fin.val (Fin.eq_zero (α.toOrderHom a))

private def relProdCupZeroInv (F : SimpSet) (q : ℕ) :
    RelProdCochain F 0 (0 + q) →ₗ[ZMod 2] SimpCochain F q where
  toFun φ x := φ.1 (constZeroHom (0 + q), F.map (backZeroInv q) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma relProdCupZeroInv_cup (F : SimpSet) (q : ℕ) (ψ : SimpCochain F q) :
    relProdCupZeroInv F q (relProdCup F 0 q ψ) = ψ := by
  ext x
  simp only [relProdCupZeroInv, LinearMap.coe_mk, AddHom.coe_mk, relProdCup_apply]
  have hid : frontSimplexHom 0 q ≫ constZeroHom (0 + q) = 𝟙 (SimplexCategory.mk 0) := by
    apply SimplexCategory.Hom.ext; ext a
    exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val (Fin.eq_zero _)).symm
  rw [if_pos hid, ← F.map_comp, backZero_comp_inv, F.map_id]

private lemma relProdCup_zeroInv (F : SimpSet) (q : ℕ) (φ : RelProdCochain F 0 (0 + q)) :
    relProdCup F 0 q (relProdCupZeroInv F q φ) = φ := by
  apply Subtype.ext; ext ⟨α, x⟩
  rw [relProdCup_apply]
  have hid : frontSimplexHom 0 q ≫ α = 𝟙 (SimplexCategory.mk 0) := by
    apply SimplexCategory.Hom.ext; ext a
    exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val (Fin.eq_zero _)).symm
  rw [if_pos hid]
  simp only [relProdCupZeroInv, LinearMap.coe_mk, AddHom.coe_mk, ← F.map_comp,
    inv_comp_backZero, F.map_id, hom_to_zero_eq α]

private lemma relProdCupCohom_zero_bijective (F : SimpSet) (q : ℕ) :
    Function.Bijective (relProdCupCohom F 0 q) := by
  cases q with
  | zero =>
    constructor
    · intro a b hab
      have h1 : relProdCup F 0 0 a.1 = relProdCup F 0 0 b.1 := congrArg Subtype.val hab
      have h2 := congrArg (relProdCupZeroInv F 0) h1
      rw [relProdCupZeroInv_cup, relProdCupZeroInv_cup] at h2
      exact Subtype.ext h2
    · intro y
      refine ⟨⟨relProdCupZeroInv F 0 y.1, LinearMap.mem_ker.mpr ?_⟩,
        Subtype.ext (relProdCup_zeroInv F 0 y.1)⟩
      have h1 : relProdCoboundary F 0 (0 + 0) y.1 = 0 := LinearMap.mem_ker.mp y.2
      rw [← relProdCup_zeroInv F 0 y.1, relProdCup_coboundary] at h1
      have h2 := congrArg (relProdCupZeroInv F 1) h1
      rw [relProdCupZeroInv_cup, map_zero] at h2
      exact h2
  | succ q =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [show (Submodule.Quotient.mk c : SimpCohomology F (q + 1)) =
        simpToCohomologyClass F (q + 1) c from rfl, relProdCupCohom_toClass] at hx
      change Submodule.Quotient.mk (relProdCupKer F 0 (q + 1) c) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨η, hη⟩
      change Submodule.Quotient.mk c = (0 : SimpCohomology F (q + 1))
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨relProdCupZeroInv F q η, Subtype.ext ?_⟩
      change simpCoboundary F q (relProdCupZeroInv F q η) = c.1
      have h1 : relProdCup F 0 (q + 1) (simpCoboundary F q (relProdCupZeroInv F q η)) =
          relProdCup F 0 (q + 1) c.1 := by
        rw [← relProdCup_coboundary, relProdCup_zeroInv]
        exact congrArg Subtype.val hη
      simpa [relProdCupZeroInv_cup] using congrArg (relProdCupZeroInv F (q + 1)) h1
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let c : LinearMap.ker (simpCoboundary F (q + 1)) :=
        ⟨relProdCupZeroInv F (q + 1) z.1, LinearMap.mem_ker.mpr (by
          have h1 : relProdCoboundary F 0 (0 + (q + 1)) z.1 = 0 := LinearMap.mem_ker.mp z.2
          rw [← relProdCup_zeroInv F (q + 1) z.1, relProdCup_coboundary] at h1
          simpa [relProdCupZeroInv_cup] using congrArg (relProdCupZeroInv F (q + 2)) h1)⟩
      refine ⟨simpToCohomologyClass F (q + 1) c, ?_⟩
      rw [relProdCupCohom_toClass]
      change Submodule.Quotient.mk (relProdCupKer F 0 (q + 1) c) = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; exact relProdCup_zeroInv F (q + 1) z.1

/-- The `p`-cochain on `Δ^{p+1}` taking value `1` on `δ 0 : [p] → [p + 1]` and `0` elsewhere. -/
private noncomputable def stdFaceZeroCochain (p : ℕ) : SimpCochain (stdSimp (p + 1)) p :=
  fun γ => if γ = SimplexCategory.δ 0 then 1 else 0

private lemma simpCoboundary_stdFaceZeroCochain (p : ℕ) :
    simpCoboundary (stdSimp (p + 1)) p (stdFaceZeroCochain p) = stdTopCochain (p + 1) := by
  ext γ
  change ∑ i : Fin (p + 2),
      (if SimplexCategory.δ i ≫ γ = SimplexCategory.δ 0 then (1 : ZMod 2) else 0) =
    if γ = 𝟙 (SimplexCategory.mk (p + 1)) then 1 else 0
  by_cases hid : γ = 𝟙 (SimplexCategory.mk (p + 1))
  · subst hid; rw [if_pos rfl]
    rw [Finset.sum_eq_single (0 : Fin (p + 2))]
    · simp
    · intro i _ hi
      rw [Category.comp_id, if_neg]
      intro heq
      have h0 := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) =>
        (f.toOrderHom 0).1) heq
      change (i.succAbove 0).1 = ((0 : Fin (p + 2)).succAbove 0).1 at h0
      have hpos : (0 : Fin (p + 1)).castSucc < i := Fin.pos_of_ne_zero hi
      rw [Fin.succAbove_of_castSucc_lt _ _ hpos] at h0
      simp at h0
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hid]
    by_cases h0 : ∀ a : Fin (p + 2), γ.toOrderHom a ≠ 0
    · let β := predHom γ h0
      have hβ : β ≫ SimplexCategory.δ 0 = γ := predHom_comp_d0 γ h0
      have hsum : (∑ i : Fin (p + 2),
          (if SimplexCategory.δ i ≫ γ = SimplexCategory.δ 0 then (1 : ZMod 2) else 0)) =
          simpCoboundary (stdSimp p) p (stdTopCochain p) β := by
        change _ = ∑ i : Fin (p + 2),
          (if SimplexCategory.δ i ≫ β = 𝟙 (SimplexCategory.mk p) then 1 else 0)
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : SimplexCategory.δ i ≫ γ = SimplexCategory.δ 0 ↔
            SimplexCategory.δ i ≫ β = 𝟙 (SimplexCategory.mk p) := by
          constructor
          · intro heq
            apply SimplexCategory.Hom.ext; ext a
            have ha := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) =>
              f.toOrderHom a) heq
            rw [← hβ, ← Category.assoc] at ha
            exact congrArg Fin.val (Fin.succ_injective _ ha)
          · intro heq; rw [← hβ, ← Category.assoc, heq, Category.id_comp]
        simp [hiff]
      rw [hsum, simpCoboundary_stdTopCochain]; rfl
    · push_neg at h0
      have hns : ¬ Function.Surjective γ.toOrderHom := by
        intro hsurj
        exact hid (by
          apply SimplexCategory.Hom.ext; ext a
          exact congrArg Fin.val (orderHom_eq_id_of_surj γ.toOrderHom hsurj a))
      have hmiss : ∃ b : Fin ((SimplexCategory.mk (p + 1)).len + 1),
          ∀ a : Fin ((SimplexCategory.mk (p + 1)).len + 1), γ.toOrderHom a ≠ b := by
        by_contra hall; push_neg at hall; exact hns hall
      rcases hmiss with ⟨b, hb⟩
      rcases h0 with ⟨a0, ha0⟩
      have hb0 : b ≠ 0 := fun h => hb a0 (ha0.trans h.symm)
      refine Finset.sum_eq_zero fun i _ => if_neg (fun heq => ?_)
      have hval := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) =>
        f.toOrderHom (b.pred hb0)) heq
      change γ.toOrderHom (i.succAbove (b.pred hb0)) = Fin.succ (b.pred hb0) at hval
      rw [Fin.succ_pred] at hval
      exact hb _ hval

private lemma hornLift_relProdCup_eq_cup (F : SimpSet) (p q : ℕ) (ψ : SimpCochain F q) :
    (hornLift F p (p + q) (relProdCup F p q ψ)).1 =
      simpCupCochain (simpProd (stdSimp (p + 1)) F) p q
        (simpCochainPullback (prodProj1 (stdSimp (p + 1)) F) p (stdFaceZeroCochain p))
        (simpCochainPullback (prodProj2 (stdSimp (p + 1)) F) q ψ) := by
  ext ⟨α, x⟩
  change (if h : ∀ a : Fin (p + q + 1), α.toOrderHom a ≠ 0
      then (relProdCup F p q ψ).1 (predHom α h, x) else 0) =
    (if frontSimplexHom p q ≫ α = SimplexCategory.δ 0 then (1 : ZMod 2) else 0) *
      ψ (F.map (backSimplexHom p q) x)
  by_cases hf : frontSimplexHom p q ≫ α = SimplexCategory.δ 0
  · have h0 : ∀ a : Fin (p + q + 1), α.toOrderHom a ≠ 0 := by
      intro a ha
      have hle : (α.toOrderHom 0).1 ≤ (α.toOrderHom a).1 := α.toOrderHom.monotone (Fin.zero_le a)
      have h0val : (α.toOrderHom 0).1 = 1 := by
        have := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) =>
          (f.toOrderHom 0).1) hf
        simpa [frontSimplexHom] using this
      rw [h0val, ha] at hle
      exact Nat.not_succ_le_zero 0 hle
    have hpred : frontSimplexHom p q ≫ predHom α h0 = 𝟙 (SimplexCategory.mk p) := by
      apply SimplexCategory.Hom.ext; ext a
      have := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) =>
        f.toOrderHom a) hf
      change (Fin.pred (α.toOrderHom ((frontSimplexHom p q).toOrderHom a)) (h0 _)).1 = a.1
      have hval : (α.toOrderHom ((frontSimplexHom p q).toOrderHom a)).1 = a.1 + 1 :=
        congrArg Fin.val this
      simp only [Fin.coe_pred, hval, Nat.add_sub_cancel]
    rw [dif_pos h0, relProdCup_apply, if_pos hpred, if_pos hf, one_mul]
  · rw [if_neg hf, zero_mul]
    split_ifs with h0
    · rw [relProdCup_apply, if_neg]
      intro hpred
      apply hf
      rw [← predHom_comp_d0 α h0, ← Category.assoc, hpred, Category.id_comp]
    · rfl

private lemma hornConnect_relProdCupCohom (F : SimpSet) (p q : ℕ) (x : SimpCohomology F q) :
    hornConnect F p (p + q) (relProdCupCohom F p q x) =
      relProdCohomCast (Nat.succ_add p q) (relProdCupCohom F (p + 1) q x) := by
  have hrep : ∀ ψ : LinearMap.ker (simpCoboundary F q),
      hornConnect F p (p + q) (relProdCupCohom F p q (simpToCohomologyClass F q ψ)) =
        relProdCohomCast (Nat.succ_add p q)
          (relProdCupCohom F (p + 1) q (simpToCohomologyClass F q ψ)) := by
    intro ψ
    rw [relProdCupCohom_toClass, hornConnect_toClass, relProdCupCohom_toClass]
    symm
    refine relProdToCohomClass_cast (Nat.succ_add p q) (relProdCupKer F (p + 1) q ψ)
      (hornConnectKer F p (p + q) (relProdCupKer F p q ψ)) ?_
    rw [show (hornConnectKer F p (p + q) (relProdCupKer F p q ψ)).1.1 =
      simpCoboundary (simpProd (stdSimp (p + 1)) F) (p + q)
        (hornLift F p (p + q) (relProdCup F p q ψ.1)).1 from rfl]
    rw [hornLift_relProdCup_eq_cup, simpCoboundary_simpCupCochain,
      simpCoboundary_pullback, simpCoboundary_stdFaceZeroCochain,
      simpCoboundary_pullback, LinearMap.mem_ker.mp ψ.2, map_zero, map_zero, add_zero]
    rfl
  cases q with
  | zero => exact hrep x
  | succ q =>
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hrep ψ

/-- **Main Theorem**: `u_p ⌣ - : H^q(F) → H^{p+q}(Δ^p × F, ∂Δ^p × F)` is bijective for all `p, q`. -/
theorem relProdCupCohom_bijective (F : SimpSet) (p q : ℕ) :
    Function.Bijective (relProdCupCohom F p q) := by
  induction p with
  | zero => exact relProdCupCohom_zero_bijective F q
  | succ p ih =>
    have hcomp : (relProdCohomCast (F := F) (p := p + 1) (Nat.succ_add p q)).toFun ∘
        relProdCupCohom F (p + 1) q =
        hornConnect F p (p + q) ∘ relProdCupCohom F p q := by
      ext x; exact (hornConnect_relProdCupCohom F p q x).symm
    have hbij : Function.Bijective
        ((relProdCohomCast (F := F) (p := p + 1) (Nat.succ_add p q)).toFun ∘
          relProdCupCohom F (p + 1) q) := by
      rw [hcomp]
      exact (hornConnect_bijective F p (p + q)).comp ih
    exact (Function.Bijective.of_comp_iff'
      (relProdCohomCast (F := F) (p := p + 1) (Nat.succ_add p q)).bijective _).mp hbij

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso

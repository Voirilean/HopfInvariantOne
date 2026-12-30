import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1FiberDecomp

/-!
# `E_1`-Page Identification for `emPathDGA n`

Constructs the linear isomorphism
`e1Equiv n p q : filtPage (emPathDGA n) 1 p q ≃ₗ[ZMod 2] NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p`
and proves the edge compatibility identities `e1Equiv_zero` and `e1Equiv_mul_base`, together with
the canonical `cellAssemble` representative lemma `exists_cellAssemble_rep`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Ident

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1FiberDecomp

/-! ### Part 1: Relative cohomology helpers and `e1Equiv` -/

/-- The relative Künneth isomorphism `H^q(K(ℤ₂, n)) ≃ₗ H^{p+q}(Δ^p × K(ℤ₂, n), ∂Δ^p × K(ℤ₂, n))`. -/
noncomputable def relProdCupEquiv (n p q : ℕ) :
    SimpCohomology (emSimpSet n) q ≃ₗ[ZMod 2] RelProdCohom (emSimpSet n) p (p + q) :=
  LinearEquiv.ofBijective (relProdCupCohom (emSimpSet n) p q)
    (relProdCupCohom_bijective (emSimpSet n) p q)

lemma simpToCohomologyClass_surj (S : SimpSet) (q : ℕ) (v : SimpCohomology S q) :
    ∃ ψ : LinearMap.ker (simpCoboundary S q), simpToCohomologyClass S q ψ = v := by
  cases q with
  | zero => exact ⟨v, rfl⟩
  | succ q => exact Submodule.Quotient.mk_surjective _ v

private lemma eqRec_symm_cancel {F : SimpSet} {p a b : ℕ} (h : a = b)
    (w : RelProdCochain F p a) :
    (h.symm ▸ (h ▸ w) : RelProdCochain F p a) = w := by
  subst h; rfl

private lemma relProdToCohomClass_eq_zero_of_exists {F : SimpSet} {p k : ℕ}
    (c : LinearMap.ker (relProdCoboundary F p k))
    (h0 : k = 0 → c = 0)
    (hsucc : ∀ m (hm : m + 1 = k), ∃ η : RelProdCochain F p m,
      relProdCoboundary F p m η = hm.symm ▸ c.1) :
    relProdToCohomClass F p k c = 0 := by
  cases k with
  | zero => exact h0 rfl
  | succ m =>
    change Submodule.Quotient.mk c = 0
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨η, hη⟩ := hsucc m rfl
    exact ⟨η, Subtype.ext hη⟩

private lemma exists_coboundary_of_relProdToCohomClass_eq_zero {F : SimpSet} {p k : ℕ}
    (c : LinearMap.ker (relProdCoboundary F p k))
    (hc : relProdToCohomClass F p k c = 0) :
    (k = 0 → c = 0) ∧ ∀ m (hm : m + 1 = k), ∃ η : RelProdCochain F p m,
      relProdCoboundary F p m η = hm.symm ▸ c.1 := by
  cases k with
  | zero => exact ⟨fun _ => hc, fun _ hm => by omega⟩
  | succ m =>
    refine ⟨fun h => by omega, fun m' hm => ?_⟩
    have hmeq : m' = m := by omega
    subst hmeq
    change Submodule.Quotient.mk c = 0 at hc
    rw [Submodule.Quotient.mk_eq_zero] at hc
    rcases hc with ⟨η, hη⟩
    exact ⟨η, congrArg Subtype.val hη⟩

/-- Pullback of a `Z_1^{p, q}` cocycle to a relative cocycle over `τ`. -/
def cellPullbackKer (n p q : ℕ) (τ : (emSimpSet (n + 1)).obj p) :
    filtZ (emPathDGA n) 1 p q →ₗ[ZMod 2] LinearMap.ker (relProdCoboundary (emSimpSet n) p (p + q)) where
  toFun x :=
    ⟨cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩,
     LinearMap.mem_ker.mpr (by
       rw [cellPullback_coboundary]
       exact cellPullback_eq_zero_of_succ_filt n p τ (p + q + 1) _ x.2.2)⟩
  map_add' x y := Subtype.ext (by
    change cellPullback n p τ (p + q) (⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩) =
      cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩ + cellPullback n p τ (p + q) ⟨y.1, y.2.1⟩
    exact map_add _ _ _)
  map_smul' r x := Subtype.ext (by
    change cellPullback n p τ (p + q) (r • ⟨x.1, x.2.1⟩) = r • cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩
    exact map_smul _ _ _)

/-- Cocycle-level evaluation `Z_1^{p, q} → NormSimpCochainV B (H^q(F)) p`. -/
noncomputable def e1EvalZ (n p q : ℕ) :
    filtZ (emPathDGA n) 1 p q →ₗ[ZMod 2]
      NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p where
  toFun x :=
    ⟨fun τ => (relProdCupEquiv n p q).symm
        (relProdToCohomClass (emSimpSet n) p (p + q) (cellPullbackKer n p q τ x)),
     fun τ hdeg => by
       dsimp only
       have h0 : cellPullbackKer n p q τ x = 0 := by
         apply Subtype.ext
         change cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩ = 0
         exact cellPullback_eq_zero_of_deg n p τ (p + q) hdeg _
       rw [h0, map_zero, map_zero]⟩
  map_add' _ _ := by apply Subtype.ext; funext τ; simp [map_add]
  map_smul' _ _ := by apply Subtype.ext; funext τ; simp [map_smul]

private lemma cellPullback_cast {n p m₁ m₂ : ℕ} (h : m₁ = m₂)
    (τ : (emSimpSet (n + 1)).obj p) (φ : skelFilt (emPathProj n) p m₁) :
    cellPullback n p τ m₂ ⟨cochainCastDGA (emPathDGA n) h φ.1,
      cochainCastDGA_mem_filt (emPathDGA n) h φ.2⟩ =
      h ▸ cellPullback n p τ m₁ φ := by
  subst h; rfl

private lemma e1EvalZ_eq_zero_of_denom (n p q : ℕ) (x : filtZ (emPathDGA n) 1 p q)
    (hx : x ∈ filtDenom (emPathDGA n) 1 p q) :
    e1EvalZ n p q x = 0 := by
  apply Subtype.ext; funext τ
  dsimp only [e1EvalZ, LinearMap.coe_mk, AddHom.coe_mk]
  change (relProdCupEquiv n p q).symm
    (relProdToCohomClass (emSimpSet n) p (p + q) (cellPullbackKer n p q τ x)) = 0
  rw [LinearEquiv.map_eq_zero_iff]
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
  change u + v = x.1 at huv
  refine relProdToCohomClass_eq_zero_of_exists (cellPullbackKer n p q τ x) ?_ ?_
  · intro h0
    apply Subtype.ext
    change cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩ = 0
    have hv0 : v = 0 := hv.2.1 h0
    have hxu : x.1 ∈ skelFilt (emPathProj n) (p + 1) (p + q) := by
      rw [← huv, hv0, add_zero]; exact hu
    exact cellPullback_eq_zero_of_succ_filt n p τ (p + q) ⟨x.1, x.2.1⟩ hxu
  · intro m hm
    obtain ⟨z, hz, hdz⟩ := hv.2.2 m hm
    refine ⟨cellPullback n p τ m ⟨z, hz⟩, ?_⟩
    rw [cellPullback_coboundary]
    have hcast := cellPullback_cast hm τ
      ⟨(emPathDGA n).d m z, (emPathDGA n).d_filt p m z hz⟩
    have hcv : cellPullback n p τ (p + q) ⟨v, hv.1⟩ =
        hm ▸ cellPullback n p τ (m + 1) ⟨(emPathDGA n).d m z, (emPathDGA n).d_filt p m z hz⟩ := by
      have : (⟨v, hv.1⟩ : skelFilt (emPathProj n) p (p + q)) =
          ⟨cochainCastDGA (emPathDGA n) hm ((emPathDGA n).d m z),
           cochainCastDGA_mem_filt (emPathDGA n) hm ((emPathDGA n).d_filt p m z hz)⟩ :=
        Subtype.ext hdz.symm
      rw [this]; exact hcast
    have hcu : cellPullback n p τ (p + q) ⟨u, filt_mono (emPathDGA n) (Nat.le_succ p) _ hu⟩ = 0 :=
      cellPullback_eq_zero_of_succ_filt n p τ (p + q) _ hu
    have hcx : cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩ = cellPullback n p τ (p + q) ⟨v, hv.1⟩ := by
      have hxsum : (⟨x.1, x.2.1⟩ : skelFilt (emPathProj n) p (p + q)) =
          ⟨u, filt_mono (emPathDGA n) (Nat.le_succ p) _ hu⟩ + ⟨v, hv.1⟩ :=
        Subtype.ext huv.symm
      rw [hxsum, map_add, hcu, zero_add]
    change cellPullback n p τ (m + 1) ⟨(emPathDGA n).d m z, (emPathDGA n).d_filt p m z hz⟩ =
      hm.symm ▸ cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩
    rw [hcx, hcv, eqRec_symm_cancel]

/-- Induced evaluation map on `E_1^{p, q}`. -/
noncomputable def e1Eval (n p q : ℕ) :
    filtPage (emPathDGA n) 1 p q →ₗ[ZMod 2]
      NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p :=
  Submodule.liftQ (filtDenom (emPathDGA n) 1 p q) (e1EvalZ n p q)
    (fun x hx => e1EvalZ_eq_zero_of_denom n p q x hx)

lemma e1Eval_injective (n p q : ℕ) : Function.Injective (e1Eval n p q) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine Submodule.Quotient.induction_on _ y (fun x hx => ?_) hy
  change Submodule.Quotient.mk (p := filtDenom (emPathDGA n) 1 p q) x = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have hzero : ∀ τ, relProdToCohomClass (emSimpSet n) p (p + q) (cellPullbackKer n p q τ x) = 0 := by
    intro τ
    have hτ := congrArg (fun c : NormSimpCochainV _ _ p => c.1 τ) hx
    change (relProdCupEquiv n p q).symm
      (relProdToCohomClass (emSimpSet n) p (p + q) (cellPullbackKer n p q τ x)) = 0 at hτ
    exact (LinearEquiv.map_eq_zero_iff _).mp hτ
  rcases eq_or_ne (p + q) 0 with h0 | hne
  · apply Submodule.mem_sup_left
    apply mem_succ_filt_of_cellPullback_eq_zero n p (p + q) ⟨x.1, x.2.1⟩
    intro τ
    exact congrArg Subtype.val ((exists_coboundary_of_relProdToCohomClass_eq_zero _ (hzero τ)).1 h0)
  · obtain ⟨m, hm0⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hm : m + 1 = p + q := hm0.symm
    have hEx : ∀ τ, ∃ η : RelProdCochain (emSimpSet n) p m,
        relProdCoboundary (emSimpSet n) p m η = hm.symm ▸ (cellPullbackKer n p q τ x).1 :=
      fun τ => (exists_coboundary_of_relProdToCohomClass_eq_zero _ (hzero τ)).2 m hm
    let η : (emSimpSet (n + 1)).obj p → RelProdCochain (emSimpSet n) p m :=
      fun τ => if IsDegenerate (emSimpSet (n + 1)) τ then 0 else (hEx τ).choose
    have hη_deg : ∀ τ, IsDegenerate (emSimpSet (n + 1)) τ → η τ = 0 :=
      fun τ hdeg => if_pos hdeg
    have hη_cob : ∀ τ, relProdCoboundary (emSimpSet n) p m (η τ) =
        hm.symm ▸ (cellPullbackKer n p q τ x).1 := by
      intro τ
      by_cases hdeg : IsDegenerate (emSimpSet (n + 1)) τ
      · rw [hη_deg τ hdeg, map_zero]
        have hcp : (cellPullbackKer n p q τ x).1 = 0 :=
          cellPullback_eq_zero_of_deg n p τ (p + q) hdeg _
        rw [hcp]
        have h0cast : ∀ {a b : ℕ} (hab : a = b),
            (hab ▸ (0 : RelProdCochain (emSimpSet n) p a) : RelProdCochain (emSimpSet n) p b) = 0 := by
          rintro a _ rfl; rfl
        exact (h0cast hm.symm).symm
      · dsimp only [η]; rw [if_neg hdeg]; exact (hEx τ).choose_spec
    let z : skelFilt (emPathProj n) p m := cellAssemble n p m η
    let v : (emPathDGA n).cochain (p + q) :=
      cochainCastDGA (emPathDGA n) hm ((emPathDGA n).d m z.1)
    have hv_filt : v ∈ (emPathDGA n).filt p (p + q) :=
      cochainCastDGA_mem_filt (emPathDGA n) hm ((emPathDGA n).d_filt p m z.1 z.2)
    have hv_B : v ∈ filtB (emPathDGA n) 1 p q := by
      refine ⟨hv_filt, fun h => by omega, fun m' hm' => ?_⟩
      have hmeq : m' = m := by omega
      subst hmeq
      exact ⟨z.1, z.2, rfl⟩
    let u : (emPathDGA n).cochain (p + q) := x.1 - v
    have hu_filt : u ∈ (emPathDGA n).filt (p + 1) (p + q) := by
      apply mem_succ_filt_of_cellPullback_eq_zero n p (p + q)
        ⟨u, ((emPathDGA n).filt p (p + q)).sub_mem x.2.1 hv_filt⟩
      intro τ
      have hsub : (⟨u, _⟩ : skelFilt (emPathProj n) p (p + q)) = ⟨x.1, x.2.1⟩ - ⟨v, hv_filt⟩ := rfl
      rw [hsub, map_sub]
      have hcv : cellPullback n p τ (p + q) ⟨v, hv_filt⟩ =
          cellPullback n p τ (p + q) ⟨x.1, x.2.1⟩ := by
        have h1 := cellPullback_cast hm τ ⟨(emPathDGA n).d m z.1, (emPathDGA n).d_filt p m z.1 z.2⟩
        have h2 : cellPullback n p τ (m + 1) ⟨(emPathDGA n).d m z.1, (emPathDGA n).d_filt p m z.1 z.2⟩ =
            hm.symm ▸ (cellPullbackKer n p q τ x).1 := by
          change cellPullback n p τ (m + 1) ⟨simpCoboundary (emPathSimpSet n) m z.1, _⟩ = _
          rw [← cellPullback_coboundary, cellPullback_cellAssemble n p m η hη_deg τ, hη_cob τ]
        change cellPullback n p τ (p + q) ⟨cochainCastDGA (emPathDGA n) hm ((emPathDGA n).d m z.1), _⟩ = _
        rw [h1, h2]
        exact eqRec_symm_cancel hm.symm (cellPullbackKer n p q τ x).1
      rw [hcv, sub_self]
    exact Submodule.mem_sup.mpr ⟨u, hu_filt, v, hv_B, sub_add_cancel x.1 v⟩

/-- Assemble a `Z_1^{p, q}` cocycle from a family of fiber cocycles `ψ`. -/
noncomputable def assembleE1Cocycle (n p q : ℕ)
    (ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q)) :
    filtZ (emPathDGA n) 1 p q :=
  let g : (emSimpSet (n + 1)).obj p → RelProdCochain (emSimpSet n) p (p + q) :=
    fun τ => if IsDegenerate (emSimpSet (n + 1)) τ then 0 else relProdCup (emSimpSet n) p q (ψ τ).1
  let u := cellAssemble n p (p + q) g
  ⟨u.1, u.2, by
    apply mem_succ_filt_of_cellPullback_eq_zero n p (p + q + 1)
      ⟨(emPathDGA n).d (p + q) u.1, (emPathDGA n).d_filt p (p + q) u.1 u.2⟩
    intro τ
    change cellPullback n p τ (p + q + 1) ⟨simpCoboundary (emPathSimpSet n) (p + q) u.1, _⟩ = 0
    rw [← cellPullback_coboundary,
      cellPullback_cellAssemble n p (p + q) g (fun τ' hdeg => if_pos hdeg) τ]
    dsimp only [g]
    split_ifs with hdeg
    · exact map_zero _
    · rw [relProdCup_coboundary, LinearMap.mem_ker.mp (ψ τ).2, map_zero]⟩

lemma e1EvalZ_assembleE1Cocycle (n p q : ℕ)
    (ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q))
    (τ : (emSimpSet (n + 1)).obj p) (hnd : ¬ IsDegenerate (emSimpSet (n + 1)) τ) :
    (e1EvalZ n p q (assembleE1Cocycle n p q ψ)).1 τ =
      simpToCohomologyClass (emSimpSet n) q (ψ τ) := by
  dsimp only [e1EvalZ, LinearMap.coe_mk, AddHom.coe_mk]
  apply (relProdCupEquiv n p q).injective
  rw [LinearEquiv.apply_symm_apply]
  change relProdToCohomClass (emSimpSet n) p (p + q)
      (cellPullbackKer n p q τ (assembleE1Cocycle n p q ψ)) =
    relProdCupCohom (emSimpSet n) p q (simpToCohomologyClass (emSimpSet n) q (ψ τ))
  rw [relProdCupCohom_toClass]
  congr 1; apply Subtype.ext
  let g : (emSimpSet (n + 1)).obj p → RelProdCochain (emSimpSet n) p (p + q) :=
    fun τ' => if IsDegenerate (emSimpSet (n + 1)) τ' then 0 else relProdCup (emSimpSet n) p q (ψ τ').1
  change cellPullback n p τ (p + q) (cellAssemble n p (p + q) g) =
    relProdCup (emSimpSet n) p q (ψ τ).1
  rw [cellPullback_cellAssemble n p (p + q) g (fun _ hdeg => if_pos hdeg) τ]
  dsimp only [g]; rw [if_neg hnd]

lemma e1Eval_surjective (n p q : ℕ) : Function.Surjective (e1Eval n p q) := by
  intro c
  let ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q) :=
    fun τ => (simpToCohomologyClass_surj (emSimpSet n) q (c.1 τ)).choose
  have hψ : ∀ τ, simpToCohomologyClass (emSimpSet n) q (ψ τ) = c.1 τ :=
    fun τ => (simpToCohomologyClass_surj (emSimpSet n) q (c.1 τ)).choose_spec
  refine ⟨mkFiltPage (emPathDGA n) 1 p q (assembleE1Cocycle n p q ψ), ?_⟩
  apply Subtype.ext; funext τ
  by_cases hdeg : IsDegenerate (emSimpSet (n + 1)) τ
  · rw [(e1Eval n p q _).2 τ hdeg, c.2 τ hdeg]
  · exact (e1EvalZ_assembleE1Cocycle n p q ψ τ hdeg).trans (hψ τ)

/-- The `E_1`-page linear equivalence `E_1^{p, q} ≃ₗ NormSimpCochainV B (H^q(F)) p`. -/
noncomputable def e1Equiv (n p q : ℕ) :
    filtPage (emPathDGA n) 1 p q ≃ₗ[ZMod 2]
      NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p :=
  LinearEquiv.ofBijective (e1Eval n p q) ⟨e1Eval_injective n p q, e1Eval_surjective n p q⟩

/-- Every `E_1^{p, q}` class is represented by an `assembleE1Cocycle` for cocycle reps of its image. -/
lemma exists_cellAssemble_rep (n p q : ℕ) (x : filtPage (emPathDGA n) 1 p q) :
    ∃ ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q),
      (∀ τ, simpToCohomologyClass (emSimpSet n) q (ψ τ) = (e1Equiv n p q x).1 τ) ∧
      x = mkFiltPage (emPathDGA n) 1 p q (assembleE1Cocycle n p q ψ) := by
  let ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q) :=
    fun τ => (simpToCohomologyClass_surj (emSimpSet n) q ((e1Equiv n p q x).1 τ)).choose
  have hψ : ∀ τ, simpToCohomologyClass (emSimpSet n) q (ψ τ) = (e1Equiv n p q x).1 τ :=
    fun τ => (simpToCohomologyClass_surj (emSimpSet n) q ((e1Equiv n p q x).1 τ)).choose_spec
  refine ⟨ψ, hψ, (e1Equiv n p q).injective ?_⟩
  apply Subtype.ext; funext τ
  by_cases hdeg : IsDegenerate (emSimpSet (n + 1)) τ
  · rw [(e1Equiv n p q x).2 τ hdeg, (e1Equiv n p q _).2 τ hdeg]
  · exact (hψ τ).symm.trans (e1EvalZ_assembleE1Cocycle n p q ψ τ hdeg).symm

/-! ### Part 2: `e1Equiv_zero` and `e1Equiv_mul_base` -/

private lemma fiberIncl_back_zero_eq {n q : ℕ} (x : SimpCochain (emPathSimpSet n) (0 + q))
    (f : (emSimpSet n).obj (0 + q)) :
    x ((emPathFiberIncl n).toFun (0 + q) f) =
      (cochainCastDGA (emPathDGA n) (Nat.zero_add q) x)
        ((emPathFiberIncl n).toFun q ((emSimpSet n).map (backSimplexHom 0 q) f)) := by
  have hback : (emPathFiberIncl n).toFun q ((emSimpSet n).map (backSimplexHom 0 q) f) =
      (emPathSimpSet n).map (backSimplexHom 0 q) ((emPathFiberIncl n).toFun (0 + q) f) :=
    ((emPathFiberIncl n).naturality (backSimplexHom 0 q) f).symm
  rw [hback]
  have hgen : ∀ (m : ℕ) (hm : m = q) (u : SimpCochain (emPathSimpSet n) m)
      (e : (emPathSimpSet n).obj m) (β : SimplexCategory.mk q ⟶ SimplexCategory.mk m),
      (∀ i : Fin (q + 1), (β.toOrderHom i).1 = i.1) →
      u e = (hm ▸ u) ((emPathSimpSet n).map β e) := by
    rintro m rfl u e β hβ
    have hβid : β = 𝟙 (SimplexCategory.mk m) := by
      apply SimplexCategory.Hom.ext; ext i; exact hβ i
    rw [hβid, (emPathSimpSet n).map_id]
  exact hgen (0 + q) (Nat.zero_add q) x ((emPathFiberIncl n).toFun (0 + q) f)
    (backSimplexHom 0 q) (fun i => Nat.zero_add i.1)

theorem e1Equiv_zero {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (x : filtZ (emPathDGA n) 2 0 q) :
    (e1Equiv n 0 q (mkFiltPage (emPathDGA n) 1 0 q (filtZ2ToZ1 (emPathDGA n) 0 q x))).1
      (emZeroSimplex n) =
      simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x) := by
  apply (relProdCupEquiv n 0 q).injective
  have hL : relProdCupEquiv n 0 q
      ((e1Equiv n 0 q (mkFiltPage (emPathDGA n) 1 0 q (filtZ2ToZ1 (emPathDGA n) 0 q x))).1
        (emZeroSimplex n)) =
      relProdToCohomClass (emSimpSet n) 0 (0 + q)
        (cellPullbackKer n 0 q (emZeroSimplex n) (filtZ2ToZ1 (emPathDGA n) 0 q x)) :=
    (relProdCupEquiv n 0 q).apply_symm_apply _
  rw [hL]
  change relProdToCohomClass (emSimpSet n) 0 (0 + q)
      (cellPullbackKer n 0 q (emZeroSimplex n) (filtZ2ToZ1 (emPathDGA n) 0 q x)) =
    relProdCupCohom (emSimpSet n) 0 q (simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x))
  rw [relProdCupCohom_toClass]
  congr 1; apply Subtype.ext; apply Subtype.ext; ext ⟨α, f⟩
  have hconst : ∀ a b : Fin (0 + q + 1), α.toOrderHom a = α.toOrderHom b := by
    intro a b
    have ha := (α.toOrderHom a).isLt; have hb := (α.toOrderHom b).isLt
    simp only [SimplexCategory.len_mk] at ha hb
    exact Fin.ext (by omega)
  have hcone : (emPathSimpSet n).map α (emConeSec n 0 (emZeroSimplex n)) =
      zeroEMPathCochain n (0 + q) :=
    emPath_map_const_eq_zero hn α hconst _
  have htriv : (cellTrivMap n 0 (emZeroSimplex n)).toFun (0 + q) (α, f) =
      (emPathFiberIncl n).toFun (0 + q) f := by
    dsimp only [cellTrivMap]
    rw [hcone, emPathAdd_zero_left]
  have hfront : frontSimplexHom 0 q ≫ α = 𝟙 (SimplexCategory.mk 0) := by
    apply SimplexCategory.Hom.ext; ext i
    have h1 := ((frontSimplexHom 0 q ≫ α).toOrderHom i).isLt
    have h2 := i.isLt
    simp only [SimplexCategory.len_mk] at h1 h2
    change ((frontSimplexHom 0 q ≫ α).toOrderHom i).1 = i.1; omega
  change x.1 ((cellTrivMap n 0 (emZeroSimplex n)).toFun (0 + q) (α, f)) =
    (relProdCup (emSimpSet n) 0 q (e2FiberRestrZ n q x).1).1 (α, f)
  rw [htriv, relProdCup_apply, if_pos hfront]
  exact fiberIncl_back_zero_eq x.1 f

private lemma deg_of_end_ne_id {S : SimpSet} {p : ℕ}
    (γ : SimplexCategory.mk p ⟶ SimplexCategory.mk p)
    (hne : γ ≠ 𝟙 (SimplexCategory.mk p)) (τ : S.obj p) :
    IsDegenerate S (S.map γ τ) := by
  have hnotinj : ¬ Function.Injective γ.toOrderHom := by
    intro hinj
    apply hne
    have hstrict : StrictMono γ.toOrderHom := γ.toOrderHom.monotone.strictMono_of_injective hinj
    apply SimplexCategory.Hom.ext; ext i
    change (γ.toOrderHom i).1 = i.1
    have hge : ∀ a : Fin (p + 1), a.1 ≤ (γ.toOrderHom a).1 := by
      intro a
      induction a using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (γ.toOrderHom j.castSucc).1 < (γ.toOrderHom j.succ).1 :=
          hstrict (Fin.castSucc_lt_succ j)
        simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢
        omega
    have hle : ∀ a : Fin (p + 1), (γ.toOrderHom a).1 ≤ a.1 := by
      intro a
      induction a using Fin.reverseInduction with
      | last =>
        have hlt := (γ.toOrderHom (Fin.last p)).isLt
        simp only [SimplexCategory.len_mk] at hlt
        change (γ.toOrderHom (Fin.last p)).1 ≤ p
        omega
      | cast j ih =>
        have hlt : (γ.toOrderHom j.castSucc).1 < (γ.toOrderHom j.succ).1 :=
          hstrict (Fin.castSucc_lt_succ j)
        simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢
        omega
    exact le_antisymm (hle i) (hge i)
  obtain ⟨r, β, ι, hr, hβ_surj, hι_inj, hfac⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor.epi_mono_factor γ
  have hrlt : r < p := by
    by_contra hge
    have hreq : r = p := by omega
    subst hreq
    have hβ_inj : Function.Injective β.toOrderHom := Finite.injective_iff_surjective.mpr hβ_surj
    exact hnotinj (by rw [← hfac]; exact hι_inj.comp hβ_inj)
  exact ⟨r, β, S.map ι τ, hrlt, by rw [← S.map_comp, hfac]⟩

private lemma filtZ2Mul_base_apply {n p q : ℕ}
    (b : LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) p))
    (x : filtZ (emPathDGA n) 2 0 q) (e : (emPathSimpSet n).obj (p + q)) :
    cochainCastDGA (emPathDGA n) (by omega : (p + 0) + (0 + q) = p + q)
        (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).1 e =
      b.1.1 ((emPathProj n).toFun p ((emPathSimpSet n).map (frontSimplexHom p q) e)) *
        (cochainCastDGA (emPathDGA n) (Nat.zero_add q) x.1)
          ((emPathSimpSet n).map (backSimplexHom p q) e) := by
  have hgen : ∀ (m₁ m₂ : ℕ) (h1 : m₁ = p) (h2 : m₂ = q) (h12 : m₁ + m₂ = p + q)
      (u : SimpCochain (emPathSimpSet n) m₁) (v : SimpCochain (emPathSimpSet n) m₂),
      (cochainCastDGA (emPathDGA n) h12 (simpCupCochain (emPathSimpSet n) m₁ m₂ u v)) e =
        (cochainCastDGA (emPathDGA n) h1 u) ((emPathSimpSet n).map (frontSimplexHom p q) e) *
        (cochainCastDGA (emPathDGA n) h2 v) ((emPathSimpSet n).map (backSimplexHom p q) e) := by
    rintro _ _ rfl rfl _ u v; rfl
  have hcomp : ∀ {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃)
      (u : (emPathDGA n).cochain m₁),
      cochainCastDGA (emPathDGA n) h2 (cochainCastDGA (emPathDGA n) h1 u) =
        cochainCastDGA (emPathDGA n) (h1.trans h2) u := by
    rintro _ _ _ rfl rfl _; rfl
  change (cochainCastDGA (emPathDGA n) (by omega : (p + 0) + (0 + q) = p + q)
    (cochainCastDGA (emPathDGA n) (by omega : (p + 0) + (0 + q) = (p + 0) + (0 + q))
      (simpCupCochain (emPathSimpSet n) (p + 0) (0 + q) (e2EdgeBaseNormZ n p b).1 x.1))) e = _
  rw [hcomp]
  exact hgen (p + 0) (0 + q) rfl (Nat.zero_add q) _ (e2EdgeBaseNormZ n p b).1 x.1

theorem e1Equiv_mul_base {n : ℕ} (hn : 1 ≤ n) (p q : ℕ)
    (b : LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) p))
    (x : filtZ (emPathDGA n) 2 0 q) :
    e1Equiv n p q
      (mkFiltPage (emPathDGA n) 1 p q
        (filtZ2ToZ1 (emPathDGA n) p q
          ⟨cochainCastDGA (emPathDGA n) (by omega)
             (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).1,
           cochainCastDGA_mem_filt (emPathDGA n) _
             (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.1),
           by
             rw [d_cochainCastDGA]
             exact cochainCastDGA_mem_filt (emPathDGA n) _
               (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.2)⟩)) =
      normCochainSmulV b.1 (simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x)) := by
  apply Subtype.ext; funext τ
  apply (relProdCupEquiv n p q).injective
  let z : filtZ (emPathDGA n) 2 p q :=
    ⟨cochainCastDGA (emPathDGA n) (by omega)
       (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).1,
     cochainCastDGA_mem_filt (emPathDGA n) _
       (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.1),
     by
       rw [d_cochainCastDGA]
       exact cochainCastDGA_mem_filt (emPathDGA n) _
         (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.2)⟩
  have hL : relProdCupEquiv n p q
      ((e1Equiv n p q (mkFiltPage (emPathDGA n) 1 p q (filtZ2ToZ1 (emPathDGA n) p q z))).1 τ) =
      relProdToCohomClass (emSimpSet n) p (p + q)
        (cellPullbackKer n p q τ (filtZ2ToZ1 (emPathDGA n) p q z)) :=
    (relProdCupEquiv n p q).apply_symm_apply _
  change relProdCupEquiv n p q
      ((e1Equiv n p q (mkFiltPage (emPathDGA n) 1 p q (filtZ2ToZ1 (emPathDGA n) p q z))).1 τ) = _
  rw [hL]
  change relProdToCohomClass (emSimpSet n) p (p + q) (cellPullbackKer n p q τ _) =
    relProdCupCohom (emSimpSet n) p q
      (b.1.1 τ • simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x))
  rw [map_smul, relProdCupCohom_toClass, ← map_smul]
  congr 1; apply Subtype.ext; apply Subtype.ext; ext ⟨α, f⟩
  change cochainCastDGA (emPathDGA n) (by omega)
      (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).1
      ((cellTrivMap n p τ).toFun (p + q) (α, f)) =
    b.1.1 τ * (relProdCup (emSimpSet n) p q (e2FiberRestrZ n q x).1).1 (α, f)
  rw [filtZ2Mul_base_apply, relProdCup_apply]
  have hproj : (emPathProj n).toFun p
      ((emPathSimpSet n).map (frontSimplexHom p q) ((cellTrivMap n p τ).toFun (p + q) (α, f))) =
      (emSimpSet (n + 1)).map (frontSimplexHom p q ≫ α) τ := by
    rw [(emPathProj n).naturality, emPathProj_cellTrivMap, ← (emSimpSet (n + 1)).map_comp]
  rw [hproj]
  by_cases hfront : frontSimplexHom p q ≫ α = 𝟙 (SimplexCategory.mk p)
  · rw [if_pos hfront, hfront, (emSimpSet (n + 1)).map_id]
    congr 1
    have hconst := back_comp_const_of_front_eq_id α hfront
    have hback : (emPathSimpSet n).map (backSimplexHom p q)
        ((cellTrivMap n p τ).toFun (p + q) (α, f)) =
        (emPathFiberIncl n).toFun q ((emSimpSet n).map (backSimplexHom p q) f) := by
      dsimp only [cellTrivMap]
      rw [emPath_map_add, ← (emPathSimpSet n).map_comp,
        emPath_map_const_eq_zero hn (backSimplexHom p q ≫ α) hconst,
        emPathAdd_zero_left, (emPathFiberIncl n).naturality]
    rw [hback]; rfl
  · rw [if_neg hfront, mul_zero]
    rw [b.1.2 _ (deg_of_end_ne_id (frontSimplexHom p q ≫ α) hfront τ), zero_mul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Ident

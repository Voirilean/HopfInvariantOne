import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.FiberHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.SkelFactor
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-!
# Entry Point for `M10M_STEP23_EM16_KUDO_PATH_SSS_REL_TRANSG`

Proves `EMPathRelTransgStatement`: for every `n ≥ 1`, `emFiberHomeo n` identifies `emSpace n`
with the fiber `geomRealMap (emPathProj n) ⁻¹' {emPathBasePt n}`, and for every `q : ℕ` and
`x : SingCohomology (emSpace n) q`,
`IsFiltTransgressive n q (geomRealUnitCohom (emSimpSet n) q x)` holds if and only if
`∃ y, relCohomologyMap (geomRealMap (emPathProj n)) _ (q + 1) y = pairConnectingMap _ _ q ((emFiberHomeo n).symm* x)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.FiberHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.SkelFactor

private lemma emSimpSet_obj_zero_eq {n : ℕ} (hn : 1 ≤ n) (c : (emSimpSet n).obj 0) :
    c = zeroEMCocycle n 0 := by
  apply Subtype.ext; funext α
  apply c.2.1
  intro hinj
  have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hcard
  change n + 1 ≤ 0 + 1 at hcard
  omega

private lemma relSingCochain_unit_zero_eq_zero (n m : ℕ)
    (α : RelSingCochain (emSpace (n + 1)) ({emPathBasePt n} : Set (emSpace (n + 1))) m) :
    simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) m α.1 (zeroEMCocycle (n + 1) m) = 0 := by
  apply α.2
  rintro _ ⟨t, rfl⟩
  exact (emPathBasePt_eq_mk n m t).symm

private lemma pullback_fiberIncl_proj_eq_zero (n m : ℕ)
    (η : SimpCochain (emSimpSet (n + 1)) m) (hη : η (zeroEMCocycle (n + 1) m) = 0) :
    simpCochainPullback (emPathFiberIncl n) m (simpCochainPullback (emPathProj n) m η) = 0 := by
  ext c
  have hproj : (emPathProj n).toFun m ((emPathFiberIncl n).toFun m c) = zeroEMCocycle (n + 1) m :=
    Subtype.ext (funext fun γ => c.2.2 γ)
  change η ((emPathProj n).toFun m ((emPathFiberIncl n).toFun m c)) = 0
  rw [hproj, hη]

/-- Extract a simplicial cochain witnessing `relCohomologyMap p* y = δ (iF⁻¹* x)` for `q ≥ 1`. -/
private lemma extract_simplicial_witness {n q : ℕ} (hq : 1 ≤ q)
    (x : SingCohomology (emSpace n) q)
    (y : RelSingCohomology (emSpace (n + 1)) ({emPathBasePt n} : Set (emSpace (n + 1))) (q + 1))
    (hrel : relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) (q + 1) y =
      pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) q
        (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) q x)) :
    ∃ (φ : SimpCochain (emPathSimpSet n) q)
      (ψ : SimpCochain (emSimpSet (n + 1)) (q + 1))
      (hres : simpCoboundary (emSimpSet n) q (simpCochainPullback (emPathFiberIncl n) q φ) = 0)
      (hψ : simpCoboundary (emSimpSet (n + 1)) (q + 1) ψ = 0),
      simpToCohomologyClass (emSimpSet n) q ⟨simpCochainPullback (emPathFiberIncl n) q φ, hres⟩ =
        geomRealUnitCohom (emSimpSet n) q x ∧
      simpToCohomologyClass (emSimpSet (n + 1)) (q + 1) ⟨ψ, hψ⟩ =
        geomRealUnitCohom (emSimpSet (n + 1)) (q + 1) (relToAbsMap _ _ (q + 1) y) ∧
      simpCoboundary (emPathSimpSet n) q φ = simpCochainPullback (emPathProj n) (q + 1) ψ ∧
      ψ (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  refine Submodule.Quotient.induction_on _ x (fun β => ?_) hrel
  refine Submodule.Quotient.induction_on _ y (fun α hrel => ?_)
  have hrel' : Submodule.Quotient.mk
      (⟨⟨cochainPullback (geomRealMap (emPathProj n)) (q' + 2) α.1.1, by
          intro σ hσ; apply α.1.2; rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩⟩, by
        apply Subtype.ext
        change coboundary _ (q' + 2) (cochainPullback (geomRealMap (emPathProj n)) (q' + 2) α.1.1) = 0
        have hα_coc : coboundary (emSpace (n + 1)) (q' + 2) α.1.1 = 0 := congrArg Subtype.val α.2
        rw [coboundary_pullback, hα_coc, map_zero]⟩ :
        LinearMap.ker (relCoboundary (GeomReal (emPathSimpSet n)) (emPathFiber n) (q' + 2))) =
      Submodule.Quotient.mk
        (pairConnectingCocycle (GeomReal (emPathSimpSet n)) (emPathFiber n) (q' + 1)
          ⟨cochainPullback ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) (q' + 1) β.1, by
            change coboundary _ (q' + 1) _ = 0; rw [coboundary_pullback, β.2, map_zero]⟩) := hrel
  rw [Submodule.Quotient.eq] at hrel'
  rcases hrel' with ⟨γ, hγ⟩
  have hγ_eq : coboundary (GeomReal (emPathSimpSet n)) (q' + 1) γ.1 =
      cochainPullback (geomRealMap (emPathProj n)) (q' + 2) α.1.1 -
        coboundary (GeomReal (emPathSimpSet n)) (q' + 1)
          (pairExtendCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) (q' + 1)
            (cochainPullback ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) (q' + 1) β.1)) :=
    congrArg (fun u => u.1.1) hγ
  let φ_top : SingCochain (GeomReal (emPathSimpSet n)) (q' + 1) :=
    pairExtendCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) (q' + 1)
      (cochainPullback ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) (q' + 1) β.1) + γ.1
  have hdφ_top : coboundary (GeomReal (emPathSimpSet n)) (q' + 1) φ_top =
      cochainPullback (geomRealMap (emPathProj n)) (q' + 2) α.1.1 := by
    simp only [φ_top, map_add, hγ_eq]; abel
  have hpull_top : cochainPullback (geomRealMap (emPathFiberIncl n)) (q' + 1) φ_top = β.1 := by
    rw [← subtypeIncl_comp_emFiberHomeo n]
    ext σ
    have hcomp : ((subtypeIncl (emPathFiber n)).comp (emFiberHomeo n : C(emSpace n, emPathFiber n))).comp σ =
        (subtypeIncl (emPathFiber n)).comp ((emFiberHomeo n : C(emSpace n, emPathFiber n)).comp σ) := by
      ext t; rfl
    change φ_top (((subtypeIncl (emPathFiber n)).comp (emFiberHomeo n : C(emSpace n, emPathFiber n))).comp σ) = β.1 σ
    rw [hcomp]
    have h1 : cochainPullback (subtypeIncl (emPathFiber n)) (q' + 1) φ_top =
        cochainPullback ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) (q' + 1) β.1 := by
      have hγ0 : cochainPullback (subtypeIncl (emPathFiber n)) (q' + 1) γ.1 = 0 :=
        (mem_relSingCochain_iff_pullback_eq_zero' (emPathFiber n) (q' + 1) γ.1).mp γ.2
      simp only [φ_top, map_add, pullback_pairExtendCochain, hγ0, add_zero]
    have h2 := congrFun h1 ((emFiberHomeo n : C(emSpace n, emPathFiber n)).comp σ)
    change φ_top ((subtypeIncl (emPathFiber n)).comp ((emFiberHomeo n : C(emSpace n, emPathFiber n)).comp σ)) =
      β.1 (((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)).comp ((emFiberHomeo n : C(emSpace n, emPathFiber n)).comp σ)) at h2
    rw [h2]
    exact congrArg β.1 (ContinuousMap.ext fun t => (emFiberHomeo n).symm_apply_apply (σ t))
  let φ : SimpCochain (emPathSimpSet n) (q' + 1) :=
    simpCochainPullback (geomRealUnit (emPathSimpSet n)) (q' + 1) φ_top
  let ψ : SimpCochain (emSimpSet (n + 1)) (q' + 2) :=
    simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) (q' + 2) α.1.1
  have hres_eq : simpCochainPullback (emPathFiberIncl n) (q' + 1) φ =
      simpCochainPullback (geomRealUnit (emSimpSet n)) (q' + 1) β.1 := by
    rw [← hpull_top]; rfl
  have hres : simpCoboundary (emSimpSet n) (q' + 1)
      (simpCochainPullback (emPathFiberIncl n) (q' + 1) φ) = 0 := by
    rw [hres_eq, simpCoboundary_pullback]; exact congrArg _ β.2
  have hψ : simpCoboundary (emSimpSet (n + 1)) (q' + 2) ψ = 0 := by
    change simpCoboundary (emSimpSet (n + 1)) (q' + 2)
      (simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) (q' + 2) α.1.1) = 0
    rw [simpCoboundary_pullback]; exact congrArg _ (congrArg Subtype.val α.2)
  have hdφ : simpCoboundary (emPathSimpSet n) (q' + 1) φ =
      simpCochainPullback (emPathProj n) (q' + 2) ψ := by
    change simpCoboundary (emPathSimpSet n) (q' + 1)
      (simpCochainPullback (geomRealUnit (emPathSimpSet n)) (q' + 1) φ_top) = _
    rw [simpCoboundary_pullback]
    change simpCochainPullback (geomRealUnit (emPathSimpSet n)) (q' + 2)
      (coboundary (GeomReal (emPathSimpSet n)) (q' + 1) φ_top) = _
    rw [hdφ_top]; rfl
  refine ⟨φ, ψ, hres, hψ, ?_, rfl, hdφ, relSingCochain_unit_zero_eq_zero n (q' + 2) α.1⟩
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext hres_eq

/-- Degree `q = 0` equivalence (both sides hold identically for `n ≥ 1`). -/
private lemma emPathRelTransg_zero {n : ℕ} (hn : 1 ≤ n) (x : SingCohomology (emSpace n) 0) :
    IsFiltTransgressive n 0 (geomRealUnitCohom (emSimpSet n) 0 x) ↔
      ∃ y : RelSingCohomology (emSpace (n + 1)) ({emPathBasePt n} : Set (emSpace (n + 1))) 1,
        relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) 1 y =
          pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) 0
            (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) 0 x) := by
  let c₀ : ZMod 2 := (geomRealUnitCohom (emSimpSet n) 0 x).1 (zeroEMCocycle n 0)
  have hL : IsFiltTransgressive n 0 (geomRealUnitCohom (emSimpSet n) 0 x) := by
    let φ : SimpCochain (emPathSimpSet n) 0 := fun _ => c₀
    have hres_eq : simpCochainPullback (emPathFiberIncl n) 0 φ =
        (geomRealUnitCohom (emSimpSet n) 0 x).1 := by
      ext c; rw [emSimpSet_obj_zero_eq hn c]; rfl
    have hres : simpCoboundary (emSimpSet n) 0 (simpCochainPullback (emPathFiberIncl n) 0 φ) = 0 := by
      rw [hres_eq]; exact (geomRealUnitCohom (emSimpSet n) 0 x).2
    refine ⟨φ, hres, Subtype.ext hres_eq, ?_⟩
    have hd0 : simpCoboundary (emPathSimpSet n) 0 φ = 0 := by
      ext σ; change ∑ _ : Fin 2, c₀ = 0
      rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero c₀
    rw [hd0]; exact Submodule.zero_mem _
  have hR : ∃ y : RelSingCohomology (emSpace (n + 1)) ({emPathBasePt n} : Set (emSpace (n + 1))) 1,
      relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) 1 y =
        pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) 0
          (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) 0 x) := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    have hx_eq : x = c₀ • cohomologyOne (emSpace n) := by
      apply (geomRealCohomIso (emSimpSet n) 0).1
      apply Subtype.ext; ext c
      rw [emSimpSet_obj_zero_eq hn c]
      change c₀ = c₀ * (1 : ZMod 2)
      rw [mul_one]
    have hxF : (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) 0 x).1 = fun _ => c₀ := by
      rw [hx_eq, map_smul]; ext σ; change c₀ * 1 = c₀; rw [mul_one]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let φ_const : SingCochain (GeomReal (emPathSimpSet n)) 0 := fun _ => c₀
    let γ : SingCochain (GeomReal (emPathSimpSet n)) 0 :=
      pairExtendCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) 0
        (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) 0 x).1 - φ_const
    have hγ : γ ∈ RelSingCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) 0 := by
      rw [mem_relSingCochain_iff_pullback_eq_zero']
      simp only [γ, map_sub, pullback_pairExtendCochain]
      rw [hxF]; ext σ; exact sub_self c₀
    refine ⟨⟨γ, hγ⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change coboundary _ 0 γ = coboundary _ 0 _
    simp only [γ, map_sub]
    have hd_const : coboundary (GeomReal (emPathSimpSet n)) 0 φ_const = 0 := by
      ext σ; change ∑ _ : Fin 2, c₀ = 0
      rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero c₀
    rw [hd_const, sub_zero]
  exact ⟨fun _ => hR, fun _ => hL⟩

/-- Degree `q ≥ 1` equivalence between `IsFiltTransgressive` and relative transgression. -/
private lemma emPathRelTransg_pos {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (x : SingCohomology (emSpace n) q) :
    IsFiltTransgressive n q (geomRealUnitCohom (emSimpSet n) q x) ↔
      ∃ y : RelSingCohomology (emSpace (n + 1)) ({emPathBasePt n} : Set (emSpace (n + 1))) (q + 1),
        relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) (q + 1) y =
          pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) q
            (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) q x) := by
  have hmax : max 2 (q + 1) = q + 1 := Nat.max_eq_right (by omega)
  constructor
  · rintro ⟨φ, hres, hcls, hfilt⟩
    rw [hmax] at hfilt
    have hdφ_coc : simpCoboundary (emPathSimpSet n) (q + 1)
        (simpCoboundary (emPathSimpSet n) q φ) = 0 :=
      LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emPathSimpSet n) q) φ
    obtain ⟨ψ, hψ_coc, hψ_pull, hψ_zero⟩ :=
      skelFilt_cocycle_factors hn (simpCoboundary (emPathSimpSet n) q φ) hdφ_coc hfilt
    obtain ⟨y_abs, hy_abs⟩ := (geomRealCohomIso (emSimpSet (n + 1)) (q + 1)).2
      (simpToCohomologyClass (emSimpSet (n + 1)) (q + 1) ⟨ψ, hψ_coc⟩)
    obtain ⟨y, hy⟩ := relToAbsMap_singleton_surjective (emPathBasePt n) q y_abs
    obtain ⟨x', hx'⟩ := pairConnectingMap_pathEM_surjective n q
      (relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) (q + 1) y)
    obtain ⟨φ', ψ', hres', hψ'_coc, hcls', hψ'_cls, hdφ', hψ'_zero⟩ :=
      extract_simplicial_witness hq x' y hx'.symm
    have hψ_eq : simpToCohomologyClass (emSimpSet (n + 1)) (q + 1) ⟨ψ', hψ'_coc⟩ =
        simpToCohomologyClass (emSimpSet (n + 1)) (q + 1) ⟨ψ, hψ_coc⟩ := by
      rw [hψ'_cls, hy, hy_abs]
    have hdiff_mem : (⟨ψ', hψ'_coc⟩ - ⟨ψ, hψ_coc⟩ :
        LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) (q + 1))) ∈
        LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) q) :=
      (Submodule.Quotient.eq _).mp hψ_eq
    rcases hdiff_mem with ⟨η, hη⟩
    have hη_eq : simpCoboundary (emSimpSet (n + 1)) q η = ψ' - ψ := congrArg Subtype.val hη
    have hη_zero : simpCoboundary (emSimpSet (n + 1)) q η (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
      rw [hη_eq]; change ψ' (zeroEMCocycle (n + 1) (q + 1)) - ψ (zeroEMCocycle (n + 1) (q + 1)) = 0
      rw [hψ'_zero, hψ_zero, sub_self]
    obtain ⟨η', hdη', hη'_zero⟩ := adjust_coboundary_zero hq η hη_zero
    let Δ : SimpCochain (emPathSimpSet n) q :=
      φ' - φ - simpCochainPullback (emPathProj n) q η'
    have hΔ_coc : simpCoboundary (emPathSimpSet n) q Δ = 0 := by
      simp only [Δ, map_sub, hdφ', ← hψ_pull, simpCoboundary_pullback, hdη', hη_eq]
      rw [← map_sub]; exact sub_self _
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hΔ_cls : simpToCohomologyClass (emPathSimpSet n) (q' + 1) ⟨Δ, hΔ_coc⟩ = 0 :=
      simpCohomology_pathEM_eq_zero n q' _
    have hiΔ : simpCohomologyMap (emPathFiberIncl n) (q' + 1)
        (simpToCohomologyClass (emPathSimpSet n) (q' + 1) ⟨Δ, hΔ_coc⟩) = 0 := by
      rw [hΔ_cls, map_zero]
    have hres_Δ : simpCochainPullback (emPathFiberIncl n) (q' + 1) Δ =
        simpCochainPullback (emPathFiberIncl n) (q' + 1) φ' -
          simpCochainPullback (emPathFiberIncl n) (q' + 1) φ := by
      simp only [Δ, map_sub, pullback_fiberIncl_proj_eq_zero n (q' + 1) η' hη'_zero, sub_zero]
    have hsub_cls : geomRealUnitCohom (emSimpSet n) (q' + 1) x' -
        geomRealUnitCohom (emSimpSet n) (q' + 1) x = 0 := by
      rw [← hcls', ← hcls, ← map_sub]
      convert hiΔ using 1
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext hres_Δ.symm
    have hx_eq : x' = x := (geomRealCohomIso (emSimpSet n) (q' + 1)).1 (sub_eq_zero.mp hsub_cls)
    rw [hx_eq] at hx'
    exact ⟨y, hx'.symm⟩
  · rintro ⟨y, hrel⟩
    obtain ⟨φ_sing, ψ_sing, hres_sing, hψ_coc, hcls_sing, _, hdφ_sing, hψ_zero⟩ :=
      extract_simplicial_witness hq x y hrel
    obtain ⟨z_norm, hz_norm⟩ := (normSimpCohomIso (emSimpSet (n + 1)) (q + 1)).2
      (simpToCohomologyClass (emSimpSet (n + 1)) (q + 1) ⟨ψ_sing, hψ_coc⟩)
    obtain ⟨⟨ψ_norm, hψ_norm_coc⟩, rfl⟩ : ∃ c, Submodule.Quotient.mk c = z_norm :=
      Submodule.Quotient.mk_surjective _ z_norm
    have hdiff_mem : (⟨ψ_norm.1, congrArg Subtype.val hψ_norm_coc⟩ - ⟨ψ_sing, hψ_coc⟩ :
        LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) (q + 1))) ∈
        LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) q) :=
      (Submodule.Quotient.eq _).mp hz_norm
    rcases hdiff_mem with ⟨η, hη⟩
    have hη_eq : simpCoboundary (emSimpSet (n + 1)) q η = ψ_norm.1 - ψ_sing :=
      congrArg Subtype.val hη
    have hψ_norm_zero : ψ_norm.1 (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
      apply ψ_norm.2
      let c0 : SimplexCategory.mk (q + 1) ⟶ SimplexCategory.mk 0 :=
        SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      exact ⟨0, c0, zeroEMCocycle (n + 1) 0, Nat.zero_lt_succ q, rfl⟩
    have hη_zero : simpCoboundary (emSimpSet (n + 1)) q η (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
      rw [hη_eq]; change ψ_norm.1 (zeroEMCocycle (n + 1) (q + 1)) - ψ_sing (zeroEMCocycle (n + 1) (q + 1)) = 0
      rw [hψ_norm_zero, hψ_zero, sub_self]
    obtain ⟨η', hdη', hη'_zero⟩ := adjust_coboundary_zero hq η hη_zero
    let φ : SimpCochain (emPathSimpSet n) q :=
      φ_sing + simpCochainPullback (emPathProj n) q η'
    have hres_eq : simpCochainPullback (emPathFiberIncl n) q φ =
        simpCochainPullback (emPathFiberIncl n) q φ_sing := by
      simp only [φ, map_add, pullback_fiberIncl_proj_eq_zero n q η' hη'_zero, add_zero]
    have hres : simpCoboundary (emSimpSet n) q (simpCochainPullback (emPathFiberIncl n) q φ) = 0 := by
      rw [hres_eq]; exact hres_sing
    refine ⟨φ, hres, ?_, ?_⟩
    · rw [← hcls_sing]; congr 1; exact Subtype.ext hres_eq
    · rw [hmax]
      have hdφ : simpCoboundary (emPathSimpSet n) q φ =
          simpCochainPullback (emPathProj n) (q + 1) ψ_norm.1 := by
        simp only [φ, map_add, hdφ_sing, simpCoboundary_pullback, hdη', hη_eq]
        rw [← map_add]; congr 1; abel
      rw [hdφ]
      rintro σ ⟨k, α, τ', hk, hτ'⟩
      exact ψ_norm.2 _ ⟨k, α, τ', Nat.lt_succ_of_le hk, hτ'⟩

/-- Main theorem for `M10M_STEP23_EM16_KUDO_PATH_SSS_REL_TRANSG`. -/
theorem emPathRelTransg : EMPathRelTransgStatement := by
  intro n hn
  refine ⟨emFiberHomeo n, fun q x => ?_⟩
  cases q with
  | zero => exact emPathRelTransg_zero hn x
  | succ q' => exact emPathRelTransg_pos hn (Nat.succ_pos q') x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.Basic

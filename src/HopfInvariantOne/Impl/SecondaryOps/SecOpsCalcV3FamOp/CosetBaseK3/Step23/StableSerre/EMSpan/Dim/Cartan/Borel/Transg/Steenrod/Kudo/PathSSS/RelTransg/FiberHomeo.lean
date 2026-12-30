import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-!
# Fiber Homeomorphism and Acyclicity of `emPathSimpSet n`

Constructs the fiber homeomorphism
`emFiberHomeo n : emSpace n ≃ₜ geomRealMap (emPathProj n) ⁻¹' {emPathBasePt n}`,
proves acyclicity of `emPathSimpSet n` and `GeomReal (emPathSimpSet n)` via an explicit
extra degeneracy, deduces surjectivity of `pairConnectingMap` for the path-fiber pair,
and proves surjectivity of `relToAbsMap X {b₀} (q + 1)` for any pointed space.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.FiberHomeo

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-- The fiber of `geomRealMap (emPathProj n)` over `emPathBasePt n`. -/
abbrev emPathFiber (n : ℕ) : Set (GeomReal (emPathSimpSet n)) :=
  geomRealMap (emPathProj n) ⁻¹' ({emPathBasePt n} : Set (emSpace (n + 1)))

lemma emPathFiber_eq_range (n : ℕ) :
    emPathFiber n = Set.range (geomRealMap (emPathFiberIncl n)) := by
  ext e
  exact (mem_range_fiberIncl_iff n e).symm

/-- Homeomorphism `emSpace n ≃ₜ geomRealMap (emPathProj n) ⁻¹' {emPathBasePt n}`. -/
noncomputable def emFiberHomeo (n : ℕ) : Homeomorph (emSpace n) (emPathFiber n) := by
  let f : emSpace n → emPathFiber n := fun y =>
    ⟨geomRealMap (emPathFiberIncl n) y, (mem_range_fiberIncl_iff n _).mp ⟨y, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h => (isClosedEmbedding_fiberIncl n).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (mem_range_fiberIncl_iff n z).mpr hz
    exact ⟨y, Subtype.ext hy⟩
  let e : emSpace n ≃ emPathFiber n := Equiv.ofBijective f hbij
  refine
    { toEquiv := e
      continuous_toFun := (geomRealMap (emPathFiberIncl n)).continuous.subtype_mk _
      continuous_invFun := ?_ }
  rw [(isClosedEmbedding_fiberIncl n).isEmbedding.continuous_iff]
  have hcomp : (geomRealMap (fiberIncl n) ∘ e.invFun) = Subtype.val := by
    funext z
    have hz : f (e.symm z) = z := e.apply_symm_apply z
    exact congrArg Subtype.val hz
  rw [hcomp]
  exact continuous_subtype_val

lemma subtypeIncl_comp_emFiberHomeo (n : ℕ) :
    (subtypeIncl (emPathFiber n)).comp (emFiberHomeo n : C(emSpace n, emPathFiber n)) =
      geomRealMap (emPathFiberIncl n) := by
  ext y
  simp [emFiberHomeo, subtypeIncl]

lemma emPathBasePt_eq_mk (n q : ℕ) (w : StdSimplex q) :
    emPathBasePt n =
      Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨q, zeroEMCocycle (n + 1) q⟩, w⟩ := by
  let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hw0 : SimplexCategory.toTop.map c0 w = stdSimplex0Pt := by
    apply Subtype.ext; funext i; fin_cases i
    have h : ∑ j : Fin 1, (SimplexCategory.toTop.map c0 w).1 j = 1 :=
      (SimplexCategory.toTop.map c0 w).2
    rw [Fin.sum_univ_one] at h; exact h
  change Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨0, zeroEMCocycle (n + 1) 0⟩, stdSimplex0Pt⟩ = _
  rw [← hw0]
  exact (Quot.sound (GeomRealRel.glue (S := emSimpSet (n + 1)) c0 (zeroEMCocycle (n + 1) 0) w)).symm

/-! ### Extra Degeneracy and Acyclicity of `emPathSimpSet n` -/

private def shiftDown {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk (m + 1))
    (h0 : (α.toOrderHom 0).1 ≠ 0) :
    SimplexCategory.mk n ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun i => ⟨(α.toOrderHom i).1 - 1, by
        have hpos : 0 < (α.toOrderHom i).1 := by
          have hle : (α.toOrderHom 0).1 ≤ (α.toOrderHom i).1 :=
            α.toOrderHom.monotone (Fin.zero_le i)
          omega
        have hlt : (α.toOrderHom i).1 < m + 2 := (α.toOrderHom i).2
        omega⟩,
      fun a b hab => by
        show (α.toOrderHom a).1 - 1 ≤ (α.toOrderHom b).1 - 1
        exact Nat.sub_le_sub_right (α.toOrderHom.monotone hab) 1⟩

/-- Extra degeneracy `s_{-1} : (emPathSimpSet n)_m → (emPathSimpSet n)_{m+1}`. -/
def extraDeg (n m : ℕ) (b : (emPathSimpSet n).obj m) : (emPathSimpSet n).obj (m + 1) :=
  ⟨fun α => if h0 : (α.toOrderHom 0).1 = 0 then 0 else b.1 (shiftDown α h0),
   fun α hα => by
     dsimp only
     split_ifs with h0
     · rfl
     · apply b.2
       intro hinj; apply hα; intro x y hxy
       apply hinj; apply Fin.ext
       change (α.toOrderHom x).1 - 1 = (α.toOrderHom y).1 - 1
       rw [hxy]⟩

lemma map_delta_zero_extraDeg (n m : ℕ) (b : (emPathSimpSet n).obj m) :
    (emPathSimpSet n).map (SimplexCategory.δ 0) (extraDeg n m b) = b := by
  apply Subtype.ext; funext α
  have hne : ((α ≫ SimplexCategory.δ 0).toOrderHom 0).1 ≠ 0 := by
    change (Fin.succ (α.toOrderHom 0)).1 ≠ 0
    simp
  change (if h0 : ((α ≫ SimplexCategory.δ 0).toOrderHom 0).1 = 0 then 0
    else b.1 (shiftDown (α ≫ SimplexCategory.δ 0) h0)) = b.1 α
  rw [dif_neg hne]
  apply congrArg b.1
  apply SimplexCategory.Hom.ext; ext i
  change (Fin.succ (α.toOrderHom i)).1 - 1 = (α.toOrderHom i).1
  simp

lemma map_delta_succ_extraDeg (n m : ℕ) (i : Fin (m + 2)) (b : (emPathSimpSet n).obj (m + 1)) :
    (emPathSimpSet n).map (SimplexCategory.δ i.succ) (extraDeg n (m + 1) b) =
      extraDeg n m ((emPathSimpSet n).map (SimplexCategory.δ i) b) := by
  apply Subtype.ext; funext α
  change (if h0 : ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1 = 0 then 0
    else b.1 (shiftDown (α ≫ SimplexCategory.δ i.succ) h0)) =
    (if h0' : (α.toOrderHom 0).1 = 0 then 0
    else b.1 (shiftDown α h0' ≫ SimplexCategory.δ i))
  have hiff : ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1 = 0 ↔ (α.toOrderHom 0).1 = 0 := by
    change (i.succ.succAbove (α.toOrderHom 0)).1 = 0 ↔ (α.toOrderHom 0).1 = 0
    cases h : α.toOrderHom 0 using Fin.cases with
    | zero =>
      rw [Fin.succAbove_of_castSucc_lt _ 0 (Fin.succ_pos i)]
      simp
    | succ k =>
      rw [Fin.succ_succAbove_succ]
      simp
  by_cases h0' : (α.toOrderHom 0).1 = 0
  · rw [dif_pos (hiff.mpr h0'), dif_pos h0']
  · have h0 : ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1 ≠ 0 := fun h => h0' (hiff.mp h)
    rw [dif_neg h0, dif_neg h0']
    apply congrArg b.1
    apply SimplexCategory.Hom.ext; ext j
    have hjpos : 0 < (α.toOrderHom j).1 := by
      have hle : (α.toOrderHom 0).1 ≤ (α.toOrderHom j).1 :=
        α.toOrderHom.monotone (Fin.zero_le j)
      omega
    let k : Fin (m + 1) := ⟨(α.toOrderHom j).1 - 1, by
      have hlt : (α.toOrderHom j).1 < m + 2 := (α.toOrderHom j).2; omega⟩
    have hkeq : α.toOrderHom j = k.succ := by
      apply Fin.ext; simp [k]; omega
    change (i.succ.succAbove (α.toOrderHom j)).1 - 1 = (i.succAbove k).1
    rw [hkeq, Fin.succ_succAbove_succ]
    simp

/-- Every `(q + 1)`-cocycle on `emPathSimpSet n` is a coboundary. -/
lemma simpCohomology_pathEM_exact (n q : ℕ) (θ : SimpCochain (emPathSimpSet n) (q + 1))
    (hθ : simpCoboundary (emPathSimpSet n) (q + 1) θ = 0) :
    ∃ φ : SimpCochain (emPathSimpSet n) q, simpCoboundary (emPathSimpSet n) q φ = θ := by
  refine ⟨fun b => θ (extraDeg n q b), ?_⟩
  ext b
  have hcoc := congrFun hθ (extraDeg n (q + 1) b)
  change ∑ j : Fin (q + 3), θ ((emPathSimpSet n).map (SimplexCategory.δ j) (extraDeg n (q + 1) b)) = 0 at hcoc
  rw [Fin.sum_univ_succ, map_delta_zero_extraDeg] at hcoc
  have hrest : (∑ i : Fin (q + 2),
      θ ((emPathSimpSet n).map (SimplexCategory.δ i.succ) (extraDeg n (q + 1) b))) =
      simpCoboundary (emPathSimpSet n) q (fun x => θ (extraDeg n q x)) b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_delta_succ_extraDeg]
  rw [hrest] at hcoc
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hcoc
  exact hcoc.symm

/-- `H^{q+1}_simp(emPathSimpSet n; ℤ₂) = 0`. -/
lemma simpCohomology_pathEM_eq_zero (n q : ℕ) (x : SimpCohomology (emPathSimpSet n) (q + 1)) :
    x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun c => ?_
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ := simpCohomology_pathEM_exact n q c.1 c.2
  exact ⟨φ, Subtype.ext hφ⟩

/-- `H^{q+1}(|emPathSimpSet n|; ℤ₂) = 0`. -/
lemma singCohomology_pathEM_eq_zero (n q : ℕ)
    (x : SingCohomology (GeomReal (emPathSimpSet n)) (q + 1)) : x = 0 := by
  apply (geomRealCohomIso (emPathSimpSet n) (q + 1)).1
  rw [map_zero]
  exact simpCohomology_pathEM_eq_zero n q _

/-- Surjectivity of `pairConnectingMap` for `(GeomReal (emPathSimpSet n), emPathFiber n)`. -/
lemma pairConnectingMap_pathEM_surjective (n q : ℕ)
    (z : RelSingCohomology (GeomReal (emPathSimpSet n)) (emPathFiber n) (q + 1)) :
    ∃ x : SingCohomology (emSpace n) q,
      pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) q
        (cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) q x) = z := by
  refine Submodule.Quotient.induction_on _ z fun α => ?_
  have hα_coc : coboundary (GeomReal (emPathSimpSet n)) (q + 1) α.1.1 = 0 :=
    congrArg Subtype.val α.2
  have hcls : toCohomologyClass (q + 1) ⟨α.1.1, hα_coc⟩ = 0 :=
    singCohomology_pathEM_eq_zero n q _
  have hmem : (⟨α.1.1, hα_coc⟩ : LinearMap.ker (coboundary (GeomReal (emPathSimpSet n)) (q + 1))) ∈
      LinearMap.range (coboundaryToKer (GeomReal (emPathSimpSet n)) q) :=
    (Submodule.Quotient.mk_eq_zero _).mp hcls
  rcases hmem with ⟨φ, hφ⟩
  have hφ_eq : coboundary (GeomReal (emPathSimpSet n)) q φ = α.1.1 := congrArg Subtype.val hφ
  let β : SingCochain (emPathFiber n) q := cochainPullback (subtypeIncl (emPathFiber n)) q φ
  have hβ_coc : coboundary (emPathFiber n) q β = 0 := by
    change coboundary (emPathFiber n) q (cochainPullback (subtypeIncl (emPathFiber n)) q φ) = 0
    rw [coboundary_pullback, hφ_eq]
    exact (mem_relSingCochain_iff_pullback_eq_zero' (emPathFiber n) (q + 1) α.1.1).mp α.1.2
  let xF : SingCohomology (emPathFiber n) q := toCohomologyClass q ⟨β, hβ_coc⟩
  refine ⟨cohomologyMap (emFiberHomeo n : C(emSpace n, emPathFiber n)) q xF, ?_⟩
  have hcancel : cohomologyMap ((emFiberHomeo n).symm : C(emPathFiber n, emSpace n)) q
      (cohomologyMap (emFiberHomeo n : C(emSpace n, emPathFiber n)) q xF) = xF := by
    cases q with
    | zero =>
      apply Subtype.ext; ext σ
      exact congrArg xF.1 (ContinuousMap.ext fun t => (emFiberHomeo n).apply_symm_apply (σ t))
    | succ q' =>
      refine Submodule.Quotient.induction_on _ xF fun c => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ
      exact congrArg c.1 (ContinuousMap.ext fun t => (emFiberHomeo n).apply_symm_apply (σ t))
  rw [hcancel]
  have hconn : pairConnectingMap (GeomReal (emPathSimpSet n)) (emPathFiber n) q xF =
      Submodule.Quotient.mk (pairConnectingCocycle (GeomReal (emPathSimpSet n)) (emPathFiber n) q ⟨β, hβ_coc⟩) := by
    cases q <;> rfl
  rw [hconn]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk α
  rw [Submodule.Quotient.eq]
  let γ : SingCochain (GeomReal (emPathSimpSet n)) q :=
    pairExtendCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) q β - φ
  have hγ : γ ∈ RelSingCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) q := by
    rw [mem_relSingCochain_iff_pullback_eq_zero']
    simp only [γ, map_sub, pullback_pairExtendCochain, β, sub_self]
  refine ⟨⟨γ, hγ⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  change coboundary (GeomReal (emPathSimpSet n)) q γ =
    coboundary (GeomReal (emPathSimpSet n)) q
      (pairExtendCochain (GeomReal (emPathSimpSet n)) (emPathFiber n) q β) - α.1.1
  simp only [γ, map_sub, hφ_eq]

/-- For any pointed space `(X, b₀)` and `q : ℕ`, `H^{q+1}(X, {b₀}; ℤ₂) → H^{q+1}(X; ℤ₂)` is surjective. -/
lemma relToAbsMap_singleton_surjective {X : Type} [TopologicalSpace X] (b₀ : X) (q : ℕ) :
    Function.Surjective (relToAbsMap X ({b₀} : Set X) (q + 1)) := by
  intro z
  refine Submodule.Quotient.induction_on _ z fun α => ?_
  let σ₀ : SingSimplex X (q + 1) := ContinuousMap.const (StdSimplex (q + 1)) b₀
  have hconst : ∀ (m : ℕ) (σ : SingSimplex X m), Set.range σ ⊆ ({b₀} : Set X) →
      σ = ContinuousMap.const (StdSimplex m) b₀ := by
    intro m σ hσ; ext t; exact hσ ⟨t, rfl⟩
  by_cases hpar : Even q
  · have hα0 : α.1 σ₀ = 0 := by
      have hcoc := congrFun α.2 (ContinuousMap.const (StdSimplex (q + 2)) b₀)
      change ∑ i : Fin (q + 3), α.1 ((ContinuousMap.const (StdSimplex (q + 2)) b₀).comp (faceMap i)) = 0 at hcoc
      have hface : ∀ i : Fin (q + 3),
          (ContinuousMap.const (StdSimplex (q + 2)) b₀).comp (faceMap i) = σ₀ :=
        fun _ => ContinuousMap.ext fun _ => rfl
      simp_rw [hface] at hcoc
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcoc
      rcases hpar with ⟨k, rfl⟩
      have hodd : ((k + k + 3 : ℕ) : ZMod 2) = 1 := by
        have : k + k + 3 = 2 * (k + 1) + 1 := by omega
        rw [this]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
      rw [hodd, one_mul] at hcoc
      exact hcoc
    have hrel : α.1 ∈ RelSingCochain X ({b₀} : Set X) (q + 1) := by
      intro σ hσ; rw [hconst (q + 1) σ hσ]; exact hα0
    refine ⟨Submodule.Quotient.mk ⟨⟨α.1, hrel⟩, Subtype.ext α.2⟩, rfl⟩
  · have hodd_q : Odd q := Nat.not_even_iff_odd.mp hpar
    let c₀ : ZMod 2 := α.1 σ₀
    let γ : SingCochain X q := fun _ => c₀
    have hdγ : ∀ σ : SingSimplex X (q + 1), coboundary X q γ σ = c₀ := by
      intro σ
      change ∑ _ : Fin (q + 2), c₀ = c₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases hodd_q with ⟨k, rfl⟩
      have hodd : ((2 * k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
        have : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [this]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
      rw [hodd, one_mul]
    have hrel : α.1 + coboundary X q γ ∈ RelSingCochain X ({b₀} : Set X) (q + 1) := by
      intro σ hσ
      change α.1 σ + coboundary X q γ σ = 0
      rw [hconst (q + 1) σ hσ, hdγ]
      exact CharTwo.add_self_eq_zero c₀
    have hcoc : coboundary X (q + 1) (α.1 + coboundary X q γ) = 0 := by
      rw [map_add, α.2, zero_add]
      exact LinearMap.congr_fun (coboundary_comp_coboundary X q) γ
    refine ⟨Submodule.Quotient.mk ⟨⟨α.1 + coboundary X q γ, hrel⟩, Subtype.ext hcoc⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk α
    rw [Submodule.Quotient.eq]
    refine ⟨γ, ?_⟩
    apply Subtype.ext
    change coboundary X q γ = (α.1 + coboundary X q γ) - α.1
    abel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.FiberHomeo

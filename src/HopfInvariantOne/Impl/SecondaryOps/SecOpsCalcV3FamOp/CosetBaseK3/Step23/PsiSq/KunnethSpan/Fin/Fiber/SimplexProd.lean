import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HornExcision
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.SigmaCoho
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic

/-!
# Relative Cohomology of `(Δ^k × F, ∂Δ^k × F)`

Proves by induction on `k` (crossing the horn-excision argument of `SimplexRel` with an
arbitrary topological space `F`):
1. If `m < k`, then `RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m`
   is `Subsingleton`.
2. If `k ≤ m`, then `RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m`
   is `ZMod 2`-linearly equivalent to `SingCohomology F (m - k)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

private def uNN (u : unitInterval) : NNReal := ⟨(u : ℝ), u.2.1⟩
private def oneSubUNN (u : unitInterval) : NNReal := ⟨1 - (u : ℝ), sub_nonneg.mpr u.2.2⟩

private lemma oneSubUNN_add_uNN (u : unitInterval) : oneSubUNN u + uNN u = 1 := by
  apply Subtype.ext; change (1 - (u : ℝ)) + (u : ℝ) = 1; ring

private lemma continuous_uNN : Continuous uNN :=
  continuous_subtype_val.subtype_mk (fun u => u.2.1)

private lemma continuous_oneSubUNN : Continuous oneSubUNN :=
  (continuous_const.sub continuous_subtype_val).subtype_mk (fun u => sub_nonneg.mpr u.2.2)

/-- Straight-line convex combination in `StdSimplex n`. -/
noncomputable def simplexLerp {n : ℕ} (u : unitInterval) (x y : StdSimplex n) :
    StdSimplex n :=
  mkSimplex (fun i => oneSubUNN u * coord x i + uNN u * coord y i) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_coord, sum_coord,
      mul_one, mul_one, oneSubUNN_add_uNN])

lemma continuous_simplexLerp {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    {f g : Z → StdSimplex n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : unitInterval × Z => simplexLerp p.1 (f p.2) (g p.2)) := by
  refine Continuous.subtype_mk (continuous_pi fun i : Fin (n + 1) => ?_) _
  exact ((continuous_oneSubUNN.comp continuous_fst).mul
      ((continuous_coord i).comp (hf.comp continuous_snd))).add
    ((continuous_uNN.comp continuous_fst).mul
      ((continuous_coord i).comp (hg.comp continuous_snd)))

lemma simplexLerp_zero {n : ℕ} (x y : StdSimplex n) : simplexLerp 0 x y = x := by
  apply simplex_ext; intro i
  change oneSubUNN 0 * coord x i + uNN 0 * coord y i = coord x i
  have h0 : uNN 0 = 0 := Subtype.ext rfl
  have h1 : oneSubUNN 0 = 1 := Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)
  rw [h0, h1, one_mul, zero_mul, add_zero]

lemma simplexLerp_one {n : ℕ} (x y : StdSimplex n) : simplexLerp 1 x y = y := by
  apply simplex_ext; intro i
  change oneSubUNN 1 * coord x i + uNN 1 * coord y i = coord y i
  have h0 : oneSubUNN 1 = 0 := Subtype.ext (by change (1 : ℝ) - 1 = 0; ring)
  have h1 : uNN 1 = 1 := Subtype.ext rfl
  rw [h0, h1, zero_mul, one_mul, zero_add]

private lemma relSingCohomology_subsingleton_of_univ {X : Type} [TopologicalSpace X] (m : ℕ) :
    Subsingleton (RelSingCohomology X Set.univ m) := by
  cases m with
  | zero =>
      refine ⟨fun x y => ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext σ
      have hx : x.1.1 σ = 0 := x.1.2 σ (fun _ _ => trivial)
      have hy : y.1.1 σ = 0 := y.1.2 σ (fun _ _ => trivial)
      rw [hx, hy]
  | succ m =>
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
          have hφ : φ.1.1 σ = 0 := φ.1.2 σ (fun _ _ => trivial)
          have hψ : ψ.1.1 σ = 0 := ψ.1.2 σ (fun _ _ => trivial)
          rw [hφ, hψ]

/-- `H^m(Δ^{k+1} × F, Λ_0^{k+1} × F; ℤ₂) = 0` for all `k, m : ℕ` and any space `F`. -/
private lemma hornZeroProd_relCohomology_subsingleton
    {F : Type} [TopologicalSpace F] (k m : ℕ) :
    Subsingleton (RelSingCohomology (StdSimplex (k + 1) × F) (hornZero k ×ˢ Set.univ) m) := by
  let f : C(F, StdSimplex (k + 1) × F) :=
    ⟨fun y => (vtxZero k, y), continuous_const.prod_mk continuous_id⟩
  have hf : Set.MapsTo f (Set.univ : Set F) (hornZero k ×ˢ Set.univ) :=
    fun _ _ => ⟨vtxZero_mem_hornZero k, trivial⟩
  let g : C(StdSimplex (k + 1) × F, F) := ContinuousMap.snd
  have hXY : ∀ n, Function.Bijective (cohomologyMap f n) := by
    intro n
    let hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (StdSimplex (k + 1) × F)) :=
      { toFun := fun p => (simplexLerp p.1 (vtxZero k) p.2.1, p.2.2)
        continuous_toFun :=
          (continuous_simplexLerp continuous_const continuous_fst).prod_mk
            (continuous_snd.comp continuous_snd)
        map_zero_left := fun p => Prod.ext (simplexLerp_zero _ _) rfl
        map_one_left := fun p => Prod.ext (simplexLerp_one _ _) rfl }
    have hgf : g.comp f = ContinuousMap.id F := by ext y; rfl
    exact cohomologyMap_bijective_of_homotopyEquiv f g hfg
      (by rw [hgf]; exact ContinuousMap.Homotopy.refl _) n
  have hAB : ∀ n, Function.Bijective (cohomologyMap (restrictSub f hf) n) := by
    intro n
    let gA : C(↥(hornZero k ×ˢ (Set.univ : Set F)), ↥(Set.univ : Set F)) :=
      ⟨fun p => ⟨p.1.2, trivial⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
    have hmemA : ∀ p : unitInterval × ↥(hornZero k ×ˢ (Set.univ : Set F)),
        (simplexLerp p.1 (vtxZero k) p.2.1.1, p.2.1.2) ∈ hornZero k ×ˢ (Set.univ : Set F) := by
      intro p
      refine ⟨?_, trivial⟩
      rcases p.2.2.1 with ⟨i, hi0, hi⟩
      refine ⟨i, hi0, ?_⟩
      change oneSubUNN p.1 * (if i = 0 then 1 else 0) + uNN p.1 * coord p.2.1.1 i = 0
      rw [if_neg hi0, hi, mul_zero, mul_zero, add_zero]
    let hfgA : ContinuousMap.Homotopy ((restrictSub f hf).comp gA)
        (ContinuousMap.id ↥(hornZero k ×ˢ (Set.univ : Set F))) :=
      { toFun := fun p => ⟨(simplexLerp p.1 (vtxZero k) p.2.1.1, p.2.1.2), hmemA p⟩
        continuous_toFun :=
          ((continuous_simplexLerp continuous_const
              (continuous_fst.comp continuous_subtype_val)).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk hmemA
        map_zero_left := fun p => Subtype.ext (Prod.ext (simplexLerp_zero _ _) rfl)
        map_one_left := fun p => Subtype.ext (Prod.ext (simplexLerp_one _ _) rfl) }
    have hgfA : gA.comp (restrictSub f hf) = ContinuousMap.id _ := by ext y; rfl
    exact cohomologyMap_bijective_of_homotopyEquiv (restrictSub f hf) gA hfgA
      (by rw [hgfA]; exact ContinuousMap.Homotopy.refl _) n
  have hbij := relCohomologyMap_bijective_of_abs_bijective f hf hXY hAB m
  haveI : Subsingleton (RelSingCohomology F Set.univ m) := relSingCohomology_subsingleton_of_univ m
  exact Function.Injective.subsingleton hbij.1

private def capOpenP {F : Type} (k : ℕ) : Set (↥(stdSimplexBdry (k + 1)) × F) :=
  { p | (1 / 2 : ℝ) < (coord p.1.1 0 : ℝ) }

private def hornSubP {F : Type} (k : ℕ) : Set (↥(stdSimplexBdry (k + 1)) × F) :=
  tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k) ×ˢ Set.univ

private lemma closure_capOpenP_subset_interior_hornSubP {F : Type} [TopologicalSpace F] (k : ℕ) :
    closure (capOpenP (F := F) k) ⊆ interior (hornSubP (F := F) k) := by
  have hcont : Continuous (fun p : ↥(stdSimplexBdry (k + 1)) × F => (coord p.1.1 0 : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_coord 0).comp (continuous_subtype_val.comp continuous_fst))
  have hclosed : IsClosed { p : ↥(stdSimplexBdry (k + 1)) × F | (1 / 2 : ℝ) ≤ (coord p.1.1 0 : ℝ) } :=
    isClosed_le continuous_const hcont
  have hopen : IsOpen { p : ↥(stdSimplexBdry (k + 1)) × F | (0 : ℝ) < (coord p.1.1 0 : ℝ) } :=
    isOpen_lt continuous_const hcont
  have hsub_open : { p : ↥(stdSimplexBdry (k + 1)) × F | (0 : ℝ) < (coord p.1.1 0 : ℝ) } ⊆
      hornSubP k := by
    intro p (hp : (0 : ℝ) < (coord p.1.1 0 : ℝ))
    refine ⟨?_, trivial⟩
    rcases p.1.2 with ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    intro h0; subst h0
    have hz : (coord p.1.1 0 : ℝ) = 0 := by exact_mod_cast hi
    linarith
  have h1 : closure (capOpenP (F := F) k) ⊆
      { p : ↥(stdSimplexBdry (k + 1)) × F | (1 / 2 : ℝ) ≤ (coord p.1.1 0 : ℝ) } :=
    closure_minimal (fun _ (ht : (1 / 2 : ℝ) < _) => le_of_lt ht) hclosed
  have h2 : { p : ↥(stdSimplexBdry (k + 1)) × F | (1 / 2 : ℝ) ≤ (coord p.1.1 0 : ℝ) } ⊆
      { p : ↥(stdSimplexBdry (k + 1)) × F | (0 : ℝ) < (coord p.1.1 0 : ℝ) } :=
    fun p (ht : (1 / 2 : ℝ) ≤ (coord p.1.1 0 : ℝ)) => by change (0 : ℝ) < _; linarith
  exact (h1.trans h2).trans (interior_maximal hsub_open hopen)

private def tailSumP {F : Type} {k : ℕ} (p : ↥((capOpenP (F := F) k)ᶜ)) : NNReal :=
  ∑ j : Fin (k + 1), coord p.1.1.1 j.succ

private lemma tailSumP_ne_zero {F : Type} {k : ℕ} (p : ↥((capOpenP (F := F) k)ᶜ)) :
    tailSumP p ≠ 0 := by
  have hle : (coord p.1.1.1 0 : ℝ) ≤ 1 / 2 := not_lt.mp p.2
  have hsum : coord p.1.1.1 0 + tailSumP p = 1 := by
    have := sum_coord p.1.1.1; rw [Fin.sum_univ_succ] at this; exact this
  intro h0; rw [h0, add_zero] at hsum
  have : (coord p.1.1.1 0 : ℝ) = 1 := by exact_mod_cast hsum
  linarith

private noncomputable def faceZeroProd {F : Type} [TopologicalSpace F] (k : ℕ) :
    C(StdSimplex k × F, ↥(stdSimplexBdry (k + 1)) × F) :=
  ⟨fun p => (faceZeroIncl k p.1, p.2),
    ((faceZeroIncl k).continuous.comp continuous_fst).prod_mk continuous_snd⟩

private lemma faceZeroProd_mapsTo {F : Type} [TopologicalSpace F] (k : ℕ) :
    Set.MapsTo (faceZeroProd (F := F) k) (stdSimplexBdry k ×ˢ Set.univ) (hornSubP k) :=
  fun _ hp => ⟨faceZeroIncl_mapsTo k hp.1, trivial⟩

private lemma faceZeroProd_relCohomology_bijective
    {F : Type} [TopologicalSpace F] (k m : ℕ) :
    Function.Bijective (relCohomologyMap (faceZeroProd (F := F) k) (faceZeroProd_mapsTo k) m) := by
  let W := ↥((capOpenP (F := F) k)ᶜ)
  let A_W : Set W := { p | p.1 ∈ hornSubP k }
  have hexc := HopfInvariantOne.Impl.Cohomology.Main.excision
    (capOpenP (F := F) k) (hornSubP k) (closure_capOpenP_subset_interior_hornSubP k) m
  have hmemW : ∀ p : StdSimplex k × F, faceZeroProd k p ∈ (capOpenP (F := F) k)ᶜ := by
    intro p; change ¬ ((1 / 2 : ℝ) < (coord (faceMap (0 : Fin (k + 2)) p.1) 0 : ℝ))
    rw [faceMap_zero_coord_zero]; norm_num
  let fW : C(StdSimplex k × F, W) :=
    ⟨fun p => ⟨faceZeroProd k p, hmemW p⟩, (faceZeroProd k).continuous.subtype_mk hmemW⟩
  have hfW : Set.MapsTo fW (stdSimplexBdry k ×ˢ Set.univ) A_W := faceZeroProd_mapsTo k
  have hsum_ret : ∀ p : W, ∑ j : Fin (k + 1), coord p.1.1.1 j.succ / tailSumP p = 1 := fun p => by
    rw [← Finset.sum_div]; exact div_self (tailSumP_ne_zero p)
  let rW : C(W, StdSimplex k × F) :=
    ⟨fun p => (mkSimplex (fun j => coord p.1.1.1 j.succ / tailSumP p) (hsum_ret p), p.1.2),
     (Continuous.subtype_mk (continuous_pi fun j : Fin (k + 1) =>
       ((continuous_coord j.succ).comp
         (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).div
       (continuous_finset_sum _ fun l _ =>
         (continuous_coord l.succ).comp
           (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
       (fun p => tailSumP_ne_zero p)) hsum_ret).prod_mk
     (continuous_snd.comp continuous_subtype_val)⟩
  have hrW_comp : rW.comp fW = ContinuousMap.id (StdSimplex k × F) := by
    apply ContinuousMap.ext; intro p; apply Prod.ext
    · apply simplex_ext; intro j
      have hts : tailSumP (fW p) = 1 := by
        change ∑ l : Fin (k + 1), coord (faceMap (0 : Fin (k + 2)) p.1) l.succ = 1
        simp only [faceMap_zero_coord_succ]; exact sum_coord p.1
      change coord (faceMap (0 : Fin (k + 2)) p.1) j.succ / tailSumP (fW p) = coord p.1 j
      rw [faceMap_zero_coord_succ, hts, div_one]
    · rfl
  have hrW_mapsTo : Set.MapsTo rW A_W (stdSimplexBdry k ×ˢ Set.univ) := by
    rintro p ⟨⟨i, hi0, hi⟩, _⟩
    refine ⟨?_, trivial⟩
    rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    change coord p.1.1.1 j.succ / tailSumP p = 0
    rw [hi, zero_div]
  let hval : unitInterval × W → StdSimplex (k + 1) :=
    fun q => simplexLerp q.1 ((fW (rW q.2)).1.1.1) q.2.1.1.1
  have hval_bdry : ∀ q : unitInterval × W, hval q ∈ stdSimplexBdry (k + 1) := by
    intro q
    by_cases h0 : coord q.2.1.1.1 0 = 0
    · refine ⟨0, ?_⟩
      change oneSubUNN q.1 * coord (faceMap (0 : Fin (k + 2)) (rW q.2).1) 0 +
        uNN q.1 * coord q.2.1.1.1 0 = 0
      rw [faceMap_zero_coord_zero, h0, mul_zero, mul_zero, add_zero]
    · rcases q.2.1.1.2 with ⟨i, hi⟩
      have hi0 : i ≠ 0 := fun heq => h0 (heq ▸ hi)
      rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
      refine ⟨j.succ, ?_⟩
      change oneSubUNN q.1 * coord (faceMap (0 : Fin (k + 2)) (rW q.2).1) j.succ +
        uNN q.1 * coord q.2.1.1.1 j.succ = 0
      rw [faceMap_zero_coord_succ]
      change oneSubUNN q.1 * (coord q.2.1.1.1 j.succ / tailSumP q.2) +
        uNN q.1 * coord q.2.1.1.1 j.succ = 0
      have hi' : coord q.2.1.1.1 j.succ = 0 := hi
      rw [hi', zero_div, mul_zero, mul_zero, add_zero]
  have hval_W : ∀ q : unitInterval × W,
      ((⟨hval q, hval_bdry q⟩ : ↥(stdSimplexBdry (k + 1))), q.2.1.2) ∈ (capOpenP (F := F) k)ᶜ := by
    intro q
    change ¬ ((1 / 2 : ℝ) < (coord (hval q) 0 : ℝ))
    have hle : (coord q.2.1.1.1 0 : ℝ) ≤ 1 / 2 := not_lt.mp q.2.2
    have hy0 : (coord (hval q) 0 : ℝ) = (q.1 : ℝ) * (coord q.2.1.1.1 0 : ℝ) := by
      change (oneSubUNN q.1 : ℝ) * (coord (faceMap (0 : Fin (k + 2)) (rW q.2).1) 0 : ℝ) +
        (uNN q.1 : ℝ) * (coord q.2.1.1.1 0 : ℝ) = (q.1 : ℝ) * (coord q.2.1.1.1 0 : ℝ)
      rw [faceMap_zero_coord_zero]; simp [uNN]
    rw [hy0]
    have hu : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have hp0 : 0 ≤ (coord q.2.1.1.1 0 : ℝ) := (coord q.2.1.1.1 0).2
    nlinarith
  let hW : ContinuousMap.Homotopy (fW.comp rW) (ContinuousMap.id W) :=
    { toFun := fun q => ⟨(⟨hval q, hval_bdry q⟩, q.2.1.2), hval_W q⟩
      continuous_toFun :=
        (((continuous_simplexLerp
          (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
            (fW.comp rW).continuous)))
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk
            hval_bdry).prod_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk hval_W
      map_zero_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (simplexLerp_zero _ _)) rfl)
      map_one_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (simplexLerp_one _ _)) rfl) }
  have hW_abs : ∀ n, Function.Bijective (cohomologyMap fW n) := fun n =>
    cohomologyMap_bijective_of_homotopyEquiv fW rW hW
      (by rw [hrW_comp]; exact ContinuousMap.Homotopy.refl _) n
  have hW_sub : ∀ n, Function.Bijective (cohomologyMap (restrictSub fW hfW) n) := by
    intro n
    let gSub : C(↥A_W, ↥(stdSimplexBdry k ×ˢ (Set.univ : Set F))) := restrictSub rW hrW_mapsTo
    have hmemSub : ∀ q : unitInterval × ↥A_W, hW (q.1, q.2.1) ∈ A_W := by
      intro q; rcases q.2.2.1 with ⟨i, hi0, hi⟩
      refine ⟨?_, trivial⟩
      rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
      refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
      change oneSubUNN q.1 * coord (faceMap (0 : Fin (k + 2)) (rW q.2.1).1) j.succ +
        uNN q.1 * coord q.2.1.1.1.1 j.succ = 0
      rw [faceMap_zero_coord_succ]
      change oneSubUNN q.1 * (coord q.2.1.1.1.1 j.succ / tailSumP q.2.1) +
        uNN q.1 * coord q.2.1.1.1.1 j.succ = 0
      rw [hi, zero_div, mul_zero, mul_zero, add_zero]
    let hSub : ContinuousMap.Homotopy ((restrictSub fW hfW).comp gSub) (ContinuousMap.id ↥A_W) :=
      { toFun := fun q => ⟨hW (q.1, q.2.1), hmemSub q⟩
        continuous_toFun :=
          (hW.continuous.comp (continuous_fst.prod_mk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk hmemSub
        map_zero_left := fun p => Subtype.ext (hW.map_zero_left p.1)
        map_one_left := fun p => Subtype.ext (hW.map_one_left p.1) }
    have hcomp_id : gSub.comp (restrictSub fW hfW) = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro p; apply Subtype.ext
      exact congrArg (fun f : C(StdSimplex k × F, StdSimplex k × F) => f p.1) hrW_comp
    exact cohomologyMap_bijective_of_homotopyEquiv (restrictSub fW hfW) gSub hSub
      (by rw [hcomp_id]; exact ContinuousMap.Homotopy.refl _) n
  have hW_rel := relCohomologyMap_bijective_of_abs_bijective fW hfW hW_abs hW_sub m
  have hcomp := HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
    (subtypeIncl ((capOpenP (F := F) k)ᶜ)) (fun _ hx => hx) fW hfW m
  have hfun : (relCohomologyMap (faceZeroProd (F := F) k) (faceZeroProd_mapsTo k) m :
      RelSingCohomology (↥(stdSimplexBdry (k + 1)) × F) (hornSubP k) m →
      RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m) =
    (relCohomologyMap fW hfW m) ∘
      (relCohomologyMap (subtypeIncl ((capOpenP (F := F) k)ᶜ)) (fun _ hx => hx) m) := by
    funext x; exact LinearMap.congr_fun hcomp x
  rw [hfun]; exact hW_rel.comp hexc

private noncomputable def bdryProdHomeo {F : Type} [TopologicalSpace F] (k : ℕ) :
    ↥(stdSimplexBdry (k + 1) ×ˢ (Set.univ : Set F)) ≃ₜ ↥(stdSimplexBdry (k + 1)) × F where
  toFun p := (⟨p.1.1, p.2.1⟩, p.1.2)
  invFun p := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _

private lemma stdSimplex0_eq (t s : StdSimplex 0) : t = s := by
  apply simplex_ext; intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have ht : ∑ j : Fin 1, coord t j = 1 := sum_coord t
  have hs : ∑ j : Fin 1, coord s j = 1 := sum_coord s
  rw [Fin.sum_univ_one] at ht hs; rw [ht, hs]

private lemma stdSimplexBdry_zero_eq_empty : stdSimplexBdry 0 = ∅ := by
  ext t; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, hi⟩
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have ht : ∑ j : Fin 1, coord t j = 1 := sum_coord t
  rw [Fin.sum_univ_one] at ht
  have hi' : coord t 0 = 0 := hi
  rw [hi'] at ht; exact zero_ne_one ht

/-- Relative cohomology of `(Δ^k × F, ∂Δ^k × F)`: vanishes for `m < k` and equals
`H^{m - k}(F; ℤ₂)` for `k ≤ m`. -/
theorem simplexProd_relCohom {F : Type} [TopologicalSpace F] :
    ∀ (k m : ℕ),
      (m < k → Subsingleton (RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m)) ∧
      (k ≤ m → Nonempty (RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m ≃ₗ[ZMod 2]
        SingCohomology F (m - k))) := by
  intro k
  induction k with
  | zero =>
      intro m
      refine ⟨fun hm => absurd hm (Nat.not_lt_zero m), fun _ => ?_⟩
      simp only [Nat.sub_zero]
      have hrel_bij : Function.Bijective
          (relToAbsMap (StdSimplex 0 × F) (stdSimplexBdry 0 ×ˢ Set.univ) m) := by
        have hempty : IsEmpty ↥(stdSimplexBdry 0 ×ˢ (Set.univ : Set F)) :=
          ⟨fun p => by
            let t := p.1.1
            have h : t ∈ stdSimplexBdry 0 := p.2.1
            rw [stdSimplexBdry_zero_eq_empty] at h; exact h⟩
        have hsub : ∀ n, Subsingleton (SingCohomology ↥(stdSimplexBdry 0 ×ˢ (Set.univ : Set F)) n) := by
          intro n
          cases n with
          | zero =>
              refine ⟨fun a b => ?_⟩; apply Subtype.ext; ext σ
              exact (hempty.false (σ (mkSimplex (fun _ => 1) (by simp)))).elim
          | succ n =>
              refine ⟨fun a b => ?_⟩
              induction a using Submodule.Quotient.induction_on with
              | _ φ =>
                induction b using Submodule.Quotient.induction_on with
                | _ ψ =>
                  congr 1; apply Subtype.ext; ext σ
                  exact (hempty.false (σ (vtxZero n))).elim
        constructor
        · cases m with
          | zero => exact relToAbsMap_zero_injective _ _
          | succ m =>
              rw [injective_iff_map_eq_zero]; intro x hx
              have hx_ker : x ∈ LinearMap.ker (relToAbsMap _ _ (m + 1)) := hx
              rw [← range_connectingMap_eq_ker_relToAbsMap] at hx_ker
              rcases hx_ker with ⟨y, rfl⟩
              rw [@Subsingleton.elim _ (hsub m) y 0, map_zero]
        · intro u
          have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl (stdSimplexBdry 0 ×ˢ (Set.univ : Set F))) m) := by
            change cohomologyMap (subtypeIncl (stdSimplexBdry 0 ×ˢ (Set.univ : Set F))) m u = 0
            exact @Subsingleton.elim _ (hsub m) _ _
          rw [← range_relToAbsMap_eq_ker_pullback] at hu
          exact hu
      let pt0 : StdSimplex 0 := mkSimplex (fun _ : Fin 1 => 1) (by simp)
      let f0 : C(F, StdSimplex 0 × F) :=
        ⟨fun y => (pt0, y), continuous_const.prod_mk continuous_id⟩
      let g0 : C(StdSimplex 0 × F, F) := ContinuousMap.snd
      have hfg0 : f0.comp g0 = ContinuousMap.id (StdSimplex 0 × F) := by
        apply ContinuousMap.ext; intro p; exact Prod.ext (stdSimplex0_eq pt0 p.1) rfl
      have hgf0 : g0.comp f0 = ContinuousMap.id F := by ext y; rfl
      have hf0_bij : Function.Bijective (cohomologyMap f0 m) :=
        cohomologyMap_bijective_of_homotopyEquiv f0 g0
          (by rw [hfg0]; exact ContinuousMap.Homotopy.refl _)
          (by rw [hgf0]; exact ContinuousMap.Homotopy.refl _) m
      exact ⟨(LinearEquiv.ofBijective _ hrel_bij).trans (LinearEquiv.ofBijective _ hf0_bij)⟩
  | succ k ih =>
      rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES
        with ⟨δ, hExact, _⟩
      have hsub_horn : hornZero k ×ˢ (Set.univ : Set F) ⊆ stdSimplexBdry (k + 1) ×ˢ Set.univ :=
        fun _ hp => ⟨hornZero_subset_bdry k hp.1, trivial⟩
      have hT := hExact (StdSimplex (k + 1) × F) (stdSimplexBdry (k + 1) ×ˢ Set.univ)
        (hornZero k ×ˢ Set.univ) hsub_horn
      have hδ_bij : ∀ n : ℕ,
          Function.Bijective (δ (StdSimplex (k + 1) × F) (stdSimplexBdry (k + 1) ×ˢ Set.univ)
            (hornZero k ×ˢ Set.univ) hsub_horn n) := by
        intro n
        have hzero_n := hornZeroProd_relCohomology_subsingleton (F := F) k n
        have hzero_s := hornZeroProd_relCohomology_subsingleton (F := F) k (n + 1)
        rcases hT.2 n with ⟨_, hker, hrange⟩
        constructor
        · rw [injective_iff_map_eq_zero]; intro x hx
          have hx_ker : x ∈ LinearMap.ker (δ _ _ _ hsub_horn n) := hx
          rw [← hker] at hx_ker; rcases hx_ker with ⟨y, rfl⟩
          rw [@Subsingleton.elim _ hzero_n y 0, map_zero]
        · intro z
          have hz_ker : z ∈ LinearMap.ker (relCohomologyMap (ContinuousMap.id _) hsub_horn (n + 1)) := by
            change relCohomologyMap _ _ (n + 1) z = 0
            exact @Subsingleton.elim _ hzero_s _ _
          rw [← hrange] at hz_ker; exact hz_ker
      intro m
      cases m with
      | zero =>
          refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_succ_le_zero k)⟩
          have hzero0 := hornZeroProd_relCohomology_subsingleton (F := F) k 0
          exact ⟨fun a b => hT.1 (@Subsingleton.elim _ hzero0 _ _)⟩
      | succ m =>
          let eδ := LinearEquiv.ofBijective _ (hδ_bij m)
          have hAB : ∀ p : ↥(stdSimplexBdry (k + 1)) × F,
              (bdryProdHomeo (F := F) k).symm p ∈
                tripleSubSet (stdSimplexBdry (k + 1) ×ˢ Set.univ) (hornZero k ×ˢ Set.univ) ↔
              p ∈ hornSubP k := fun _ => Iff.rfl
          have hhomeo_bij :=
            HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.relCohomologyMap_bijective_of_homeomorph
              (bdryProdHomeo (F := F) k).symm hAB m
          let eh := LinearEquiv.ofBijective _ hhomeo_bij
          let ef := LinearEquiv.ofBijective _ (faceZeroProd_relCohomology_bijective (F := F) k m)
          let stepEquiv :
              RelSingCohomology (StdSimplex (k + 1) × F) (stdSimplexBdry (k + 1) ×ˢ Set.univ) (m + 1) ≃ₗ[ZMod 2]
              RelSingCohomology (StdSimplex k × F) (stdSimplexBdry k ×ˢ Set.univ) m :=
            eδ.symm.trans (eh.trans ef)
          refine ⟨fun hmk => ?_, fun hkm => ?_⟩
          · haveI : Subsingleton (RelSingCohomology (StdSimplex k × F)
                (stdSimplexBdry k ×ˢ Set.univ) m) := (ih m).1 (Nat.lt_of_succ_lt_succ hmk)
            exact Function.Injective.subsingleton stepEquiv.injective
          · rcases (ih m).2 (Nat.le_of_succ_le_succ hkm) with ⟨eIH⟩
            rw [Nat.succ_sub_succ_eq_sub]
            exact ⟨stepEquiv.trans eIH⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

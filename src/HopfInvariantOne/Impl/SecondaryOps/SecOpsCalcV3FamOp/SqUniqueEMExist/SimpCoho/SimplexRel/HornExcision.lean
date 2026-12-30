import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HomotopyFive

/-!
# Horn Contractibility and Face-0 Excision on `(∂Δ^{k+1}, Λ_0^{k+1})`

Proves `H^m(Δ^{k+1}, Λ_0^{k+1}; ℤ₂) = 0` via straight-line contraction to vertex `0`, and proves
`faceZeroIncl k : (Δ^k, ∂Δ^k) → (∂Δ^{k+1}, Λ_0^{k+1})` induces a bijection on relative cohomology
in all degrees by excision of `{t_0 > 1/2}` and radial deformation retraction onto face `0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux

/-- Typed barycentric coordinate of `t : StdSimplex n` at `i : Fin (n + 1)`. -/
def coord {n : ℕ} (t : StdSimplex n) (i : Fin (n + 1)) : NNReal := t.1 i

/-- Constructor for `StdSimplex n` from a typed `Fin (n + 1) → NNReal` coordinate map. -/
def mkSimplex {n : ℕ} (f : Fin (n + 1) → NNReal) (hf : ∑ i : Fin (n + 1), f i = 1) :
    StdSimplex n := ⟨f, hf⟩

lemma sum_coord {n : ℕ} (t : StdSimplex n) : ∑ i : Fin (n + 1), coord t i = 1 := t.2

lemma continuous_coord {n : ℕ} (i : Fin (n + 1)) : Continuous (fun t : StdSimplex n => coord t i) :=
  (continuous_apply i).comp continuous_subtype_val

lemma simplex_ext {n : ℕ} {x y : StdSimplex n} (h : ∀ i : Fin (n + 1), coord x i = coord y i) :
    x = y := Subtype.ext (funext h)

/-- The 0-th horn `Λ_0^{k+1} = { t ∈ Δ^{k+1} | ∃ i ≠ 0, t_i = 0 }`. -/
def hornZero (k : ℕ) : Set (StdSimplex (k + 1)) :=
  { t | ∃ i : Fin (k + 2), i ≠ 0 ∧ coord t i = 0 }

lemma hornZero_subset_bdry (k : ℕ) : hornZero k ⊆ stdSimplexBdry (k + 1) := by
  rintro t ⟨i, _, hi⟩; exact ⟨i, hi⟩

/-- Vertex `0` of `Δ^{k+1}`: `(1, 0, ..., 0)`. -/
noncomputable def vtxZero (k : ℕ) : StdSimplex (k + 1) :=
  mkSimplex (fun i : Fin (k + 2) => if i = 0 then 1 else 0) (by simp)

lemma vtxZero_mem_hornZero (k : ℕ) : vtxZero k ∈ hornZero k := by
  refine ⟨(0 : Fin (k + 1)).succ, Fin.succ_ne_zero 0, ?_⟩
  simp [vtxZero, coord, mkSimplex]

private def uNN (u : unitInterval) : NNReal := ⟨(u : ℝ), u.2.1⟩
private def oneSubUNN (u : unitInterval) : NNReal := ⟨1 - (u : ℝ), sub_nonneg.mpr u.2.2⟩

private lemma oneSubUNN_add_uNN (u : unitInterval) : oneSubUNN u + uNN u = 1 := by
  apply Subtype.ext; change (1 - (u : ℝ)) + (u : ℝ) = 1; ring

private lemma continuous_uNN : Continuous uNN :=
  continuous_subtype_val.subtype_mk (fun u => u.2.1)

private lemma continuous_oneSubUNN : Continuous oneSubUNN :=
  (continuous_const.sub continuous_subtype_val).subtype_mk (fun u => sub_nonneg.mpr u.2.2)

/-- Straight-line convex combination in `StdSimplex n`. -/
private noncomputable def simplexLerp {n : ℕ} (u : unitInterval) (x y : StdSimplex n) :
    StdSimplex n :=
  mkSimplex (fun i => oneSubUNN u * coord x i + uNN u * coord y i) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_coord, sum_coord,
      mul_one, mul_one, oneSubUNN_add_uNN])

private lemma continuous_simplexLerp {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    {f g : Z → StdSimplex n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : unitInterval × Z => simplexLerp p.1 (f p.2) (g p.2)) := by
  refine Continuous.subtype_mk (continuous_pi fun i : Fin (n + 1) => ?_) _
  exact ((continuous_oneSubUNN.comp continuous_fst).mul
      ((continuous_coord i).comp (hf.comp continuous_snd))).add
    ((continuous_uNN.comp continuous_fst).mul
      ((continuous_coord i).comp (hg.comp continuous_snd)))

private lemma simplexLerp_zero {n : ℕ} (x y : StdSimplex n) : simplexLerp 0 x y = x := by
  apply simplex_ext; intro i
  change oneSubUNN 0 * coord x i + uNN 0 * coord y i = coord x i
  have h0 : uNN 0 = 0 := Subtype.ext rfl
  have h1 : oneSubUNN 0 = 1 := Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)
  rw [h0, h1, one_mul, zero_mul, add_zero]

private lemma simplexLerp_one {n : ℕ} (x y : StdSimplex n) : simplexLerp 1 x y = y := by
  apply simplex_ext; intro i
  change oneSubUNN 1 * coord x i + uNN 1 * coord y i = coord y i
  have h0 : oneSubUNN 1 = 0 := Subtype.ext (by change (1 : ℝ) - 1 = 0; ring)
  have h1 : uNN 1 = 1 := Subtype.ext rfl
  rw [h0, h1, zero_mul, one_mul, zero_add]

/-- `H^m(Δ^{k+1}, Λ_0^{k+1}; ℤ₂) = 0` for all `k, m : ℕ`. -/
theorem hornZero_relCohomology_subsingleton (k m : ℕ) :
    Subsingleton (RelSingCohomology (StdSimplex (k + 1)) (hornZero k) m) := by
  let a₀ : ↥(hornZero k) := ⟨vtxZero k, vtxZero_mem_hornZero k⟩
  let hcX : ContinuousMap.Homotopy
      (ContinuousMap.const (StdSimplex (k + 1)) a₀.1) (ContinuousMap.id (StdSimplex (k + 1))) :=
    { toFun := fun p => simplexLerp p.1 a₀.1 p.2
      continuous_toFun := continuous_simplexLerp continuous_const continuous_id
      map_zero_left := fun x => simplexLerp_zero a₀.1 x
      map_one_left := fun x => simplexLerp_one a₀.1 x }
  have hmemA : ∀ p : unitInterval × ↥(hornZero k), simplexLerp p.1 a₀.1 p.2.1 ∈ hornZero k := by
    intro p; rcases p.2.2 with ⟨i, hi0, hi⟩
    refine ⟨i, hi0, ?_⟩
    change oneSubUNN p.1 * (if i = 0 then 1 else 0) + uNN p.1 * coord p.2.1 i = 0
    rw [if_neg hi0, hi, mul_zero, mul_zero, add_zero]
  let hcA : ContinuousMap.Homotopy
      (ContinuousMap.const (↥(hornZero k)) a₀) (ContinuousMap.id (↥(hornZero k))) :=
    { toFun := fun p => ⟨simplexLerp p.1 a₀.1 p.2.1, hmemA p⟩
      continuous_toFun :=
        (continuous_simplexLerp continuous_const continuous_subtype_val).subtype_mk hmemA
      map_zero_left := fun x => Subtype.ext (hcX.map_zero_left x.1)
      map_one_left := fun x => Subtype.ext (hcX.map_one_left x.1) }
  exact relSingCohomology_subsingleton_of_contractible a₀ hcX hcA m

/-- Coordinate formulas for `faceMap 0`. -/
lemma faceMap_zero_coord_zero {k : ℕ} (s : StdSimplex k) :
    coord (faceMap (0 : Fin (k + 2)) s) 0 = 0 := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin (k + 2))) s).1 (0 : Fin (k + 2)) = 0
  simp only [SimplexCategory.toTopMap]
  apply Finset.sum_eq_zero; intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact absurd hj (Fin.succ_ne_zero j)

lemma faceMap_zero_coord_succ {k : ℕ} (s : StdSimplex k) (j : Fin (k + 1)) :
    coord (faceMap (0 : Fin (k + 2)) s) j.succ = coord s j := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin (k + 2))) s).1 j.succ = coord s j
  simp only [SimplexCategory.toTopMap]
  refine (Finset.sum_eq_single j ?_ ?_).trans rfl
  · intro r hr hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact absurd (Fin.succ_injective _ hr) hne
  · intro hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact absurd rfl hj

/-- Inclusion of the 0-th face `Δ^k → ∂Δ^{k+1}`. -/
noncomputable def faceZeroIncl (k : ℕ) : C(StdSimplex k, ↥(stdSimplexBdry (k + 1))) :=
  ⟨fun s => ⟨faceMap 0 s, faceMap_mem_stdSimplexBdry 0 s⟩,
   (faceMap (0 : Fin (k + 2))).continuous.subtype_mk (fun s => faceMap_mem_stdSimplexBdry 0 s)⟩

lemma faceZeroIncl_mapsTo (k : ℕ) :
    Set.MapsTo (faceZeroIncl k) (stdSimplexBdry k)
      (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) := by
  rintro s ⟨j, hj⟩
  refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
  change coord (faceMap (0 : Fin (k + 2)) s) j.succ = 0
  rw [faceMap_zero_coord_succ]; exact hj

/-- Excised open cap `{ t ∈ ∂Δ^{k+1} | t_0 > 1/2 }`. -/
private def capOpen (k : ℕ) : Set (↥(stdSimplexBdry (k + 1))) :=
  { t | (1 / 2 : ℝ) < (coord t.1 0 : ℝ) }

private lemma closure_capOpen_subset_interior_horn (k : ℕ) :
    closure (capOpen k) ⊆ interior (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) := by
  have hcont : Continuous (fun t : ↥(stdSimplexBdry (k + 1)) => (coord t.1 0 : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_coord 0).comp continuous_subtype_val)
  have hclosed : IsClosed { t : ↥(stdSimplexBdry (k + 1)) | (1 / 2 : ℝ) ≤ (coord t.1 0 : ℝ) } :=
    isClosed_le continuous_const hcont
  have hopen : IsOpen { t : ↥(stdSimplexBdry (k + 1)) | (0 : ℝ) < (coord t.1 0 : ℝ) } :=
    isOpen_lt continuous_const hcont
  have hsub_open : { t : ↥(stdSimplexBdry (k + 1)) | (0 : ℝ) < (coord t.1 0 : ℝ) } ⊆
      tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k) := by
    intro t (ht : (0 : ℝ) < (coord t.1 0 : ℝ))
    rcases t.2 with ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    intro h0; subst h0
    have hz : (coord t.1 0 : ℝ) = 0 := by exact_mod_cast hi
    linarith
  have h1 : closure (capOpen k) ⊆
      { t : ↥(stdSimplexBdry (k + 1)) | (1 / 2 : ℝ) ≤ (coord t.1 0 : ℝ) } :=
    closure_minimal (fun t (ht : (1 / 2 : ℝ) < (coord t.1 0 : ℝ)) => le_of_lt ht) hclosed
  have h2 : { t : ↥(stdSimplexBdry (k + 1)) | (1 / 2 : ℝ) ≤ (coord t.1 0 : ℝ) } ⊆
      { t : ↥(stdSimplexBdry (k + 1)) | (0 : ℝ) < (coord t.1 0 : ℝ) } :=
    fun t (ht : (1 / 2 : ℝ) ≤ (coord t.1 0 : ℝ)) => by
      change (0 : ℝ) < (coord t.1 0 : ℝ); linarith
  exact (h1.trans h2).trans (interior_maximal hsub_open hopen)

/-- Sum of coordinates `1, ..., k+1` on `W = (capOpen k)ᶜ`. -/
private def tailSum {k : ℕ} (t : ↥((capOpen k)ᶜ)) : NNReal :=
  ∑ j : Fin (k + 1), coord t.1.1 j.succ

private lemma tailSum_ne_zero {k : ℕ} (t : ↥((capOpen k)ᶜ)) : tailSum t ≠ 0 := by
  have hle : (coord t.1.1 0 : ℝ) ≤ 1 / 2 := not_lt.mp t.2
  have hsum : coord t.1.1 0 + tailSum t = 1 := by
    have := sum_coord t.1.1; rw [Fin.sum_univ_succ] at this; exact this
  intro h0; rw [h0, add_zero] at hsum
  have : (coord t.1.1 0 : ℝ) = 1 := by exact_mod_cast hsum
  linarith

private lemma faceZeroIncl_mem_W {k : ℕ} (s : StdSimplex k) :
    faceZeroIncl k s ∈ (capOpen k)ᶜ := by
  change ¬ ((1 / 2 : ℝ) < (coord (faceMap (0 : Fin (k + 2)) s) 0 : ℝ))
  rw [faceMap_zero_coord_zero]; norm_num

/-- Face `0` inclusion into `W = (capOpen k)ᶜ`. -/
private noncomputable def faceZeroToW (k : ℕ) : C(StdSimplex k, ↥((capOpen k)ᶜ)) :=
  ⟨fun s => ⟨faceZeroIncl k s, faceZeroIncl_mem_W s⟩,
   (faceZeroIncl k).continuous.subtype_mk (fun s => faceZeroIncl_mem_W s)⟩

private lemma retractW_sum {k : ℕ} (t : ↥((capOpen k)ᶜ)) :
    ∑ j : Fin (k + 1), coord t.1.1 j.succ / tailSum t = 1 := by
  rw [← Finset.sum_div]; exact div_self (tailSum_ne_zero t)

/-- Radial retraction `W → Δ^k` dividing the tail coordinates by `tailSum`. -/
private noncomputable def retractW (k : ℕ) : C(↥((capOpen k)ᶜ), StdSimplex k) :=
  ⟨fun t => mkSimplex (fun j => coord t.1.1 j.succ / tailSum t) (retractW_sum t),
   Continuous.subtype_mk (continuous_pi fun j : Fin (k + 1) =>
     ((continuous_coord j.succ).comp (continuous_subtype_val.comp continuous_subtype_val)).div
     (continuous_finset_sum _ fun l _ =>
       (continuous_coord l.succ).comp (continuous_subtype_val.comp continuous_subtype_val))
     (fun t => tailSum_ne_zero t)) (fun t => retractW_sum t)⟩

private lemma retractW_comp_faceZeroToW (k : ℕ) :
    (retractW k).comp (faceZeroToW k) = ContinuousMap.id (StdSimplex k) := by
  apply ContinuousMap.ext; intro s; apply simplex_ext; intro j
  have hts : tailSum (faceZeroToW k s) = 1 := by
    change ∑ l : Fin (k + 1), coord (faceMap (0 : Fin (k + 2)) s) l.succ = 1
    simp only [faceMap_zero_coord_succ]; exact sum_coord s
  change coord (faceMap (0 : Fin (k + 2)) s) j.succ / tailSum (faceZeroToW k s) = coord s j
  rw [faceMap_zero_coord_succ, hts, div_one]

private lemma retractW_mapsTo_bdry (k : ℕ) :
    Set.MapsTo (retractW k)
      { t : ↥((capOpen k)ᶜ) | t.1 ∈ tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k) }
      (stdSimplexBdry k) := by
  rintro t ⟨i, hi0, hi⟩
  rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
  refine ⟨j, ?_⟩
  change coord t.1.1 j.succ / tailSum t = 0
  rw [hi, zero_div]

private lemma faceZeroToW_mapsTo_horn (k : ℕ) :
    Set.MapsTo (faceZeroToW k) (stdSimplexBdry k)
      { t : ↥((capOpen k)ᶜ) | t.1 ∈ tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k) } :=
  faceZeroIncl_mapsTo k

private noncomputable def homotopyWVal {k : ℕ} (p : unitInterval × ↥((capOpen k)ᶜ)) :
    StdSimplex (k + 1) :=
  simplexLerp p.1 ((faceZeroToW k (retractW k p.2)).1.1) p.2.1.1

private lemma homotopyWVal_mem_bdry {k : ℕ} (p : unitInterval × ↥((capOpen k)ᶜ)) :
    homotopyWVal p ∈ stdSimplexBdry (k + 1) := by
  by_cases h0 : coord p.2.1.1 0 = 0
  · refine ⟨0, ?_⟩
    change oneSubUNN p.1 * coord (faceMap (0 : Fin (k + 2)) (retractW k p.2)) 0 +
      uNN p.1 * coord p.2.1.1 0 = 0
    rw [faceMap_zero_coord_zero, h0, mul_zero, mul_zero, add_zero]
  · rcases p.2.1.2 with ⟨i, hi⟩
    have hi0 : i ≠ 0 := fun heq => h0 (heq ▸ hi)
    rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
    refine ⟨j.succ, ?_⟩
    change oneSubUNN p.1 * coord (faceMap (0 : Fin (k + 2)) (retractW k p.2)) j.succ +
      uNN p.1 * coord p.2.1.1 j.succ = 0
    rw [faceMap_zero_coord_succ]
    change oneSubUNN p.1 * (coord p.2.1.1 j.succ / tailSum p.2) +
      uNN p.1 * coord p.2.1.1 j.succ = 0
    have hi' : coord p.2.1.1 j.succ = 0 := hi
    rw [hi', zero_div, mul_zero, mul_zero, add_zero]

private lemma homotopyWVal_mem_W {k : ℕ} (p : unitInterval × ↥((capOpen k)ᶜ)) :
    (⟨homotopyWVal p, homotopyWVal_mem_bdry p⟩ : ↥(stdSimplexBdry (k + 1))) ∈ (capOpen k)ᶜ := by
  change ¬ ((1 / 2 : ℝ) < (coord (homotopyWVal p) 0 : ℝ))
  have hle : (coord p.2.1.1 0 : ℝ) ≤ 1 / 2 := not_lt.mp p.2.2
  have hy0 : (coord (homotopyWVal p) 0 : ℝ) = (p.1 : ℝ) * (coord p.2.1.1 0 : ℝ) := by
    change (oneSubUNN p.1 : ℝ) * (coord (faceMap (0 : Fin (k + 2)) (retractW k p.2)) 0 : ℝ) +
      (uNN p.1 : ℝ) * (coord p.2.1.1 0 : ℝ) = (p.1 : ℝ) * (coord p.2.1.1 0 : ℝ)
    rw [faceMap_zero_coord_zero]; simp [uNN]
  rw [hy0]
  have hu : (p.1 : ℝ) ≤ 1 := p.1.2.2
  have hp0 : 0 ≤ (coord p.2.1.1 0 : ℝ) := (coord p.2.1.1 0).2
  nlinarith

/-- Straight-line homotopy `faceZeroToW ∘ retractW ≃ id_W` preserving `W ∩ Λ_0^{k+1}`. -/
private noncomputable def homotopyW (k : ℕ) :
    ContinuousMap.Homotopy
      ((faceZeroToW k).comp (retractW k)) (ContinuousMap.id ↥((capOpen k)ᶜ)) :=
  { toFun := fun p => ⟨⟨homotopyWVal p, homotopyWVal_mem_bdry p⟩, homotopyWVal_mem_W p⟩
    continuous_toFun :=
      ((continuous_simplexLerp
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((faceZeroToW k).comp (retractW k)).continuous))
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          (fun p => homotopyWVal_mem_bdry p)).subtype_mk (fun p => homotopyWVal_mem_W p)
    map_zero_left := fun t =>
      Subtype.ext (Subtype.ext (simplexLerp_zero (faceZeroToW k (retractW k t)).1.1 t.1.1))
    map_one_left := fun t =>
      Subtype.ext (Subtype.ext (simplexLerp_one (faceZeroToW k (retractW k t)).1.1 t.1.1)) }

/-- `faceZeroIncl k : (Δ^k, ∂Δ^k) → (∂Δ^{k+1}, Λ_0^{k+1})` induces a bijection on relative
cohomology in every degree `m`. -/
theorem faceZeroIncl_relCohomology_bijective (k m : ℕ) :
    Function.Bijective (relCohomologyMap (faceZeroIncl k) (faceZeroIncl_mapsTo k) m) := by
  let A_W : Set (↥((capOpen k)ᶜ)) :=
    { t | t.1 ∈ tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k) }
  have hexc := HopfInvariantOne.Impl.Cohomology.Main.excision
    (capOpen k) (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k))
    (closure_capOpen_subset_interior_horn k) m
  have hW_abs : ∀ n, Function.Bijective (cohomologyMap (faceZeroToW k) n) := fun n =>
    cohomologyMap_bijective_of_homotopyEquiv (faceZeroToW k) (retractW k) (homotopyW k)
      (by rw [retractW_comp_faceZeroToW]; exact ContinuousMap.Homotopy.refl _) n
  have hW_sub : ∀ n, Function.Bijective
      (cohomologyMap (restrictSub (faceZeroToW k) (faceZeroToW_mapsTo_horn k)) n) := by
    intro n
    let gSub : C(↥A_W, ↥(stdSimplexBdry k)) := restrictSub (retractW k) (retractW_mapsTo_bdry k)
    have hmemSub : ∀ p : unitInterval × ↥A_W, homotopyW k (p.1, p.2.1) ∈ A_W := by
      intro p; rcases p.2.2 with ⟨i, hi0, hi⟩
      rcases Fin.exists_succ_eq.mpr hi0 with ⟨j, rfl⟩
      refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
      change oneSubUNN p.1 * coord (faceMap (0 : Fin (k + 2)) (retractW k p.2.1)) j.succ +
        uNN p.1 * coord p.2.1.1.1 j.succ = 0
      rw [faceMap_zero_coord_succ]
      change oneSubUNN p.1 * (coord p.2.1.1.1 j.succ / tailSum p.2.1) +
        uNN p.1 * coord p.2.1.1.1 j.succ = 0
      rw [hi, zero_div, mul_zero, mul_zero, add_zero]
    let hSub : ContinuousMap.Homotopy
        ((restrictSub (faceZeroToW k) (faceZeroToW_mapsTo_horn k)).comp gSub)
        (ContinuousMap.id ↥A_W) :=
      { toFun := fun p => ⟨homotopyW k (p.1, p.2.1), hmemSub p⟩
        continuous_toFun :=
          ((homotopyW k).continuous.comp (continuous_fst.prod_mk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk hmemSub
        map_zero_left := fun t => Subtype.ext ((homotopyW k).map_zero_left t.1)
        map_one_left := fun t => Subtype.ext ((homotopyW k).map_one_left t.1) }
    have hcomp_id : gSub.comp (restrictSub (faceZeroToW k) (faceZeroToW_mapsTo_horn k)) =
        ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro s; apply Subtype.ext
      exact congrArg (fun f : C(StdSimplex k, StdSimplex k) => f s.1)
        (retractW_comp_faceZeroToW k)
    exact cohomologyMap_bijective_of_homotopyEquiv
      (restrictSub (faceZeroToW k) (faceZeroToW_mapsTo_horn k)) gSub hSub
      (by rw [hcomp_id]; exact ContinuousMap.Homotopy.refl _) n
  have hW_rel := relCohomologyMap_bijective_of_abs_bijective
    (faceZeroToW k) (faceZeroToW_mapsTo_horn k) hW_abs hW_sub m
  have hcomp := HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
    (subtypeIncl ((capOpen k)ᶜ)) (fun _ hx => hx)
    (faceZeroToW k) (faceZeroToW_mapsTo_horn k) m
  have hfun : (relCohomologyMap (faceZeroIncl k) (faceZeroIncl_mapsTo k) m :
      RelSingCohomology (↥(stdSimplexBdry (k + 1)))
        (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) m →
      RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m) =
    (relCohomologyMap (faceZeroToW k) (faceZeroToW_mapsTo_horn k) m) ∘
      (relCohomologyMap (subtypeIncl ((capOpen k)ᶜ)) (fun _ hx => hx) m) := by
    funext x; exact LinearMap.congr_fun hcomp x
  rw [hfun]; exact hW_rel.comp hexc

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

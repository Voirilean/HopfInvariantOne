import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom

/-!
# Block Products `((ℝP^∞)^n)^L`, Dual Cycles, and Naturality of `evalPolyRing`

Provides:
1. Naturality of `sqList`, `cupPow`, `evalPolyMonomial`, `evalPolyRing`, and `gradedCohMap`.
2. Characteristic-2 identity `cupPow (∑ r, u r) (2 ^ p) = ∑ r, cupPow (u r) (2 ^ p)`.
3. Block product spaces `RPBlock RP n L = ((ℝP^∞)^n)^L`, projections `blockProj`,
   exterior products `blockExtProd`, dual shuffle cycles `exists_iterCycle` and `exists_blockCycle`,
   and the distributive expansion of products of sums over block indices.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.BlockEval

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom

noncomputable section

/-! ### 1. Naturality of `GradedCoh`, `sqList`, and `evalPolyRing` -/

lemma cohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X :=
  Subtype.ext (funext fun _ => rfl)

lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {a b : ℕ} (h : a = b) (u : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h u) = cohomologyCast h (cohomologyMap f a u) := by
  subst h; rfl

lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (u : SingCohomology Z n) :
    cohomologyMap (g.comp f) n u = cohomologyMap f n (cohomologyMap g n u) := by
  cases n with
  | zero => exact Subtype.ext (funext fun σ => rfl)
  | succ m =>
    refine Submodule.Quotient.induction_on _ u fun φ => ?_
    rfl

def gradedCohMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    GradedCoh Y →* GradedCoh X where
  toFun a := ⟨a.deg, cohomologyMap f a.deg a.val⟩
  map_one' := gradedCoh_eq_iff.mpr ⟨rfl, cohomologyMap_one f⟩
  map_mul' a b := gradedCoh_eq_iff.mpr ⟨rfl, cupProduct_natural f a.deg b.deg a.val b.val⟩

lemma gradedCohMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (a : GradedCoh Z) :
    gradedCohMap (g.comp f) a = gradedCohMap f (gradedCohMap g a) :=
  gradedCoh_eq_iff.mpr ⟨rfl, cohomologyMap_comp_apply g f a.deg a.val⟩

lemma gradedCoh_prod_deg {X : Type} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → GradedCoh X) :
    (∏ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).deg + ·) ih

lemma cohomologyMap_sqList {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (x : SingCohomology Y n) :
    ∀ I : List ℕ,
      cohomologyMap f (n + I.sum) (sqList S I n x) = sqList S I n (cohomologyMap f n x)
  | [] => rfl
  | a :: rest => by
    simp only [sqList]
    rw [cohomologyMap_cast, ← hS.natural a f, cohomologyMap_sqList hS f n x rest]

lemma cohomologyMap_cupPow {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {d : ℕ} (u : SingCohomology Y d) (e : ℕ) :
    cohomologyMap f (e * d) (cupPow u e) = cupPow (cohomologyMap f d u) e := by
  have h1 : gradedCohMap f ((⟨d, u⟩ : GradedCoh Y) ^ e) = (gradedCohMap f ⟨d, u⟩) ^ e :=
    map_pow (gradedCohMap f) _ e
  rw [gradedCoh_pow_eq, gradedCoh_pow_eq] at h1
  exact gradedCoh_val_eq h1

lemma cohomologyMap_evalPolyMonomial {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {c : ℕ → ℕ} {k : ℕ} (f : C(X, Y))
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology Y d) (m : PolyMonomial c k) :
    cohomologyMap f k (evalPolyMonomial g m) =
      evalPolyMonomial (fun d j => cohomologyMap f d (g d j)) m := by
  refine gradedCoh_val_eq ?_
  change gradedCohMap f ⟨k, evalPolyMonomial g m⟩ =
    ⟨k, evalPolyMonomial (fun d j => cohomologyMap f d (g d j)) m⟩
  unfold evalPolyMonomial
  rw [gradedCoh_cohomologyCast, gradedCoh_cohomologyCast, ← gradedCoh_list_prod_eq,
    ← gradedCoh_list_prod_eq, map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  change gradedCohMap f ⟨m.1 p * p.1, cupPow (g p.1 p.2) (m.1 p)⟩ =
    ⟨m.1 p * p.1, cupPow (cohomologyMap f p.1 (g p.1 p.2)) (m.1 p)⟩
  exact gradedCoh_eq_iff.mpr ⟨rfl, cohomologyMap_cupPow f (g p.1 p.2) (m.1 p)⟩

lemma cohomologyMap_evalPolyRing {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {c : ℕ → ℕ} (f : C(X, Y))
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology Y d) (k : ℕ)
    (v : PolyMonomial c k →₀ ZMod 2) :
    cohomologyMap f k (evalPolyRing g k v) =
      evalPolyRing (fun d j => cohomologyMap f d (g d j)) k v := by
  change cohomologyMap f k (v.sum fun m a => a • evalPolyMonomial g m) =
    v.sum fun m a => a • evalPolyMonomial (fun d j => cohomologyMap f d (g d j)) m
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, cohomologyMap_evalPolyMonomial]

/-! ### 2. Characteristic-2 `2^p`-th Cup Power of a Sum -/

lemma cupPow_one_eq {X : Type} [TopologicalSpace X] {d : ℕ} (u : SingCohomology X d) :
    cupPow u 1 = cohomologyCast (one_mul d).symm u := by
  have h1 : (⟨1 * d, cupPow u 1⟩ : GradedCoh X) = ⟨d, u⟩ := by
    rw [← gradedCoh_pow_eq, pow_one]
  exact gradedCoh_val_eq (h1.trans (gradedCoh_cohomologyCast (one_mul d).symm u).symm)

lemma cupPow_zero_eq_zero {X : Type} [TopologicalSpace X] {d e : ℕ} (he : 1 ≤ e) :
    cupPow (0 : SingCohomology X d) e = 0 := by
  cases e with
  | zero => omega
  | succ m =>
    simp only [cupPow, map_zero, LinearMap.zero_apply]

lemma cupPow_two_pow_add {X : Type} [TopologicalSpace X] {d : ℕ}
    (a b : SingCohomology X d) :
    ∀ p : ℕ, cupPow (a + b) (2 ^ p) = cupPow a (2 ^ p) + cupPow b (2 ^ p)
  | 0 => by
    rw [pow_zero, cupPow_one_eq, cupPow_one_eq, cupPow_one_eq, map_add]
  | p + 1 => by
    have h2 : 2 ^ p * d + 2 ^ p * d = 2 ^ (p + 1) * d := by rw [pow_succ]; ring
    have hsq : ∀ u : SingCohomology X d,
        cupPow u (2 ^ (p + 1)) =
          cohomologyCast h2
            (cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow u (2 ^ p)) (cupPow u (2 ^ p))) := by
      intro u
      have h1 : (⟨2 ^ (p + 1) * d, cupPow u (2 ^ (p + 1))⟩ : GradedCoh X) =
          (⟨2 ^ p * d, cupPow u (2 ^ p)⟩ : GradedCoh X) * ⟨2 ^ p * d, cupPow u (2 ^ p)⟩ := by
        rw [← gradedCoh_pow_eq, ← gradedCoh_pow_eq, pow_succ, pow_mul, sq]
      exact gradedCoh_val_eq (h1.trans (gradedCoh_cohomologyCast h2 _).symm)
    rw [hsq (a + b), hsq a, hsq b, cupPow_two_pow_add a b p]
    simp_rw [map_add, LinearMap.add_apply, map_add]
    have hcomm : cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow b (2 ^ p)) (cupPow a (2 ^ p)) =
        cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow a (2 ^ p)) (cupPow b (2 ^ p)) := by
      rw [cupProduct_comm]; rfl
    rw [hcomm]
    set x := cohomologyCast h2 (cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow a (2 ^ p)) (cupPow a (2 ^ p)))
    set y := cohomologyCast h2 (cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow a (2 ^ p)) (cupPow b (2 ^ p)))
    set z := cohomologyCast h2 (cupProduct (2 ^ p * d) (2 ^ p * d) (cupPow b (2 ^ p)) (cupPow b (2 ^ p)))
    have hyy : y + y = 0 := by
      have h1 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) y, ← add_smul, h1, zero_smul]
    rw [add_assoc x, ← add_assoc y y z, hyy, zero_add]

lemma cupPow_two_pow_sum {X : Type} [TopologicalSpace X] {d : ℕ} {ι : Type*}
    (s : Finset ι) (u : ι → SingCohomology X d) (p : ℕ) :
    cupPow (∑ r ∈ s, u r) (2 ^ p) = ∑ r ∈ s, cupPow (u r) (2 ^ p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact cupPow_zero_eq_zero (Nat.one_le_pow p 2 (by norm_num))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, cupPow_two_pow_add, ih, Finset.sum_insert ha]

/-! ### 3. Block Products `((ℝP^∞)^n)^L` and Dual Shuffle Cycles -/

def RPBlock (RP : RealProjectiveSpaceData) (n : ℕ) : ℕ → Type
  | 0 => PUnit
  | L + 1 => RPProd RP n × RPBlock RP n L

instance instTopRPBlock (RP : RealProjectiveSpaceData) (n : ℕ) :
    ∀ L : ℕ, TopologicalSpace (RPBlock RP n L)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | L + 1 => @instTopologicalSpaceProd (RPProd RP n) (RPBlock RP n L)
      (instTopRPProd RP n) (instTopRPBlock RP n L)

def blockProj (RP : RealProjectiveSpaceData) (n : ℕ) :
    ∀ {L : ℕ}, Fin L → C(RPBlock RP n L, RPProd RP n)
  | 0, i => Fin.elim0 i
  | L + 1, i => Fin.cases ContinuousMap.fst (fun j => (blockProj RP n j).comp ContinuousMap.snd) i

set_option linter.unusedVariables false in
def blockExtProd (RP : RealProjectiveSpaceData) (n : ℕ) :
    ∀ {L : ℕ} (d : Fin L → ℕ), (∀ r : Fin L, SingCohomology (RPProd RP n) (d r)) →
      SingCohomology (RPBlock RP n L) (∑ r : Fin L, d r)
  | 0, _, _ => cohomologyCast (by simp) (cohomologyOne PUnit)
  | L + 1, d, u =>
      cohomologyCast (by rw [Fin.sum_univ_succ])
        (cupProduct (d 0) (∑ j : Fin L, d j.succ)
          (cohomologyMap ContinuousMap.fst (d 0) (u 0))
          (cohomologyMap ContinuousMap.snd (∑ j : Fin L, d j.succ)
            (blockExtProd RP n (fun j => d j.succ) (fun j => u j.succ))))

lemma gradedCoh_blockExtProd (RP : RealProjectiveSpaceData) (n : ℕ) :
    ∀ {L : ℕ} (g : Fin L → GradedCoh (RPProd RP n)),
      (⟨∑ r : Fin L, (g r).deg, blockExtProd RP n (fun r => (g r).deg) (fun r => (g r).val)⟩ :
        GradedCoh (RPBlock RP n L)) =
        ∏ r : Fin L, gradedCohMap (blockProj RP n r) (g r)
  | 0, _ => gradedCoh_eq_iff.mpr ⟨by simp; rfl, by simp [blockExtProd, cohomologyCast_trans]; rfl⟩
  | L + 1, g => by
    rw [Fin.prod_univ_succ]
    have ih := gradedCoh_blockExtProd RP n (fun j : Fin L => g j.succ)
    have htail : gradedCohMap (ContinuousMap.snd : C(RPBlock RP n (L + 1), RPBlock RP n L))
        (⟨∑ j : Fin L, (g j.succ).deg,
          blockExtProd RP n (fun j => (g j.succ).deg) (fun j => (g j.succ).val)⟩) =
        ∏ j : Fin L, gradedCohMap (blockProj RP n j.succ) (g j.succ) := by
      rw [ih, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← gradedCohMap_comp]; rfl
    rw [← htail]
    exact gradedCoh_eq_iff.mpr ⟨by
      change ∑ r : Fin (L + 1), (g r).deg = (g 0).deg + ∑ j : Fin L, (g j.succ).deg
      rw [Fin.sum_univ_succ], by
      simp only [blockExtProd, cohomologyCast_trans]; rfl⟩

/-- Iterated shuffle cycles on `(ℝP^∞)^m` dual to `monomClass RP m s`. -/
theorem exists_iterCycle (RP : RealProjectiveSpaceData) {S : SteenrodSquareOperations}
    (hRP : RealProjectiveSpaceAxioms S RP) :
    ∀ (m : ℕ) (s : Fin m → ℕ) (d : ℕ), monomDeg m s = d →
      ∃ (z : SingChain (RPProd RP m) d) (hz : IsCycle z),
        ∀ (r : Fin m → ℕ) (h : monomDeg m r = d),
          evalCohomLinear z hz (cohomologyCast h (monomClass RP m r)) =
            if r = s then 1 else 0
  | 0, s, d, hd => by
    have hd0 : d = 0 := by rw [← hd]; simp [monomDeg]
    subst hd0
    let σ₀ : SingSimplex PUnit 0 := ContinuousMap.const _ PUnit.unit
    refine ⟨Finsupp.single σ₀ 1, trivial, fun r h => ?_⟩
    have hrs : r = s := funext fun j => Fin.elim0 j
    rw [if_pos hrs]
    change evalCochain (cohomologyCast h (monomClass RP 0 r)).1 (Finsupp.single σ₀ 1) = 1
    rw [evalCochain_single]
    simp only [monomClass, cohomologyCast_trans]; rfl
  | m + 1, s, d, hd => by
    letI : TopologicalSpace RP.space := RP.top
    have hd' : 2 ^ (s 0) + monomDeg m (Fin.tail s) = d := by rw [← monomDeg_succ, hd]
    subst hd'
    obtain ⟨z₁, hz₁, hev₁⟩ := exists_cycle_eval_eq_one (hRP.pow_ne_zero (2 ^ (s 0)))
    obtain ⟨z₂, hz₂, hev₂⟩ := exists_iterCycle RP hRP m (Fin.tail s) (monomDeg m (Fin.tail s)) rfl
    refine ⟨shuffleChain (2 ^ (s 0)) (monomDeg m (Fin.tail s)) z₁ z₂,
      isCycle_shuffleChain hz₁ hz₂, fun r h => ?_⟩
    have hdeg_r : 2 ^ (r 0) + monomDeg m (Fin.tail r) = 2 ^ (s 0) + monomDeg m (Fin.tail s) := by
      rw [← monomDeg_succ, h]
    have hcast : cohomologyCast h (monomClass RP (m + 1) r) =
        cohomologyCast hdeg_r
          (cupProduct (2 ^ (r 0)) (monomDeg m (Fin.tail r))
            (cohomologyMap ContinuousMap.fst (2 ^ (r 0)) (cupPowOdd RP.x (2 ^ (r 0))))
            (cohomologyMap ContinuousMap.snd (monomDeg m (Fin.tail r))
              (monomClass RP m (Fin.tail r)))) := by
      simp only [monomClass, cohomologyCast_trans]; rfl
    rw [hcast]
    trans (if hap : 2 ^ (r 0) = 2 ^ (s 0) then
      evalCohomLinear z₁ hz₁ (cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0)))) *
        evalCohomLinear z₂ hz₂
          (cohomologyCast (by omega : monomDeg m (Fin.tail r) = monomDeg m (Fin.tail s))
            (monomClass RP m (Fin.tail r)))
    else 0)
    · exact @evalCohomLinear_cup_shuffle RP.space (RPProd RP m) RP.top (instTopRPProd RP m)
        _ _ _ _ hdeg_r
        (cupPowOdd RP.x (2 ^ (r 0))) (monomClass RP m (Fin.tail r)) z₁ hz₁ z₂ hz₂
    by_cases hap : 2 ^ (r 0) = 2 ^ (s 0)
    · rw [dif_pos hap]
      have hr0 : r 0 = s 0 := Nat.pow_right_injective (by omega : 2 ≤ 2) hap
      have h1 : evalCohomLinear z₁ hz₁ (cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0)))) = 1 := by
        have hcup : cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0))) = cupPowOdd RP.x (2 ^ (s 0)) := by
          generalize hq : r 0 = a at hr0 hap ⊢; subst hr0; rfl
        rw [hcup, hev₁]
      rw [h1, one_mul, hev₂]
      by_cases htail : Fin.tail r = Fin.tail s
      · have hrs : r = s := funext fun j => Fin.cases hr0 (fun k => congrFun htail k) j
        rw [if_pos htail, if_pos hrs]
      · have hrs : r ≠ s := fun hc => htail (by rw [hc])
        rw [if_neg htail, if_neg hrs]
    · rw [dif_neg hap]
      have hrs : r ≠ s := fun hc => hap (by rw [hc])
      rw [if_neg hrs]

lemma evalCohomLinear_cast {X : Type} [TopologicalSpace X] {a b : ℕ} (hab : a = b)
    (z : SingChain X a) (hz : IsCycle z) (hZ : IsCycle (hab ▸ z))
    (u : SingCohomology X a) :
    evalCohomLinear (hab ▸ z) hZ (cohomologyCast hab u) = evalCohomLinear z hz u := by
  subst hab; rfl

/-- Block shuffle cycle on `RPBlock RP n L` built from per-block cycles `z_r`. -/
theorem exists_blockCycle (RP : RealProjectiveSpaceData) (n : ℕ) :
    ∀ {L : ℕ} (dt : Fin L → ℕ) (z : ∀ r : Fin L, SingChain (RPProd RP n) (dt r))
      (hz : ∀ r : Fin L, IsCycle (z r)),
      ∃ (Z : SingChain (RPBlock RP n L) (∑ r : Fin L, dt r)) (hZ : IsCycle Z),
        ∀ (d : Fin L → ℕ) (h : ∑ r : Fin L, d r = ∑ r : Fin L, dt r)
          (u : ∀ r : Fin L, SingCohomology (RPProd RP n) (d r)),
          evalCohomLinear Z hZ (cohomologyCast h (blockExtProd RP n d u)) =
            if hd : d = dt then
              ∏ r : Fin L, evalCohomLinear (z r) (hz r) (cohomologyCast (congrFun hd r) (u r))
            else 0
  | 0, dt, z, hz => by
    let σ₀ : SingSimplex PUnit 0 := ContinuousMap.const _ PUnit.unit
    refine ⟨Finsupp.single σ₀ 1, trivial, fun d h u => ?_⟩
    have hdd : d = dt := funext fun r => Fin.elim0 r
    rw [dif_pos hdd]
    conv_rhs => rw [Finset.univ_eq_empty, Finset.prod_empty]
    change evalCochain (cohomologyCast h (blockExtProd RP n d u)).1 (Finsupp.single σ₀ 1) = 1
    rw [evalCochain_single]
    simp only [blockExtProd, cohomologyCast_trans]; rfl
  | L + 1, dt, z, hz => by
    obtain ⟨Zt, hZt, hev_t⟩ :=
      exists_blockCycle RP n (fun j : Fin L => dt j.succ) (fun j => z j.succ) (fun j => hz j.succ)
    have hsum_dt : dt 0 + ∑ j : Fin L, dt j.succ = ∑ r : Fin (L + 1), dt r :=
      (Fin.sum_univ_succ dt).symm
    let Z : SingChain (RPBlock RP n (L + 1)) (∑ r : Fin (L + 1), dt r) :=
      hsum_dt ▸ shuffleChain (dt 0) (∑ j : Fin L, dt j.succ) (z 0) Zt
    have hZ : IsCycle Z := by
      have haux : ∀ {a b : ℕ} (hab : a = b) (c : SingChain (RPBlock RP n (L + 1)) a),
          IsCycle c → IsCycle (hab ▸ c) := fun hab _ hc => by subst hab; exact hc
      exact haux hsum_dt _ (isCycle_shuffleChain (hz 0) hZt)
    refine ⟨Z, hZ, fun d h u => ?_⟩
    have hd_eq : d 0 + ∑ j : Fin L, d j.succ = dt 0 + ∑ j : Fin L, dt j.succ := by
      rw [← Fin.sum_univ_succ, h, Fin.sum_univ_succ]
    have hcast_eq : cohomologyCast h (blockExtProd RP n d u) =
        cohomologyCast hsum_dt
          (cohomologyCast hd_eq
            (cupProduct (d 0) (∑ j : Fin L, d j.succ)
              (cohomologyMap ContinuousMap.fst (d 0) (u 0))
              (cohomologyMap ContinuousMap.snd (∑ j : Fin L, d j.succ)
                (blockExtProd RP n (fun j => d j.succ) (fun j => u j.succ))))) := by
      simp only [blockExtProd, cohomologyCast_trans]; rfl
    rw [hcast_eq]
    refine (evalCohomLinear_cast hsum_dt _ (isCycle_shuffleChain (hz 0) hZt) hZ _).trans ?_
    have hshuf := @evalCohomLinear_cup_shuffle (RPProd RP n) (RPBlock RP n L)
      (instTopRPProd RP n) (instTopRPBlock RP n L)
      (d 0) (∑ j : Fin L, d j.succ) (dt 0) (∑ j : Fin L, dt j.succ) hd_eq
      (u 0) (blockExtProd RP n (fun j => d j.succ) (fun j => u j.succ))
      (z 0) (hz 0) Zt hZt
    rw [hshuf]
    by_cases h0 : d 0 = dt 0
    · rw [dif_pos h0, hev_t]
      by_cases ht : (fun j : Fin L => d j.succ) = (fun j : Fin L => dt j.succ)
      · have hd : d = dt := funext fun r => Fin.cases h0 (fun j => congrFun ht j) r
        rw [dif_pos ht, dif_pos hd, Fin.prod_univ_succ]
      · have hd : d ≠ dt := fun hc => ht (funext fun j => congrFun hc j.succ)
        rw [dif_neg ht, dif_neg hd, mul_zero]
    · have hd : d ≠ dt := fun hc => h0 (congrFun hc 0)
      rw [dif_neg h0, dif_neg hd]

/-! ### 4. Distributive Expansion of Products of Sums in `GradedCoh` -/

lemma prod_sum_expand {X : Type} [TopologicalSpace X] {α : Type*} [DecidableEq α]
    (s : Finset α) (L : ℕ) (d : α → ℕ) (F : ∀ q : α, Fin L → SingCohomology X (d q)) :
    cohomologyCast (gradedCoh_prod_deg s fun q => ⟨d q, ∑ r : Fin L, F q r⟩)
      (∏ q ∈ s, (⟨d q, ∑ r : Fin L, F q r⟩ : GradedCoh X)).val =
      ∑ f : {q // q ∈ s} → Fin L,
        cohomologyCast (by
          rw [gradedCoh_prod_deg]
          exact Finset.sum_attach s d)
          (∏ q ∈ s.attach, (⟨d q.1, F q.1 (f q)⟩ : GradedCoh X)).val := by
  induction s using Finset.induction with
  | empty =>
    have huniq : (Finset.univ : Finset ({q // q ∈ (∅ : Finset α)} → Fin L)) =
        {fun q => False.elim (Finset.not_mem_empty _ q.2)} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext q; exact False.elim (Finset.not_mem_empty _ q.2)
    rw [huniq, Finset.sum_singleton]
    rfl
  | @insert a s ha ih =>
    let A : SingCohomology X (d a) := ∑ r : Fin L, F a r
    let B : GradedCoh X := ∏ q ∈ s, (⟨d q, ∑ r : Fin L, F q r⟩ : GradedCoh X)
    have hmul : cohomologyCast (gradedCoh_prod_deg (insert a s) fun q => ⟨d q, ∑ r : Fin L, F q r⟩)
        (∏ q ∈ insert a s, (⟨d q, ∑ r : Fin L, F q r⟩ : GradedCoh X)).val =
        cohomologyCast (by rw [Finset.sum_insert ha])
          (cupProduct (d a) (∑ q ∈ s, d q) A (cohomologyCast (gradedCoh_prod_deg s _) B.val)) := by
      have h1 : (∏ q ∈ insert a s, (⟨d q, ∑ r : Fin L, F q r⟩ : GradedCoh X)) =
          (⟨d a, A⟩ : GradedCoh X) * ⟨∑ q ∈ s, d q, cohomologyCast (gradedCoh_prod_deg s _) B.val⟩ := by
        rw [Finset.prod_insert ha, gradedCoh_cohomologyCast]
      rcases gradedCoh_eq_iff.mp h1 with ⟨_, hval⟩
      change cohomologyCast _ _ = cupProduct (d a) (∑ q ∈ s, d q) A (cohomologyCast _ B.val) at hval
      rw [← hval, cohomologyCast_trans]
    rw [hmul, ih]
    dsimp only [A]
    rw [map_sum, map_sum]
    simp_rw [map_sum, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let e : (Fin L × ({q // q ∈ s} → Fin L)) ≃ ({q // q ∈ insert a s} → Fin L) :=
      { toFun := fun ⟨r, f⟩ q => if hq : q.1 = a then r else f ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hq⟩
        invFun := fun g => (g ⟨a, Finset.mem_insert_self a s⟩,
          fun q => g ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
        left_inv := fun ⟨r, f⟩ => by
          refine Prod.ext (by simp) (funext fun q => ?_)
          have hne : q.1 ≠ a := fun h => ha (h ▸ q.2)
          simp [hne]
        right_inv := fun g => by
          funext ⟨q, hq⟩
          by_cases hqa : q = a
          · subst hqa; simp
          · simp [hqa] }
    refine Fintype.sum_equiv e _ _ fun ⟨r, f⟩ => ?_
    have hprod_eq :
        (∏ q ∈ (insert a s).attach,
          (⟨d q.1, F q.1 (e (r, f) q)⟩ : GradedCoh X)) =
        (⟨d a, F a r⟩ : GradedCoh X) *
          (∏ q ∈ s.attach, (⟨d q.1, F q.1 (f q)⟩ : GradedCoh X)) := by
      have ha_mem : (⟨a, Finset.mem_insert_self a s⟩ : {q // q ∈ insert a s}) ∈ (insert a s).attach :=
        Finset.mem_attach _ _
      rw [← Finset.mul_prod_erase _ _ ha_mem]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun q hq => ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left
            (fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro q₁ _ q₂ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
        · intro q _
          have hne : q.1 ≠ a := fun h => ha (h ▸ q.2)
          refine ⟨⟨q.1, Finset.mem_insert_of_mem q.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_attach _ _⟩, rfl⟩
        · intro q hq
          have hne : q.1 ≠ a := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          simp [e, hne]
    have hprod_cast :
        (⟨d a, F a r⟩ : GradedCoh X) *
          (⟨∑ q ∈ s, d q, cohomologyCast (by rw [gradedCoh_prod_deg]; exact Finset.sum_attach s d)
            (∏ q ∈ s.attach, (⟨d q.1, F q.1 (f q)⟩ : GradedCoh X)).val⟩ : GradedCoh X) =
        ∏ q ∈ (insert a s).attach,
          (⟨d q.1, F q.1 (e (r, f) q)⟩ : GradedCoh X) := by
      rw [gradedCoh_cohomologyCast, ← hprod_eq]
    rcases gradedCoh_eq_iff.mp hprod_cast with ⟨_, hval⟩
    change cohomologyCast _ (cupProduct (d a) (∑ q ∈ s, d q) (F a r) _) = _
    rw [← hval, cohomologyCast_trans]; rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.BlockEval

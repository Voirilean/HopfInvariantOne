import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.BlockEval
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LexMax

/-!
# Polynomial Generators of `H*(K(ℤ₂, n); ℤ₂)` as Iterated Steenrod Squares

Proves `EMCartanPolySteenrodGen` (`M10M_STEP23_EM16_CARTAN_SQGEN`):
for every `n ≥ 1` with `IsCartanPolyRing n`, the classes `Sq^I(ι_n)` indexed by admissible
sequences `I` of excess `< n` form a polynomial generating set of `H*(emSpace n; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
open HopfInvariantOne.Impl.ProjectiveSpaces.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.BlockEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LexMax

noncomputable section

/-! ### 1. Generator Indexing, Binary-Power Decomposition, and Finiteness -/

private def eAdm (n : ℕ) (hn : 1 ≤ n) (d : ℕ) : Fin (cartanGenCount n d) ≃ AdmSet n d :=
  letI : Fintype (AdmSet n d) := Fintype.ofFinite _
  (Fintype.equivFinOfCardEq (cartanGenCount_eq_card_admSet n d hn).symm).symm

private lemma cartanGenCount_eq_zero_of_lt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    cartanGenCount n d = 0 := by
  letI : Fintype (AdmSet n d) := Fintype.ofFinite _
  rw [cartanGenCount_eq_card_admSet n d hn]
  haveI : IsEmpty (AdmSet n d) := ⟨fun ⟨_, _, _, hsum⟩ => by omega⟩
  exact Fintype.card_eq_zero

private lemma finite_polyMonomial (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Finite (PolyMonomial (cartanGenCount n) k) := by
  let D := Σ d : Fin (k + 1), Fin (cartanGenCount n d.1)
  have hge1 : ∀ x : GenIdx (cartanGenCount n), 1 ≤ x.1 := by
    intro ⟨d, j⟩
    by_contra hlt
    dsimp only at hlt
    have hd0 : d = 0 := by omega
    subst hd0
    have h0 : cartanGenCount n 0 = 0 := cartanGenCount_eq_zero_of_lt (d := 0) hn (by omega)
    exact Fin.elim0 (h0 ▸ j)
  let φ : PolyMonomial (cartanGenCount n) k → (D → Fin (k + 1)) := fun m p =>
    ⟨m.1 ⟨p.1.1, p.2⟩, by
      by_cases h0 : m.1 ⟨p.1.1, p.2⟩ = 0
      · omega
      · have hmem : (⟨p.1.1, p.2⟩ : GenIdx (cartanGenCount n)) ∈ m.1.support :=
          Finsupp.mem_support_iff.mpr h0
        have hle : m.1 ⟨p.1.1, p.2⟩ * p.1.1 ≤ k :=
          (Finset.single_le_sum (f := fun x => m.1 x * x.1) (fun _ _ => Nat.zero_le _) hmem).trans
            (le_of_eq m.2)
        have hp1 : 1 ≤ p.1.1 := hge1 ⟨p.1.1, p.2⟩
        have : m.1 ⟨p.1.1, p.2⟩ ≤ m.1 ⟨p.1.1, p.2⟩ * p.1.1 := Nat.le_mul_of_pos_right _ (by omega)
        omega⟩
  refine Finite.of_injective φ fun m₁ m₂ h => ?_
  apply Subtype.ext; ext x
  by_cases hxk : x.1 ≤ k
  · have hpx := congrFun h ⟨⟨x.1, Nat.lt_succ_of_le hxk⟩, x.2⟩
    exact congrArg Fin.val hpx
  · have hzero : ∀ m : PolyMonomial (cartanGenCount n) k, m.1 x = 0 := by
      intro m; by_contra hne
      have hmem : x ∈ m.1.support := Finsupp.mem_support_iff.mpr hne
      have hle : m.1 x * x.1 ≤ k :=
        (Finset.single_le_sum (f := fun y => m.1 y * y.1) (fun _ _ => Nat.zero_le _) hmem).trans
          (le_of_eq m.2)
      have : x.1 ≤ m.1 x * x.1 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
    rw [hzero m₁, hzero m₂]

private abbrev BinIdx (n : ℕ) : Type := ℕ × GenIdx (cartanGenCount n)

private def binDeg {n : ℕ} (q : BinIdx n) : ℕ := 2 ^ q.1 * q.2.1

private def binSet {n k : ℕ} (m : PolyMonomial (cartanGenCount n) k) : Finset (BinIdx n) :=
  m.1.support.biUnion fun x => (bitSet (m.1 x)).image fun p => (p, x)

private lemma mem_binSet {n k : ℕ} (m : PolyMonomial (cartanGenCount n) k) (q : BinIdx n) :
    q ∈ binSet m ↔ q.1 ∈ bitSet (m.1 q.2) := by
  simp only [binSet, Finset.mem_biUnion, Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨x, _, p, hp, hqp⟩
    have hpq : p = q.1 := congrArg Prod.fst hqp
    have hxq : x = q.2 := congrArg Prod.snd hqp
    subst hpq; subst hxq; exact hp
  · intro hp
    have hne : m.1 q.2 ≠ 0 := by
      intro h0; rw [h0] at hp; simp [bitSet] at hp
    exact ⟨q.2, hne, q.1, hp, rfl⟩

private lemma binSet_injective {n k : ℕ} :
    Function.Injective (binSet (n := n) (k := k)) := by
  intro m₁ m₂ h
  apply Subtype.ext; ext x
  rw [← sum_pow_two_bitSet (m₁.1 x), ← sum_pow_two_bitSet (m₂.1 x)]
  congr 1; ext p
  rw [← mem_binSet m₁ (p, x), ← mem_binSet m₂ (p, x), h]

private lemma sum_binDeg_binSet {n k : ℕ} (m : PolyMonomial (cartanGenCount n) k) :
    ∑ q ∈ binSet m, binDeg q = k := by
  unfold binSet
  rw [Finset.sum_biUnion]
  · calc ∑ x ∈ m.1.support, ∑ q ∈ (bitSet (m.1 x)).image (fun p => (p, x)), binDeg q
        = ∑ x ∈ m.1.support, ∑ p ∈ bitSet (m.1 x), 2 ^ p * x.1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
          rfl
      _ = ∑ x ∈ m.1.support, (∑ p ∈ bitSet (m.1 x), 2 ^ p) * x.1 := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x ∈ m.1.support, m.1 x * x.1 := by
          refine Finset.sum_congr rfl fun x _ => by rw [sum_pow_two_bitSet]
      _ = k := m.2
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun q hqx hqy => ?_
    rcases Finset.mem_image.mp hqx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hqy with ⟨_, _, h⟩
    exact hxy (congrArg Prod.snd h).symm

private lemma gradedCoh_evalPolyMonomial_eq_binProd {X : Type} [TopologicalSpace X] {n k : ℕ}
    (g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology X d)
    (m : PolyMonomial (cartanGenCount n) k) :
    (⟨k, evalPolyMonomial g m⟩ : GradedCoh X) =
      ∏ q ∈ binSet m, (⟨binDeg q, cupPow (g q.2.1 q.2.2) (2 ^ q.1)⟩ : GradedCoh X) := by
  unfold evalPolyMonomial
  rw [gradedCoh_cohomologyCast, ← gradedCoh_list_prod_eq, List.map_map, gradedCoh_sort_prod_eq]
  have h1 : (∏ x ∈ m.1.support, (⟨m.1 x * x.1, cupPow (g x.1 x.2) (m.1 x)⟩ : GradedCoh X)) =
      ∏ x ∈ m.1.support, ∏ p ∈ bitSet (m.1 x),
        (⟨2 ^ p * x.1, cupPow (g x.1 x.2) (2 ^ p)⟩ : GradedCoh X) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← gradedCoh_pow_eq]
    conv_lhs => rw [← sum_pow_two_bitSet (m.1 x)]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun p _ => gradedCoh_pow_eq (g x.1 x.2) (2 ^ p)
  simp only [Function.comp_apply]
  rw [h1]
  unfold binSet
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
    rfl
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun q hqx hqy => ?_
    rcases Finset.mem_image.mp hqx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hqy with ⟨_, _, h⟩
    exact hxy (congrArg Prod.snd h).symm

/-! ### 2. Admissible Sequence and Leading Exponent of Each Binary-Power Factor -/

private def binSeq (n : ℕ) (hn : 1 ≤ n) (q : BinIdx n) : List ℕ :=
  prependPow q.1 q.2.1 (eAdm n hn q.2.1 q.2.2).1

private def binLead (n : ℕ) (hn : 1 ≤ n) (q : BinIdx n) : Fin n → ℕ :=
  leadExp n (binSeq n hn q)

private lemma binSeq_isAdmissible (n : ℕ) (hn : 1 ≤ n) (q : BinIdx n) :
    IsAdmissible (binSeq n hn q) :=
  prependPow_isAdmissible hn (eAdm n hn q.2.1 q.2.2).2.1
    (eAdm n hn q.2.1 q.2.2).2.2.1 (eAdm n hn q.2.1 q.2.2).2.2.2 q.1

private lemma binSeq_excess_le (n : ℕ) (hn : 1 ≤ n) (q : BinIdx n) :
    excess (binSeq n hn q) ≤ n :=
  prependPow_excess_le (eAdm n hn q.2.1 q.2.2).2.2.1 (eAdm n hn q.2.1 q.2.2).2.2.2 q.1

private lemma binSeq_sum (n : ℕ) (hn : 1 ≤ n) (q : BinIdx n) :
    n + (binSeq n hn q).sum = binDeg q := by
  unfold binSeq binDeg
  rw [prependPow_sum]
  have h1 : 1 ≤ 2 ^ q.1 := Nat.one_le_pow q.1 2 (by norm_num)
  have hsum := (eAdm n hn q.2.1 q.2.2).2.2.2
  zify [h1]; linarith

private lemma binLead_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (binLead n hn) := by
  intro q₁ q₂ heq
  have hseq : binSeq n hn q₁ = binSeq n hn q₂ :=
    leadExp_injective n (binSeq_isAdmissible n hn q₁) (binSeq_excess_le n hn q₁)
      (binSeq_isAdmissible n hn q₂) (binSeq_excess_le n hn q₂) heq
  obtain ⟨hp, hd, hI⟩ := prependPow_injective
    (eAdm n hn q₁.2.1 q₁.2.2).2.2.1 (eAdm n hn q₁.2.1 q₁.2.2).2.2.2
    (eAdm n hn q₂.2.1 q₂.2.2).2.2.1 (eAdm n hn q₂.2.1 q₂.2.2).2.2.2 hseq
  rcases q₁ with ⟨p₁, ⟨d₁, j₁⟩⟩
  rcases q₂ with ⟨p₂, ⟨d₂, j₂⟩⟩
  dsimp only at hp hd hI
  subst hp; subst hd
  have hj : j₁ = j₂ := (eAdm n hn d₁).injective (Subtype.ext hI)
  subst hj; rfl

/-! ### 3. Naturality Pullback to Arbitrary Spaces and Block Evaluation -/

private lemma sqList_sum {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → SingCohomology X n) :
    ∀ I : List ℕ, sqList S I n (∑ r ∈ s, f r) = ∑ r ∈ s, sqList S I n (f r)
  | [] => by simp only [sqList, map_sum]
  | a :: rest => by
    simp only [sqList]
    rw [sqList_sum s n f rest, map_sum, map_sum]

private def uOf (S : SteenrodSquareOperations) (n : ℕ) (hn : 1 ≤ n)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X n) :
    ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology X d :=
  fun d j => cohomologyCast (eAdm n hn d j).2.2.2 (sqList S (eAdm n hn d j).1 n x)

private lemma evalPolyRing_uOf_eq_zero {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {n : ℕ} (hn : 1 ≤ n) {ι : SingCohomology (emSpace n) n}
    (hι : geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n)
    {k : ℕ} {v : PolyMonomial (cartanGenCount n) k →₀ ZMod 2}
    (hv : evalPolyRing (uOf S n hn ι) k v = 0)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X n) :
    evalPolyRing (uOf S n hn x) k v = 0 := by
  obtain ⟨φ, hφ⟩ := rep_by_simpMap n hn x
  have hfund : cohomologyMap (geomRealMap φ) n ι = cohomologyMap (geomRealCounit X) n x := by
    apply (geomRealCohomIso (singSimpSet X) n).1
    rw [geomRealUnitCohom_natural, hι, hφ, geomRealUnitCohom_counit]
  have hpull : ∀ d j, cohomologyMap (geomRealMap φ) d (uOf S n hn ι d j) =
      cohomologyMap (geomRealCounit X) d (uOf S n hn x d j) := by
    intro d j
    simp only [uOf]
    rw [cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_sqList hS, cohomologyMap_sqList hS,
      hfund]
  have hcounit : cohomologyMap (geomRealCounit X) k (evalPolyRing (uOf S n hn x) k v) = 0 := by
    rw [cohomologyMap_evalPolyRing]
    have hfun : (fun d j => cohomologyMap (geomRealCounit X) d (uOf S n hn x d j)) =
        (fun d j => cohomologyMap (geomRealMap φ) d (uOf S n hn ι d j)) :=
      funext fun d => funext fun j => (hpull d j).symm
    rw [hfun, ← cohomologyMap_evalPolyRing, hv, map_zero]
  rw [← geomRealUnitCohom_counit X k (evalPolyRing (uOf S n hn x) k v), hcounit, map_zero]

private lemma eval_single_block {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    {n : ℕ} (hn : 1 ≤ n) (q : BinIdx n) (e : Fin n → ℕ)
    (z : SingChain (RPProd RP n) (monomDeg n e)) (hz : IsCycle z)
    (hev : ∀ (r : Fin n → ℕ) (h : monomDeg n r = monomDeg n e),
      evalCohomLinear z hz (cohomologyCast h (monomClass RP n r)) = if r = e then 1 else 0)
    (hdeg : binDeg q = monomDeg n e) :
    evalCohomLinear z hz
      (cohomologyCast hdeg
        (cohomologyCast (binSeq_sum n hn q)
          (sqList S (binSeq n hn q) n
            (cohomologyCast (by simp [monomDeg]) (monomClass RP n (fun _ => 0)))))) =
      sqListCoeff n (binSeq n hn q) e := by
  have hsum : n + (binSeq n hn q).sum = monomDeg n e := (binSeq_sum n hn q).trans hdeg
  rw [cohomologyCast_trans]
  have hsq := sqList_monomClass_zero hS hRP n (binSeq n hn q)
  rw [hsq, map_sum, map_sum]
  have hev_term : ∀ r ∈ (Finset.univ : Finset (Fin n → Fin (n + (binSeq n hn q).sum + 1))),
      evalCohomLinear z hz
        (cohomologyCast (by omega : n + (binSeq n hn q).sum = monomDeg n e)
          (if hr : monomDeg n (fun i => (r i).1) = n + (binSeq n hn q).sum then
            sqListCoeff n (binSeq n hn q) (fun i => (r i).1) •
              cohomologyCast hr (monomClass RP n (fun i => (r i).1))
          else 0)) =
      if (fun i => (r i).1) = e then sqListCoeff n (binSeq n hn q) e else 0 := by
    intro r _
    by_cases hr : monomDeg n (fun i => (r i).1) = n + (binSeq n hn q).sum
    · rw [dif_pos hr, map_smul, map_smul, cohomologyCast_trans, hev _ (by omega)]
      by_cases hre : (fun i => (r i).1) = e
      · rw [if_pos hre, if_pos hre, hre, smul_eq_mul, mul_one]
      · rw [if_neg hre, if_neg hre, smul_zero]
    · rw [dif_neg hr, map_zero, map_zero]
      have hne : (fun i => (r i).1) ≠ e := by
        intro h; rw [h] at hr; exact hr (by omega)
      rw [if_neg hne]
  rw [Finset.sum_congr rfl hev_term]
  have he_lt : ∀ i : Fin n, e i < n + (binSeq n hn q).sum + 1 := by
    intro i
    have h1 : e i < 2 ^ (e i) := Nat.lt_two_pow_self
    have h2 : 2 ^ (e i) ≤ monomDeg n e := by
      unfold monomDeg
      exact Finset.single_le_sum (f := fun j => 2 ^ e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let r₀ : Fin n → Fin (n + (binSeq n hn q).sum + 1) := fun i => ⟨e i, he_lt i⟩
  rw [Finset.sum_eq_single r₀]
  · simp [r₀]
  · intro r _ hne
    have hne' : (fun i => (r i).1) ≠ e := by
      intro h; apply hne; funext i; exact Fin.ext (congrFun h i)
    rw [if_neg hne']
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-! ### 4. Injectivity of `evalPolyRing` and Main Theorem -/

private lemma evalPolyRing_uOf_injective {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {n : ℕ} (hn : 1 ≤ n) {ι : SingCohomology (emSpace n) n}
    (hι : geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n) (k : ℕ) :
    Function.Injective (evalPolyRing (uOf S n hn ι) k) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv_ne
  have hsupp_ne : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv_ne
  let L : ℕ := v.support.sup' hsupp_ne (fun m => (binSet m).card)
  let Smax : Finset (PolyMonomial (cartanGenCount n) k) :=
    v.support.filter (fun m => (binSet m).card = L)
  have hSmax_ne : Smax.Nonempty := by
    obtain ⟨m, hm, hcard⟩ := Finset.exists_mem_eq_sup' hsupp_ne (fun m => (binSet m).card)
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hcard.symm⟩⟩
  have hcard_le : ∀ m ∈ v.support, (binSet m).card ≤ L :=
    fun m hm => Finset.le_sup' (fun m => (binSet m).card) hm
  let T : PolyMonomial (cartanGenCount n) k → Finset (Fin n → ℕ) :=
    fun m => (binSet m).image (binLead n hn)
  have hT_card : ∀ m, (T m).card = (binSet m).card :=
    fun m => Finset.card_image_of_injective _ (binLead_injective n hn)
  let vecOf : PolyMonomial (cartanGenCount n) k → Fin L → (Fin n → ℕ) := fun m =>
    if hm : (T m).card = L then descVec n (T m) hm else fun _ _ => 0
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_vecLex_max Smax hSmax_ne vecOf
  have hm₀_supp : m₀ ∈ v.support := (Finset.mem_filter.mp hm₀_mem).1
  have hm₀_card : (binSet m₀).card = L := (Finset.mem_filter.mp hm₀_mem).2
  have hm₀_Tcard : (T m₀).card = L := by rw [hT_card, hm₀_card]
  let e_tgt : Fin L → (Fin n → ℕ) := descVec n (T m₀) hm₀_Tcard
  have hvec_m₀ : vecOf m₀ = e_tgt := dif_pos hm₀_Tcard
  -- Obtain ℝP^∞ and build the dual block cycle on RPBlock RP n L
  obtain ⟨_, RP, hRP⟩ := projectiveSpacesStatement S hS
  let dt : Fin L → ℕ := fun r => monomDeg n (e_tgt r)
  have hdt_pos : ∀ r : Fin L, 1 ≤ dt r := by
    intro r
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hle : 2 ^ (e_tgt r ⟨0, by omega⟩) ≤ monomDeg n (e_tgt r) := by
      unfold monomDeg
      exact Finset.single_le_sum (f := fun j => 2 ^ (e_tgt r j)) (fun _ _ => Nat.zero_le _) h0
    have h2 : 1 ≤ 2 ^ (e_tgt r ⟨0, by omega⟩) := Nat.one_le_pow _ 2 (by norm_num)
    change 1 ≤ monomDeg n (e_tgt r)
    omega
  have hsum_dt : ∑ r : Fin L, dt r = k := by
    have hsum_T : ∑ e ∈ T m₀, monomDeg n e = k := by
      rw [Finset.sum_image (fun _ _ _ _ h => binLead_injective n hn h)]
      trans ∑ q ∈ binSet m₀, binDeg q
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [binLead, monomDeg_leadExp n (binSeq_isAdmissible n hn q) (binSeq_excess_le n hn q),
          binSeq_sum n hn q]
      · exact sum_binDeg_binSet m₀
    rw [← hsum_T]
    refine Finset.sum_bij (fun r _ => e_tgt r) ?_ ?_ ?_ ?_
    · intro r _; exact descVec_mem (T m₀) hm₀_Tcard r
    · intro r₁ _ r₂ _ h; exact descVec_injective (T m₀) hm₀_Tcard h
    · intro e he
      obtain ⟨r, hr⟩ := descVec_surjective (T m₀) hm₀_Tcard he
      exact ⟨r, Finset.mem_univ r, hr⟩
    · intro r _; rfl
  choose z hz hev_z using fun r : Fin L => exists_iterCycle RP hRP n (e_tgt r) (dt r) rfl
  obtain ⟨Z, hZ, hev_Z⟩ := exists_blockCycle RP n dt z hz
  -- Evaluate the vanishing polynomial on X = RPBlock RP n L at x_block = ∑ r, pr_r*(monomClass 0)
  let x_block : SingCohomology (RPBlock RP n L) n :=
    ∑ r : Fin L, cohomologyMap (blockProj RP n r) n
      (cohomologyCast (by simp [monomDeg]) (monomClass RP n (fun _ => 0)))
  have hzero_block : evalPolyRing (uOf S n hn x_block) k v = 0 :=
    evalPolyRing_uOf_eq_zero hS hn hι hv x_block
  -- Compute evaluation of each monomial m ∈ v.support on Z
  let F_block : ∀ q : BinIdx n, SingCohomology (RPProd RP n) (binDeg q) := fun q =>
    cohomologyCast (binSeq_sum n hn q)
      (sqList S (binSeq n hn q) n
        (cohomologyCast (by simp [monomDeg]) (monomClass RP n (fun _ => 0))))
  have hfactor : ∀ q : BinIdx n,
      cupPow (uOf S n hn x_block q.2.1 q.2.2) (2 ^ q.1) =
        ∑ r : Fin L, cohomologyMap (blockProj RP n r) (binDeg q) (F_block q) := by
    intro q
    simp only [uOf, x_block]
    rw [sqList_sum, map_sum, cupPow_two_pow_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← cohomologyMap_sqList hS, ← cohomologyMap_cast, ← cohomologyMap_cupPow, cupPow_sqList_eq hS]
    rfl
  have heval_monom : ∀ m ∈ v.support,
      evalCohomLinear Z hZ (cohomologyCast hsum_dt.symm (evalPolyMonomial (uOf S n hn x_block) m)) =
        if m = m₀ then 1 else 0 := by
    intro m hm_supp
    have hm_prod : cohomologyCast hsum_dt.symm (evalPolyMonomial (uOf S n hn x_block) m) =
        ∑ f : {q // q ∈ binSet m} → Fin L,
          cohomologyCast (by
            rw [gradedCoh_prod_deg, Finset.sum_attach (binSet m) binDeg, sum_binDeg_binSet m, hsum_dt])
            (∏ q ∈ (binSet m).attach,
              (⟨binDeg q.1, cohomologyMap (blockProj RP n (f q)) (binDeg q.1) (F_block q.1)⟩ :
                GradedCoh (RPBlock RP n L))).val := by
      have h1 := gradedCoh_evalPolyMonomial_eq_binProd (uOf S n hn x_block) m
      have h2 : (∏ q ∈ binSet m, (⟨binDeg q, cupPow (uOf S n hn x_block q.2.1 q.2.2) (2 ^ q.1)⟩ :
            GradedCoh (RPBlock RP n L))) =
          ∏ q ∈ binSet m, (⟨binDeg q, ∑ r : Fin L, cohomologyMap (blockProj RP n r) (binDeg q) (F_block q)⟩ :
            GradedCoh (RPBlock RP n L)) :=
        Finset.prod_congr rfl fun q _ => by rw [hfactor q]
      rw [h2] at h1
      have hcast : cohomologyCast hsum_dt.symm (evalPolyMonomial (uOf S n hn x_block) m) =
          cohomologyCast (by rw [sum_binDeg_binSet m, hsum_dt])
            (cohomologyCast (gradedCoh_prod_deg (binSet m) _)
              (∏ q ∈ binSet m, (⟨binDeg q, ∑ r : Fin L, cohomologyMap (blockProj RP n r) (binDeg q) (F_block q)⟩ :
                GradedCoh (RPBlock RP n L))).val) := by
        have hdeg_eq : (∏ q ∈ binSet m,
            (⟨binDeg q, ∑ r : Fin L, cohomologyMap (blockProj RP n r) (binDeg q) (F_block q)⟩ :
              GradedCoh (RPBlock RP n L))).deg = k :=
          (gradedCoh_prod_deg _ _).trans (sum_binDeg_binSet m)
        rcases gradedCoh_eq_iff.mp h1 with ⟨_, hv1⟩
        rw [← hv1, cohomologyCast_trans, cohomologyCast_trans]
      rw [hcast, prod_sum_expand, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [cohomologyCast_trans]
    rw [hm_prod, map_sum]
    -- Evaluate each assignment f : binSet m → Fin L
    have heval_f : ∀ f : {q // q ∈ binSet m} → Fin L,
        evalCohomLinear Z hZ
          (cohomologyCast (by
            rw [gradedCoh_prod_deg, Finset.sum_attach (binSet m) binDeg, sum_binDeg_binSet m, hsum_dt])
            (∏ q ∈ (binSet m).attach,
              (⟨binDeg q.1, cohomologyMap (blockProj RP n (f q)) (binDeg q.1) (F_block q.1)⟩ :
                GradedCoh (RPBlock RP n L))).val) =
        if hbij : Function.Bijective f then
          if hd : (fun r : Fin L => binDeg ((Equiv.ofBijective f hbij).symm r).1) = dt then
            ∏ r : Fin L, sqListCoeff n (binSeq n hn ((Equiv.ofBijective f hbij).symm r).1) (e_tgt r)
          else 0
        else 0 := by
      intro f
      let P : Fin L → GradedCoh (RPProd RP n) := fun r =>
        ∏ q ∈ (binSet m).attach.filter (fun q => f q = r), ⟨binDeg q.1, F_block q.1⟩
      have hgroup : (∏ q ∈ (binSet m).attach,
            (⟨binDeg q.1, cohomologyMap (blockProj RP n (f q)) (binDeg q.1) (F_block q.1)⟩ :
              GradedCoh (RPBlock RP n L))) =
          ⟨∑ r : Fin L, (P r).deg, blockExtProd RP n (fun r => (P r).deg) (fun r => (P r).val)⟩ := by
        rw [gradedCoh_blockExtProd]
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [P]
        rw [map_prod]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hfq : f q = r := (Finset.mem_filter.mp hq).2
        rw [hfq]; rfl
      have hcast_ext : cohomologyCast (by
            rw [gradedCoh_prod_deg, Finset.sum_attach (binSet m) binDeg, sum_binDeg_binSet m, hsum_dt] :
              _ = ∑ r : Fin L, dt r)
            (∏ q ∈ (binSet m).attach,
              (⟨binDeg q.1, cohomologyMap (blockProj RP n (f q)) (binDeg q.1) (F_block q.1)⟩ :
                GradedCoh (RPBlock RP n L))).val =
          cohomologyCast (by
            have h1 := congrArg GradedCoh.deg hgroup
            dsimp only at h1
            rw [gradedCoh_prod_deg, Finset.sum_attach (binSet m) binDeg, sum_binDeg_binSet m] at h1
            exact h1.symm.trans hsum_dt.symm)
            (blockExtProd RP n (fun r => (P r).deg) (fun r => (P r).val)) := by
        rcases gradedCoh_eq_iff.mp hgroup with ⟨_, hval⟩
        dsimp only at hval
        have hval_cast := congrArg (cohomologyCast (show ∑ r : Fin L, (P r).deg = ∑ r : Fin L, dt r by
          have h1 := congrArg GradedCoh.deg hgroup
          dsimp only at h1
          rw [gradedCoh_prod_deg, Finset.sum_attach (binSet m) binDeg, sum_binDeg_binSet m] at h1
          exact h1.symm.trans hsum_dt.symm)) hval
        rw [cohomologyCast_trans] at hval_cast
        exact hval_cast
      rw [hcast_ext, hev_Z]
      by_cases hbij : Function.Bijective f
      · rw [dif_pos hbij]
        let ef := Equiv.ofBijective f hbij
        have hfiber : ∀ r : Fin L, (binSet m).attach.filter (fun q => f q = r) = {ef.symm r} := by
          intro r; ext q
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact hbij.1 (h.trans (ef.apply_symm_apply r).symm)
          · rintro rfl; exact ef.apply_symm_apply r
        have hP_eq : ∀ r : Fin L, P r = ⟨binDeg (ef.symm r).1, F_block (ef.symm r).1⟩ := by
          intro r; simp only [P, hfiber r, Finset.prod_singleton]
        have hP_deg : (fun r => (P r).deg) = (fun r => binDeg (ef.symm r).1) :=
          funext fun r => congrArg GradedCoh.deg (hP_eq r)
        by_cases hd : (fun r : Fin L => binDeg (ef.symm r).1) = dt
        · have hdP : (fun r => (P r).deg) = dt := hP_deg.trans hd
          rw [dif_pos hdP, dif_pos hd]
          refine Finset.prod_congr rfl fun r _ => ?_
          rcases gradedCoh_eq_iff.mp (hP_eq r) with ⟨hwP, hvP⟩
          dsimp only at hwP hvP
          rw [show cohomologyCast (congrFun hdP r) (P r).val =
              cohomologyCast (congrFun hd r) (F_block (ef.symm r).1) by
            rw [← hvP, cohomologyCast_trans]]
          exact eval_single_block hS hRP hn (ef.symm r).1 (e_tgt r) (z r) (hz r) (hev_z r) (congrFun hd r)
        · have hdP : (fun r => (P r).deg) ≠ dt := fun h => hd (hP_deg.symm.trans h)
          rw [dif_neg hdP, dif_neg hd]
      · rw [dif_neg hbij]
        have hnot_surj : ¬ Function.Surjective f := by
          intro hsurj
          have hle_card : L ≤ (binSet m).card := by
            have := Fintype.card_le_of_surjective f hsurj
            simpa only [Fintype.card_fin, Fintype.card_coe] using this
          have heq_card : (binSet m).card = L := le_antisymm (hcard_le m hm_supp) hle_card
          have hcard_eq : Fintype.card {q // q ∈ binSet m} = Fintype.card (Fin L) := by
            simp [heq_card]
          exact hbij ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩)
        obtain ⟨r₀, hr₀⟩ := not_forall.mp hnot_surj
        have hempty : (binSet m).attach.filter (fun q => f q = r₀) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.not_mem_empty,
            iff_false]
          intro h; exact hr₀ ⟨q, h⟩
        have hP0 : (P r₀).deg = 0 := by simp [P, hempty]; rfl
        have hne_dt : (fun r => (P r).deg) ≠ dt := by
          intro h; have := congrFun h r₀; have := hdt_pos r₀; omega
        rw [dif_neg hne_dt]
    -- Show nonzero terms only occur for m = m₀ and the unique matching bijection f₀
    by_cases hm_eq : m = m₀
    · subst m
      rw [if_pos rfl]
      -- Construct the unique matching bijection f₀ : {q // q ∈ binSet m₀} → Fin L
      let f₀ : {q // q ∈ binSet m₀} → Fin L := fun q =>
        Classical.choose (descVec_surjective (T m₀) hm₀_Tcard
          (Finset.mem_image_of_mem (binLead n hn) q.2))
      have hf₀_spec : ∀ q : {q // q ∈ binSet m₀}, e_tgt (f₀ q) = binLead n hn q.1 := fun q =>
        Classical.choose_spec (descVec_surjective (T m₀) hm₀_Tcard
          (Finset.mem_image_of_mem (binLead n hn) q.2))
      have hf₀_inj : Function.Injective f₀ := by
        intro q₁ q₂ h
        have hlead : binLead n hn q₁.1 = binLead n hn q₂.1 := by
          rw [← hf₀_spec q₁, ← hf₀_spec q₂, h]
        exact Subtype.ext (binLead_injective n hn hlead)
      have hf₀_bij : Function.Bijective f₀ :=
        (Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, by simp [hm₀_card]⟩
      rw [Finset.sum_eq_single f₀]
      · rw [heval_f f₀, dif_pos hf₀_bij]
        have hsymm : ∀ r : Fin L, binLead n hn ((Equiv.ofBijective f₀ hf₀_bij).symm r).1 = e_tgt r := by
          intro r
          rw [← hf₀_spec ((Equiv.ofBijective f₀ hf₀_bij).symm r)]
          exact congrArg e_tgt ((Equiv.ofBijective f₀ hf₀_bij).apply_symm_apply r)
        have hd : (fun r : Fin L => binDeg ((Equiv.ofBijective f₀ hf₀_bij).symm r).1) = dt := by
          funext r
          rw [← binSeq_sum n hn, ← monomDeg_leadExp n (binSeq_isAdmissible n hn _) (binSeq_excess_le n hn _)]
          change monomDeg n (binLead n hn ((Equiv.ofBijective f₀ hf₀_bij).symm r).1) = monomDeg n (e_tgt r)
          rw [hsymm r]
        rw [dif_pos hd]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [← hsymm r]
        exact (sqListCoeff_leading n (binSeq_isAdmissible n hn _) (binSeq_excess_le n hn _)).1
      · intro f _ hf_ne
        rw [heval_f f]
        split_ifs with hbij hd
        · by_contra hprod_ne
          have hnz : ∀ r : Fin L,
              sqListCoeff n (binSeq n hn ((Equiv.ofBijective f hbij).symm r).1) (e_tgt r) ≠ 0 := by
            intro r hr; exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ r) hr)
          let g : Fin L → (Fin n → ℕ) := fun r => binLead n hn ((Equiv.ofBijective f hbij).symm r).1
          have hdom : ∀ r : Fin L, expLexLE (e_tgt r) (g r) := fun r =>
            (sqListCoeff_leading n (binSeq_isAdmissible n hn _) (binSeq_excess_le n hn _)).2 (e_tgt r) (hnz r)
          have hg_eq : g = e_tgt := eq_descVec_of_ge hm₀_Tcard
            (fun r => Finset.mem_image_of_mem (binLead n hn) ((Equiv.ofBijective f hbij).symm r).2)
            (fun r₁ r₂ h => (Equiv.ofBijective f hbij).symm.injective (Subtype.ext (binLead_injective n hn h)))
            hdom
          apply hf_ne; funext q
          apply descVec_injective (T m₀) hm₀_Tcard
          change e_tgt (f q) = e_tgt (f₀ q)
          rw [hf₀_spec q]
          have := congrFun hg_eq (f q)
          dsimp only [g] at this
          rw [← this]
          exact congrArg (binLead n hn) (congrArg Subtype.val ((Equiv.ofBijective f hbij).symm_apply_apply q))
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ f₀) h
    · rw [if_neg hm_eq]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [heval_f f]
      split_ifs with hbij hd
      · by_contra hprod_ne
        have hnz : ∀ r : Fin L,
            sqListCoeff n (binSeq n hn ((Equiv.ofBijective f hbij).symm r).1) (e_tgt r) ≠ 0 := by
          intro r hr; exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ r) hr)
        have hm_card : (binSet m).card = L := by
          have := Fintype.card_of_bijective hbij
          simpa only [Fintype.card_coe, Fintype.card_fin] using this
        have hm_Smax : m ∈ Smax := Finset.mem_filter.mpr ⟨hm_supp, hm_card⟩
        have hm_Tcard : (T m).card = L := by rw [hT_card, hm_card]
        let g : Fin L → (Fin n → ℕ) := fun r => binLead n hn ((Equiv.ofBijective f hbij).symm r).1
        have hdom : ∀ r : Fin L, expLexLE (e_tgt r) (g r) := fun r =>
          (sqListCoeff_leading n (binSeq_isAdmissible n hn _) (binSeq_excess_le n hn _)).2 (e_tgt r) (hnz r)
        have hge : ∀ r : Fin L, expLexLE (e_tgt r) (descVec n (T m) hm_Tcard r) :=
          descVec_ge_of_dom (fun hij => descVec_antitone (T m₀) hm₀_Tcard hij) hm_Tcard
            (fun r => Finset.mem_image_of_mem (binLead n hn) ((Equiv.ofBijective f hbij).symm r).2)
            (fun r₁ r₂ h => (Equiv.ofBijective f hbij).symm.injective (Subtype.ext (binLead_injective n hn h)))
            hdom
        have hnot_lt : ¬ vecLexLT n e_tgt (descVec n (T m) hm_Tcard) := by
          have := hm₀_max m hm_Smax
          rwa [hvec_m₀, show vecOf m = descVec n (T m) hm_Tcard from dif_pos hm_Tcard] at this
        have hdesc_eq : descVec n (T m) hm_Tcard = e_tgt := eq_of_pointwise_ge_not_lt hge hnot_lt
        have hT_eq : T m = T m₀ := descVec_eq_imp_finset_eq hdesc_eq
        have hbin_eq : binSet m = binSet m₀ := by
          ext q
          have h1 : binLead n hn q ∈ T m ↔ q ∈ binSet m :=
            ⟨fun h => by rcases Finset.mem_image.mp h with ⟨q', hq', heq⟩; rwa [← binLead_injective n hn heq],
             fun h => Finset.mem_image_of_mem _ h⟩
          have h2 : binLead n hn q ∈ T m₀ ↔ q ∈ binSet m₀ :=
            ⟨fun h => by rcases Finset.mem_image.mp h with ⟨q', hq', heq⟩; rwa [← binLead_injective n hn heq],
             fun h => Finset.mem_image_of_mem _ h⟩
          rw [← h1, ← h2, hT_eq]
        exact hm_eq (binSet_injective hbin_eq)
      · rfl
      · rfl
  -- Derive the contradiction 0 = v m₀ ≠ 0
  have hev_total : evalCohomLinear Z hZ (cohomologyCast hsum_dt.symm (evalPolyRing (uOf S n hn x_block) k v)) =
      v m₀ := by
    change evalCohomLinear Z hZ (cohomologyCast hsum_dt.symm (v.sum fun m a => a • evalPolyMonomial (uOf S n hn x_block) m)) = v m₀
    rw [Finsupp.sum, map_sum, map_sum]
    have hterm : ∀ m ∈ v.support,
        evalCohomLinear Z hZ (cohomologyCast hsum_dt.symm (v m • evalPolyMonomial (uOf S n hn x_block) m)) =
          if m = m₀ then v m₀ else 0 := by
      intro m hm
      rw [map_smul, map_smul, heval_monom m hm]
      by_cases h : m = m₀
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' v.support m₀, if_pos hm₀_supp]
  rw [hzero_block, map_zero, map_zero] at hev_total
  exact (Finsupp.mem_support_iff.mp hm₀_supp) hev_total.symm

/-- Main theorem (`M10M_STEP23_EM16_CARTAN_SQGEN`):
Given `IsCartanPolyRing n` (`n ≥ 1`), the polynomial generators of `H*(emSpace n; ℤ₂)` can be
chosen as iterated Steenrod squares `sqList S I n ι` of the fundamental class `ι ∈ H^n(emSpace n; ℤ₂)`. -/
theorem emCartanPolySteenrodGen : EMCartanPolySteenrodGen := by
  intro S hS n hn hcartan
  obtain ⟨ι, hι⟩ := (geomRealCohomIso (emSimpSet n) n).2 (emFundSimpClass n)
  refine ⟨uOf S n hn ι, fun k => ?_, fun d j => ⟨(eAdm n hn d j).1, (eAdm n hn d j).2.2.2, ι, rfl⟩⟩
  have hinj : Function.Injective (evalPolyRing (uOf S n hn ι) k) :=
    evalPolyRing_uOf_injective hS hn hι k
  rcases hcartan with ⟨g, hg⟩
  let e_cart : (PolyMonomial (cartanGenCount n) k →₀ ZMod 2) ≃ SingCohomology (emSpace n) k :=
    Equiv.ofBijective (evalCartanPoly g k) (hg k)
  haveI : Finite (PolyMonomial (cartanGenCount n) k) := finite_polyMonomial n hn k
  haveI : Finite (PolyMonomial (cartanGenCount n) k →₀ ZMod 2) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have hcomp_inj : Function.Injective (e_cart.symm ∘ evalPolyRing (uOf S n hn ι) k) :=
    e_cart.symm.injective.comp hinj
  have hcomp_bij : Function.Bijective (e_cart.symm ∘ evalPolyRing (uOf S n hn ι) k) :=
    Finite.injective_iff_bijective.mp hcomp_inj
  have heq : evalPolyRing (uOf S n hn ι) k = e_cart ∘ (e_cart.symm ∘ evalPolyRing (uOf S n hn ι) k) := by
    funext v; simp
  rw [heq]
  exact e_cart.bijective.comp hcomp_bij

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.Basic

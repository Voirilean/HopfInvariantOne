import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SteenrodSquares.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Basic

open scoped TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (hp : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast hp x) y =
      cohomologyCast (congrArg (· + q) hp) (cupProduct p q x y) := by
  subst hp; rfl

private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (hq : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast hq y) =
      cohomologyCast (congrArg (p + ·) hq) (cupProduct p q x y) := by
  subst hq; rfl

private lemma cupPow_congr {X : Type} [TopologicalSpace X] {d : ℕ}
    (x : SingCohomology X d) {a b : ℕ} (h : a = b) :
    cupPow x a = cohomologyCast (congrArg (· * d) h.symm) (cupPow x b) := by
  subst h; rfl

private lemma cupPow_one {X : Type} [TopologicalSpace X] {d : ℕ}
    (x : SingCohomology X d) :
    cupPow x 1 = cohomologyCast (Nat.one_mul d).symm x := by
  change cohomologyCast (Nat.succ_mul 0 d).symm
    (cupProduct (0 * d) d (cohomologyCast (Nat.zero_mul d).symm (cohomologyOne X)) x) = _
  rw [cupProduct_cast_left]
  rw [(HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X d x).1]
  rw [cohomologyCast_trans, cohomologyCast_trans]

private lemma cupPow_add {X : Type} [TopologicalSpace X] {d : ℕ}
    (x : SingCohomology X d) (a b : ℕ) :
    cupPow x (a + b) =
      cohomologyCast (Nat.add_mul a b d).symm (cupProduct (a * d) (b * d) (cupPow x a) (cupPow x b)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, cupPow]
    rw [cupProduct_cast_right]
    rw [(HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X (a * d) (cupPow x a)).2]
    rw [cohomologyCast_trans]
    rfl
  | succ b ih =>
    have h1 : cupPow x (a + (b + 1)) =
        cohomologyCast (by ring : ((a + b) * d) + d = (a + (b + 1)) * d)
          (cupProduct ((a + b) * d) d (cupPow x (a + b)) x) := rfl
    rw [h1, ih, cupProduct_cast_left]
    rw [HopfInvariantOne.Impl.Cohomology.Main.cupProduct_assoc]
    rw [cohomologyCast_trans, cohomologyCast_trans]
    have h2 : cupPow x (b + 1) =
        cohomologyCast (Nat.succ_mul b d).symm (cupProduct (b * d) d (cupPow x b) x) := rfl
    rw [h2, cupProduct_cast_right, cohomologyCast_trans]

private lemma cupPow_pow_two_succ {X : Type} [TopologicalSpace X]
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {d : ℕ} (x : SingCohomology X d) (r : ℕ) :
    cupPow x (2 ^ (r + 1)) =
      cohomologyCast (by ring : 2 ^ r * d + 2 ^ r * d = 2 ^ (r + 1) * d)
        (S.sq (2 ^ r * d) (2 ^ r * d) (cupPow x (2 ^ r))) := by
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  rw [cupPow_congr x hpow, cupPow_add, cohomologyCast_trans, hS.sq_degree_eq_cup]

private lemma isTransgressive_cast {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) {q q' : ℕ} (h : q = q') (x : SingCohomology F q)
    (hx : IsTransgressive ss q x) :
    IsTransgressive ss q' (cohomologyCast h x) := by
  subst h; exact hx

private lemma isTransgressive_sqList {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (S : SteenrodSquareOperations) (ss : ContractibleSerreSS B F)
    (hkudo : ∀ (q k : ℕ) (x : SingCohomology F q),
      IsTransgressive ss q x → IsTransgressive ss (q + k) (S.sq k q x))
    (I : List ℕ) (q : ℕ) (x : SingCohomology F q) (hx : IsTransgressive ss q x) :
    IsTransgressive ss (q + I.sum) (sqList S I q x) := by
  induction I with
  | nil => exact isTransgressive_cast ss (Nat.add_zero q).symm x hx
  | cons a rest ih =>
    exact isTransgressive_cast ss _ _ (hkudo (q + rest.sum) a (sqList S rest q x) ih)

private lemma isTransgressive_cupPow_two {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ss : ContractibleSerreSS B F)
    (hkudo : ∀ (q k : ℕ) (x : SingCohomology F q),
      IsTransgressive ss q x → IsTransgressive ss (q + k) (S.sq k q x))
    {d : ℕ} (x : SingCohomology F d) (hx : IsTransgressive ss d x) (r : ℕ) :
    IsTransgressive ss (2 ^ r * d) (cupPow x (2 ^ r)) := by
  induction r with
  | zero =>
    change IsTransgressive ss (1 * d) (cupPow x 1)
    rw [cupPow_one]
    exact isTransgressive_cast ss (Nat.one_mul d).symm x hx
  | succ r ih =>
    rw [cupPow_pow_two_succ S hS x r]
    exact isTransgressive_cast ss _ _ (hkudo (2 ^ r * d) (2 ^ r * d) (cupPow x (2 ^ r)) ih)

private lemma cartanGenCount_lt_self : ∀ (n d : ℕ), 1 ≤ n → d < n → cartanGenCount n d = 0
  | 0, _, hn, _ => by omega
  | 1, d, _, hd => by
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | m + 2, d, _, hd => by
    change cartanStep (cartanGenCount (m + 1)) d = 0
    unfold cartanStep
    split_ifs with hlt
    · rfl
    · apply Finset.sum_eq_zero
      intro r _
      split_ifs with hdiv
      · apply cartanGenCount_lt_self (m + 1) ((d - 1) / 2 ^ r) (by omega)
        have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have hle : (d - 1) / 2 ^ r ≤ d - 1 := Nat.div_le_self (d - 1) (2 ^ r)
        omega
      · rfl

private lemma emSpace_cohom_zero_below (n : ℕ) (hn : 1 ≤ n)
    (u : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d)
    (hu : ∀ k : ℕ, Function.Bijective (evalPolyRing u k))
    (q : ℕ) (hq0 : 0 < q) (hqn : q < n) (x : SingCohomology (emSpace n) q) :
    x = 0 := by
  obtain ⟨v, rfl⟩ := (hu q).2 x
  have hv : v = 0 := by
    ext m
    exfalso
    have hsum : m.1.sum (fun g e => e * g.1) = q := m.2
    have hne : m.1.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : m.1.sum (fun g e => e * g.1) = 0 := by
        simp [Finsupp.sum, hempty]
      omega
    obtain ⟨g, hg⟩ := hne
    have hge1 : 1 ≤ m.1 g := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg)
    have hle : m.1 g * g.1 ≤ q :=
      calc m.1 g * g.1
        _ ≤ m.1.sum (fun y e => e * y.1) :=
          Finset.single_le_sum (f := fun y => m.1 y * y.1) (fun _ _ => Nat.zero_le _) hg
        _ = q := hsum
    have hg_lt : g.1 < n := by
      have : g.1 ≤ m.1 g * g.1 := Nat.le_mul_of_pos_left g.1 hge1
      omega
    have hzero : cartanGenCount n g.1 = 0 := cartanGenCount_lt_self n g.1 hn hg_lt
    exact (hzero ▸ g.2).elim0
  rw [hv, map_zero]

private lemma piece_zero_below {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) (n : ℕ)
    (hvan : ∀ q, 0 < q → q < n → ∀ x : SingCohomology F q, x = 0) :
    ∀ (r : ℕ), 2 ≤ r → ∀ (p q : ℕ), 0 < q → q < n →
      letI := ss.ring r; letI := ss.alg r
      ∀ y : ss.E r, y ∈ ss.piece r p q → y = 0 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro p q hq0 hqn y hy
    letI := ss.ring 2
    letI := ss.alg 2
    obtain ⟨t, ht⟩ := (ss.e2_tensor_bijective p q).2 ⟨y, hy⟩
    have ht0 : ∀ t : SingCohomology B p ⊗[ZMod 2] SingCohomology F q, t = 0 := fun t =>
      TensorProduct.induction_on t rfl
        (fun b f => by rw [hvan q hq0 hqn f, TensorProduct.tmul_zero])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [ht0 t, map_zero] at ht
    exact (congrArg Subtype.val ht).symm
  | succ r hr ih =>
    intro p q hq0 hqn y hy
    letI := ss.ring r
    letI := ss.alg r
    letI := ss.ring (r + 1)
    letI := ss.alg (r + 1)
    obtain ⟨x, hxmem, rfl⟩ := ss.next_surj r p q y hy
    have hx0 : x.1 = 0 := ih p q hq0 hqn x.1 hxmem
    have hzero : ss.next r ⟨0, map_zero (ss.d r)⟩ = 0 := by
      have h := ss.next_add r ⟨0, map_zero (ss.d r)⟩ ⟨0, map_zero (ss.d r)⟩
      have h00 : (⟨(0 : ss.E r) + 0, by rw [map_add, map_zero, add_zero]⟩ :
          { z : ss.E r // ss.d r z = 0 }) = ⟨0, map_zero (ss.d r)⟩ := by
        apply Subtype.ext; exact add_zero 0
      rw [h00] at h
      exact self_eq_add_left.mp h
    have hx_eq : x = ⟨0, map_zero (ss.d r)⟩ := Subtype.ext hx0
    rw [hx_eq, hzero]

private noncomputable def buildTransg {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) (n : ℕ)
    (hvan : ∀ q, 0 < q → q < n → ∀ x : SingCohomology F q, x = 0)
    (ι : SingCohomology F n) :
    ∀ r : ℕ, { x : ss.E r // 2 ≤ r → r ≤ n + 1 →
      letI := ss.ring r; letI := ss.alg r; x ∈ ss.piece r 0 n }
  | 0 => ⟨@Zero.zero (ss.E 0) (ss.ring 0).toZero, fun h => by omega⟩
  | 1 => ⟨@Zero.zero (ss.E 1) (ss.ring 1).toZero, fun h => by omega⟩
  | 2 => ⟨ss.edgeFiber n ι, fun _ _ => ss.edgeFiber_mem n ι⟩
  | r + 3 =>
    let prev := buildTransg ss n hvan ι (r + 2)
    if hrn : r + 2 ≤ n then
      letI := ss.ring (r + 2)
      letI := ss.alg (r + 2)
      have hmem : prev.1 ∈ ss.piece (r + 2) 0 n := prev.2 (by omega) (by omega)
      have hd : ss.d (r + 2) prev.1 = 0 := by
        have hdmem := ss.d_mem (r + 2) 0 n hmem
        rw [if_pos (by omega)] at hdmem
        exact piece_zero_below ss n hvan (r + 2) (by omega) (0 + (r + 2)) (n + 1 - (r + 2))
          (by omega) (by omega) (ss.d (r + 2) prev.1) hdmem
      ⟨ss.next (r + 2) ⟨prev.1, hd⟩, fun _ _ => ss.next_mem (r + 2) 0 n ⟨prev.1, hd⟩ hmem⟩
    else
      ⟨@Zero.zero (ss.E (r + 3)) (ss.ring (r + 3)).toZero, fun _ hle => by omega⟩

private lemma isTransgressive_of_below_vanish {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) (n : ℕ)
    (hvan : ∀ q, 0 < q → q < n → ∀ x : SingCohomology F q, x = 0)
    (ι : SingCohomology F n) :
    IsTransgressive ss n ι := by
  refine ⟨fun r => (buildTransg ss n hvan ι r).1, rfl, ?_⟩
  intro r hr2 hrn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr2
  letI := ss.ring (k + 2)
  letI := ss.alg (k + 2)
  have hmem : (buildTransg ss n hvan ι (k + 2)).1 ∈ ss.piece (k + 2) 0 n :=
    (buildTransg ss n hvan ι (k + 2)).2 (by omega) (by omega)
  have hd : ss.d (k + 2) (buildTransg ss n hvan ι (k + 2)).1 = 0 := by
    have hdmem := ss.d_mem (k + 2) 0 n hmem
    rw [if_pos (by omega)] at hdmem
    exact piece_zero_below ss n hvan (k + 2) (by omega) (0 + (k + 2)) (n + 1 - (k + 2))
      (by omega) (by omega) (ss.d (k + 2) (buildTransg ss n hvan ι (k + 2)).1) hdmem
  refine ⟨hd, ?_⟩
  change (buildTransg ss n hvan ι (k + 3)).1 =
    ss.next (k + 2) ⟨(buildTransg ss n hvan ι (k + 2)).1, hd⟩
  simp only [buildTransg, dif_pos hrn]

theorem emPathLoopTransgressivePoly : EMPathLoopTransgressivePoly := by
  obtain ⟨S, hS, _⟩ := HopfInvariantOne.Impl.SteenrodSquares.Main.steenrodSquaresStatement
  intro n hn hcartan
  obtain ⟨ss, hkudo⟩ := Kudo.Basic.emPathLoopKudoSerreSS S hS n hn
  obtain ⟨u, hu_bij, hu_sq⟩ := SqGen.Basic.emCartanPolySteenrodGen S hS n hn hcartan
  have hvan : ∀ q, 0 < q → q < n → ∀ x : SingCohomology (emSpace n) q, x = 0 :=
    emSpace_cohom_zero_below n hn u hu_bij
  refine ⟨ss, u, hu_bij, ?_⟩
  intro d j r
  obtain ⟨I, hI, ι, huj⟩ := hu_sq d j
  have hι : IsTransgressive ss n ι := isTransgressive_of_below_vanish ss n hvan ι
  have hsq : IsTransgressive ss (n + I.sum) (sqList S I n ι) :=
    isTransgressive_sqList S ss hkudo I n ι hι
  have hu_tr : IsTransgressive ss d (u d j) := by
    rw [huj]
    exact isTransgressive_cast ss hI (sqList S I n ι) hsq
  exact isTransgressive_cupPow_two S hS ss hkudo (u d j) hu_tr r

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Basic

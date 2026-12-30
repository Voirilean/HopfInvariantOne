import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.CrossIndep
import HopfInvariantOne.Specs.SecondaryOpsV2

/-!
# Symbolic Steenrod Square Evaluation on `H^*((ℝP^∞)^3; ℤ₂)`

Defines computable list-based Steenrod square evaluation `sq3List` and `sq3Seq` on trivariate
monomials `x₁^a × x₂^b × x₃^c` (`1 ≤ a`, `1 ≤ b`, `1 ≤ c`, `a + b + c = n`) and proves
soundness with respect to `eval3` and any `SteenrodAction S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2

/-! ### Basic algebraic properties of `crossTerm`, `eval3`, and `mono3` -/

lemma crossTerm_add_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n q : ℕ) (u₁ u₂ : SingCohomology X (n - q)) (v : SingCohomology Y q) :
    crossTerm n q (u₁ + u₂) v = crossTerm n q u₁ v + crossTerm n q u₂ v := by
  unfold crossTerm; split_ifs with h
  · rw [map_add, LinearMap.map_add, LinearMap.add_apply, map_add]
  · simp

lemma crossTerm_smul_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n q : ℕ) (r : ZMod 2) (u : SingCohomology X (n - q)) (v : SingCohomology Y q) :
    crossTerm n q (r • u) v = r • crossTerm n q u v := by
  unfold crossTerm; split_ifs with h
  · rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, map_smul]
  · simp

lemma crossTerm_smul_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n q : ℕ) (r : ZMod 2) (u : SingCohomology X (n - q)) (v : SingCohomology Y q) :
    crossTerm n q u (r • v) = r • crossTerm n q u v := by
  unfold crossTerm; split_ifs with h
  · rw [map_smul, map_smul, map_smul]
  · simp

lemma crossTerm_sum_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (s : Finset ι) (n q : ℕ) (u : ι → SingCohomology X (n - q))
    (v : SingCohomology Y q) :
    crossTerm n q (∑ i ∈ s, u i) v = ∑ i ∈ s, crossTerm n q (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossTerm_zero_left]
  | insert ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossTerm_add_left, ih]

lemma eval3_zero (RP : RealProjectiveSpaceData) (n : ℕ) :
    eval3 RP n (fun _ _ => 0) = 0 := by
  unfold eval3
  apply Finset.sum_eq_zero; intro c _
  have : (∑ b ∈ Finset.Ico 1 (n - c),
      crossTerm (n - c) b ((0 : ZMod 2) • cupPowOdd RP.x (n - c - b)) (cupPowOdd RP.x b)) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [zero_smul, crossTerm_zero_left]
  rw [this, crossTerm_zero_left]

lemma eval3_add (RP : RealProjectiveSpaceData) (n : ℕ) (P Q : ℕ → ℕ → ZMod 2) :
    eval3 RP n (fun a b => P a b + Q a b) = eval3 RP n P + eval3 RP n Q := by
  unfold eval3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← crossTerm_add_left, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_smul, crossTerm_add_left]

lemma eval3_smul (RP : RealProjectiveSpaceData) (n : ℕ) (r : ZMod 2) (P : ℕ → ℕ → ZMod 2) :
    eval3 RP n (fun a b => r * P a b) = r • eval3 RP n P := by
  unfold eval3
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← crossTerm_smul_left, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← crossTerm_smul_left, mul_smul]

/-- Single trivariate monomial `x₁^a × x₂^b × x₃^{n-a-b}` in `H^n((ℝP^∞)^3; ℤ₂)`. -/
noncomputable def mono3 (RP : RealProjectiveSpaceData) (n a b : ℕ) :
    SingCohomology ((RP.space × RP.space) × RP.space) n :=
  eval3 RP n (fun i j => if i = a ∧ j = b then 1 else 0)

/-- Evaluation of a list of `(a, b)` pairs in `H^n((ℝP^∞)^3; ℤ₂)`. -/
noncomputable def eval3List (RP : RealProjectiveSpaceData) (n : ℕ) (L : List (ℕ × ℕ)) :
    SingCohomology ((RP.space × RP.space) × RP.space) n :=
  (L.map (fun p => mono3 RP n p.1 p.2)).sum

lemma eval3List_nil (RP : RealProjectiveSpaceData) (n : ℕ) :
    eval3List RP n [] = 0 := rfl

lemma eval3List_cons (RP : RealProjectiveSpaceData) (n : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    eval3List RP n (p :: L) = mono3 RP n p.1 p.2 + eval3List RP n L := rfl

lemma eval3List_append (RP : RealProjectiveSpaceData) (n : ℕ) (L₁ L₂ : List (ℕ × ℕ)) :
    eval3List RP n (L₁ ++ L₂) = eval3List RP n L₁ + eval3List RP n L₂ := by
  simp [eval3List]

lemma eval3List_eq_eval3 (RP : RealProjectiveSpaceData) (n : ℕ) (L : List (ℕ × ℕ)) :
    eval3List RP n L = eval3 RP n (fun a b => ((L.count (a, b) : ℕ) : ZMod 2)) := by
  induction L with
  | nil =>
    rw [eval3List_nil]
    simpa using (eval3_zero RP n).symm
  | cons p L ih =>
    rw [eval3List_cons, ih, mono3, ← eval3_add]
    congr 1; funext a b
    rw [List.count_cons]
    rcases p with ⟨pa, pb⟩
    by_cases h : a = pa ∧ b = pb
    · rcases h with ⟨rfl, rfl⟩
      simp [add_comm]
    · have hne : (pa, pb) ≠ (a, b) := fun heq =>
        h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      simp [h, hne]

private lemma cupPowOdd_cast {X : Type} [TopologicalSpace X] (x : SingCohomology X 1)
    {p q : ℕ} (h : p = q) :
    cohomologyCast h (cupPowOdd x p) = cupPowOdd x q := by
  subst h; rfl

private lemma cohomologyCast_rfl' {X : Type} [TopologicalSpace X] {m : ℕ}
    (x : SingCohomology X m) : cohomologyCast rfl x = x := rfl

private lemma eval3List_cast (RP : RealProjectiveSpaceData) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (L : List (ℕ × ℕ)) :
    cohomologyCast h (eval3List RP m₁ L) = eval3List RP m₂ L := by
  subst h; rfl

lemma mono3_eq_cross (RP : RealProjectiveSpaceData) {n a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n) :
    mono3 RP n a b =
      crossTerm n (n - a - b)
        (crossTerm (n - (n - a - b)) b
          (cohomologyCast (by omega : a = n - (n - a - b) - b) (cupPowOdd RP.x a))
          (cupPowOdd RP.x b))
        (cupPowOdd RP.x (n - a - b)) := by
  unfold mono3 eval3
  have hc_mem : n - a - b ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (n - a - b)]
  · have hb_mem : b ∈ Finset.Ico 1 (n - (n - a - b)) := Finset.mem_Ico.mpr ⟨hb, by omega⟩
    congr 1
    rw [Finset.sum_eq_single b]
    · have hsub : n - (n - a - b) - b = a := by omega
      dsimp only
      rw [cupPowOdd_cast, if_pos ⟨hsub, rfl⟩, one_smul]
    · intro b' _ hb'ne
      dsimp only
      rw [if_neg (fun h => hb'ne h.2), zero_smul, crossTerm_zero_left]
    · intro h; exact absurd hb_mem h
  · intro c hc hcne
    have hbd := Finset.mem_Ico.mp hc
    have hinner : (∑ b' ∈ Finset.Ico 1 (n - c),
        crossTerm (n - c) b'
          ((if n - c - b' = a ∧ b' = b then (1 : ZMod 2) else 0) •
            cupPowOdd RP.x (n - c - b'))
          (cupPowOdd RP.x b')) = 0 := by
      apply Finset.sum_eq_zero; intro b' hb'
      have hb'bd := Finset.mem_Ico.mp hb'
      rw [if_neg (fun h => hcne (by omega)), zero_smul, crossTerm_zero_left]
    dsimp only
    rw [hinner, crossTerm_zero_left]
  · intro h; exact absurd hc_mem h

/-! ### Action of `S.sq k` on `crossTerm` and `mono3` -/

private lemma sq_cohomologyCast (S : SteenrodSquareOperations) (k : ℕ)
    {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    S.sq k n (cohomologyCast h x) = cohomologyCast (by omega : m + k = n + k) (S.sq k m x) := by
  subst h; rfl

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cup_cast_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c d : ℕ} (hab : a = b) (h1 : a + c = d) (h2 : b + c = d)
    (u : SingCohomology X a) (v : SingCohomology Y c) :
    cohomologyCast h1 (cupProduct a c (cohomologyMap ContinuousMap.fst a u)
      (cohomologyMap ContinuousMap.snd c v)) =
    cohomologyCast h2 (cupProduct b c (cohomologyMap ContinuousMap.fst b (cohomologyCast hab u))
      (cohomologyMap ContinuousMap.snd c v)) := by
  subst hab; rfl

private lemma sq_crossTerm (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n q : ℕ} (hq : q ≤ n) (k : ℕ) (u : SingCohomology X (n - q)) (v : SingCohomology Y q) :
    S.sq k n (crossTerm n q u v) =
      ∑ i ∈ Finset.range (k + 1),
        if hi : i ≤ k then
          crossTerm (n + k) (q + (k - i))
            (cohomologyCast (by omega : (n - q) + i = (n + k) - (q + (k - i))) (S.sq i (n - q) u))
            (S.sq (k - i) q v)
        else 0 := by
  unfold crossTerm
  rw [dif_pos hq, sq_cohomologyCast S k (by omega : (n - q) + q = n),
    hS.sq_cartan k (n - q) q, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hq' : q + (k - i) ≤ n + k := by omega
  rw [dif_pos hik, dif_pos hik, dif_pos hq', cohomologyCast_trans', hS.natural, hS.natural]
  exact cup_cast_left (by omega) _ _ _ _

/-- Computable Steenrod square `Sq^k` on a single trivariate monomial `(a, b, n - a - b)`. -/
def sq3Mono (n k a b : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun i =>
    if (Nat.choose (n - a - b) (k - i)) % 2 = 1 then
      (List.range (i + 1)).filterMap fun r =>
        if (Nat.choose a r) % 2 = 1 ∧ (Nat.choose b (i - r)) % 2 = 1 then
          some (a + r, b + (i - r))
        else none
    else []

/-- Computable Steenrod square `Sq^k` on a list of trivariate monomials. -/
def sq3List (n k : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.flatMap fun p => sq3Mono n k p.1 p.2

/-- Computable action of a monomial sequence `Sq^I` on a list of trivariate monomials. -/
def sq3Seq : List ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, L => L
  | k :: rest, n, L => sq3List (n + rest.sum) k (sq3Seq rest n L)

private lemma nat_cast_zmod2_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (m : ℕ) (x : M) :
    ((m : ℕ) : ZMod 2) • x = if m % 2 = 1 then x else 0 := by
  have hmod : ((m : ℕ) : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma eval3List_flatMap_range (RP : RealProjectiveSpaceData) (m : ℕ)
    (N : ℕ) (f : ℕ → List (ℕ × ℕ)) :
    eval3List RP m ((List.range N).flatMap f) = ∑ i ∈ Finset.range N, eval3List RP m (f i) := by
  induction N with
  | zero => simp [eval3List_nil]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, eval3List_append,
      Finset.sum_range_succ, ih]

private lemma eval3List_filterMap_range (RP : RealProjectiveSpaceData) (m : ℕ)
    (N : ℕ) (g : ℕ → Option (ℕ × ℕ)) :
    eval3List RP m ((List.range N).filterMap g) =
      ∑ i ∈ Finset.range N, match g i with | some p => mono3 RP m p.1 p.2 | none => 0 := by
  induction N with
  | zero => simp [eval3List_nil]
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append, eval3List_append, Finset.sum_range_succ, ih]
    congr 1
    cases h : g N with
    | none => simp [List.filterMap, h, eval3List_nil]
    | some p => simp [List.filterMap, h, eval3List_cons, eval3List_nil]

private lemma cross_mono_cast (RP : RealProjectiveSpaceData) {N c₁ c₂ m₁ a b : ℕ}
    (hc : c₁ = c₂) (hm : m₁ = N - c₁) (ha1 : a = m₁ - b) (ha2 : a = (N - c₂) - b) :
    crossTerm N c₁
      (cohomologyCast hm
        (crossTerm m₁ b (cohomologyCast ha1 (cupPowOdd RP.x a)) (cupPowOdd RP.x b)))
      (cupPowOdd RP.x c₁) =
    crossTerm N c₂
      (crossTerm (N - c₂) b (cohomologyCast ha2 (cupPowOdd RP.x a)) (cupPowOdd RP.x b))
      (cupPowOdd RP.x c₂) := by
  subst hc; subst hm; rfl

lemma sq_mono3 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n) (k : ℕ) :
    S.sq k n (mono3 RP n a b) = eval3List RP (n + k) (sq3Mono n k a b) := by
  rw [mono3_eq_cross RP ha hb hab, sq_crossTerm S hS (by omega : n - a - b ≤ n) k]
  unfold sq3Mono
  rw [eval3List_flatMap_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [dif_pos hik, hRP.sq (n - a - b) (k - i), crossTerm_smul_right, nat_cast_zmod2_smul]
  split_ifs with hc
  · rw [sq_crossTerm S hS (by omega : b ≤ n - (n - a - b)) i,
      map_sum, crossTerm_sum_left, eval3List_filterMap_range]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcast_sq :
        S.sq r (n - (n - a - b) - b)
          (cohomologyCast (by omega : a = n - (n - a - b) - b) (cupPowOdd RP.x a)) =
          cohomologyCast (by omega : a + r = (n - (n - a - b) - b) + r)
            (((Nat.choose a r : ℕ) : ZMod 2) • cupPowOdd RP.x (a + r)) := by
      rw [sq_cohomologyCast, hRP.sq a r]
    rw [dif_pos hri, hcast_sq, hRP.sq b (i - r), map_smul, map_smul,
      crossTerm_smul_left, crossTerm_smul_right, map_smul, map_smul,
      crossTerm_smul_left, crossTerm_smul_left, smul_smul,
      ← Nat.cast_mul, nat_cast_zmod2_smul]
    have hmod_iff : (Nat.choose a r * Nat.choose b (i - r)) % 2 = 1 ↔
        Nat.choose a r % 2 = 1 ∧ Nat.choose b (i - r) % 2 = 1 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (Nat.choose a r) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (Nat.choose b (i - r)) with h2 | h2 <;>
        simp [h1, h2]
    by_cases hboth : Nat.choose a r % 2 = 1 ∧ Nat.choose b (i - r) % 2 = 1
    · rw [if_pos (hmod_iff.mpr hboth), if_pos hboth]
      dsimp only
      rw [mono3_eq_cross RP (by omega : 1 ≤ a + r) (by omega : 1 ≤ b + (i - r))
        (by omega : (a + r) + (b + (i - r)) < n + k), cohomologyCast_trans']
      exact cross_mono_cast RP (by omega) _ _ _
    · rw [if_neg (mt hmod_iff.mp hboth), if_neg hboth]
  · rw [eval3List_nil]

/-- All pairs in `L` represent strictly positive exponents `(a, b, n - a - b)`. -/
def ValidList (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n

lemma validList_sq3Mono {n k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n) :
    ValidList (n + k) (sq3Mono n k a b) := by
  intro p hp
  unfold sq3Mono at hp
  simp only [List.mem_flatMap, List.mem_range] at hp
  rcases hp with ⟨i, hi, hp'⟩
  split_ifs at hp' with hc
  · simp only [List.mem_filterMap, List.mem_range] at hp'
    rcases hp' with ⟨r, hr, hsome⟩
    split_ifs at hsome with hab'
    injection hsome with hp_eq
    subst hp_eq
    exact ⟨by omega, by omega, by omega⟩
  · cases hp'

lemma validList_sq3List {n k : ℕ} {L : List (ℕ × ℕ)} (hL : ValidList n L) :
    ValidList (n + k) (sq3List n k L) := by
  intro p hp
  unfold sq3List at hp
  simp only [List.mem_flatMap] at hp
  rcases hp with ⟨q, hqL, hpq⟩
  have hq := hL q hqL
  exact validList_sq3Mono hq.1 hq.2.1 hq.2.2 p hpq

lemma validList_sq3Seq : ∀ (I : List ℕ) {n : ℕ} {L : List (ℕ × ℕ)},
    ValidList n L → ValidList (n + I.sum) (sq3Seq I n L)
  | [], _, _, hL => by simpa [sq3Seq] using hL
  | k :: rest, n, L, hL => by
    have hrest := validList_sq3Seq rest hL
    have hstep := validList_sq3List (k := k) hrest
    have hsum : (n + rest.sum) + k = n + (k :: rest).sum := by simp [List.sum_cons]; omega
    simpa [sq3Seq, hsum] using hstep

lemma sq_eval3List {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    {n : ℕ} {L : List (ℕ × ℕ)} (hL : ValidList n L) (k : ℕ) :
    S.sq k n (eval3List RP n L) = eval3List RP (n + k) (sq3List n k L) := by
  induction L with
  | nil => simp [eval3List_nil, sq3List]
  | cons p L ih =>
    have hp := hL p (by simp)
    have hL' : ValidList n L := fun q hq => hL q (by simp [hq])
    rw [eval3List_cons, map_add, sq_mono3 hS hRP hp.1 hp.2.1 hp.2.2 k, ih hL']
    simp [sq3List, eval3List_append]

lemma act_sqMonomial_eval3List {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP) :
    ∀ (I : List ℕ) {n : ℕ} {L : List (ℕ × ℕ)}, ValidList n L →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ n (eval3List RP n L) =
        eval3List RP (n + I.sum) (sq3Seq I n L)
  | [], n, L, _ => by
    have h1 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨sq 0, sq_mem_degreePiece 0⟩ := Subtype.ext sq_zero.symm
    change α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ n (eval3List RP n L) =
      eval3List RP (n + 0) L
    rw [h1, hα.act_sq 0 n, hS.sq_zero n]
    exact eval3List_cast RP _ _
  | k :: rest, n, L, hL => by
    have ih := act_sqMonomial_eval3List hS hα hRP rest hL
    have hmul := hα.act_mul k rest.sum
      ⟨sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
      n (eval3List RP n L)
      (by simpa [sqMonomial] using sqMonomial_mem_degreePiece (k :: rest))
    have hact : α.act (k :: rest).sum
        ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ n (eval3List RP n L) =
        cohomologyCast (by simp [List.sum_cons]; omega : (n + rest.sum) + k = n + (k :: rest).sum)
          (S.sq k (n + rest.sum)
            (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n (eval3List RP n L))) := by
      rw [← hα.act_sq k (n + rest.sum), ← hmul, cohomologyCast_trans']
      simp [cohomologyCast_rfl', sqMonomial]
    rw [hact, ih, sq_eval3List hS hRP (validList_sq3Seq rest hL) k]
    exact eval3List_cast RP _ _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj

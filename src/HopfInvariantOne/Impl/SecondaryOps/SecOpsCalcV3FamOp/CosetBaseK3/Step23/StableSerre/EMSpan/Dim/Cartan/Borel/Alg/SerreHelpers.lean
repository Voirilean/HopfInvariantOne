import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-!
# Helper Lemmas for `ContractibleSerreSS` and Transgression Data

Provides algebraic lemmas for `ss.d`, `ss.next`, homogeneous preimages via `ss.decomp`,
bijectivity of `edgeBase` / `edgeFiber` under `HasTrivialH0`, and extraction of
transgression representatives `(zGen, wGen, tauGen)` for a simple system of transgressive generators.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers

open scoped Classical TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

noncomputable section

variable {B F : Type} [TopologicalSpace B] [TopologicalSpace F]

lemma ss_d_one (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    ss.d r 1 = 0 :=
  (ss.next_one r).1

lemma ss_d_pow_eq_zero (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    ∀ {x : ss.E r} (n : ℕ), ss.d r x = 0 → ss.d r (x ^ n) = 0 := by
  letI := ss.ring r; letI := ss.alg r
  intro x n hx
  induction n with
  | zero => simpa using ss_d_one ss r
  | succ k ih =>
    rw [pow_succ, ss.d_leibniz, ih, hx, zero_mul, mul_zero, add_zero]

lemma ss_d_prod_eq_zero (ss : ContractibleSerreSS B F) (r : ℕ) {ι : Type*} (s : Finset ι) :
    letI := ss.ring r; letI := ss.alg r
    ∀ (f : ι → ss.E r), (∀ i ∈ s, ss.d r (f i) = 0) → ss.d r (∏ i ∈ s, f i) = 0 := by
  letI := ss.ring r; letI := ss.alg r
  induction s using Finset.induction_on with
  | empty => intro _ _; simpa using ss_d_one ss r
  | @insert a s ha ih =>
    intro f hf
    rw [Finset.prod_insert ha, ss.d_leibniz, hf a (Finset.mem_insert_self a s),
      ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)), zero_mul, mul_zero, add_zero]

lemma ss_d_finset_prod (ss : ContractibleSerreSS B F) (r : ℕ) {ι : Type*} (s : Finset ι) :
    letI := ss.ring r; letI := ss.alg r
    ∀ (f : ι → ss.E r),
      ss.d r (∏ i ∈ s, f i) = ∑ i ∈ s, ss.d r (f i) * (∏ j ∈ s.erase i, f j) := by
  letI := ss.ring r; letI := ss.alg r
  induction s using Finset.induction_on with
  | empty => intro _; simpa using ss_d_one ss r
  | @insert a s ha ih =>
    intro f
    rw [Finset.prod_insert ha, ss.d_leibniz, ih f, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have herase : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
    rw [herase, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

lemma ss_next_eq_of_val_eq (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    ∀ {x y : { z : ss.E r // ss.d r z = 0 }}, x.1 = y.1 → ss.next r x = ss.next r y := by
  letI := ss.ring r; letI := ss.alg r
  intro x y h
  exact congrArg (ss.next r) (Subtype.ext h)

lemma ss_next_zero (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
    ss.next r ⟨0, map_zero _⟩ = 0 := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
  exact (ss.next_ker r ⟨0, map_zero _⟩).mpr ⟨0, map_zero _⟩

lemma ss_next_smul (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1); letI := ss.alg (r + 1)
    ∀ (a : ZMod 2) (x : { z : ss.E r // ss.d r z = 0 }),
      ss.next r ⟨a • x.1, by rw [map_smul, x.2, smul_zero]⟩ = a • ss.next r x := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1); letI := ss.alg (r + 1)
  intro a x
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, zero_smul]
    exact ss_next_zero ss r
  · simp only [Fin.mk_one, Fin.isValue, one_smul]

lemma ss_next_sum (ss : ContractibleSerreSS B F) (r : ℕ) {ι : Type*} (s : Finset ι) :
    letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
    ∀ (f : ι → { z : ss.E r // ss.d r z = 0 }),
      ss.next r ⟨∑ i ∈ s, (f i).1, by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => (f i).2⟩ =
        ∑ i ∈ s, ss.next r (f i) := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using ss_next_zero ss r
  | @insert a s ha ih =>
    intro f
    have h1 := ss.next_add r (f a)
      ⟨∑ i ∈ s, (f i).1, by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => (f i).2⟩
    have h2 : ss.next r ⟨∑ i ∈ insert a s, (f i).1,
        by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => (f i).2⟩ =
        ss.next r ⟨(f a).1 + ∑ i ∈ s, (f i).1,
          by rw [map_add, (f a).2, map_sum, Finset.sum_eq_zero (fun i _ => (f i).2), add_zero]⟩ :=
      ss_next_eq_of_val_eq ss r (Finset.sum_insert ha)
    rw [h2, h1, ih f, Finset.sum_insert ha]

lemma ss_next_prod (ss : ContractibleSerreSS B F) (r : ℕ) {ι : Type*} (s : Finset ι) :
    letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
    ∀ (f : ι → { z : ss.E r // ss.d r z = 0 }),
      ss.next r ⟨∏ i ∈ s, (f i).1, ss_d_prod_eq_zero ss r s (fun i => (f i).1) (fun i _ => (f i).2)⟩ =
        ∏ i ∈ s, ss.next r (f i) := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
  induction s using Finset.induction_on with
  | empty =>
    intro f
    obtain ⟨h1, hnext1⟩ := ss.next_one r
    exact (ss_next_eq_of_val_eq ss r (y := ⟨1, h1⟩) (Finset.prod_empty (f := fun i => (f i).1))).trans
      (hnext1.trans Finset.prod_empty.symm)
  | @insert a s ha ih =>
    intro f
    obtain ⟨hm, hmul⟩ := ss.next_mul r (f a)
      ⟨∏ i ∈ s, (f i).1, ss_d_prod_eq_zero ss r s (fun i => (f i).1) (fun i _ => (f i).2)⟩
    have h2 : ss.next r ⟨∏ i ∈ insert a s, (f i).1,
        ss_d_prod_eq_zero ss r (insert a s) (fun i => (f i).1) (fun i _ => (f i).2)⟩ =
        ss.next r ⟨(f a).1 * ∏ i ∈ s, (f i).1, hm⟩ :=
      ss_next_eq_of_val_eq ss r (Finset.prod_insert ha)
    rw [h2, hmul, ih f, Finset.prod_insert ha]

lemma ss_next_pow (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
    ∀ (x : { z : ss.E r // ss.d r z = 0 }) (n : ℕ),
      ss.next r ⟨x.1 ^ n, ss_d_pow_eq_zero ss r n x.2⟩ = (ss.next r x) ^ n := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1)
  intro x n
  induction n with
  | zero =>
    obtain ⟨h1, hnext1⟩ := ss.next_one r
    exact (ss_next_eq_of_val_eq ss r (y := ⟨1, h1⟩) (pow_zero x.1)).trans
      (hnext1.trans (pow_zero _).symm)
  | succ k ih =>
    obtain ⟨hm, hmul⟩ := ss.next_mul r ⟨x.1 ^ k, ss_d_pow_eq_zero ss r k x.2⟩ x
    have h2 : ss.next r ⟨x.1 ^ (k + 1), ss_d_pow_eq_zero ss r (k + 1) x.2⟩ =
        ss.next r ⟨x.1 ^ k * x.1, hm⟩ :=
      ss_next_eq_of_val_eq ss r (pow_succ x.1 k)
    rw [h2, hmul, ih, pow_succ]

lemma ss_piece_pow (ss : ContractibleSerreSS B F) (r p q : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    ∀ {x : ss.E r} (n : ℕ), x ∈ ss.piece r p q → x ^ n ∈ ss.piece r (n * p) (n * q) := by
  letI := ss.ring r; letI := ss.alg r
  intro x n hx
  induction n with
  | zero => simpa using ss.one_mem r
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ss.mul_mem r (k * p) (k * q) p q ih hx

lemma ss_piece_finset_prod (ss : ContractibleSerreSS B F) (r : ℕ) {ι : Type*} (s : Finset ι) :
    letI := ss.ring r; letI := ss.alg r
    ∀ (p q : ι → ℕ) (f : ι → ss.E r),
      (∀ i ∈ s, f i ∈ ss.piece r (p i) (q i)) →
      ∏ i ∈ s, f i ∈ ss.piece r (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  letI := ss.ring r; letI := ss.alg r
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _; simpa using ss.one_mem r
  | @insert a s ha ih =>
    intro p q f hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact ss.mul_mem r (p a) (q a) (∑ i ∈ s, p i) (∑ i ∈ s, q i)
      (hf a (Finset.mem_insert_self a s))
      (ih p q f fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Homogeneous preimage for `ss.d r` via `ss.decomp r`:
if `x ∈ E_r^{p,q}` is a `d_r`-boundary (`r ≥ 1`), then for `r ≤ p` it has a boundary preimage
in `E_r^{p-r, q+r-1}`, and for `p < r` we have `x = 0`. -/
lemma ss_exists_homog_preimage_d (ss : ContractibleSerreSS B F) {r p q : ℕ} (hr : 1 ≤ r) :
    letI := ss.ring r; letI := ss.alg r
    ∀ {x : ss.E r}, x ∈ ss.piece r p q → (∃ z : ss.E r, ss.d r z = x) →
      if r ≤ p then ∃ y : ss.E r, y ∈ ss.piece r (p - r) (q + r - 1) ∧ ss.d r y = x
      else x = 0 := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.decomp r
  intro x hx ⟨z, hz⟩
  let M : ℕ × ℕ → Submodule (ZMod 2) (ss.E r) := fun pq => ss.piece r pq.1 pq.2
  let dec := DirectSum.decomposeAddEquiv M
  have hdec_z : ∑ pq ∈ (dec z).support, ((dec z pq : M pq) : ss.E r) = z :=
    DirectSum.sum_support_decompose M z
  have hx_sum : x = ∑ pq ∈ (dec z).support, ss.d r ((dec z pq : M pq) : ss.E r) := by
    calc x = ss.d r z := hz.symm
      _ = ss.d r (∑ pq ∈ (dec z).support, ((dec z pq : M pq) : ss.E r)) := by rw [hdec_z]
      _ = ∑ pq ∈ (dec z).support, ss.d r ((dec z pq : M pq) : ss.E r) := map_sum _ _ _
  have hcomp : dec x (p, q) =
      ∑ pq ∈ (dec z).support, dec (ss.d r ((dec z pq : M pq) : ss.E r)) (p, q) := by
    conv_lhs => rw [hx_sum]
    rw [map_sum, DFinsupp.finset_sum_apply]
  have hlhs : (dec x (p, q) : ss.E r) = x := by
    have h1 : dec ((⟨x, hx⟩ : M (p, q)) : ss.E r) =
        DirectSum.of (fun pq => M pq) (p, q) ⟨x, hx⟩ :=
      DirectSum.decompose_coe M ⟨x, hx⟩
    rw [h1, DirectSum.of_eq_same]
  have hterm : ∀ pq : ℕ × ℕ,
      pq ≠ (p - r, q + r - 1) ∨ ¬ (r ≤ p) →
      dec (ss.d r ((dec z pq : M pq) : ss.E r)) (p, q) = 0 := by
    intro pq hcond
    have hmem := ss.d_mem r pq.1 pq.2 (dec z pq).2
    split_ifs at hmem with hqle
    · have hneq : (pq.1 + r, pq.2 + 1 - r) ≠ (p, q) := by
        intro heq
        have hp1 : pq.1 + r = p := congrArg Prod.fst heq
        have hq1 : pq.2 + 1 - r = q := congrArg Prod.snd heq
        rcases hcond with hne | hnotle
        · apply hne; apply Prod.ext <;> dsimp <;> omega
        · omega
      have h1 : dec ((⟨ss.d r ((dec z pq : M pq) : ss.E r), hmem⟩ :
            M (pq.1 + r, pq.2 + 1 - r)) : ss.E r) =
          DirectSum.of (fun pq' => M pq') (pq.1 + r, pq.2 + 1 - r) ⟨_, hmem⟩ :=
        DirectSum.decompose_coe M ⟨_, hmem⟩
      rw [h1, DirectSum.of_eq_of_ne (pq.1 + r, pq.2 + 1 - r) (p, q) _ hneq]
    · rw [hmem, map_zero, DFinsupp.zero_apply]
  split_ifs with hp
  · refine ⟨((dec z (p - r, q + r - 1) : M (p - r, q + r - 1)) : ss.E r),
      (dec z (p - r, q + r - 1)).2, ?_⟩
    by_cases hmem_supp : (p - r, q + r - 1) ∈ (dec z).support
    · rw [Finset.sum_eq_single (p - r, q + r - 1) (fun pq _ hne => hterm pq (Or.inl hne))
        (fun h => absurd hmem_supp h)] at hcomp
      have hd_mem := ss.d_mem r (p - r) (q + r - 1) (dec z (p - r, q + r - 1)).2
      rw [if_pos (by omega)] at hd_mem
      have hp1 : p - r + r = p := by omega
      have hq1 : q + r - 1 + 1 - r = q := by omega
      rw [hp1, hq1] at hd_mem
      have h1 : dec ((⟨ss.d r ((dec z (p - r, q + r - 1) : M (p - r, q + r - 1)) : ss.E r),
            hd_mem⟩ : M (p, q)) : ss.E r) =
          DirectSum.of (fun pq' => M pq') (p, q) ⟨_, hd_mem⟩ :=
        DirectSum.decompose_coe M ⟨_, hd_mem⟩
      rw [h1, DirectSum.of_eq_same] at hcomp
      have hval := congrArg Subtype.val hcomp
      dsimp only at hval
      rw [hlhs] at hval
      exact hval.symm
    · have hz0 : dec z (p - r, q + r - 1) = 0 :=
        DFinsupp.not_mem_support_iff.mp hmem_supp
      rw [hz0, ZeroMemClass.coe_zero, map_zero]
      have hsum0 : ∑ pq ∈ (dec z).support,
          dec (ss.d r ((dec z pq : M pq) : ss.E r)) (p, q) = 0 :=
        Finset.sum_eq_zero fun pq hpq => hterm pq (Or.inl fun heq => hmem_supp (heq ▸ hpq))
      rw [hsum0] at hcomp
      have hval := congrArg Subtype.val hcomp
      dsimp only at hval
      rw [hlhs, ZeroMemClass.coe_zero] at hval
      exact hval.symm
  · have hsum0 : ∑ pq ∈ (dec z).support,
        dec (ss.d r ((dec z pq : M pq) : ss.E r)) (p, q) = 0 :=
      Finset.sum_eq_zero fun pq _ => hterm pq (Or.inr hp)
    rw [hsum0] at hcomp
    have hval := congrArg Subtype.val hcomp
    dsimp only at hval
    rw [hlhs, ZeroMemClass.coe_zero] at hval
    exact hval

/-- A simple system with `c 0 = 0` implies `HasTrivialH0 F`. -/
lemma hasTrivialH0_of_simpleSystem {c : ℕ → ℕ} (hc0 : c 0 = 0)
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology F d) (hg : IsSimpleSystem g) :
    HasTrivialH0 F := by
  have huniq : ∀ s : SimpleMonomial c 0, s = ⟨∅, rfl⟩ := by
    intro ⟨s, hs⟩
    apply Subtype.ext
    ext i
    simp only [Finset.not_mem_empty, iff_false]
    intro hi
    have hle : i.1 ≤ ∑ x ∈ s, x.1 :=
      Finset.single_le_sum (f := fun x : GenIdx c => x.1) (fun _ _ => Nat.zero_le _) hi
    rw [hs] at hle
    have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero hle
    have hfin : Fin (c 0) := hi0 ▸ i.2
    rw [hc0] at hfin
    exact Fin.elim0 hfin
  have heval_empty : evalSimpleMonomial g (⟨∅, rfl⟩ : SimpleMonomial c 0) = cohomologyOne F := by
    have hcast_eq : ∀ (l : List (Σ d : ℕ, SingCohomology F d)) (hl : l = [])
        (hdeg : (l.map Sigma.fst).sum = 0),
        cohomologyCast hdeg (cupProdList l) = cohomologyOne F := by
      intro l hl hdeg; subst hl; rfl
    exact hcast_eq _ (by simp) _
  obtain ⟨hinj, hsurj⟩ := hg 0
  constructor
  · intro h0
    have h1 : evalSimpleSys g 0 (Finsupp.single ⟨∅, rfl⟩ 1) = evalSimpleSys g 0 0 := by
      simp [evalSimpleSys, heval_empty, h0]
    have hne : Finsupp.single (⟨∅, rfl⟩ : SimpleMonomial c 0) (1 : ZMod 2) ≠ 0 := by
      intro h
      have h' := congrArg (fun f => f ⟨∅, rfl⟩) h
      simp at h'
    exact hne (hinj h1)
  · intro x
    obtain ⟨v, rfl⟩ := hsurj x
    have hv : v = v ⟨∅, rfl⟩ • Finsupp.single (⟨∅, rfl⟩ : SimpleMonomial c 0) (1 : ZMod 2) := by
      ext s
      rw [huniq s, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [hv, map_smul]
    have hsingle : evalSimpleSys g 0 (Finsupp.single ⟨∅, rfl⟩ 1) = cohomologyOne F := by
      simp [evalSimpleSys, heval_empty]
    rw [hsingle]
    have ha : v ⟨∅, rfl⟩ = 0 ∨ v ⟨∅, rfl⟩ = 1 := by
      generalize v ⟨∅, rfl⟩ = a
      fin_cases a <;> simp
    rcases ha with h0 | h1
    · left; simp [h0]
    · right; simp [h1]

/-- Linear equivalence `ZMod 2 ≃ₗ[ZMod 2] SingCohomology X 0` from `HasTrivialH0 X`. -/
def trivialH0Equiv {X : Type} [TopologicalSpace X] (hX : HasTrivialH0 X) :
    ZMod 2 ≃ₗ[ZMod 2] SingCohomology X 0 :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (ZMod 2) (SingCohomology X 0) (cohomologyOne X))
    ⟨by
      intro a b hab
      simp only [LinearMap.toSpanSingleton_apply] at hab
      fin_cases a <;> fin_cases b <;> simp_all [hX.1, hX.1.symm],
     by
      intro x
      rcases hX.2 x with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩⟩

/-- Under `HasTrivialH0 F`, `edgeBase p : H^p(B; ℤ₂) → E_2^{p,0}` is bijective. -/
lemma edgeBase_bijective (ss : ContractibleSerreSS B F) (hF : HasTrivialH0 F) (p : ℕ) :
    letI := ss.ring 2; letI := ss.alg 2
    Function.Bijective (fun b : SingCohomology B p =>
      (⟨ss.edgeBase p b, ss.edgeBase_mem p b⟩ : ss.piece 2 p 0)) := by
  letI := ss.ring 2; letI := ss.alg 2
  have h1 : Function.Bijective (fun b : SingCohomology B p =>
      b ⊗ₜ[ZMod 2] cohomologyOne F) := by
    let e : SingCohomology B p ≃ₗ[ZMod 2] SingCohomology B p ⊗[ZMod 2] SingCohomology F 0 :=
      (TensorProduct.rid (ZMod 2) (SingCohomology B p)).symm.trans
        (LinearEquiv.lTensor (R := ZMod 2) (SingCohomology B p) (trivialH0Equiv hF))
    have he : (fun b : SingCohomology B p => b ⊗ₜ[ZMod 2] cohomologyOne F) = e := by
      ext b
      simp [e, trivialH0Equiv]
    rw [he]
    exact e.bijective
  have hcomp := (ss.e2_tensor_bijective p 0).comp h1
  convert hcomp using 1
  ext b
  simp [ss.edgeFiber_one]

/-- Under `HasTrivialH0 B`, `edgeFiber q : H^q(F; ℤ₂) → E_2^{0,q}` is bijective. -/
lemma edgeFiber_bijective (ss : ContractibleSerreSS B F) (hB : HasTrivialH0 B) (q : ℕ) :
    letI := ss.ring 2; letI := ss.alg 2
    Function.Bijective (fun f : SingCohomology F q =>
      (⟨ss.edgeFiber q f, ss.edgeFiber_mem q f⟩ : ss.piece 2 0 q)) := by
  letI := ss.ring 2; letI := ss.alg 2
  have h1 : Function.Bijective (fun f : SingCohomology F q =>
      cohomologyOne B ⊗ₜ[ZMod 2] f) := by
    let e : SingCohomology F q ≃ₗ[ZMod 2] SingCohomology B 0 ⊗[ZMod 2] SingCohomology F q :=
      (TensorProduct.lid (ZMod 2) (SingCohomology F q)).symm.trans
        (LinearEquiv.rTensor (R := ZMod 2) (SingCohomology F q) (trivialH0Equiv hB))
    have he : (fun f : SingCohomology F q => cohomologyOne B ⊗ₜ[ZMod 2] f) = e := by
      ext f
      simp [e, trivialH0Equiv]
    rw [he]
    exact e.bijective
  have hcomp := (ss.e2_tensor_bijective 0 q).comp h1
  convert hcomp using 1
  ext f
  simp [ss.edgeBase_one]

/-- Pull a base element `y ∈ E_n^{p,0}` (`n ≥ 2`) back through `next` to all pages `2 ≤ r ≤ n`. -/
lemma lift_base_chain (ss : ContractibleSerreSS B F) (p : ℕ) :
    ∀ (n : ℕ), 2 ≤ n →
      letI := ss.ring n; letI := ss.alg n
      ∀ (y : ss.E n), y ∈ ss.piece n p 0 →
        ∃ w : ∀ r : ℕ, ss.E r,
          w n = y ∧
          (∀ r, 2 ≤ r → r ≤ n → letI := ss.ring r; letI := ss.alg r; w r ∈ ss.piece r p 0) ∧
          (∀ r, 2 ≤ r → r < n →
            letI := ss.ring r; letI := ss.alg r
            ∃ hw : ss.d r (w r) = 0, w (r + 1) = ss.next r ⟨w r, hw⟩) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro y hy
    by_cases hk2 : 2 ≤ k
    · letI := ss.ring k; letI := ss.alg k
      obtain ⟨x, hx_mem, hx_next⟩ := ss.next_surj k p 0 y hy
      obtain ⟨w, hwk, hw_mem, hw_next⟩ := ih hk2 x.1 hx_mem
      refine ⟨fun r => if hr : r = k + 1 then hr ▸ y else w r, by simp, ?_, ?_⟩
      · intro r h2 hr
        by_cases hreq : r = k + 1
        · subst hreq; simpa using hy
        · simp only [dif_neg hreq]
          exact hw_mem r h2 (by omega)
      · intro r h2 hr
        by_cases hreq : r = k
        · subst hreq
          have hne : r ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_self r)
          simp only [dif_neg hne, dite_true]
          refine ⟨by rw [hwk]; exact x.2, ?_⟩
          exact hx_next.symm.trans (ss_next_eq_of_val_eq ss r hwk.symm)
        · have hne1 : r ≠ k + 1 := by omega
          have hne2 : r + 1 ≠ k + 1 := by omega
          simp only [dif_neg hne1, dif_neg hne2]
          exact hw_next r h2 (by omega)
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨fun r => if hr : r = 2 then hr ▸ y else (letI := ss.ring r; 0), by simp, ?_, ?_⟩
      · intro r h2 hr
        have hreq : r = 2 := by omega
        subst hreq; simpa using hy
      · intro r h2 hr; omega

/-- Bundled transgression representatives `(zGen, wGen, tauGen)` for a simple system `g`. -/
structure TransgressionData (ss : ContractibleSerreSS B F) (c : ℕ → ℕ)
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology F d) where
  zGen : GenIdx c → ∀ r : ℕ, ss.E r
  wGen : GenIdx c → ∀ r : ℕ, ss.E r
  tauGen : ∀ i : GenIdx c, SingCohomology B (i.1 + 1)
  zGen_two : ∀ i, zGen i 2 = ss.edgeFiber i.1 (g i.1 i.2)
  zGen_mem : ∀ i r, 2 ≤ r → r ≤ i.1 + 1 →
    letI := ss.ring r; letI := ss.alg r; zGen i r ∈ ss.piece r 0 i.1
  zGen_d_zero : ∀ i r, 2 ≤ r → r ≤ i.1 →
    letI := ss.ring r; letI := ss.alg r; ss.d r (zGen i r) = 0
  zGen_next : ∀ i r (h2 : 2 ≤ r) (hr : r ≤ i.1),
    letI := ss.ring r; letI := ss.alg r
    zGen i (r + 1) = ss.next r ⟨zGen i r, zGen_d_zero i r h2 hr⟩
  zGen_d_top : ∀ i,
    letI := ss.ring (i.1 + 1); letI := ss.alg (i.1 + 1)
    ss.d (i.1 + 1) (zGen i (i.1 + 1)) = wGen i (i.1 + 1)
  wGen_two : ∀ i, wGen i 2 = ss.edgeBase (i.1 + 1) (tauGen i)
  wGen_mem : ∀ i r, 2 ≤ r → r ≤ i.1 + 1 →
    letI := ss.ring r; letI := ss.alg r; wGen i r ∈ ss.piece r (i.1 + 1) 0
  wGen_d_zero : ∀ i r, 2 ≤ r → r ≤ i.1 + 1 →
    letI := ss.ring r; letI := ss.alg r; ss.d r (wGen i r) = 0
  wGen_next : ∀ i r (h2 : 2 ≤ r) (hr : r ≤ i.1),
    letI := ss.ring r; letI := ss.alg r
    wGen i (r + 1) = ss.next r ⟨wGen i r, wGen_d_zero i r h2 (Nat.le_succ_of_le hr)⟩

/-- Construct `TransgressionData` from `IsSimpleSystem g`, `c 0 = 0`, and `IsTransgressive`. -/
def buildTransgressionData (ss : ContractibleSerreSS B F) {c : ℕ → ℕ} (hc0 : c 0 = 0)
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology F d)
    (hg_sys : IsSimpleSystem g)
    (hg_tr : ∀ d (i : Fin (c d)), IsTransgressive ss d (g d i)) :
    TransgressionData ss c g := by
  have hF : HasTrivialH0 F := hasTrivialH0_of_simpleSystem hc0 g hg_sys
  have hi_pos : ∀ i : GenIdx c, 1 ≤ i.1 := by
    intro i
    by_contra h
    have hi0 : i.1 = 0 := by omega
    have hfin : Fin (c 0) := hi0 ▸ i.2
    rw [hc0] at hfin
    exact Fin.elim0 hfin
  have hex : ∀ i : GenIdx c,
      ∃ (z w : ∀ r : ℕ, ss.E r) (t : SingCohomology B (i.1 + 1)),
        z 2 = ss.edgeFiber i.1 (g i.1 i.2) ∧
        (∀ r, 2 ≤ r → r ≤ i.1 + 1 → letI := ss.ring r; letI := ss.alg r; z r ∈ ss.piece r 0 i.1) ∧
        (∀ r, 2 ≤ r → r ≤ i.1 →
          letI := ss.ring r; letI := ss.alg r
          ∃ hz : ss.d r (z r) = 0, z (r + 1) = ss.next r ⟨z r, hz⟩) ∧
        (letI := ss.ring (i.1 + 1); letI := ss.alg (i.1 + 1); ss.d (i.1 + 1) (z (i.1 + 1)) = w (i.1 + 1)) ∧
        w 2 = ss.edgeBase (i.1 + 1) t ∧
        (∀ r, 2 ≤ r → r ≤ i.1 + 1 → letI := ss.ring r; letI := ss.alg r; w r ∈ ss.piece r (i.1 + 1) 0) ∧
        (∀ r, 2 ≤ r → r ≤ i.1 →
          letI := ss.ring r; letI := ss.alg r
          ∃ hw : ss.d r (w r) = 0, w (r + 1) = ss.next r ⟨w r, hw⟩) := by
    intro i
    obtain ⟨z, hz2, hz_step⟩ := hg_tr i.1 i.2
    have hz_mem : ∀ r, 2 ≤ r → r ≤ i.1 + 1 →
        letI := ss.ring r; letI := ss.alg r; z r ∈ ss.piece r 0 i.1 := by
      intro r h2 hr
      induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : 2 ≤ k
        · obtain ⟨hz, hnext⟩ := hz_step k hk2 (by omega)
          rw [hnext]
          exact ss.next_mem k 0 i.1 ⟨z k, hz⟩ (ih hk2 (by omega))
        · have hk1 : k = 1 := by omega
          subst hk1
          rw [hz2]
          exact ss.edgeFiber_mem i.1 (g i.1 i.2)
    have hd_top_mem : letI := ss.ring (i.1 + 1); letI := ss.alg (i.1 + 1)
        ss.d (i.1 + 1) (z (i.1 + 1)) ∈ ss.piece (i.1 + 1) (i.1 + 1) 0 := by
      letI := ss.ring (i.1 + 1); letI := ss.alg (i.1 + 1)
      have hmem := ss.d_mem (i.1 + 1) 0 i.1 (hz_mem (i.1 + 1) (by have := hi_pos i; omega) le_rfl)
      simpa using hmem
    obtain ⟨w, hw_top, hw_mem, hw_next⟩ :=
      lift_base_chain ss (i.1 + 1) (i.1 + 1) (by have := hi_pos i; omega) _ hd_top_mem
    obtain ⟨t, ht⟩ := (edgeBase_bijective ss hF (i.1 + 1)).2
      ⟨w 2, hw_mem 2 le_rfl (by have := hi_pos i; omega)⟩
    have ht_eq : w 2 = ss.edgeBase (i.1 + 1) t := (congrArg Subtype.val ht).symm
    exact ⟨z, w, t, hz2, hz_mem, hz_step, hw_top.symm, ht_eq, hw_mem,
      fun r h2 hr => hw_next r h2 (Nat.lt_succ_of_le hr)⟩
  refine
    { zGen := fun i => (hex i).choose
      wGen := fun i => (hex i).choose_spec.choose
      tauGen := fun i => (hex i).choose_spec.choose_spec.choose
      zGen_two := fun i => (hex i).choose_spec.choose_spec.choose_spec.1
      zGen_mem := fun i => (hex i).choose_spec.choose_spec.choose_spec.2.1
      zGen_d_zero := fun i r h2 hr =>
        ((hex i).choose_spec.choose_spec.choose_spec.2.2.1 r h2 hr).1
      zGen_next := fun i r h2 hr =>
        ((hex i).choose_spec.choose_spec.choose_spec.2.2.1 r h2 hr).2
      zGen_d_top := fun i => (hex i).choose_spec.choose_spec.choose_spec.2.2.2.1
      wGen_two := fun i => (hex i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      wGen_mem := fun i => (hex i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      wGen_d_zero := fun i r h2 hr => by
        letI := ss.ring r; letI := ss.alg r
        have hmem := ss.d_mem r (i.1 + 1) 0
          ((hex i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 r h2 hr)
        rw [if_neg (by omega)] at hmem
        exact hmem
      wGen_next := fun i r h2 hr => by
        letI := ss.ring r; letI := ss.alg r
        obtain ⟨hw, hnext⟩ := (hex i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 r h2 hr
        exact hnext.trans (ss_next_eq_of_val_eq ss r rfl) }

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers

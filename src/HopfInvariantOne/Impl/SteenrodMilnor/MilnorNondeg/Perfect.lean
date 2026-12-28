import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

/-!
# Triangular Milnor pairing is perfect (`M1D3`)

Adams 1960, Theorem 2.4.1; Milnor 1958, Lemma 8 at `p = 2`.
A pairing whose matrix against `ξ^R` and `Sq^{I(S)}` is triangular with
diagonal `1` induces a bijection `A*_n → Hom(A_n, ℤ₂)` in every degree.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix

/-! ### Right-lexicographic order properties -/
lemma getElem!_eq_zero_of_le {L : List ℕ} {k : ℕ} (hk : L.length ≤ k) :
    L[k]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

lemma getElem!_padRightZeros (I : List ℕ) (len k : ℕ) (hI : I.length ≤ len) :
    (padRightZeros I len)[k]! = I[k]! := by
  by_cases hkI : k < I.length
  · have hklen : k < (padRightZeros I len).length := by
      simp [padRightZeros, Nat.add_sub_of_le hI]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hklen,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkI]
    simp [padRightZeros, List.getElem_append_left hkI]
  · have hgeI : I.length ≤ k := Nat.le_of_not_lt hkI
    rw [getElem!_eq_zero_of_le hgeI]
    by_cases hklen : k < len
    · have hk' : k < (padRightZeros I len).length := by
        simp [padRightZeros, Nat.add_sub_of_le hI, hklen]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk']
      simp [padRightZeros, List.getElem_append_right hgeI]
    · have hge : (padRightZeros I len).length ≤ k := by
        simp [padRightZeros, Nat.add_sub_of_le hI]; omega
      exact getElem!_eq_zero_of_le hge

lemma lexLtFromRight_iff (I J : List ℕ) :
    lexLtFromRight I J ↔ ∃ k : ℕ, (∀ t : ℕ, k < t → I[t]! = J[t]!) ∧ I[k]! < J[k]! := by
  unfold lexLtFromRight
  dsimp only
  have hI : I.length ≤ max I.length J.length := le_max_left _ _
  have hJ : J.length ≤ max I.length J.length := le_max_right _ _
  constructor
  · rintro ⟨k, hk, htail, hlt⟩
    refine ⟨k, ?_, ?_⟩
    · intro t hkt
      by_cases ht : t < max I.length J.length
      · have := htail t hkt ht
        rwa [getElem!_padRightZeros I _ t hI, getElem!_padRightZeros J _ t hJ] at this
      · have hge : max I.length J.length ≤ t := Nat.le_of_not_lt ht
        rw [getElem!_eq_zero_of_le (le_trans hI hge),
          getElem!_eq_zero_of_le (le_trans hJ hge)]
    · rwa [getElem!_padRightZeros I _ k hI, getElem!_padRightZeros J _ k hJ] at hlt
  · rintro ⟨k, htail, hlt⟩
    have hk : k < max I.length J.length := by
      by_contra hge
      have hge' : max I.length J.length ≤ k := Nat.le_of_not_lt hge
      rw [getElem!_eq_zero_of_le (le_trans hI hge'),
        getElem!_eq_zero_of_le (le_trans hJ hge')] at hlt
      exact Nat.lt_irrefl 0 hlt
    refine ⟨k, hk, ?_, ?_⟩
    · intro t hkt _
      rw [getElem!_padRightZeros I _ t hI, getElem!_padRightZeros J _ t hJ]
      exact htail t hkt
    · rw [getElem!_padRightZeros I _ k hI, getElem!_padRightZeros J _ k hJ]
      exact hlt

lemma lexLtFromRight_irrefl (I : List ℕ) : ¬ lexLtFromRight I I := by
  rw [lexLtFromRight_iff]
  rintro ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

lemma lexLtFromRight_trans {I J K : List ℕ}
    (h1 : lexLtFromRight I J) (h2 : lexLtFromRight J K) :
    lexLtFromRight I K := by
  rw [lexLtFromRight_iff] at h1 h2 ⊢
  rcases h1 with ⟨k1, htail1, hlt1⟩
  rcases h2 with ⟨k2, htail2, hlt2⟩
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · refine ⟨k2, fun t ht => (htail1 t (lt_trans hlt ht)).trans (htail2 t ht), ?_⟩
    rwa [htail1 k2 hlt]
  · exact ⟨k1, fun t ht => (htail1 t ht).trans (htail2 t ht), lt_trans hlt1 hlt2⟩
  · refine ⟨k1, fun t ht => (htail1 t ht).trans (htail2 t (lt_trans hgt ht)), ?_⟩
    rwa [← htail2 k1 hgt]

lemma admissibleSeq_no_trailing_zero (r : ℕ+ →₀ ℕ) :
    milnorAdmissibleSeq r = [] ∨ (milnorAdmissibleSeq r).getLast? ≠ some 0 := by
  by_cases hr : milnorMaxIndex r = 0
  · left; simp [milnorAdmissibleSeq, hr]
  · right
    have hpos : 0 < milnorMaxIndex r := Nat.pos_of_ne_zero hr
    have hne : milnorAdmissibleSeq r ≠ [] := by
      simp [milnorAdmissibleSeq, hr]
    rw [List.getLast?_eq_getLast _ hne]
    intro h0
    have hlast : (milnorAdmissibleSeq r).getLast hne =
        milnorAdmissibleEntry r (milnorMaxIndex r) := by
      rw [List.getLast_eq_getElem]
      simp only [milnorAdmissibleSeq, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range]
      congr 1
      omega
    have hentry0 : milnorAdmissibleEntry r (milnorMaxIndex r) = 0 := by
      have : (milnorAdmissibleSeq r).getLast hne = 0 := Option.some.inj h0
      rwa [hlast] at this
    have hsupp : r.support.Nonempty := by
      by_contra hempty
      have : milnorMaxIndex r = 0 := by
        simp [milnorMaxIndex, Finset.not_nonempty_iff_eq_empty.mp hempty]
      exact hr this
    obtain ⟨i, hi, hmax⟩ :=
      Finset.exists_mem_eq_sup r.support hsupp (fun i : ℕ+ => (i : ℕ))
    have hmax' : milnorMaxIndex r = (i : ℕ) := hmax
    have hval : milnorAdmissibleEntry r (milnorMaxIndex r) = r i := by
      unfold milnorAdmissibleEntry
      rw [Finsupp.sum, Finset.sum_eq_single i]
      · rw [if_pos (le_of_eq hmax'), hmax', Nat.sub_self, pow_zero, mul_one]
      · intro j hj hji
        have hjle : (j : ℕ) ≤ milnorMaxIndex r :=
          Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hj
        have hnot : ¬ milnorMaxIndex r ≤ (j : ℕ) := by
          intro hle
          have : (j : ℕ) = (i : ℕ) := (le_antisymm hjle hle).trans hmax'
          exact hji (Subtype.ext this)
        rw [if_neg hnot]
      · intro hni; exact (hni hi).elim
    exact (Finsupp.mem_support_iff.mp hi) (hval ▸ hentry0)

lemma eq_of_getElem!_eq_of_no_trailing {I J : List ℕ}
    (htI : I = [] ∨ I.getLast? ≠ some 0)
    (htJ : J = [] ∨ J.getLast? ≠ some 0)
    (heq : ∀ k : ℕ, I[k]! = J[k]!) : I = J := by
  have hlen : I.length = J.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hJne : J ≠ [] := by intro h; simp [h] at hlt
      have hpos : 0 < J.length := List.length_pos.mpr hJne
      have hJlast : J[J.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = 0 := by
        have h1 : J[J.length - 1]! = J[J.length - 1]'(Nat.sub_lt hpos Nat.one_pos) := by
          rw [List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos)]
          rfl
        have h2 : I[J.length - 1]! = 0 := getElem!_eq_zero_of_le (by omega)
        rw [← h1, ← heq, h2]
      have hlast : J.getLast? = some 0 := by
        rw [List.getLast?_eq_getLast _ hJne, List.getLast_eq_getElem]
        exact congrArg some hJlast
      rcases htJ with hJ0 | hJl
      · exact hJne hJ0
      · exact hJl hlast
    · have hIne : I ≠ [] := by intro h; simp [h] at hgt
      have hpos : 0 < I.length := List.length_pos.mpr hIne
      have hIlast : I[I.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = 0 := by
        have h1 : I[I.length - 1]! = I[I.length - 1]'(Nat.sub_lt hpos Nat.one_pos) := by
          rw [List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos)]
          rfl
        have h2 : J[I.length - 1]! = 0 := getElem!_eq_zero_of_le (by omega)
        rw [← h1, heq, h2]
      have hlast : I.getLast? = some 0 := by
        rw [List.getLast?_eq_getLast _ hIne, List.getLast_eq_getElem]
        exact congrArg some hIlast
      rcases htI with hI0 | hIl
      · exact hIne hI0
      · exact hIl hlast
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have h1 : I[k]! = I[k]'hk1 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl
  have h2 : J[k]! = J[k]'hk2 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
  rw [← h1, ← h2, heq k]

lemma lexLtFromRight_total_of_no_trailing {I J : List ℕ}
    (htI : I = [] ∨ I.getLast? ≠ some 0)
    (htJ : J = [] ∨ J.getLast? ≠ some 0)
    (hne : I ≠ J) :
    lexLtFromRight I J ∨ lexLtFromRight J I := by
  let S : Finset ℕ := (Finset.range (max I.length J.length)).filter fun k => I[k]! ≠ J[k]!
  have hSne : S.Nonempty := by
    by_contra hempty
    apply hne
    apply eq_of_getElem!_eq_of_no_trailing htI htJ
    intro k
    by_cases hk : k < max I.length J.length
    · by_contra hdiff
      exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hdiff⟩⟩
    · have hge : max I.length J.length ≤ k := Nat.le_of_not_lt hk
      rw [getElem!_eq_zero_of_le (le_trans (le_max_left _ _) hge),
        getElem!_eq_zero_of_le (le_trans (le_max_right _ _) hge)]
  let k := S.max' hSne
  have hkS : k ∈ S := Finset.max'_mem S hSne
  have hkdiff : I[k]! ≠ J[k]! := (Finset.mem_filter.mp hkS).2
  have htail : ∀ t : ℕ, k < t → I[t]! = J[t]! := by
    intro t hkt
    by_cases ht : t < max I.length J.length
    · by_contra hdiff
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdiff⟩
      exact Nat.not_lt.mpr (Finset.le_max' S t htS) hkt
    · have hge : max I.length J.length ≤ t := Nat.le_of_not_lt ht
      rw [getElem!_eq_zero_of_le (le_trans (le_max_left _ _) hge),
        getElem!_eq_zero_of_le (le_trans (le_max_right _ _) hge)]
  rcases lt_or_gt_of_ne hkdiff with hlt | hgt
  · left; exact (lexLtFromRight_iff I J).mpr ⟨k, htail, hlt⟩
  · right; exact (lexLtFromRight_iff J I).mpr ⟨k, fun t ht => (htail t ht).symm, hgt⟩

lemma exists_minimal_of_strictLinearOrder {α : Type*} [DecidableEq α]
    (lt : α → α → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htotal : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ s ∈ S, ∀ r ∈ S, r ≠ s → lt s r := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hmmin⟩ := ih hT
      have ham : a ≠ m := fun h => ha (h ▸ hmT)
      rcases htotal a m ham with hlt | hgt
      · refine ⟨a, Finset.mem_insert_self a T, fun r hr hra => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · exact (hra rfl).elim
        · by_cases hrm : r = m
          · exact hrm ▸ hlt
          · exact htrans a m r hlt (hmmin r hrT hrm)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun r hr hrm => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · exact hgt
        · exact hmmin r hrT hrm
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨a, Finset.mem_singleton_self a, fun r hr hra => ?_⟩
      exact (hra (Finset.mem_singleton.mp hr)).elim

/-! ### Degree-`n` exponent indices and equivalences -/

abbrev ExpIdx (n : ℕ) : Type :=
  { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n }

lemma milnorExponentDeg_eq_weight (r : ℕ+ →₀ ℕ) :
    milnorExponentDeg r = Finsupp.weight milnorVarDeg r := by
  simp [milnorExponentDeg, Finsupp.weight_apply, nsmul_eq_mul]

lemma monomial_mem_piece (hFin : MilnorDegreeFinite) {n : ℕ} (r : ExpIdx n) :
    milnorMonomial r.1 ∈ milnorDegreePiece n := by
  simpa [r.2] using hFin.monomial_mem r.1

lemma admissible_mem_piece (hCorr : MilnorAdmissibleCorrespondence) {n : ℕ}
    (r : ExpIdx n) :
    sqMonomial (milnorAdmissibleSeq r.1) ∈ steenrodDegreePiece n := by
  have := sqMonomial_mem_degreePiece (milnorAdmissibleSeq r.1)
  rwa [hCorr.sum_deg, r.2] at this

noncomputable def admissibleVec (hCorr : MilnorAdmissibleCorrespondence) {n : ℕ}
    (r : ExpIdx n) : steenrodDegreePiece n :=
  ⟨sqMonomial (milnorAdmissibleSeq r.1), admissible_mem_piece hCorr r⟩

noncomputable def expIdxEquivAdmissible (hCorr : MilnorAdmissibleCorrespondence) (n : ℕ) :
    ExpIdx n ≃ AdmissibleSeq n :=
  Equiv.ofBijective
    (fun r => ⟨milnorAdmissibleSeq r.1, hCorr.admissible r.1,
      by rw [hCorr.sum_deg, r.2]⟩)
    ⟨fun r s h => Subtype.ext (hCorr.injective (congrArg Subtype.val h)),
     fun I => by
       obtain ⟨r, hrdeg, hrseq⟩ := hCorr.hits_admissible n I
       exact ⟨⟨r, hrdeg⟩, Subtype.ext hrseq⟩⟩

noncomputable def pairingMap
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (n : ℕ) :
    milnorDegreePiece n →ₗ[ZMod 2] Module.Dual (ZMod 2) (steenrodDegreePiece n) where
  toFun p := (P p.1).comp (steenrodDegreePiece n).subtype
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; simp

noncomputable def milnorDegreePieceEquivFun (n : ℕ) [Fintype (ExpIdx n)] :
    milnorDegreePiece n ≃ₗ[ZMod 2] (ExpIdx n → ZMod 2) :=
  { toFun := fun p r => MvPolynomial.coeff r.1 p.1
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp
    invFun := fun f =>
      ⟨∑ r : ExpIdx n, MvPolynomial.monomial r.1 (f r),
        Submodule.sum_mem _ fun r _ => by
          have hw : Finsupp.weight milnorVarDeg r.1 = n := by
            rw [← milnorExponentDeg_eq_weight]; exact r.2
          exact (MvPolynomial.mem_weightedHomogeneousSubmodule
            (ZMod 2) milnorVarDeg n _).mpr
            (MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg r.1 (f r) hw)⟩
    left_inv := fun p => by
      apply Subtype.ext
      ext d
      dsimp only
      rw [MvPolynomial.coeff_sum]
      by_cases hd : milnorExponentDeg d = n
      · let r₀ : ExpIdx n := ⟨d, hd⟩
        rw [Finset.sum_eq_single r₀]
        · simp [r₀, MvPolynomial.coeff_monomial]
        · intro r _ hne
          have : r.1 ≠ d := fun h => hne (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, this]
        · intro h; exact (h (Finset.mem_univ r₀)).elim
      · have h0 : MvPolynomial.coeff d p.1 = 0 := by
          by_contra hne
          have hhom : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p.1 n :=
            (MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) milnorVarDeg n _).mp p.2
          have : Finsupp.weight milnorVarDeg d = n := hhom hne
          exact hd ((milnorExponentDeg_eq_weight d).trans this)
        rw [h0]
        refine Finset.sum_eq_zero fun r _ => ?_
        have : r.1 ≠ d := fun h => hd (h ▸ r.2)
        simp [MvPolynomial.coeff_monomial, this]
    right_inv := fun f => by
      ext r
      dsimp only
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single r]
      · simp [MvPolynomial.coeff_monomial]
      · intro r' _ hne
        have : r'.1 ≠ r.1 := fun h => hne (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, this]
      · intro h; exact (h (Finset.mem_univ r)).elim }

lemma milnor_eq_sum_coeff (n : ℕ) [Fintype (ExpIdx n)] (p : milnorDegreePiece n) :
    p.1 = ∑ r : ExpIdx n, MvPolynomial.coeff r.1 p.1 • milnorMonomial r.1 := by
  let e := milnorDegreePieceEquivFun n
  have hp : p = e.symm (e p) := (e.left_inv p).symm
  have hval : p.1 = ∑ r : ExpIdx n, MvPolynomial.monomial r.1 (e p r) := by
    simpa [e, milnorDegreePieceEquivFun] using congrArg Subtype.val hp
  refine hval.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [e, milnorDegreePieceEquivFun, milnorMonomial, MvPolynomial.smul_monomial]

/-! ### Main theorem -/

/-- Card `M1D3` (Adams 1960, Theorem 2.4.1; Milnor 1958, Lemma 8): a triangular
Milnor pairing is perfect in each degree. -/
theorem milnor_pairing_bijective_of_triangular
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (_hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence)
    (hTri : MilnorPairingTriangular P)
    (n : ℕ) :
    Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Module.Finite (ZMod 2) (milnorDegreePiece n) := hFin.milnorFinite n
  haveI : Module.Finite (ZMod 2) (steenrodDegreePiece n) := hFin.steenrodFinite n
  have hli_mon : LinearIndependent (ZMod 2)
      (fun r : ExpIdx n => (⟨milnorMonomial r.1, monomial_mem_piece hFin r⟩ : milnorDegreePiece n)) :=
    LinearIndependent.of_comp (milnorDegreePiece n).subtype (hFin.monomial_indep n)
  haveI : Finite (ExpIdx n) := hli_mon.finite
  letI : Fintype (ExpIdx n) := Fintype.ofFinite (ExpIdx n)
  let eAdm : ExpIdx n ≃ AdmissibleSeq n := expIdxEquivAdmissible hCorr n
  letI : Fintype (AdmissibleSeq n) := Fintype.ofEquiv (ExpIdx n) eAdm
  let Φ := pairingMap P n
  -- Step 1: Triangularity implies `Φ` is injective.
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hpair : ∀ s : ExpIdx n,
        P p.1 (sqMonomial (milnorAdmissibleSeq s.1)) = 0 := by
      intro s
      have := LinearMap.congr_fun hp (admissibleVec hCorr s)
      simpa [Φ, pairingMap, admissibleVec] using this
    let support : Finset (ExpIdx n) :=
      Finset.univ.filter fun r => MvPolynomial.coeff r.1 p.1 ≠ 0
    by_cases hsupp : support.Nonempty
    · let lt : ExpIdx n → ExpIdx n → Prop :=
        fun r s => lexLtFromRight (milnorAdmissibleSeq r.1) (milnorAdmissibleSeq s.1)
      have htrans : ∀ a b c, lt a b → lt b c → lt a c :=
        fun _ _ _ => lexLtFromRight_trans
      have htotal : ∀ a b, a ≠ b → lt a b ∨ lt b a := fun a b hab =>
        lexLtFromRight_total_of_no_trailing
          (admissibleSeq_no_trailing_zero a.1)
          (admissibleSeq_no_trailing_zero b.1)
          (fun h => hab (Subtype.ext (hCorr.injective h)))
      obtain ⟨s, hs, hmin⟩ := exists_minimal_of_strictLinearOrder lt htrans htotal support hsupp
      have hcs : MvPolynomial.coeff s.1 p.1 ≠ 0 := (Finset.mem_filter.mp hs).2
      have hsum :
          ∑ r : ExpIdx n, MvPolynomial.coeff r.1 p.1 *
            P (milnorMonomial r.1) (sqMonomial (milnorAdmissibleSeq s.1)) = 0 := by
        have := hpair s
        rw [milnor_eq_sum_coeff n p, map_sum] at this
        simpa [LinearMap.map_smul] using this
      have hsingle :
          MvPolynomial.coeff s.1 p.1 *
            P (milnorMonomial s.1) (sqMonomial (milnorAdmissibleSeq s.1)) = 0 := by
        have hzero : ∀ r ∈ (Finset.univ : Finset (ExpIdx n)), r ≠ s →
            MvPolynomial.coeff r.1 p.1 *
              P (milnorMonomial r.1) (sqMonomial (milnorAdmissibleSeq s.1)) = 0 := by
          intro r _ hrs
          by_cases hcr : MvPolynomial.coeff r.1 p.1 = 0
          · simp [hcr]
          · have hrS : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hcr⟩
            have hlt : lexLtFromRight (milnorAdmissibleSeq s.1) (milnorAdmissibleSeq r.1) :=
              hmin r hrS hrs
            have h0 : P (milnorMonomial r.1)
                (sqMonomial (milnorAdmissibleSeq s.1)) = 0 :=
              hTri.below r.1 s.1 (r.2.trans s.2.symm) hlt
            simp [h0]
        have := Finset.sum_eq_single s (fun r hr hrs => hzero r hr hrs)
          (fun h => (h (Finset.mem_univ s)).elim)
        rwa [this] at hsum
      have : MvPolynomial.coeff s.1 p.1 = 0 := by
        simpa [hTri.diag] using hsingle
      exact (hcs this).elim
    · have hzero : ∀ r : ExpIdx n, MvPolynomial.coeff r.1 p.1 = 0 := by
        intro r
        by_contra h
        exact hsupp ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩
      apply Subtype.ext
      rw [milnor_eq_sum_coeff n p]
      simp [hzero]
  -- Step 2: Admissible spanning gives `finrank A_n ≤ |ExpIdx n| = finrank A*_n`.
  let v : AdmissibleSeq n → steenrodDegreePiece n :=
    fun I => ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩
  let L : (AdmissibleSeq n → ZMod 2) →ₗ[ZMod 2] steenrodDegreePiece n :=
    { toFun := fun f => ∑ I : AdmissibleSeq n, f I • v I
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [mul_smul, Finset.smul_sum] }
  have hL_range : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan.steenrod_admissible_span n]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, rfl⟩
    refine ⟨fun J => if J = I then (1 : ZMod 2) else 0, ?_⟩
    change ∑ J : AdmissibleSeq n, (if J = I then (1 : ZMod 2) else 0) • v J = v I
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJI
      simp [hJI]
    · intro h; exact (h (Finset.mem_univ I)).elim
  have hfinrank_A_le :
      Module.finrank (ZMod 2) (steenrodDegreePiece n) ≤ Fintype.card (AdmissibleSeq n) := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range L) ≤
        Module.finrank (ZMod 2) (AdmissibleSeq n → ZMod 2) :=
      LinearMap.finrank_range_le L
    rw [hL_range, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  have hcard_eq : Fintype.card (AdmissibleSeq n) = Fintype.card (ExpIdx n) :=
    Fintype.card_congr eAdm.symm
  have hfinrank_star :
      Module.finrank (ZMod 2) (milnorDegreePiece n) = Fintype.card (ExpIdx n) := by
    rw [(milnorDegreePieceEquivFun n).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hfinrank_A_le_star :
      Module.finrank (ZMod 2) (steenrodDegreePiece n) ≤
        Module.finrank (ZMod 2) (milnorDegreePiece n) := by
    simpa [hcard_eq, hfinrank_star] using hfinrank_A_le
  -- Step 3: Equal finite dimensions + injectivity yield bijectivity.
  have hfinrank_dual :
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (steenrodDegreePiece n)) =
        Module.finrank (ZMod 2) (steenrodDegreePiece n) :=
    Subspace.dual_finrank_eq
  have hle_inj :
      Module.finrank (ZMod 2) (milnorDegreePiece n) ≤
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (steenrodDegreePiece n)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hfinrank_eq :
      Module.finrank (ZMod 2) (milnorDegreePiece n) =
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (steenrodDegreePiece n)) :=
    le_antisymm hle_inj (by rwa [hfinrank_dual])
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq).1 hinj
  exact ⟨hinj, hsurj⟩

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect

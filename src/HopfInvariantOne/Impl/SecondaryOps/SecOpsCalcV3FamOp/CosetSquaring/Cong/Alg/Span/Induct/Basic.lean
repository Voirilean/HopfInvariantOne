import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import Mathlib.LinearAlgebra.Projection

/-!
# Card `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_INDUCT`

Strong-induction assembly of `SquaringAlgDataRaw S α k hk M d₁ d₂` from
`KerFunctionalVanishingData k hk M d₁` (Adams 1960, §4.3, Lemma 4.3.3).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Induct.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading

private lemma one_mem_steenrodDegreePiece_zero :
    (1 : SteenrodAlgebra) ∈ steenrodDegreePiece 0 :=
  Submodule.subset_span ⟨[], rfl, rfl⟩

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

private lemma exists_smul_one_of_mem_degreePiece_zero {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece 0) :
    ∃ c : ZMod 2, x = c • (1 : SteenrodAlgebra) := by
  refine Submodule.span_induction (p := fun y _ => ∃ c : ZMod 2, y = c • (1 : SteenrodAlgebra))
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨I, hI, rfl⟩
    exact ⟨1, by rw [sqMonomial_eq_one_of_sum_zero hI, one_smul]⟩
  · exact ⟨0, by simp⟩
  · rintro y z _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by rw [add_smul]⟩
  · rintro a y _ ⟨c, rfl⟩
    exact ⟨a * c, by rw [mul_smul]⟩

private lemma sq_one_ne_zero : Specs.SteenrodAlgebra.sq 1 ≠ 0 := by
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  intro h0
  have h1 := hP.monomial_sq (Finsupp.single (1 : ℕ+) 1) 1
  simp only [↓reduceIte, h0, map_zero] at h1
  exact zero_ne_one h1

private lemma degC0''_pos (k : ℕ) (i : Fin (2 * (k + 1))) : 1 ≤ degC0'' k i := by
  unfold degC0''
  split_ifs
  · exact Nat.one_le_two_pow
  · exact le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)

private lemma degC0''_gt_one_of_ne_zero (k : ℕ) (i : Fin (2 * (k + 1))) (hi : i.1 ≠ 0) :
    1 < degC0'' k i := by
  unfold degC0''
  split_ifs with h
  · have h1 : 2 ^ 1 ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + 1) + 2 ^ (i.1 - (k + 1)) := Nat.le_add_right _ _
    omega

private lemma kerC0Submodule_eq_zero_of_le_one (k N : ℕ) (hN : N ≤ 1)
    (w : kerC0Submodule k N) : w = 0 := by
  ext i
  change w.1 i = 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
  · exact (w.2.1 i).1 (degC0''_pos k i)
  · by_cases hi : i.1 = 0
    · let i0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
      have hi0 : i = i0 := Fin.ext hi
      have hdeg0 : degC0'' k i0 = 1 := by simp [degC0'', i0]
      have hmem : w.1 i0 ∈ steenrodDegreePiece 0 := by
        have h := (w.2.1 i0).2; rw [hdeg0] at h; exact h
      obtain ⟨c, hc⟩ := exists_smul_one_of_mem_degreePiece_zero hmem
      have hsum : w.1 i0 * Specs.SteenrodAlgebra.sq 1 = 0 := by
        have hcyc := w.2.2
        rw [Finset.sum_eq_single i0] at hcyc
        · rw [hdeg0] at hcyc; exact hcyc
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          rw [(w.2.1 j).1 (degC0''_gt_one_of_ne_zero k j hj0), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc, smul_mul_assoc, one_mul] at hsum
      rcases smul_eq_zero.mp hsum with rfl | hsq
      · rw [hi0, hc, zero_smul]
      · exact absurd hsq sq_one_ne_zero
    · exact (w.2.1 i).1 (degC0''_gt_one_of_ne_zero k i hi)

private lemma submodule_eq_top_of_dual_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V)
    (h : ∀ φ : V →ₗ[ZMod 2] ZMod 2, (∀ w ∈ W, φ w = 0) → φ = 0) :
    W = ⊤ := by
  by_contra hne
  haveI : Nontrivial (V ⧸ W) :=
    Submodule.Quotient.nontrivial_of_lt_top W (lt_top_iff_ne_top.mpr hne)
  obtain ⟨x, hx⟩ := exists_ne (0 : V ⧸ W)
  let L : Submodule (ZMod 2) (V ⧸ W) := Submodule.span (ZMod 2) {x}
  obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
  let e : ZMod 2 ≃ₗ[ZMod 2] L := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (V ⧸ W) x hx
  let ψ : V ⧸ W →ₗ[ZMod 2] ZMod 2 := e.symm.toLinearMap.comp (Submodule.linearProjOfIsCompl L K hLK)
  let φ : V →ₗ[ZMod 2] ZMod 2 := ψ.comp W.mkQ
  have hφ : φ = 0 := h φ (fun w hw => by
    change ψ (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero])
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W x
  have h0 : φ v = 0 := by rw [hφ]; rfl
  have h1 : ψ x = 1 := by
    have hxL : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
    have hproj : Submodule.linearProjOfIsCompl L K hLK x = ⟨x, hxL⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hLK ⟨x, hxL⟩
    change e.symm (Submodule.linearProjOfIsCompl L K hLK x) = 1
    rw [hproj]
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    change x = (1 : ZMod 2) • x
    simp
  exact zero_ne_one (by rw [← h1, ← hv]; exact h0.symm)

private lemma d1Free_eq_fin_sum {z : ℕ →₀ SteenrodAlgebra} {J : ℕ}
    (hcut : ∀ r : ℕ, J < r → z r = 0) :
    d1Free z = ∑ r : Fin (J + 1), z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1) := by
  unfold d1Free
  rw [Finsupp.lsum_apply, Finsupp.sum]
  have hsub : z.support ⊆ Finset.range (J + 1) := by
    intro r hr
    rw [Finset.mem_range]
    by_contra hge
    exact (Finsupp.mem_support_iff.mp hr) (hcut r (by omega))
  rw [Finset.sum_subset hsub]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Fin.sum_univ_eq_sum_range (fun r => z r * Specs.SteenrodAlgebra.sq (2 ^ r)) (J + 1)]
  · intro r _ hr
    have hz : z r = 0 := Finsupp.not_mem_support_iff.mp hr
    simp [hz]

private lemma iotaK_mem_kerC0 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (d₁ : StdCycle S α k) :
    iotaK k d₁.z ∈ kerC0Submodule k (2 ^ k + 1) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold iotaK degC0''
    split_ifs with h
    · have hN := d₁.hN i.1; rw [d₁.hNk] at hN; exact ⟨fun hlt => hN.1 hlt, hN.2⟩
    · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  · have hsplit :
        ∑ i : Fin (2 * (k + 1)), iotaK k d₁.z i * Specs.SteenrodAlgebra.sq (degC0'' k i) =
        ∑ r : Fin (k + 1), d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1) := by
      have h2 : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
      let e : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (2 * (k + 1)) :=
        finSumFinEquiv.trans (finCongr h2.symm)
      rw [(Fintype.sum_equiv e
        (fun x => iotaK k d₁.z (e x) * Specs.SteenrodAlgebra.sq (degC0'' k (e x)))
        (fun i => iotaK k d₁.z i * Specs.SteenrodAlgebra.sq (degC0'' k i))
        (fun _ => rfl)).symm, Fintype.sum_sum_type]
      have hright : ∑ r : Fin (k + 1),
          iotaK k d₁.z (e (Sum.inr r)) * Specs.SteenrodAlgebra.sq (degC0'' k (e (Sum.inr r))) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hge : ¬ (e (Sum.inr r)).1 < k + 1 := by simp [e]
        simp [iotaK, hge]
      rw [hright, add_zero]
      apply Finset.sum_congr rfl; intro r _
      have hlt : (e (Sum.inl r)).1 < k + 1 := by simp [e]
      have hval : (e (Sum.inl r)).1 = r.1 := by simp [e]
      simp [iotaK, degC0'', hlt, hval]
    rw [hsplit, ← d1Free_eq_fin_sum (fun r hr => d₁.hcut r (by rw [d₁.hJk]; exact hr))]
    exact d₁.hz.1

private lemma rhoK_mem_kerC0 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k) :
    rhoK k M d₁.z ∈ kerC0Submodule k (3 * 2 ^ k + 1) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine ⟨fun hlt => ?_, ?_⟩
    · unfold rhoK; apply Finset.sum_eq_zero; intro r _
      have hr : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hlt' : 2 ^ (⟨r.1, by omega⟩ : Fin (k + 2)).1 + 2 ^ (k + 1) < degC0'' k i := by
        dsimp only; omega
      rw [(M.hdeg ⟨r.1, by omega⟩ i).1 hlt', mul_zero]
    · unfold rhoK; apply Submodule.sum_mem; intro r _
      by_cases hlt : 2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i
      · rw [(M.hdeg ⟨r.1, by omega⟩ i).1 hlt, mul_zero]; exact Submodule.zero_mem _
      · have hr : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have hz : d₁.z r.1 ∈ steenrodDegreePiece (2 ^ k + 1 - 2 ^ r.1) := by
          have h := (d₁.hN r.1).2; rw [d₁.hNk] at h; exact h
        have heq : (2 ^ k + 1 - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
            3 * 2 ^ k + 1 - degC0'' k i := by omega
        rw [← heq]
        exact steenrodDegreePiece_mul_mem _ _ hz (M.hdeg ⟨r.1, by omega⟩ i).2
  · unfold rhoK
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← M.hadem, ← mul_assoc, ← Finset.sum_mul]
    rw [← d1Free_eq_fin_sum (fun r hr => d₁.hcut r (by rw [d₁.hJk]; exact hr)), d₁.hz.1, zero_mul]

private lemma rhoKSucc_mem_kerC0 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (M : AdemRightMulMatrix k) (d₂ : StdCycle S α (k + 1)) :
    rhoKSucc k M d₂.z ∈ kerC0Submodule k (2 ^ (k + 2) + 1) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine ⟨fun hlt => ?_, ?_⟩
    · unfold rhoKSucc; apply Finset.sum_eq_zero; intro r _
      have hr : 2 ^ r.1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      rw [(M.hdeg r i).1 (by omega), mul_zero]
    · unfold rhoKSucc; apply Submodule.sum_mem; intro r _
      by_cases hlt : 2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i
      · rw [(M.hdeg r i).1 hlt, mul_zero]; exact Submodule.zero_mem _
      · have hr : 2 ^ r.1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
        have hz : d₂.z r.1 ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1) := by
          have h := (d₂.hN r.1).2; rw [d₂.hNk] at h; exact h
        have heq : (2 ^ (k + 1) + 1 - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
            2 ^ (k + 2) + 1 - degC0'' k i := by omega
        rw [← heq]
        exact steenrodDegreePiece_mul_mem _ _ hz (M.hdeg r i).2
  · unfold rhoKSucc
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← M.hadem, ← mul_assoc, ← Finset.sum_mul]
    rw [← d1Free_eq_fin_sum (fun r hr => d₂.hcut r (by rw [d₂.hJk]; exact hr)), d₂.hz.1, zero_mul]

private def AllowedRep {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k)
    (N : ℕ) (w : kerC0Submodule k N) : Prop :=
  ∃ (a₁ a₂ : SteenrodAlgebra) (numAux : ℕ)
    (Nv : Fin numAux → ℕ)
    (wv : Fin numAux → Fin (2 * (k + 1)) → SteenrodAlgebra)
    (bv : Fin numAux → SteenrodAlgebra),
    (N < 2 ^ k + 1 → a₁ = 0) ∧
    a₁ ∈ steenrodDegreePiece (N - (2 ^ k + 1)) ∧
    (N < 3 * 2 ^ k + 1 → a₂ = 0) ∧
    a₂ ∈ steenrodDegreePiece (N - (3 * 2 ^ k + 1)) ∧
    (∀ j, InHNRang k (Nv j) ∧ Nv j ≤ N) ∧
    (∀ j, wv j ∈ kerC0Submodule k (Nv j)) ∧
    (∀ j, bv j ∈ steenrodDegreePiece (N - Nv j)) ∧
    (∀ i : Fin (2 * (k + 1)),
      w.1 i = a₁ * iotaK k d₁.z i + a₂ * rhoK k M d₁.z i +
        ∑ j : Fin numAux, bv j * wv j i)

private def allowedSubmodule {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k) (N : ℕ) :
    Submodule (ZMod 2) (kerC0Submodule k N) where
  carrier := { w | AllowedRep k M d₁ N w }
  zero_mem' :=
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun _ => rfl, Submodule.zero_mem _, fun _ => rfl, Submodule.zero_mem _,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨a₁, a₂, m, N₁, w₁, b₁, ha₁0, ha₁, ha₂0, ha₂, hN₁, hw₁, hb₁, hu⟩
      ⟨a₁', a₂', n, N₂, w₂, b₂, ha₁'0, ha₁', ha₂'0, ha₂', hN₂, hw₂, hb₂, hv⟩
    let Nv : Fin (m + n) → ℕ := fun j => if h : j.1 < m then N₁ ⟨j.1, h⟩ else N₂ ⟨j.1 - m, by omega⟩
    let wv : Fin (m + n) → Fin (2 * (k + 1)) → SteenrodAlgebra :=
      fun j => if h : j.1 < m then w₁ ⟨j.1, h⟩ else w₂ ⟨j.1 - m, by omega⟩
    let bv : Fin (m + n) → SteenrodAlgebra :=
      fun j => if h : j.1 < m then b₁ ⟨j.1, h⟩ else b₂ ⟨j.1 - m, by omega⟩
    refine ⟨a₁ + a₁', a₂ + a₂', m + n, Nv, wv, bv,
      fun h => by rw [ha₁0 h, ha₁'0 h, add_zero], Submodule.add_mem _ ha₁ ha₁',
      fun h => by rw [ha₂0 h, ha₂'0 h, add_zero], Submodule.add_mem _ ha₂ ha₂',
      fun j => by dsimp only [Nv]; split_ifs with h; exact hN₁ _; exact hN₂ _,
      fun j => by dsimp only [Nv, wv]; split_ifs with h; exact hw₁ _; exact hw₂ _,
      fun j => by dsimp only [Nv, bv]; split_ifs with h; exact hb₁ _; exact hb₂ _,
      fun i => ?_⟩
    change u.1 i + v.1 i = _
    rw [hu i, hv i, Fin.sum_univ_add]
    have hL : ∀ j : Fin m, bv (Fin.castAdd n j) * wv (Fin.castAdd n j) i = b₁ j * w₁ j i := by
      intro j
      simp only [bv, wv, Fin.coe_castAdd, j.2, ↓reduceDIte, Fin.eta]
    have hR : ∀ j : Fin n, bv (Fin.natAdd m j) * wv (Fin.natAdd m j) i = b₂ j * w₂ j i := by
      intro j
      simp only [bv, wv, Fin.coe_natAdd, show ¬ (m + j.1 < m) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
    simp_rw [hL, hR, add_mul]
    abel
  smul_mem' := by
    rintro c u ⟨a₁, a₂, m, Nv, wv, bv, ha₁0, ha₁, ha₂0, ha₂, hN, hwv, hb, hu⟩
    refine ⟨c • a₁, c • a₂, m, Nv, wv, fun j => c • bv j,
      fun h => by rw [ha₁0 h, smul_zero], Submodule.smul_mem _ c ha₁,
      fun h => by rw [ha₂0 h, smul_zero], Submodule.smul_mem _ c ha₂,
      hN, hwv, fun j => Submodule.smul_mem _ c (hb j), fun i => ?_⟩
    change c • u.1 i = _
    rw [hu i, smul_add, smul_add, Finset.smul_sum]
    simp only [smul_mul_assoc]

private lemma mul_mem_allowedSubmodule {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k N N' : ℕ} {M : AdemRightMulMatrix k} {d₁ : StdCycle S α k}
    (hNN' : N' ≤ N) {b : SteenrodAlgebra} (hb : b ∈ steenrodDegreePiece (N - N'))
    {w' : kerC0Submodule k N'} (hw' : w' ∈ allowedSubmodule k M d₁ N')
    {w : kerC0Submodule k N} (hw : ∀ i, w.1 i = b * w'.1 i) :
    w ∈ allowedSubmodule k M d₁ N := by
  change AllowedRep k M d₁ N' w' at hw'
  change AllowedRep k M d₁ N w
  rcases hw' with ⟨a₁, a₂, m, Nv, wv, bv, ha₁0, ha₁, ha₂0, ha₂, hN, hwv, hbv, hrep⟩
  refine ⟨b * a₁, b * a₂, m, Nv, wv, fun j => b * bv j,
    fun h => by rw [ha₁0 (by omega), mul_zero], ?_,
    fun h => by rw [ha₂0 (by omega), mul_zero], ?_,
    fun j => ⟨(hN j).1, le_trans (hN j).2 hNN'⟩, hwv, ?_, fun i => ?_⟩
  · by_cases h : N' < 2 ^ k + 1
    · rw [ha₁0 h, mul_zero]; exact Submodule.zero_mem _
    · have heq : (N - N') + (N' - (2 ^ k + 1)) = N - (2 ^ k + 1) := by omega
      rw [← heq]; exact steenrodDegreePiece_mul_mem _ _ hb ha₁
  · by_cases h : N' < 3 * 2 ^ k + 1
    · rw [ha₂0 h, mul_zero]; exact Submodule.zero_mem _
    · have heq : (N - N') + (N' - (3 * 2 ^ k + 1)) = N - (3 * 2 ^ k + 1) := by omega
      rw [← heq]; exact steenrodDegreePiece_mul_mem _ _ hb ha₂
  · intro j
    have hj := (hN j).2
    have heq : (N - N') + (N' - Nv j) = N - Nv j := by omega
    rw [← heq]; exact steenrodDegreePiece_mul_mem _ _ hb (hbv j)
  · rw [hw i, hrep i, mul_add, mul_add, Finset.mul_sum]
    simp only [mul_assoc]

private lemma allowedSubmodule_eq_top {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k)
    (hvan : KerFunctionalVanishingData k hk M d₁) :
    ∀ N : ℕ, N ≤ 2 ^ (k + 2) + 1 → allowedSubmodule k M d₁ N = ⊤ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNle
    by_cases hle1 : N ≤ 1
    · rw [eq_top_iff]; intro w _
      rw [kerC0Submodule_eq_zero_of_le_one k N hle1 w]; exact Submodule.zero_mem _
    · have hN2 : 2 ≤ N := by omega
      have hdecomp : decomposableKerSubmodule k N ≤ allowedSubmodule k M d₁ N := by
        unfold decomposableKerSubmodule
        rw [Submodule.span_le]
        rintro w ⟨N', hlt, b, hb, w', hw⟩
        have hw' : w' ∈ allowedSubmodule k M d₁ N' := by rw [ih N' hlt (by omega)]; trivial
        exact mul_mem_allowedSubmodule (le_of_lt hlt) hb hw' hw
      by_cases hHN : InHNRang k N
      · rw [eq_top_iff]; intro w _
        change AllowedRep k M d₁ N w
        refine ⟨0, 0, 1, fun _ => N, fun _ => w.1, fun _ => 1,
          fun _ => rfl, Submodule.zero_mem _, fun _ => rfl, Submodule.zero_mem _,
          fun _ => ⟨hHN, le_rfl⟩, fun _ => w.2,
          fun _ => by simpa using one_mem_steenrodDegreePiece_zero, fun i => by simp⟩
      · by_cases h1 : N = 2 ^ k + 1
        · subst h1
          apply submodule_eq_top_of_dual_eq_zero; intro φ hφ
          apply hvan.vanish_z1 φ (fun w hw => hφ w (hdecomp hw))
          intro hz₁; apply hφ ⟨iotaK k d₁.z, hz₁⟩
          change AllowedRep k M d₁ (2 ^ k + 1) ⟨iotaK k d₁.z, hz₁⟩
          refine ⟨1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
            fun h => by omega, by simpa using one_mem_steenrodDegreePiece_zero,
            fun _ => rfl, Submodule.zero_mem _,
            fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => by simp⟩
        · by_cases h2 : N = 3 * 2 ^ k + 1
          · subst h2
            apply submodule_eq_top_of_dual_eq_zero; intro φ hφ
            apply hvan.vanish_z2 φ (fun w hw => hφ w (hdecomp hw))
            intro hz₂; apply hφ ⟨rhoK k M d₁.z, hz₂⟩
            change AllowedRep k M d₁ (3 * 2 ^ k + 1) ⟨rhoK k M d₁.z, hz₂⟩
            refine ⟨0, 1, 0, Fin.elim0, Fin.elim0, Fin.elim0,
              fun _ => rfl, Submodule.zero_mem _,
              fun h => by omega, by simpa using one_mem_steenrodDegreePiece_zero,
              fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => by simp⟩
          · apply submodule_eq_top_of_dual_eq_zero; intro φ hφ
            exact hvan.vanish_other N hN2 hNle hHN h1 h2 φ (fun w hw => hφ w (hdecomp hw))

/-- Main theorem for card `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_INDUCT`. -/
theorem squaringAlgSpanFromVanishing : SquaringAlgSpanFromVanishing := by
  intro S α _ _ k hk M d₁ d₂ hvan
  have htop := allowedSubmodule_eq_top k hk M d₁ hvan (2 ^ (k + 2) + 1) le_rfl
  have hmem : (⟨rhoKSucc k M d₂.z, rhoKSucc_mem_kerC0 k M d₂⟩ :
      kerC0Submodule k (2 ^ (k + 2) + 1)) ∈ allowedSubmodule k M d₁ (2 ^ (k + 2) + 1) := by
    rw [htop]; trivial
  change AllowedRep k M d₁ (2 ^ (k + 2) + 1) _ at hmem
  rcases hmem with ⟨a₁, a₂, numAux, Nv, wv, bv, _, ha₁, _, ha₂, hNv, hwv, hbv, hrep⟩
  have hdeg1 : 2 ^ (k + 2) + 1 - (2 ^ k + 1) = 3 * 2 ^ k := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  have hdeg2 : 2 ^ (k + 2) + 1 - (3 * 2 ^ k + 1) = 2 ^ k := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  exact ⟨{
    a0k := a₁, ha0k := by rw [← hdeg1]; exact ha₁
    a0k' := a₂, ha0k' := by rw [← hdeg2]; exact ha₂
    numAux := numAux, N := Nv, hN_range := fun j => (hNv j).1
    w := wv, hw_deg := fun j => (hwv j).1, hw_cyc := fun j => (hwv j).2
    b := bv, hb := hbv, hdecomp := hrep
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Induct.Basic

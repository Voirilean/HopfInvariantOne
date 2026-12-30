import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Fundamental Simplicial Cohomology Class of `emSimpSet n`

Proves that for every `n ≥ 1`, `H^n_simp(emSimpSet n; ℤ₂) = {0, emFundSimpClass n}` with
`emFundSimpClass n ≠ 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- The zero normalized `n`-cocycle on `Δ^k`. -/
def zeroEMCocycle (n k : ℕ) : EMCocycle n k :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- No order-preserving map `Fin (m + 2) →o Fin (m + 1)` is injective. -/
private lemma not_injective_succ_to (m : ℕ)
    (α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk m) :
    ¬ Function.Injective α.toOrderHom := by
  intro hinj
  have h := Fintype.card_le_of_injective α.toOrderHom hinj
  simp at h

/-- Every `(m+1)`-cocycle on `Δ^m` is zero. -/
theorem emCocycle_sub_eq_zero (m : ℕ) (c : EMCocycle (m + 1) m) :
    c = zeroEMCocycle (m + 1) m := by
  apply Subtype.ext; ext α
  exact c.2.1 α (not_injective_succ_to m α)

/-- A strictly monotone function `Fin k → Fin k` is the identity. -/
private lemma strictMono_fin_self_eq_id {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  have hle : ∀ (a : ℕ) (ha : a < k), a ≤ (f ⟨a, ha⟩).1 := by
    intro a
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha
      have hlt : f ⟨a, by omega⟩ < f ⟨a + 1, ha⟩ := hf (by show a < a + 1; omega)
      have := ih (by omega)
      omega
  have hge : ∀ (d : ℕ) (a : ℕ) (ha : a < k), k - 1 - a = d → (f ⟨a, ha⟩).1 ≤ a := by
    intro d
    induction d with
    | zero =>
      intro a ha hd
      have h1 : (f ⟨a, ha⟩).1 < k := (f ⟨a, ha⟩).2
      omega
    | succ d ih =>
      intro a ha hd
      have ha1 : a + 1 < k := by omega
      have hlt : f ⟨a, ha⟩ < f ⟨a + 1, ha1⟩ := hf (by show a < a + 1; omega)
      have h1 := ih (a + 1) ha1 (by omega)
      omega
  intro i
  apply Fin.ext
  have h1 := hle i.1 i.2
  have h2 := hge (k - 1 - i.1) i.1 i.2 rfl
  simp only [Fin.eta] at h1 h2
  omega

/-- Every injective endomorphism of `[n]` in `SimplexCategory` is `𝟙`. -/
private lemma eq_id_of_injective {n : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk n)
    (hinj : Function.Injective α.toOrderHom) :
    α = 𝟙 (SimplexCategory.mk n) := by
  ext i
  exact congrArg Fin.val (strictMono_fin_self_eq_id α.toOrderHom
    (α.toOrderHom.monotone.strictMono_of_injective hinj) i)

open Classical in
/-- For `γ : [n + 1] ⟶ [n]`, the number of faces `i : Fin (n + 2)` with `δ i ≫ γ = 𝟙 [n]`
is either `0` or `2`, hence `0` in `ZMod 2`. -/
private lemma sum_indicator_delta_comp_eq_id {n : ℕ}
    (γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk n) :
    (∑ i : Fin (n + 2),
      if SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0) = 0 := by
  by_cases hsurj : Function.Surjective γ.toOrderHom
  · have hnotinj := not_injective_succ_to n γ
    have hex : ∃ k : Fin (n + 1), γ.toOrderHom k.castSucc = γ.toOrderHom k.succ := by
      by_contra hnone
      push_neg at hnone
      apply hnotinj
      have hstrict : StrictMono γ.toOrderHom := by
        intro a b hab
        have hstep : ∀ d : ℕ, ∀ x y : Fin (n + 2), x.1 + d + 1 = y.1 →
            γ.toOrderHom x < γ.toOrderHom y := by
          intro d
          induction d with
          | zero =>
            intro x y hxy
            have hy_lt : y.1 < n + 2 := y.2
            let k : Fin (n + 1) := ⟨x.1, by omega⟩
            have hx : k.castSucc = x := Fin.ext rfl
            have hy : k.succ = y := Fin.ext (by simp [k]; omega)
            rw [← hx, ← hy]
            exact lt_of_le_of_ne (γ.toOrderHom.monotone (by show k.1 ≤ k.1 + 1; omega)) (hnone k)
          | succ d ih =>
            intro x y hxy
            have hy_lt : y.1 < n + 2 := y.2
            let z : Fin (n + 2) := ⟨x.1 + d + 1, by omega⟩
            have hz_val : z.1 = x.1 + d + 1 := rfl
            have h1 := ih x z rfl
            let k : Fin (n + 1) := ⟨z.1, by omega⟩
            have hz : k.castSucc = z := Fin.ext rfl
            have hy : k.succ = y := Fin.ext (by simp [k, hz_val]; omega)
            have h2 : γ.toOrderHom z < γ.toOrderHom y := by
              rw [← hz, ← hy]
              exact lt_of_le_of_ne (γ.toOrderHom.monotone (by show k.1 ≤ k.1 + 1; omega)) (hnone k)
            exact lt_trans h1 h2
        exact hstep (b.1 - a.1 - 1) a b (by omega)
      exact hstrict.injective
    obtain ⟨k, hk⟩ := hex
    have hcomp_eq : ∀ i : Fin (n + 2),
        SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) ↔ i = k.castSucc ∨ i = k.succ := by
      have hsurj_of : ∀ i : Fin (n + 2), i = k.castSucc ∨ i = k.succ →
          SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) := by
        intro i hi
        have hsurji : Function.Surjective (SimplexCategory.δ i ≫ γ).toOrderHom := by
          intro y
          obtain ⟨x, hx⟩ := hsurj y
          by_cases hxi : x = i
          · subst hxi
            rcases hi with rfl | rfl
            · refine ⟨k, ?_⟩
              change γ.toOrderHom (k.castSucc.succAbove k) = y
              rw [Fin.succAbove_castSucc_self]
              exact hk.symm.trans hx
            · refine ⟨k, ?_⟩
              change γ.toOrderHom (k.succ.succAbove k) = y
              rw [Fin.succAbove_succ_self]
              exact hk.trans hx
          · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hxi
            exact ⟨z, by change γ.toOrderHom (i.succAbove z) = y; rw [hz]; exact hx⟩
        exact eq_id_of_injective _ (Finite.injective_iff_surjective.mpr hsurji)
      intro i
      constructor
      · intro hid
        by_contra hne
        push_neg at hne
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne.1.symm
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne.2.symm
        have hab : a ≠ b := by
          intro heq; subst heq
          exact (Fin.castSucc_lt_succ k).ne (ha.symm.trans hb)
        have hga : (SimplexCategory.δ i ≫ γ).toOrderHom a = γ.toOrderHom k.castSucc := by
          change γ.toOrderHom (i.succAbove a) = _; rw [ha]
        have hgb : (SimplexCategory.δ i ≫ γ).toOrderHom b = γ.toOrderHom k.succ := by
          change γ.toOrderHom (i.succAbove b) = _; rw [hb]
        have hfa : (SimplexCategory.δ i ≫ γ).toOrderHom a = a := by rw [hid]; rfl
        have hfb : (SimplexCategory.δ i ≫ γ).toOrderHom b = b := by rw [hid]; rfl
        exact hab (hfa.symm.trans (hga.trans (hk.trans (hgb.symm.trans hfb))))
      · exact hsurj_of i
    have hsum :
        (∑ i : Fin (n + 2),
          if SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0) =
        ∑ i : Fin (n + 2), if i = k.castSucc ∨ i = k.succ then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_congr (hcomp_eq i) rfl rfl]
    rw [hsum]
    have hfilter :
        (Finset.univ.filter fun i : Fin (n + 2) => i = k.castSucc ∨ i = k.succ) =
        {k.castSucc, k.succ} := by ext i; simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair (Fin.castSucc_lt_succ k).ne]
    exact CharTwo.add_self_eq_zero 1
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro hid
    apply hsurj
    intro y
    refine ⟨(SimplexCategory.δ i).toOrderHom y, ?_⟩
    change (SimplexCategory.δ i ≫ γ).toOrderHom y = y
    rw [hid]; rfl

open Classical in
/-- The nontrivial normalized `n`-cocycle on `Δ^n`, sending `𝟙 [n]` to `1`. -/
noncomputable def oneEMCocycle (n : ℕ) : EMCocycle n n :=
  ⟨fun α => if α = 𝟙 (SimplexCategory.mk n) then 1 else 0,
   fun α hnotinj => by
     dsimp only
     rw [if_neg]
     intro hid; subst hid; exact hnotinj Function.injective_id,
   fun γ => sum_indicator_delta_comp_eq_id γ⟩

/-- Every `c : EMCocycle n n` is determined by `c.1 (𝟙 [n]) : ZMod 2`. -/
theorem emCocycle_self_cases (n : ℕ) (c : EMCocycle n n) :
    c = zeroEMCocycle n n ∨ c = oneEMCocycle n := by
  classical
  rcases zmod2_eq_zero_or_one (c.1 (𝟙 (SimplexCategory.mk n))) with h0 | h1
  · left
    apply Subtype.ext; ext α
    by_cases hinj : Function.Injective α.toOrderHom
    · rw [eq_id_of_injective α hinj]; exact h0
    · exact c.2.1 α hinj
  · right
    apply Subtype.ext; ext α
    change c.1 α = if α = 𝟙 (SimplexCategory.mk n) then 1 else 0
    by_cases hinj : Function.Injective α.toOrderHom
    · rw [eq_id_of_injective α hinj, if_pos rfl]; exact h1
    · have hne : α ≠ 𝟙 (SimplexCategory.mk n) := fun hid => hinj (hid ▸ Function.injective_id)
      rw [if_neg hne]; exact c.2.1 α hinj

/-- For every `n ≥ 1`, `H^n_simp(emSimpSet n; ℤ₂) = {0, emFundSimpClass n}` with
`emFundSimpClass n ≠ 0`. -/
theorem emFundSimpClass_spec (n : ℕ) (hn : 1 ≤ n) :
    emFundSimpClass n ≠ 0 ∧
    ∀ x : SimpCohomology (emSimpSet n) n, x = 0 ∨ x = emFundSimpClass n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcob : ∀ (ψ : SimpCochain (emSimpSet (m + 1)) m) (c : EMCocycle (m + 1) (m + 1)),
      simpCoboundary (emSimpSet (m + 1)) m ψ c =
        ((m + 2 : ℕ) : ZMod 2) * ψ (zeroEMCocycle (m + 1) m) := by
    intro ψ c
    change ∑ i : Fin (m + 2), ψ ((emSimpSet (m + 1)).map (SimplexCategory.δ i) c) = _
    have hconst : ∀ i : Fin (m + 2),
        ψ ((emSimpSet (m + 1)).map (SimplexCategory.δ i) c) = ψ (zeroEMCocycle (m + 1) m) := by
      intro i
      rw [emCocycle_sub_eq_zero m ((emSimpSet (m + 1)).map (SimplexCategory.δ i) c)]
    simp [hconst]
  have hfund0 : (emFundSimpCocycle (m + 1)).1 (zeroEMCocycle (m + 1) (m + 1)) = 0 := rfl
  have hfund1 : (emFundSimpCocycle (m + 1)).1 (oneEMCocycle (m + 1)) = 1 := by
    classical
    change (if (𝟙 (SimplexCategory.mk (m + 1))) = 𝟙 (SimplexCategory.mk (m + 1)) then (1 : ZMod 2) else 0) = 1
    simp
  have hne : emFundSimpClass (m + 1) ≠ 0 := by
    intro h0
    change Submodule.Quotient.mk (emFundSimpCocycle (m + 1)) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨ψ, hψ⟩
    have h0' : simpCoboundary (emSimpSet (m + 1)) m ψ (zeroEMCocycle (m + 1) (m + 1)) = 0 := by
      rw [← hfund0]; exact congrFun (congrArg Subtype.val hψ) (zeroEMCocycle (m + 1) (m + 1))
    have h1' : simpCoboundary (emSimpSet (m + 1)) m ψ (oneEMCocycle (m + 1)) = 1 := by
      rw [← hfund1]; exact congrFun (congrArg Subtype.val hψ) (oneEMCocycle (m + 1))
    rw [hcob] at h0' h1'
    exact zero_ne_one (h0'.symm.trans h1')
  refine ⟨hne, ?_⟩
  intro x
  refine Submodule.Quotient.induction_on _ x fun φ => ?_
  by_cases hpar : ((m + 2 : ℕ) : ZMod 2) = 1
  · let b := φ.1 (zeroEMCocycle (m + 1) (m + 1))
    let c := φ.1 (oneEMCocycle (m + 1))
    by_cases hbc : b = c
    · left
      change Submodule.Quotient.mk φ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨fun _ => b, ?_⟩
      apply Subtype.ext; ext y
      change simpCoboundary (emSimpSet (m + 1)) m (fun _ => b) y = φ.1 y
      rw [hcob, hpar, one_mul]
      rcases emCocycle_self_cases (m + 1) y with rfl | rfl
      · rfl
      · exact hbc
    · right
      change Submodule.Quotient.mk φ = Submodule.Quotient.mk (emFundSimpCocycle (m + 1))
      rw [Submodule.Quotient.eq]
      refine ⟨fun _ => b, ?_⟩
      apply Subtype.ext; ext y
      change simpCoboundary (emSimpSet (m + 1)) m (fun _ => b) y =
        φ.1 y - (emFundSimpCocycle (m + 1)).1 y
      rw [hcob, hpar, one_mul]
      rcases emCocycle_self_cases (m + 1) y with rfl | rfl
      · rw [hfund0, sub_zero]
      · rw [hfund1]
        change b = c - 1
        rcases zmod2_eq_zero_or_one b with hb | hb <;>
          rcases zmod2_eq_zero_or_one c with hc | hc <;> (simp_all; try decide)
  · have hpar0 : ((m + 2 : ℕ) : ZMod 2) = 0 := by
      rcases zmod2_eq_zero_or_one ((m + 2 : ℕ) : ZMod 2) with h | h
      · exact h
      · exact absurd h hpar
    have hpar3 : ((m + 3 : ℕ) : ZMod 2) = 1 := by
      rw [show m + 3 = (m + 2) + 1 from rfl, Nat.cast_add, Nat.cast_one, hpar0, zero_add]
    have hφ0 : φ.1 (zeroEMCocycle (m + 1) (m + 1)) = 0 := by
      have hcoc : simpCoboundary (emSimpSet (m + 1)) (m + 1) φ.1
          (zeroEMCocycle (m + 1) (m + 2)) = 0 :=
        congrFun φ.2 (zeroEMCocycle (m + 1) (m + 2))
      change ∑ i : Fin (m + 3),
        φ.1 ((emSimpSet (m + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (m + 1) (m + 2))) = 0 at hcoc
      have hzero : ∀ i : Fin (m + 3),
          (emSimpSet (m + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (m + 1) (m + 2)) =
            zeroEMCocycle (m + 1) (m + 1) := by
        intro i; apply Subtype.ext; ext α; rfl
      simp [hzero, hpar3] at hcoc
      exact hcoc
    rcases zmod2_eq_zero_or_one (φ.1 (oneEMCocycle (m + 1))) with h10 | h11
    · left
      have hφeq : φ = 0 := by
        apply Subtype.ext; ext y
        rcases emCocycle_self_cases (m + 1) y with rfl | rfl
        · exact hφ0
        · exact h10
      rw [hφeq]; rfl
    · right
      have hφeq : φ = emFundSimpCocycle (m + 1) := by
        apply Subtype.ext; ext y
        rcases emCocycle_self_cases (m + 1) y with rfl | rfl
        · rw [hfund0]; exact hφ0
        · rw [hfund1]; exact h11
      rw [hφeq]; rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass

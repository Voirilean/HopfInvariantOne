import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.ConeSimplex

/-!
# Zero and fundamental cocycles on `Δ^n` for `M10M_SQFAM_SQ_UNIQUE_EM_SUSP`

Defines `zeroCocycle`, `emBasepoint`, `topCocycle`, and helper lemmas for low-degree
`EMCocycle n m` and the 0-simplex.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- The zero `n`-cocycle on `Δ^m`. -/
def zeroCocycle (n m : ℕ) : EMCocycle n m :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- The canonical basepoint `[⟨0, 0⟩, *]` of `emSpace n`. -/
noncomputable def emBasepoint (n : ℕ) : emSpace n :=
  Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, zeroCocycle n 0⟩, stdSimplexZeroPt⟩

/-- Constant morphism `[m] ⟶ [0]`. -/
def constZeroHom (m : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩

lemma stdSimplexZero_eq (t : StdSimplex 0) : t = stdSimplexZeroPt := by
  apply Subtype.ext; funext (i : Fin 1)
  fin_cases i
  have h : ∑ j : Fin 1, t.1 j = 1 := t.2
  simp only [Fin.sum_univ_one] at h
  exact h

lemma emSpace_zero_eq_basepoint (n m : ℕ) (t : StdSimplex m) :
    Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨m, zeroCocycle n m⟩, t⟩ = emBasepoint n := by
  have hmap : (emSimpSet n).map (constZeroHom m) (zeroCocycle n 0) = zeroCocycle n m := by
    apply Subtype.ext; rfl
  have hpt : SimplexCategory.toTop.map (constZeroHom m) t = stdSimplexZeroPt :=
    stdSimplexZero_eq _
  rw [← hmap]
  simpa only [emBasepoint, hpt] using
    Quot.sound (GeomRealRel.glue (S := emSimpSet n) (constZeroHom m) (zeroCocycle n 0) t)

lemma emCocycle_eq_zero_of_lt {n m : ℕ} (h : m < n) (c : EMCocycle n m) :
    c = zeroCocycle n m := by
  apply Subtype.ext; funext α
  apply c.2.1 α
  intro hinj
  have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
  simp at hcard
  omega

private lemma strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ x : Fin k, f x = x := by
  have hle : ∀ (m : ℕ) (hm : m < k), m ≤ (f ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have h2 : (f ⟨m, Nat.lt_of_succ_lt hm⟩).1 < (f ⟨m + 1, hm⟩).1 :=
        hf (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      omega
  have hge : ∀ (d : ℕ) (m : ℕ) (hm : m < k), k - 1 - m = d → (f ⟨m, hm⟩).1 ≤ m := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hfk := (f ⟨m, hm⟩).isLt
      omega
    | succ d ih =>
      intro m hm hd
      have hm1 : m + 1 < k := by omega
      have h1 := ih (m + 1) hm1 (by omega)
      have h2 : (f ⟨m, hm⟩).1 < (f ⟨m + 1, hm1⟩).1 :=
        hf (show (⟨m, hm⟩ : Fin k) < ⟨m + 1, hm1⟩ from Nat.lt_succ_self m)
      omega
  intro x
  apply Fin.ext
  exact le_antisymm (hge (k - 1 - x.1) x.1 x.isLt rfl) (hle x.1 x.isLt)

/-- The fundamental `n`-cocycle on `Δ^n`, equal to `1` on `𝟙 [n]` and `0` elsewhere. -/
noncomputable def topCocycle (n : ℕ) : EMCocycle n n := by
  classical
  refine ⟨fun α => if α = 𝟙 (SimplexCategory.mk n) then 1 else 0, ?_, ?_⟩
  · intro α hα
    dsimp only
    rw [if_neg]
    intro heq
    rw [heq] at hα
    exact hα Function.injective_id
  · intro γ
    dsimp only
    let S : Finset (Fin (n + 2)) :=
      Finset.univ.filter (fun i => SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n))
    have hsum : (∑ i : Fin (n + 2),
        (if SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0)) =
        (S.card : ZMod 2) := by
      simp [S, Finset.sum_boole]
    rw [hsum]
    by_cases hne : S.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_eq : SimplexCategory.δ i₀ ≫ γ = 𝟙 (SimplexCategory.mk n) :=
        (Finset.mem_filter.mp hi₀).2
      have hval : ∀ j : Fin (n + 1), γ.toOrderHom (i₀.succAbove j) = j := fun j => by
        have := congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n => f.toOrderHom j)
          hi₀_eq
        simpa [SimplexCategory.δ] using this
      have hpair : ∃ i₁ : Fin (n + 2), i₁ ≠ i₀ ∧ γ.toOrderHom i₁ = γ.toOrderHom i₀ := by
        by_cases h0 : i₀.1 = 0
        · let p1 : Fin (n + 2) := ⟨1, by omega⟩
          refine ⟨p1, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [p1] at this; omega
          · have hle : γ.toOrderHom i₀ ≤ γ.toOrderHom p1 :=
              γ.toOrderHom.monotone (show i₀ ≤ p1 by change i₀.1 ≤ 1; omega)
            have h1 : γ.toOrderHom p1 = 0 := by
              have := hval 0
              have hsu : i₀.succAbove 0 = p1 := by
                ext; simp [Fin.succAbove, Fin.lt_def, h0, p1]
              rwa [hsu] at this
            rw [h1] at hle ⊢
            exact (Fin.le_zero_iff.mp hle).symm
        · by_cases hlast : i₀.1 = n + 1
          · let pn : Fin (n + 2) := ⟨n, by omega⟩
            refine ⟨pn, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp [pn] at this; omega
            · have hge : γ.toOrderHom pn ≤ γ.toOrderHom i₀ :=
                γ.toOrderHom.monotone (show pn ≤ i₀ by change n ≤ i₀.1; omega)
              have hn : γ.toOrderHom pn = Fin.last n := by
                have := hval (Fin.last n)
                have hsu : i₀.succAbove (Fin.last n) = pn := by
                  ext; simp [Fin.succAbove, Fin.lt_def, hlast, pn]
                rwa [hsu] at this
              rw [hn] at hge ⊢
              exact le_antisymm hge (Fin.le_last _)
          · let plo2 : Fin (n + 2) := ⟨i₀.1 - 1, by omega⟩
            let plo1 : Fin (n + 1) := ⟨i₀.1 - 1, by omega⟩
            let phi2 : Fin (n + 2) := ⟨i₀.1 + 1, by omega⟩
            let phi1 : Fin (n + 1) := ⟨i₀.1, by omega⟩
            have hlo : γ.toOrderHom plo2 = plo1 := by
              have := hval plo1
              have hsu : i₀.succAbove plo1 = plo2 := by
                have hlt : plo1.castSucc < i₀ := by change i₀.1 - 1 < i₀.1; omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                rfl
              rwa [hsu] at this
            have hhi : γ.toOrderHom phi2 = phi1 := by
              have := hval phi1
              have hsu : i₀.succAbove phi1 = phi2 := by
                ext; simp [Fin.succAbove, Fin.lt_def, phi1, phi2]
              rwa [hsu] at this
            have hle1 : plo1 ≤ γ.toOrderHom i₀ := by
              rw [← hlo]
              exact γ.toOrderHom.monotone (show plo2 ≤ i₀ by change i₀.1 - 1 ≤ i₀.1; omega)
            have hle2 : γ.toOrderHom i₀ ≤ phi1 := by
              rw [← hhi]
              exact γ.toOrderHom.monotone (show i₀ ≤ phi2 by change i₀.1 ≤ i₀.1 + 1; omega)
            have hv1 : i₀.1 - 1 ≤ (γ.toOrderHom i₀).1 := hle1
            have hv2 : (γ.toOrderHom i₀).1 ≤ i₀.1 := hle2
            rcases (show (γ.toOrderHom i₀).1 = i₀.1 - 1 ∨ (γ.toOrderHom i₀).1 = i₀.1 by omega)
              with heq | heq
            · refine ⟨plo2, ?_, ?_⟩
              · intro h; have := congrArg Fin.val h; simp [plo2] at this; omega
              · rw [hlo]; exact Fin.ext heq.symm
            · refine ⟨phi2, ?_, ?_⟩
              · intro h; have := congrArg Fin.val h; simp [phi2] at this
              · rw [hhi]; exact Fin.ext heq.symm
      obtain ⟨i₁, hi₁_ne, hi₁_eq⟩ := hpair
      have hS_eq : S = {i₀, i₁} := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi
          by_contra hnot
          push_neg at hnot
          have hinj : Function.Injective (SimplexCategory.δ i ≫ γ).toOrderHom := by
            rw [hi]; exact Function.injective_id
          obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hnot.1.symm
          obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hnot.2.symm
          have hjeq : j₀ = j₁ := hinj (by
            change γ.toOrderHom (i.succAbove j₀) = γ.toOrderHom (i.succAbove j₁)
            rw [hj₀, hj₁, hi₁_eq])
          rw [hjeq] at hj₀
          exact hi₁_ne (hj₁.symm.trans hj₀)
        · rintro (rfl | rfl)
          · exact hi₀_eq
          · apply SimplexCategory.Hom.ext; ext (j : Fin (n + 1))
            change (γ.toOrderHom (i.succAbove j)).1 = j.1
            have hmem : ∀ a b : Fin (n + 2), a ≠ i₀ → b ≠ i₀ →
                γ.toOrderHom a = γ.toOrderHom b → a = b := by
              intro a b ha hb hab
              obtain ⟨ja, rfl⟩ := Fin.exists_succAbove_eq ha
              obtain ⟨jb, rfl⟩ := Fin.exists_succAbove_eq hb
              rw [hval ja, hval jb] at hab
              rw [hab]
            have hinj1 : Function.Injective (fun k : Fin (n + 1) => γ.toOrderHom (i.succAbove k)) := by
              intro a b hab
              dsimp only at hab
              by_cases ha : i.succAbove a = i₀
              · by_cases hb : i.succAbove b = i₀
                · exact i.succAbove_right_injective (ha.trans hb.symm)
                · rw [ha, ← hi₁_eq] at hab
                  exact absurd (hmem i (i.succAbove b) hi₁_ne hb hab).symm (i.succAbove_ne b)
              · by_cases hb : i.succAbove b = i₀
                · rw [hb, ← hi₁_eq] at hab
                  exact absurd (hmem (i.succAbove a) i ha hi₁_ne hab) (i.succAbove_ne a)
                · exact i.succAbove_right_injective (hmem _ _ ha hb hab)
            have hmono : StrictMono (fun k : Fin (n + 1) => γ.toOrderHom (i.succAbove k)) :=
              (γ.toOrderHom.monotone.comp (i.succAboveOrderEmb.monotone)).strictMono_of_injective hinj1
            exact congrArg Fin.val (strictMono_fin_eq_id hmono j)
      rw [hS_eq, Finset.card_pair hi₁_ne.symm]
      decide
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

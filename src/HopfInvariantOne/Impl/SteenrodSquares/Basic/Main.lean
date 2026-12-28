import HopfInvariantOne.Specs.SteenrodSquaresCupI

/-!
# Basic Steenrod Square Axioms from Cup-`i` Products (`M4B`)

Given `hb : CupIBasicBundle` and `hc : CupICoboundaryBundle`, this module
constructs the Steenrod square operations `S : SteenrodSquareOperations` on
mod 2 singular cohomology via `Sq^k([α]) = [α ⌣_{n-k} α]` for `k ≤ n` and
`Sq^k = 0` for `k > n` (Steenrod 1947), and proves `SteenrodBasicAxioms S`
together with `SqAgreesWithCupI hc S`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

private lemma cochainCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ} (h : n = n)
    (φ : SingCochain X n) : cochainCast h φ = φ := rfl

private lemma cochainCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (φ : SingCochain X a) :
    cochainCast h₂ (cochainCast h₁ φ) = cochainCast (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

private lemma cochainCast_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (φ : SingCochain Y m) :
    cochainCast h (cochainPullback f m φ) = cochainPullback f n (cochainCast h φ) := by
  subst h; rfl

private lemma cochainCast_coboundary {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : SingCochain X m) :
    cochainCast (congrArg (· + 1) h) (coboundary X m φ) =
      coboundary X n (cochainCast h φ) := by
  subst h; rfl

private lemma cochainCast_cupI_congr {X : Type} [TopologicalSpace X]
    {i₁ i₂ p q d : ℕ} (hi : i₁ = i₂) (h₁ : p + q - i₁ = d) (h₂ : p + q - i₂ = d)
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    cochainCast h₁ (cupI i₁ p q φ ψ) = cochainCast h₂ (cupI i₂ p q φ ψ) := by
  subst hi; rfl

private lemma cochain_add_self {X : Type} [TopologicalSpace X] {n : ℕ} (φ : SingCochain X n) :
    φ + φ = 0 := by
  ext σ; exact CharTwo.add_self_eq_zero _

private lemma toCohomologyClass_eq_zero_of_coboundary {X : Type} [TopologicalSpace X]
    (e : ℕ) (c : LinearMap.ker (coboundary X (e + 1)))
    (γ : SingCochain X e) (hγ : c.1 = coboundary X e γ) :
    toCohomologyClass (e + 1) c = 0 := by
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨γ, Subtype.ext hγ.symm⟩

private lemma toCohomologyClass_surjective {X : Type} [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (toCohomologyClass (X := X) n) := by
  cases n with
  | zero => exact Function.surjective_id
  | succ m => exact Submodule.mkQ_surjective _

private lemma cohomologyMap_toCohomologyClass {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (α : LinearMap.ker (coboundary Y n)) :
    cohomologyMap f n (toCohomologyClass n α) =
      toCohomologyClass n ⟨cochainPullback f n α.1, by
        change coboundary X n (cochainPullback f n α.1) = 0
        rw [coboundary_pullback, α.2, map_zero]⟩ := by
  cases n <;> rfl

private lemma cupProduct_toCohomologyClass {X : Type} [TopologicalSpace X] (p q : ℕ)
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q)) :
    cupProduct p q (toCohomologyClass p α) (toCohomologyClass q β) =
      toCohomologyClass (p + q) ⟨cupCochain p q α.1 β.1, by
        change coboundary X (p + q) (cupCochain p q α.1 β.1) = 0
        rw [coboundary_cupCochain, α.2, β.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩ := by
  cases p <;> cases q <;> rfl

private lemma zmod2_mul_self (r : ZMod 2) : r * r = r := by
  fin_cases r <;> rfl

private lemma cupISqCocycle_zero (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    {X : Type} [TopologicalSpace X] (n : ℕ) (α : LinearMap.ker (coboundary X n)) :
    cupISqCocycle hc n 0 (Nat.zero_le n) α = α := by
  apply Subtype.ext
  exact hb.sq_zero_cochain n α.1

private lemma cupISqCocycle_add_cohomology (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    {X : Type} [TopologicalSpace X] (k n : ℕ) (hk : k ≤ n)
    (α β : LinearMap.ker (coboundary X n)) :
    toCohomologyClass (n + k) (cupISqCocycle hc n k hk (α + β)) =
      toCohomologyClass (n + k) (cupISqCocycle hc n k hk α) +
      toCohomologyClass (n + k) (cupISqCocycle hc n k hk β) := by
  cases k with
  | zero =>
    rw [cupISqCocycle_zero hb hc n (α + β), cupISqCocycle_zero hb hc n α,
      cupISqCocycle_zero hb hc n β, map_add]
  | succ k' =>
    have hsub :
        toCohomologyClass (n + (k' + 1))
          (cupISqCocycle hc n (k' + 1) hk (α + β) -
            (cupISqCocycle hc n (k' + 1) hk α + cupISqCocycle hc n (k' + 1) hk β)) = 0 := by
      let i := n - (k' + 1)
      have hi : i + 1 ≤ n + n := by omega
      have hdeg1 : n + n - (i + 1) = n + k' := by omega
      have hdeg2 : n + n - (i + 1) + 1 = n + n - i := by omega
      let γ : SingCochain X (n + k') := cochainCast hdeg1 (cupI (i + 1) n n α.1 β.1)
      refine toCohomologyClass_eq_zero_of_coboundary (n + k') _ γ ?_
      have hrel := hc.coboundary_succ i n n hi α.1 β.1
      rw [α.2, β.2, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
        zero_add, zero_add, cochainCast_rfl] at hrel
      have hcb : coboundary X (n + k') γ =
          cochainCast (cupISqDeg hk) (cupI i n n α.1 β.1 + cupI i n n β.1 α.1) := by
        dsimp only [γ]
        rw [← cochainCast_coboundary hdeg1]
        have htrans : cochainCast (congrArg (· + 1) hdeg1)
            (coboundary X (n + n - (i + 1)) (cupI (i + 1) n n α.1 β.1)) =
            cochainCast (cupISqDeg hk)
              (cochainCast hdeg2 (coboundary X (n + n - (i + 1)) (cupI (i + 1) n n α.1 β.1))) :=
          (cochainCast_trans hdeg2 (cupISqDeg hk) _).symm
        rw [htrans, hrel]
      rw [hcb]
      change cochainCast (cupISqDeg hk) (cupI i n n (α.1 + β.1) (α.1 + β.1)) -
        (cochainCast (cupISqDeg hk) (cupI i n n α.1 α.1) +
         cochainCast (cupISqDeg hk) (cupI i n n β.1 β.1)) =
        cochainCast (cupISqDeg hk) (cupI i n n α.1 β.1 + cupI i n n β.1 α.1)
      rw [← map_add, ← map_sub]
      congr 1
      rw [LinearMap.map_add (cupI i n n), LinearMap.add_apply, LinearMap.map_add,
        LinearMap.map_add]
      abel
    rw [map_sub, map_add, sub_eq_zero] at hsub
    exact hsub

/-- Linear map on `n`-cocycles induced by `α ↦ [α ⌣_{n-k} α]` for `k ≤ n`. -/
noncomputable def sqOnCocycles (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    {X : Type} [TopologicalSpace X] (k n : ℕ) (hk : k ≤ n) :
    LinearMap.ker (coboundary X n) →ₗ[ZMod 2] SingCohomology X (n + k) where
  toFun α := toCohomologyClass (n + k) (cupISqCocycle hc n k hk α)
  map_add' α β := cupISqCocycle_add_cohomology hb hc k n hk α β
  map_smul' r α := by
    simp only [RingHom.id_apply]
    have hsmul : cupISqCocycle hc n k hk (r • α) = r • cupISqCocycle hc n k hk α := by
      apply Subtype.ext
      change cochainCast (cupISqDeg hk) (cupI (n - k) n n (r • α.1) (r • α.1)) =
        r • cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1 α.1)
      rw [LinearMap.map_smul (cupI (n - k) n n), LinearMap.smul_apply, LinearMap.map_smul,
        smul_smul, zmod2_mul_self, map_smul]
    rw [hsmul, map_smul]

private lemma coboundary_cupI_self (hc : CupICoboundaryBundle)
    {X : Type} [TopologicalSpace X] (m j : ℕ) (hj : j ≤ m + m) (β : SingCochain X m) :
    cochainCast (by omega : m + m - j + 1 = m + (m + 1) - j)
      (coboundary X (m + m - j) (cupI j m m β β)) =
    cupI j m (m + 1) β (coboundary X m β) +
    cochainCast (by omega : (m + 1) + m - j = m + (m + 1) - j)
      (cupI j (m + 1) m (coboundary X m β) β) := by
  cases j with
  | zero =>
    have hrel := hc.coboundary_zero m m β β
    have hcast := congrArg (cochainCast (by omega : m + m + 1 = m + (m + 1) - 0)) hrel
    rw [map_add, cochainCast_trans, cochainCast_trans] at hcast
    calc cochainCast (by omega : m + m - 0 + 1 = m + (m + 1) - 0)
            (coboundary X (m + m - 0) (cupI 0 m m β β))
        = cochainCast (by omega : m + m + 1 = m + (m + 1) - 0)
            (coboundary X (m + m) (cupI 0 m m β β)) := rfl
      _ = cochainCast (by omega : (m + 1) + m - 0 = m + (m + 1) - 0)
            (cupI 0 (m + 1) m (coboundary X m β) β) +
          cochainCast (by omega : m + (m + 1) - 0 = m + (m + 1) - 0)
            (cupI 0 m (m + 1) β (coboundary X m β)) := hcast
      _ = cupI 0 m (m + 1) β (coboundary X m β) +
          cochainCast (by omega : (m + 1) + m - 0 = m + (m + 1) - 0)
            (cupI 0 (m + 1) m (coboundary X m β) β) := add_comm _ _
  | succ j' =>
    have hi2 : j' + 1 ≤ m + m := by omega
    have hrel := hc.coboundary_succ j' m m hi2 β β
    have hself : cupI j' m m β β +
        cochainCast (by omega : m + m - j' = m + m - j') (cupI j' m m β β) = 0 := by
      rw [cochainCast_rfl]
      exact cochain_add_self _
    rw [add_assoc, hself, add_zero] at hrel
    have hcast := congrArg (cochainCast (by omega : m + m - j' = m + (m + 1) - (j' + 1))) hrel
    rw [cochainCast_trans, map_add, cochainCast_trans, cochainCast_trans] at hcast
    exact hcast.trans (add_comm _ _)

private lemma sqOnCocycles_coboundary (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    {X : Type} [TopologicalSpace X] (k m : ℕ) (hk : k ≤ m + 1) (β : SingCochain X m) :
    sqOnCocycles hb hc k (m + 1) hk (coboundaryToKer X m β) = 0 := by
  change toCohomologyClass ((m + 1) + k)
    (cupISqCocycle hc (m + 1) k hk (coboundaryToKer X m β)) = 0
  cases k with
  | zero =>
    rw [cupISqCocycle_zero hb hc (m + 1) (coboundaryToKer X m β)]
    change Submodule.Quotient.mk (coboundaryToKer X m β) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨β, rfl⟩
  | succ k' =>
    have hdd : coboundary X (m + 1) (coboundary X m β) = 0 := by
      change ((coboundary X (m + 1)).comp (coboundary X m)) β = 0
      rw [coboundary_comp_coboundary]; rfl
    rcases hi_eq : (m + 1) - (k' + 1) with _ | j
    · have hk_eq : k' = m := by omega
      have hdeg1 : m + (m + 1) = (m + 1) + k' := by omega
      let γ : SingCochain X ((m + 1) + k') :=
        cochainCast hdeg1 (cupI 0 m (m + 1) β (coboundary X m β))
      refine toCohomologyClass_eq_zero_of_coboundary ((m + 1) + k') _ γ ?_
      have hrel := hc.coboundary_zero m (m + 1) β (coboundary X m β)
      rw [hdd, map_zero, map_zero, add_zero] at hrel
      dsimp only [γ]
      rw [← cochainCast_coboundary hdeg1, hrel, cochainCast_trans]
      change cochainCast (cupISqDeg hk)
        (cupI ((m + 1) - (k' + 1)) (m + 1) (m + 1) (coboundary X m β) (coboundary X m β)) = _
      exact cochainCast_cupI_congr hi_eq (cupISqDeg hk)
        (by omega : (m + 1) + (m + 1) - 0 = (m + 1) + (k' + 1))
        (coboundary X m β) (coboundary X m β)
    · have hi1 : j + 1 ≤ m + (m + 1) := by omega
      have hj_le : j ≤ m + m := by omega
      have hdeg_a : m + (m + 1) - (j + 1) = (m + 1) + k' := by omega
      have hdeg_b : m + m - j = (m + 1) + k' := by omega
      have hdeg_mid : m + (m + 1) - j = (m + 1) + (k' + 1) := by omega
      have hrel1 := hc.coboundary_succ j m (m + 1) hi1 β (coboundary X m β)
      rw [hdd, map_zero, map_zero, add_zero] at hrel1
      have hcross := coboundary_cupI_self hc m j hj_le β
      let γ : SingCochain X ((m + 1) + k') :=
        cochainCast hdeg_a (cupI (j + 1) m (m + 1) β (coboundary X m β)) +
        cochainCast hdeg_b (cupI j m m β β)
      refine toCohomologyClass_eq_zero_of_coboundary ((m + 1) + k') _ γ ?_
      have hcancel : ∀ (A B C : SingCochain X (m + (m + 1) - j)),
          (A + B + C) + (B + C) = A := by
        intro A B C
        have hBC : (B + C) + (B + C) = 0 := cochain_add_self _
        calc (A + B + C) + (B + C) = A + ((B + C) + (B + C)) := by abel
          _ = A + 0 := by rw [hBC]
          _ = A := add_zero A
      have hsum_mid := (congrArg₂ (· + ·) hrel1 hcross).trans (hcancel _ _ _)
      have hcb_γ : coboundary X ((m + 1) + k') γ =
          cochainCast (by omega : (m + 1) + (m + 1) - (j + 1) = (m + 1) + (k' + 1))
            (cupI (j + 1) (m + 1) (m + 1) (coboundary X m β) (coboundary X m β)) := by
        dsimp only [γ]
        rw [map_add, ← cochainCast_coboundary hdeg_a, ← cochainCast_coboundary hdeg_b]
        calc cochainCast (congrArg (· + 1) hdeg_a)
                (coboundary X (m + (m + 1) - (j + 1))
                  (cupI (j + 1) m (m + 1) β (coboundary X m β))) +
              cochainCast (congrArg (· + 1) hdeg_b)
                (coboundary X (m + m - j) (cupI j m m β β))
            = cochainCast hdeg_mid
                (cochainCast (by omega : m + (m + 1) - (j + 1) + 1 = m + (m + 1) - j)
                  (coboundary X (m + (m + 1) - (j + 1))
                    (cupI (j + 1) m (m + 1) β (coboundary X m β)))) +
              cochainCast hdeg_mid
                (cochainCast (by omega : m + m - j + 1 = m + (m + 1) - j)
                  (coboundary X (m + m - j) (cupI j m m β β))) := by
              rw [cochainCast_trans, cochainCast_trans]; rfl
          _ = cochainCast hdeg_mid
                (cochainCast (by omega : m + (m + 1) - (j + 1) + 1 = m + (m + 1) - j)
                  (coboundary X (m + (m + 1) - (j + 1))
                    (cupI (j + 1) m (m + 1) β (coboundary X m β))) +
                cochainCast (by omega : m + m - j + 1 = m + (m + 1) - j)
                  (coboundary X (m + m - j) (cupI j m m β β))) := (map_add _ _ _).symm
          _ = cochainCast hdeg_mid
                (cochainCast (by omega : (m + 1) + (m + 1) - (j + 1) = m + (m + 1) - j)
                  (cupI (j + 1) (m + 1) (m + 1) (coboundary X m β) (coboundary X m β))) :=
              congrArg (cochainCast hdeg_mid) hsum_mid
          _ = _ := cochainCast_trans _ hdeg_mid _
      rw [hcb_γ]
      change cochainCast (cupISqDeg hk)
        (cupI ((m + 1) - (k' + 1)) (m + 1) (m + 1) (coboundary X m β) (coboundary X m β)) = _
      exact cochainCast_cupI_congr hi_eq (cupISqDeg hk)
        (by omega : (m + 1) + (m + 1) - (j + 1) = (m + 1) + (k' + 1))
        (coboundary X m β) (coboundary X m β)

/-- The Steenrod square operations constructed from Steenrod's cup-`i` products. -/
noncomputable def cupISteenrodOps (hb : CupIBasicBundle) (hc : CupICoboundaryBundle) :
    SteenrodSquareOperations where
  sq k {X} _ n :=
    if hk : k ≤ n then
      match n, hk with
      | 0, hk => sqOnCocycles hb hc k 0 hk
      | m + 1, hk =>
          Submodule.liftQ (LinearMap.range (coboundaryToKer X m))
            (sqOnCocycles hb hc k (m + 1) hk)
            (by
              rintro _ ⟨β, rfl⟩
              exact sqOnCocycles_coboundary hb hc k m hk β)
    else 0

private lemma cupISteenrodOps_agrees (hb : CupIBasicBundle) (hc : CupICoboundaryBundle) :
    SqAgreesWithCupI hc (cupISteenrodOps hb hc) := by
  refine ⟨?_, ?_⟩
  · intro k n hnk X _ x
    dsimp only [cupISteenrodOps]
    rw [dif_neg (not_le.mpr hnk)]
    rfl
  · intro k n hk X _ α
    dsimp only [cupISteenrodOps]
    rw [dif_pos hk]
    cases n <;> rfl

private lemma cupISteenrodOps_basic (hb : CupIBasicBundle) (hc : CupICoboundaryBundle) :
    SteenrodBasicAxioms (cupISteenrodOps hb hc) := by
  have hag := cupISteenrodOps_agrees hb hc
  refine
    { natural := ?_
      sq_zero := ?_
      sq_instability := ?_
      sq_degree_eq_cup := ?_ }
  · intro k X Y _ _ f n x
    rcases toCohomologyClass_surjective n x with ⟨α, rfl⟩
    by_cases hk : k ≤ n
    · rw [cohomologyMap_toCohomologyClass, hag.2 k n hk, hag.2 k n hk,
        cohomologyMap_toCohomologyClass]
      congr 1
      apply Subtype.ext
      change cochainCast (cupISqDeg hk)
          (cupI (n - k) n n (cochainPullback f n α.1) (cochainPullback f n α.1)) =
        cochainPullback f (n + k) (cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1 α.1))
      rw [hb.natural, cochainCast_pullback]
    · have hlt : n < k := Nat.lt_of_not_ge hk
      rw [hag.1 k n hlt, hag.1 k n hlt, map_zero]
  · intro X _ n x
    rcases toCohomologyClass_surjective n x with ⟨α, rfl⟩
    rw [hag.2 0 n (Nat.zero_le n) α, cupISqCocycle_zero hb hc n α]
    rfl
  · intro k X _ n x hnk
    exact hag.1 k n hnk x
  · intro X _ n x
    rcases toCohomologyClass_surjective n x with ⟨α, rfl⟩
    rw [hag.2 n n le_rfl α, cupProduct_toCohomologyClass]
    congr 1
    apply Subtype.ext
    change cochainCast (cupISqDeg le_rfl) (cupI (n - n) n n α.1 α.1) = cupCochain n n α.1 α.1
    rw [cochainCast_cupI_congr (Nat.sub_self n) (cupISqDeg le_rfl) (by omega : n + n - 0 = n + n)]
    change cupI 0 n n α.1 α.1 = cupCochain n n α.1 α.1
    exact hb.aw n n α.1 α.1

/-- Main theorem for `M4B`: construct Steenrod square operations from cup-`i`
products satisfying the basic axioms and agreeing with `cupISqCocycle`. -/
theorem basic_steenrodSquares
    (hb : CupIBasicBundle) (hc : CupICoboundaryBundle) :
    ∃ S : SteenrodSquareOperations,
      SteenrodBasicAxioms S ∧ SqAgreesWithCupI hc S :=
  ⟨cupISteenrodOps hb hc, cupISteenrodOps_basic hb hc, cupISteenrodOps_agrees hb hc⟩

end HopfInvariantOne.Impl.SteenrodSquares.Basic

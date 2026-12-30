import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel

/-!
# Definition and naturality of relative Steenrod squares (`M10M_STEP23_EM16_KUDO_REL_SQ`)

Constructs relative Steenrod squares `relSq k A n : H^n(X, A; ℤ₂) → H^{n+k}(X, A; ℤ₂)` from
Steenrod's `cupI` cochains (`α ↦ α ⌣_{n-k} α`), proves well-definedness on relative cohomology
classes, and proves naturality under maps of pairs `(X, A) → (Y, B)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.RelSqDef

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SteenrodSquares.Coboundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel

lemma relCohomologyCast_zero {X : Type} [TopologicalSpace X] (A : Set X)
    {a b : ℕ} (h : a = b) :
    relCohomologyCast h (0 : RelSingCohomology X A a) = 0 := by
  subst h; rfl

lemma cochainCast_cupI_congr {X : Type} [TopologicalSpace X]
    {i₁ i₂ p q r : ℕ} (hi : i₁ = i₂) (h₁ : p + q - i₁ = r) (h₂ : p + q - i₂ = r)
    (α : SingCochain X p) (β : SingCochain X q) :
    cochainCast h₁ (cupI i₁ p q α β) = cochainCast h₂ (cupI i₂ p q α β) := by
  subst hi; rfl

/-- Cocycle-level relative Steenrod square `α ↦ α ⌣_{n-k} α` for `k ≤ n`. -/
noncomputable def relCupISqCocycle {X : Type} [TopologicalSpace X] (A : Set X)
    (n k : ℕ) (hk : k ≤ n) (α : LinearMap.ker (relCoboundary X A n)) :
    LinearMap.ker (relCoboundary X A (n + k)) :=
  ⟨⟨cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1.1 α.1.1),
      cochainCast_mem_rel (cupISqDeg hk)
        (cupI_mem_rel_left (n - k) n n α.1.1 α.1.1 α.1.2)⟩, by
    apply Subtype.ext
    exact cupICoboundaryBundle.self_cocycle n k hk ⟨α.1.1, congrArg Subtype.val α.2⟩⟩

/-- Canonical map from relative `n`-cocycles to `RelSingCohomology X A n`. -/
noncomputable def toRelClass {X : Type} [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, LinearMap.ker (relCoboundary X A n) →ₗ[ZMod 2] RelSingCohomology X A n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))

/-- Transporting `toRelClass` along `a = b + 1` yields `Submodule.Quotient.mk` of the cast cocycle. -/
lemma relCohomologyCast_toRelClass {X : Type} [TopologicalSpace X] (A : Set X)
    {a b : ℕ} (h : a = b + 1) (z : LinearMap.ker (relCoboundary X A a)) :
    relCohomologyCast h (toRelClass A a z) =
      Submodule.Quotient.mk (⟨⟨cochainCast h z.1.1, cochainCast_mem_rel h z.1.2⟩, by
        apply Subtype.ext
        have hz : coboundary X a z.1.1 = 0 := congrArg Subtype.val z.2
        change coboundary X (b + 1) (cochainCast h z.1.1) = 0
        rw [coboundary_cochainCast, hz, map_zero]⟩ :
        LinearMap.ker (relCoboundary X A (b + 1))) := by
  subst h; rfl

/-- Inverse form: `toRelClass A a z` equals `relCohomologyCast h` applied to the cast quotient class. -/
lemma toRelClass_eq_cast_mk {X : Type} [TopologicalSpace X] (A : Set X)
    {a b : ℕ} (h : b + 1 = a) (z : LinearMap.ker (relCoboundary X A a)) :
    toRelClass A a z =
      relCohomologyCast h
        (Submodule.Quotient.mk (⟨⟨cochainCast h.symm z.1.1, cochainCast_mem_rel h.symm z.1.2⟩, by
          apply Subtype.ext
          have hz : coboundary X a z.1.1 = 0 := congrArg Subtype.val z.2
          change coboundary X (b + 1) (cochainCast h.symm z.1.1) = 0
          rw [coboundary_cochainCast, hz, map_zero]⟩ :
          LinearMap.ker (relCoboundary X A (b + 1)))) := by
  subst h; rfl

/-- Well-definedness of `relCupISqCocycle` on relative cohomology classes in degree `m + 1`. -/
lemma relCupISq_respects_coboundary {X : Type} [TopologicalSpace X] (A : Set X)
    (m k : ℕ) (hk : k ≤ m + 1)
    (α₁ α₂ : LinearMap.ker (relCoboundary X A (m + 1)))
    (hdiff : α₁ - α₂ ∈ LinearMap.range (relCoboundaryToKer X A m)) :
    toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α₁) =
      toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α₂) := by
  rcases hdiff with ⟨β, hβ⟩
  have hα₁ : α₁.1.1 = α₂.1.1 + coboundary X m β.1 := by
    have hval : coboundary X m β.1 = α₁.1.1 - α₂.1.1 := congrArg (fun z => z.1.1) hβ
    ext σ
    have hσ := congrFun hval σ
    simp only [Pi.sub_apply, Pi.add_apply] at hσ ⊢
    rw [hσ]
    ring
  have hdeg : (m + 1) + k = (m + k) + 1 := by omega
  suffices hsub :
      ∃ γ : RelSingCochain X A (m + k),
        coboundary X (m + k) γ.1 =
          cochainCast hdeg
            ((relCupISqCocycle A (m + 1) k hk α₁).1.1 -
              (relCupISqCocycle A (m + 1) k hk α₂).1.1) by
    rcases hsub with ⟨γ, hγ⟩
    have h1 : relCohomologyCast hdeg (toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α₁)) =
        relCohomologyCast hdeg (toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α₂)) := by
      rw [relCohomologyCast_toRelClass A hdeg, relCohomologyCast_toRelClass A hdeg, Submodule.Quotient.eq]
      refine ⟨γ, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simpa only [map_sub] using hγ
    have h2 := congrArg (relCohomologyCast hdeg.symm) h1
    simpa only [relCohomologyCast_relCohomologyCast, relCohomologyCast_rfl] using h2
  set i := (m + 1) - k with hi_def
  have hadd := cupI_add_self_sub_cocycles i (m + 1) (by omega)
    α₂.1.1 (coboundary X m β.1) (congrArg Subtype.val α₂.2) (coboundary_coboundary_zero m β.1)
  have hα₁_sub :
      cupI i (m + 1) (m + 1) α₁.1.1 α₁.1.1 - cupI i (m + 1) (m + 1) α₂.1.1 α₂.1.1 =
        cochainCast (by omega : (m + 1) + (m + 1) - (i + 1) + 1 = (m + 1) + (m + 1) - i)
          (coboundary X ((m + 1) + (m + 1) - (i + 1)) (cupI (i + 1) (m + 1) (m + 1) α₂.1.1 (coboundary X m β.1))) +
        cupI i (m + 1) (m + 1) (coboundary X m β.1) (coboundary X m β.1) := by
    rw [hα₁]
    ext σ
    have hσ := congrFun hadd σ
    simp only [Pi.sub_apply, Pi.add_apply] at hσ ⊢
    rw [← hσ]
    ring
  cases hi_zero : i with
  | zero =>
    have h0 := cupI_zero_coboundary_self m β.1
    let γ₁ : SingCochain X (m + k) :=
      cochainCast (by omega : (m + 1) + (m + 1) - (i + 1) = m + k)
        (cupI (i + 1) (m + 1) (m + 1) α₂.1.1 (coboundary X m β.1))
    let γ₂ : SingCochain X (m + k) :=
      cochainCast (by omega : m + (m + 1) - 0 = m + k)
        (cupI 0 m (m + 1) β.1 (coboundary X m β.1))
    have hγ₁ : γ₁ ∈ RelSingCochain X A (m + k) :=
      cochainCast_mem_rel _ (cupI_mem_rel_left _ _ _ _ _ α₂.1.2)
    have hγ₂ : γ₂ ∈ RelSingCochain X A (m + k) :=
      cochainCast_mem_rel _ (cupI_mem_rel_left 0 m (m + 1) β.1 (coboundary X m β.1) β.2)
    refine ⟨⟨γ₁ + γ₂, add_mem hγ₁ hγ₂⟩, ?_⟩
    change coboundary X (m + k) (γ₁ + γ₂) =
      cochainCast hdeg (cochainCast (cupISqDeg hk) (cupI i (m + 1) (m + 1) α₁.1.1 α₁.1.1) -
        cochainCast (cupISqDeg hk) (cupI i (m + 1) (m + 1) α₂.1.1 α₂.1.1))
    rw [← map_sub, cochainCast_trans, hα₁_sub, map_add, map_add,
      coboundary_cochainCast, coboundary_cochainCast, cochainCast_trans]
    congr 1
    have h0' := congrArg (cochainCast (by omega : (m + 1) + (m + 1) - 0 = (m + k) + 1)) h0
    rw [cochainCast_trans] at h0'
    exact h0'.symm.trans (cochainCast_cupI_congr hi_zero.symm _ _ _ _)
  | succ j =>
    have hj : j ≤ m := by omega
    have hs := cupI_succ_coboundary_self j m hj β.1
    let γ₁ : SingCochain X (m + k) :=
      cochainCast (by omega : (m + 1) + (m + 1) - (i + 1) = m + k)
        (cupI (i + 1) (m + 1) (m + 1) α₂.1.1 (coboundary X m β.1))
    let γ₂ : SingCochain X (m + k) :=
      cochainCast (by omega : m + (m + 1) - (j + 1) = m + k)
        (cupI (j + 1) m (m + 1) β.1 (coboundary X m β.1))
    let γ₃ : SingCochain X (m + k) :=
      cochainCast (by omega : m + m - j = m + k)
        (cupI j m m β.1 β.1)
    have hγ₁ : γ₁ ∈ RelSingCochain X A (m + k) :=
      cochainCast_mem_rel _ (cupI_mem_rel_left _ _ _ _ _ α₂.1.2)
    have hγ₂ : γ₂ ∈ RelSingCochain X A (m + k) :=
      cochainCast_mem_rel _ (cupI_mem_rel_left _ _ _ _ _ β.2)
    have hγ₃ : γ₃ ∈ RelSingCochain X A (m + k) :=
      cochainCast_mem_rel _ (cupI_mem_rel_left _ _ _ _ _ β.2)
    refine ⟨⟨γ₁ + (γ₂ + γ₃), add_mem hγ₁ (add_mem hγ₂ hγ₃)⟩, ?_⟩
    change coboundary X (m + k) (γ₁ + (γ₂ + γ₃)) =
      cochainCast hdeg (cochainCast (cupISqDeg hk) (cupI i (m + 1) (m + 1) α₁.1.1 α₁.1.1) -
        cochainCast (cupISqDeg hk) (cupI i (m + 1) (m + 1) α₂.1.1 α₂.1.1))
    rw [← map_sub, cochainCast_trans, hα₁_sub, map_add, map_add, map_add,
      coboundary_cochainCast, coboundary_cochainCast, coboundary_cochainCast, cochainCast_trans]
    congr 1
    have hs' := congrArg (cochainCast (by omega : m + (m + 1) - j = (m + k) + 1)) hs
    simp only [map_add, cochainCast_trans] at hs'
    exact hs'.symm.trans (cochainCast_cupI_congr hi_zero.symm _ _ _ _)

/-- Relative Steenrod square `relSq k A n : H^n(X, A; ℤ₂) → H^{n+k}(X, A; ℤ₂)` defined via `cupI`. -/
noncomputable def relSq (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) :
    ∀ (n : ℕ), RelSingCohomology X A n → RelSingCohomology X A (n + k)
  | 0, x =>
      if hk : k ≤ 0 then
        toRelClass A (0 + k) (relCupISqCocycle A 0 k hk x)
      else 0
  | m + 1, x =>
      if hk : k ≤ m + 1 then
        Quotient.liftOn' x
          (fun α => toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α))
          (fun α₁ α₂ hrel => by
            have hdiff : α₁ - α₂ ∈ LinearMap.range (relCoboundaryToKer X A m) := by
              have hq : (Submodule.Quotient.mk α₁ : RelSingCohomology X A (m + 1)) =
                  Submodule.Quotient.mk α₂ := Quotient.sound' hrel
              exact (Submodule.Quotient.eq _).mp hq
            exact relCupISq_respects_coboundary A m k hk α₁ α₂ hdiff)
      else 0

lemma relSq_zero (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X)
    (x : RelSingCohomology X A 0) :
    relSq k A 0 x =
      if hk : k ≤ 0 then toRelClass A (0 + k) (relCupISqCocycle A 0 k hk x) else 0 := rfl

lemma relSq_succ_mk (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (α : LinearMap.ker (relCoboundary X A (m + 1))) :
    relSq k A (m + 1) (Submodule.Quotient.mk α) =
      if hk : k ≤ m + 1 then
        toRelClass A ((m + 1) + k) (relCupISqCocycle A (m + 1) k hk α)
      else 0 := rfl

lemma relSq_succ_of_gt (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (hgt : m + 1 < k) (x : RelSingCohomology X A (m + 1)) :
    relSq k A (m + 1) x = 0 := by
  change (if hk : k ≤ m + 1 then _ else 0) = 0
  rw [dif_neg (by omega)]

/-- Naturality of `relSq` under maps of pairs `f : (X, A) → (Y, B)`. -/
lemma relSq_natural (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (n : ℕ) (y : RelSingCohomology Y B n) :
    relCohomologyMap f hf (n + k) (relSq k B n y) =
      relSq k A n (relCohomologyMap f hf n y) := by
  cases n with
  | zero =>
    rw [relSq_zero, relSq_zero]
    split_ifs with hk
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      apply Subtype.ext; apply Subtype.ext
      change cochainPullback f 0 (cochainCast (cupISqDeg hk) (cupI 0 0 0 y.1.1 y.1.1)) =
        cochainCast (cupISqDeg hk)
          (cupI 0 0 0 (cochainPullback f 0 y.1.1) (cochainPullback f 0 y.1.1))
      rw [cochainPullback_cochainCast, cupIBasicBundle.natural]
    · simp
  | succ m =>
    by_cases hk : k ≤ m + 1
    · induction y using Submodule.Quotient.induction_on with
      | _ α =>
        have hpull_mem : cochainPullback f (m + 1) α.1.1 ∈ RelSingCochain X A (m + 1) := by
          rw [mem_relSingCochain_iff_pullback_eq_zero']
          ext σ
          have hα0 := (mem_relSingCochain_iff_pullback_eq_zero' B (m + 1) α.1.1).mp α.1.2
          have hcomp : cochainPullback (subtypeIncl A) (m + 1) (cochainPullback f (m + 1) α.1.1) σ =
              cochainPullback (subtypeIncl B) (m + 1) α.1.1
                (⟨fun x => ⟨f (σ x), hf (σ x).2⟩, by fun_prop⟩) := rfl
          rw [hcomp, hα0]; rfl
        have hpull_cocyc : relCoboundary X A (m + 1) ⟨cochainPullback f (m + 1) α.1.1, hpull_mem⟩ = 0 := by
          apply Subtype.ext
          change coboundary X (m + 1) (cochainPullback f (m + 1) α.1.1) = 0
          have hαz : coboundary Y (m + 1) α.1.1 = 0 := congrArg Subtype.val α.2
          rw [coboundary_pullback, hαz, map_zero]
        let α' : LinearMap.ker (relCoboundary X A (m + 1)) :=
          ⟨⟨cochainPullback f (m + 1) α.1.1, hpull_mem⟩, hpull_cocyc⟩
        have hmap : relCohomologyMap f hf (m + 1) (Submodule.Quotient.mk α) =
            Submodule.Quotient.mk α' := rfl
        rw [hmap, relSq_succ_mk, relSq_succ_mk, dif_pos hk, dif_pos hk]
        have hdeg : (m + k) + 1 = (m + 1) + k := by omega
        rw [toRelClass_eq_cast_mk B hdeg, toRelClass_eq_cast_mk A hdeg,
          relCohomologyMap_relCohomologyCast]
        congr 1
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1
        apply Subtype.ext; apply Subtype.ext
        change cochainPullback f ((m + k) + 1)
            (cochainCast hdeg.symm (cochainCast (cupISqDeg hk)
              (cupI (m + 1 - k) (m + 1) (m + 1) α.1.1 α.1.1))) =
          cochainCast hdeg.symm (cochainCast (cupISqDeg hk)
            (cupI (m + 1 - k) (m + 1) (m + 1)
              (cochainPullback f (m + 1) α.1.1) (cochainPullback f (m + 1) α.1.1)))
        rw [cochainPullback_cochainCast, cochainPullback_cochainCast, cupIBasicBundle.natural]
    · rw [relSq_succ_of_gt k B m (by omega), relSq_succ_of_gt k A m (by omega), map_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.RelSqDef

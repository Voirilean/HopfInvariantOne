import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Relative Cup Product and Leibniz Rule for `connectingMap`

Provides:
1. `relCupLeft : H^p(X, A; ℤ₂) → H^q(X; ℤ₂) → H^{p+q}(X, A; ℤ₂)` with `relToAbsMap`
   compatibility and naturality under pair maps.
2. `connectingMap_cupProduct_right`: Leibniz rule `δ(a ⌣ b|_A) = δ(a) ⌣ b` in `H^{p+q+1}(X, A; ℤ₂)`.
3. `relToAbsMap_injective_of_retract`: injectivity of `j^* : H^n(X, A) → H^n(X)` when `A` is a
   retract of `X`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

/-- Degree cast for relative singular cohomology. -/
def relCohomologyCast {X : Type} [TopologicalSpace X] {A : Set X} {m n : ℕ} (h : m = n) :
    RelSingCohomology X A m ≃ₗ[ZMod 2] RelSingCohomology X A n :=
  h ▸ LinearEquiv.refl (ZMod 2) (RelSingCohomology X A m)

lemma relToAbsMap_relCohomologyCast {X : Type} [TopologicalSpace X] {A : Set X}
    {m n : ℕ} (h : m = n) (x : RelSingCohomology X A m) :
    relToAbsMap X A n (relCohomologyCast h x) = cohomologyCast h (relToAbsMap X A m x) := by
  subst h; rfl

lemma relCohomologyMap_relCohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    {m n : ℕ} (h : m = n) (x : RelSingCohomology Y B m) :
    relCohomologyMap f hf n (relCohomologyCast h x) =
      relCohomologyCast h (relCohomologyMap f hf m x) := by
  subst h; rfl

lemma cupCochain_mem_rel {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (φ : SingCochain X p) (hφ : φ ∈ RelSingCochain X A p) (ψ : SingCochain X q) :
    cupCochain p q φ ψ ∈ RelSingCochain X A (p + q) := by
  intro σ hσ
  change φ (σ.comp (frontFaceMap p q)) * ψ (σ.comp (backFaceMap p q)) = 0
  have hfront : Set.range (σ.comp (frontFaceMap p q)) ⊆ A := by
    rintro _ ⟨t, rfl⟩; exact hσ ⟨frontFaceMap p q t, rfl⟩
  rw [hφ _ hfront, zero_mul]

private def relCupCocycle {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ) :
    LinearMap.ker (relCoboundary X A p) →ₗ[ZMod 2]
      LinearMap.ker (coboundary X q) →ₗ[ZMod 2]
        LinearMap.ker (relCoboundary X A (p + q)) where
  toFun φ :=
    { toFun := fun ψ =>
        ⟨⟨cupCochain p q φ.1.1 ψ.1, cupCochain_mem_rel A p q φ.1.1 φ.1.2 ψ.1⟩, by
          apply Subtype.ext
          change coboundary X (p + q) (cupCochain p q φ.1.1 ψ.1) = 0
          have hφ0 : coboundary X p φ.1.1 = 0 := congrArg Subtype.val φ.2
          rw [coboundary_cupCochain, hφ0, ψ.2, LinearMap.map_zero, LinearMap.zero_apply,
            LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext; apply Subtype.ext
        exact LinearMap.map_add (cupCochain p q φ.1.1) ψ₁.1 ψ₂.1
      map_smul' := fun r ψ => by
        apply Subtype.ext; apply Subtype.ext
        exact LinearMap.map_smul (cupCochain p q φ.1.1) r ψ.1 }
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_add (cupCochain p q) φ₁.1.1 φ₂.1.1) ψ.1
  map_smul' r φ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_smul (cupCochain p q) r φ.1.1) ψ.1

private def relToClass {X : Type} [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, LinearMap.ker (relCoboundary X A n) →ₗ[ZMod 2] RelSingCohomology X A n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))

private lemma relCupCocycle_left_coboundary {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (α : RelSingCochain X A p) (ψ : LinearMap.ker (coboundary X q)) :
    relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q (relCoboundaryToKer X A p α) ψ) = 0 := by
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  have hrel := coboundary_cupCochain p q α.1 ψ.1
  rw [ψ.2, LinearMap.map_zero, add_zero] at hrel
  have h2 : cupCochain (p + 1) q (coboundary X p α.1) ψ.1 =
      cochainCast h1.symm (coboundary X (p + q) (cupCochain p q α.1 ψ.1)) := by
    rw [hrel, cochainCast_symm_apply]
  have hzero_cast : ∀ {k n : ℕ} (hn : n + 1 = k) (c : LinearMap.ker (relCoboundary X A (n + 1))),
      c.1 ∈ LinearMap.range (relCoboundary X A n) → relToClass A k (hn ▸ c) = 0 := by
    intro k n hn c hc; subst hn
    rcases hc with ⟨β, hβ⟩
    change Submodule.Quotient.mk c = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨β, Subtype.ext hβ⟩
  let c : LinearMap.ker (relCoboundary X A (p + q + 1)) :=
    ⟨⟨coboundary X (p + q) (cupCochain p q α.1 ψ.1), by
        rw [hrel]
        intro σ hσ
        rw [cochainCast_apply]
        change (coboundary X p α.1) _ * ψ.1 _ = 0
        have hmem : coboundary X p α.1 ∈ RelSingCochain X A (p + 1) := (relCoboundary X A p α).2
        rw [hmem _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨_, rfl⟩), zero_mul]⟩, by
      apply Subtype.ext
      change ((coboundary X (p + q + 1)).comp (coboundary X (p + q))) _ = 0
      rw [coboundary_comp_coboundary]; rfl⟩
  have hceq : (h1.symm ▸ c : LinearMap.ker (relCoboundary X A ((p + 1) + q))) =
      relCupCocycle A (p + 1) q (relCoboundaryToKer X A p α) ψ := by
    have hcast : ∀ {m k : ℕ} (hm : m = k) (z : LinearMap.ker (relCoboundary X A m)),
        (hm ▸ z : LinearMap.ker (relCoboundary X A k)).1.1 = cochainCast hm z.1.1 := by
      intro m k hm z; subst hm; rfl
    apply Subtype.ext; apply Subtype.ext
    rw [hcast]; exact h2.symm
  rw [← hceq]
  exact hzero_cast h1.symm c ⟨⟨cupCochain p q α.1 ψ.1, cupCochain_mem_rel A p q α.1 α.2 ψ.1⟩, rfl⟩

private lemma relCupCocycle_right_coboundary {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (φ : LinearMap.ker (relCoboundary X A p)) (β : SingCochain X q) :
    relToClass A (p + (q + 1)) (relCupCocycle A p (q + 1) φ (coboundaryToKer X q β)) = 0 := by
  have hrel := coboundary_cupCochain p q φ.1.1 β
  have hφ0 : coboundary X p φ.1.1 = 0 := congrArg Subtype.val φ.2
  rw [hφ0, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add] at hrel
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨cupCochain p q φ.1.1 β, cupCochain_mem_rel A p q φ.1.1 φ.1.2 β⟩,
    Subtype.ext (Subtype.ext hrel)⟩

private lemma relCup_left_eq {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (φ₁ φ₂ : LinearMap.ker (relCoboundary X A (p + 1))) (ψ : LinearMap.ker (coboundary X q))
    (h : φ₁ - φ₂ ∈ LinearMap.range (relCoboundaryToKer X A p)) :
    relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q φ₁ ψ) =
      relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q φ₂ ψ) := by
  rcases h with ⟨a, ha⟩
  have hdiff : relCupCocycle A (p + 1) q φ₁ ψ - relCupCocycle A (p + 1) q φ₂ ψ =
      relCupCocycle A (p + 1) q (relCoboundaryToKer X A p a) ψ := by
    apply Subtype.ext; apply Subtype.ext; ext σ
    have hσ := congrFun (congrArg (fun x => x.1.1) ha) (σ.comp (frontFaceMap (p + 1) q))
    change (relCoboundaryToKer X A p a).1.1 _ = φ₁.1.1 _ - φ₂.1.1 _ at hσ
    change φ₁.1.1 _ * ψ.1 _ - φ₂.1.1 _ * ψ.1 _ = (relCoboundaryToKer X A p a).1.1 _ * ψ.1 _
    rw [hσ, sub_mul]
  have h0 : relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q φ₁ ψ) -
      relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q φ₂ ψ) = 0 := by
    rw [← LinearMap.map_sub, hdiff]
    exact relCupCocycle_left_coboundary A p q a ψ
  exact sub_eq_zero.mp h0

private lemma relCup_right_eq {X : Type} [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (φ : LinearMap.ker (relCoboundary X A p)) (ψ₁ ψ₂ : LinearMap.ker (coboundary X (q + 1)))
    (h : ψ₁ - ψ₂ ∈ LinearMap.range (coboundaryToKer X q)) :
    relToClass A (p + (q + 1)) (relCupCocycle A p (q + 1) φ ψ₁) =
      relToClass A (p + (q + 1)) (relCupCocycle A p (q + 1) φ ψ₂) := by
  rcases h with ⟨b, hb⟩
  have hdiff : relCupCocycle A p (q + 1) φ ψ₁ - relCupCocycle A p (q + 1) φ ψ₂ =
      relCupCocycle A p (q + 1) φ (coboundaryToKer X q b) := by
    apply Subtype.ext; apply Subtype.ext; ext σ
    have hσ := congrFun (congrArg Subtype.val hb) (σ.comp (backFaceMap p (q + 1)))
    change (coboundaryToKer X q b).1 _ = ψ₁.1 _ - ψ₂.1 _ at hσ
    change φ.1.1 _ * ψ₁.1 _ - φ.1.1 _ * ψ₂.1 _ = φ.1.1 _ * (coboundaryToKer X q b).1 _
    rw [hσ, mul_sub]
  have h0 : relToClass A (p + (q + 1)) (relCupCocycle A p (q + 1) φ ψ₁) -
      relToClass A (p + (q + 1)) (relCupCocycle A p (q + 1) φ ψ₂) = 0 := by
    rw [← LinearMap.map_sub, hdiff]
    exact relCupCocycle_right_coboundary A p q φ b
  exact sub_eq_zero.mp h0

/-- Relative cup product `H^p(X, A; ℤ₂) × H^q(X; ℤ₂) → H^{p+q}(X, A; ℤ₂)`. -/
def relCupLeft (X : Type) [TopologicalSpace X] (A : Set X) :
    ∀ (p q : ℕ), RelSingCohomology X A p → SingCohomology X q → RelSingCohomology X A (p + q)
  | 0, 0, φ, ψ => relToClass A 0 (relCupCocycle A 0 0 φ ψ)
  | 0, q + 1, φ, β =>
      Quotient.liftOn β (fun ψ => relToClass A (0 + (q + 1)) (relCupCocycle A 0 (q + 1) φ ψ))
        (fun _ _ hψ => relCup_right_eq A 0 q φ _ _
          ((Submodule.Quotient.eq _).mp (Quotient.sound hψ)))
  | p + 1, 0, α, ψ =>
      Quotient.liftOn α (fun φ => relToClass A ((p + 1) + 0) (relCupCocycle A (p + 1) 0 φ ψ))
        (fun _ _ hφ => relCup_left_eq A p 0 _ _ ψ
          ((Submodule.Quotient.eq _).mp (Quotient.sound hφ)))
  | p + 1, q + 1, α, β =>
      Quotient.liftOn₂ α β
        (fun φ ψ => relToClass A ((p + 1) + (q + 1)) (relCupCocycle A (p + 1) (q + 1) φ ψ))
        (fun φ₁ ψ₁ φ₂ ψ₂ hφ hψ =>
          (relCup_left_eq A p (q + 1) φ₁ φ₂ ψ₁
            ((Submodule.Quotient.eq _).mp (Quotient.sound hφ))).trans
          (relCup_right_eq A (p + 1) q φ₂ ψ₁ ψ₂
            ((Submodule.Quotient.eq _).mp (Quotient.sound hψ))))

lemma relToAbsMap_relCupLeft (X : Type) [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (α : RelSingCohomology X A p) (β : SingCohomology X q) :
    relToAbsMap X A (p + q) (relCupLeft X A p q α β) =
      cupProduct p q (relToAbsMap X A p α) β := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => refine Submodule.Quotient.induction_on _ β fun ψ => rfl
  | succ p =>
    cases q with
    | zero => refine Submodule.Quotient.induction_on _ α fun φ => rfl
    | succ q =>
      refine Submodule.Quotient.induction_on _ α fun φ =>
        Submodule.Quotient.induction_on _ β fun ψ => rfl

lemma relCohomologyMap_relCupLeft {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (p q : ℕ)
    (α : RelSingCohomology Y B p) (β : SingCohomology Y q) :
    relCohomologyMap f hf (p + q) (relCupLeft Y B p q α β) =
      relCupLeft X A p q (relCohomologyMap f hf p α) (cohomologyMap f q β) := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => refine Submodule.Quotient.induction_on _ β fun ψ => rfl
  | succ p =>
    cases q with
    | zero => refine Submodule.Quotient.induction_on _ α fun φ => rfl
    | succ q =>
      refine Submodule.Quotient.induction_on _ α fun φ =>
        Submodule.Quotient.induction_on _ β fun ψ => rfl

/-- Leibniz rule for the pair connecting map `δ : H^p(A) → H^{p+1}(X, A)` with a global class
`b ∈ H^q(X)`: `δ(a ⌣ b|_A) = δ(a) ⌣ b` (up to `(p + q) + 1 = (p + 1) + q`). -/
lemma connectingMap_cupProduct_right (X : Type) [TopologicalSpace X] (A : Set X) (p q : ℕ)
    (a : SingCohomology A p) (b : SingCohomology X q) :
    connectingMap X A (p + q) (cupProduct p q a (cohomologyMap (subtypeIncl A) q b)) =
      relCohomologyCast (by omega : (p + 1) + q = (p + q) + 1)
        (relCupLeft X A (p + 1) q (connectingMap X A p a) b) := by
  have hmain : ∀ (φ : LinearMap.ker (coboundary A p)) (ψ : LinearMap.ker (coboundary X q)),
      connectingMap X A (p + q)
          (cupProduct p q (toCohomologyClass p φ)
            (cohomologyMap (subtypeIncl A) q (toCohomologyClass q ψ))) =
        relCohomologyCast (by omega : (p + 1) + q = (p + q) + 1)
          (relCupLeft X A (p + 1) q (connectingMap X A p (toCohomologyClass p φ))
            (toCohomologyClass q ψ)) := by
    intro φ ψ
    let ψA : LinearMap.ker (coboundary A q) :=
      ⟨cochainPullback (subtypeIncl A) q ψ.1, by
        change coboundary A q (cochainPullback (subtypeIncl A) q ψ.1) = 0
        rw [coboundary_pullback, ψ.2, map_zero]⟩
    have hψA : cohomologyMap (subtypeIncl A) q (toCohomologyClass q ψ) = toCohomologyClass q ψA := by
      cases q <;> rfl
    have hcup_cls : cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψA) =
        toCohomologyClass (p + q) ⟨cupCochain p q φ.1 ψA.1, by
          change coboundary A (p + q) (cupCochain p q φ.1 ψA.1) = 0
          rw [coboundary_cupCochain, φ.2, ψA.2, LinearMap.map_zero, LinearMap.zero_apply,
            LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩ := by
      cases p <;> cases q <;> rfl
    rw [hψA, hcup_cls]
    let β : SingCochain X (p + q) := cupCochain p q (extendCochain X A p φ.1) ψ.1
    have hβ_pull : cochainPullback (subtypeIncl A) (p + q) β = cupCochain p q φ.1 ψA.1 := by
      ext τ
      change extendCochain X A p φ.1 (((subtypeIncl A).comp τ).comp (frontFaceMap p q)) *
        ψ.1 (((subtypeIncl A).comp τ).comp (backFaceMap p q)) = _
      have hf : ((subtypeIncl A).comp τ).comp (frontFaceMap p q) =
          (subtypeIncl A).comp (τ.comp (frontFaceMap p q)) := rfl
      rw [hf]
      have h1 := congrFun (pullback_extendCochain X A p φ.1) (τ.comp (frontFaceMap p q))
      exact congrArg (· * _) h1
    have hcob_β : coboundary X (p + q) β =
        cochainCast (by omega : (p + 1) + q = p + (q + 1))
          (cupCochain (p + 1) q (coboundary X p (extendCochain X A p φ.1)) ψ.1) := by
      dsimp only [β]
      rw [coboundary_cupCochain, ψ.2, LinearMap.map_zero, add_zero]
    have hrel_β : coboundary X (p + q) β ∈ RelSingCochain X A ((p + q) + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_pull]
      change coboundary A (p + q) (cupCochain p q φ.1 ψA.1) = 0
      rw [coboundary_cupCochain, φ.2, ψA.2, LinearMap.map_zero, LinearMap.zero_apply,
        LinearEquiv.map_zero, LinearMap.map_zero, add_zero]
    have hcoc_β : relCoboundary X A ((p + q) + 1) ⟨coboundary X (p + q) β, hrel_β⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X ((p + q) + 1)).comp (coboundary X (p + q))) β = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [connectingMap_toCohomologyClass_eq_of_lift X A (p + q) _ β hβ_pull hrel_β hcoc_β]
    have hconn_p : connectingMap X A p (toCohomologyClass p φ) =
        Submodule.Quotient.mk (connectingCocycle X A p φ) := by cases p <;> rfl
    rw [hconn_p]
    have hrelcup_mk : relCupLeft X A (p + 1) q (Submodule.Quotient.mk (connectingCocycle X A p φ))
        (toCohomologyClass q ψ) =
        relToClass A ((p + 1) + q) (relCupCocycle A (p + 1) q (connectingCocycle X A p φ) ψ) := by
      cases q <;> rfl
    rw [hrelcup_mk]
    have hcast_mk : ∀ {m n : ℕ} (h : m = n + 1)
        (z : LinearMap.ker (relCoboundary X A m))
        (w : LinearMap.ker (relCoboundary X A (n + 1))),
        w.1.1 = cochainCast h z.1.1 →
        (Submodule.Quotient.mk w : RelSingCohomology X A (n + 1)) =
          relCohomologyCast h (relToClass A m z) := by
      intro m n h z w hzw
      subst h
      have hzw' : w = z := Subtype.ext (Subtype.ext hzw)
      rw [hzw']; rfl
    exact hcast_mk (by omega) _ _ hcob_β
  cases p with
  | zero =>
    cases q with
    | zero => exact hmain a b
    | succ q => refine Submodule.Quotient.induction_on _ b fun ψ => hmain a ψ
  | succ p =>
    cases q with
    | zero => refine Submodule.Quotient.induction_on _ a fun φ => hmain φ b
    | succ q =>
      refine Submodule.Quotient.induction_on _ a fun φ =>
        Submodule.Quotient.induction_on _ b fun ψ => hmain φ ψ

/-- If `A ⊆ X` is a retract of `X`, then `relToAbsMap X A n : H^n(X, A) → H^n(X)` is injective. -/
lemma relToAbsMap_injective_of_retract {X : Type} [TopologicalSpace X] {A : Set X}
    (r : C(X, A)) (hr : r.comp (subtypeIncl A) = ContinuousMap.id A) (n : ℕ) :
    Function.Injective (relToAbsMap X A n) := by
  cases n with
  | zero => exact relToAbsMap_zero_injective X A
  | succ n =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ LinearMap.range (connectingMap X A n) := by
      rw [range_connectingMap_eq_ker_relToAbsMap]; exact hx
    rcases hmem with ⟨y, rfl⟩
    have hsurj : y ∈ LinearMap.range (cohomologyMap (subtypeIncl A) n) := by
      refine ⟨cohomologyMap r n y, ?_⟩
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hr, cohomologyMap_id, LinearMap.id_apply]
    rw [range_pullback_eq_ker_connectingMap] at hsurj
    exact hsurj

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup

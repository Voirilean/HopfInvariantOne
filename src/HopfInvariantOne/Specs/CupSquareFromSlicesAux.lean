import HopfInvariantOne.Specs.UnitalSliceAux

/-!
# Auxiliary contracts for card `M3H3C2` (relative cup product from unital slices)

Factors `CupSquareFromSlicesBundle` into three independent sub-goals:
* `OpenTriadSmallBundle` (`M3H3C2A`): small-chains isomorphism
  `H^k(X, U ∪ V; ℤ₂) ≃ H^k(C*(X, U) ∩ C*(X, V); ℤ₂)` for open `U, V ⊆ X`.
* `DiskProdCupNonzeroBundle` (`M3H3C2B`): the relative cup product on the disk product
  `(D^n × D^n; D^n × ∂D^n, ∂D^n × D^n)` sends nonzero degree-`n` classes to a nonzero class.
* `HopfTriadLiftBundle` (`M3H3C2C`): open triad neighborhoods `B₁, B₂ ⊆ M_f`, a triad map
  `Φ : (D^n × D^n; D^n × ∂D^n, ∂D^n × D^n) → (M_f; B₁, B₂)`, and relative lifts `u₁, u₂`
  of `u` with injective `H^{2n}(M_f, B₁ ∪ B₂) → H^{2n}(M_f)` and `Φ*(uᵢ) ≠ 0`.
-/

namespace HopfInvariantOne.Specs.CupSquareFromSlicesAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.UnitalSliceAux

universe u v

/-! ### Relative-sum cochains `C*(X, A) ∩ C*(X, B)` and cohomology -/

/-- Mod 2 singular `n`-cochains vanishing on simplices in `A` and on simplices in `B`. -/
def RelSumCochain (X : Type u) [TopologicalSpace X] (A B : Set X) (n : ℕ) :
    Submodule (ZMod 2) (SingCochain X n) where
  carrier := { φ | (∀ σ : SingSimplex X n, Set.range σ ⊆ A → φ σ = 0) ∧
                   (∀ σ : SingSimplex X n, Set.range σ ⊆ B → φ σ = 0) }
  add_mem' hφ hψ := ⟨fun σ hσ => by simp [hφ.1 σ hσ, hψ.1 σ hσ],
                     fun σ hσ => by simp [hφ.2 σ hσ, hψ.2 σ hσ]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' r _ hφ := ⟨fun σ hσ => by simp [hφ.1 σ hσ],
                       fun σ hσ => by simp [hφ.2 σ hσ]⟩

/-- Coboundary operator on `RelSumCochain X A B`. -/
noncomputable def relSumCoboundary (X : Type u) [TopologicalSpace X] (A B : Set X) (n : ℕ) :
    RelSumCochain X A B n →ₗ[ZMod 2] RelSumCochain X A B (n + 1) where
  toFun φ := ⟨coboundary X n φ.1,
    ⟨fun σ hσ => by
      change ∑ i : Fin (n + 2), φ.1 (σ.comp (faceMap i)) = 0
      apply Finset.sum_eq_zero; intro i _
      apply φ.2.1
      rintro _ ⟨x, rfl⟩; exact hσ ⟨faceMap i x, rfl⟩,
     fun σ hσ => by
      change ∑ i : Fin (n + 2), φ.1 (σ.comp (faceMap i)) = 0
      apply Finset.sum_eq_zero; intro i _
      apply φ.2.2
      rintro _ ⟨x, rfl⟩; exact hσ ⟨faceMap i x, rfl⟩⟩⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

theorem relSumCoboundary_comp_relSumCoboundary (X : Type u) [TopologicalSpace X]
    (A B : Set X) (n : ℕ) :
    (relSumCoboundary X A B (n + 1)).comp (relSumCoboundary X A B n) = 0 := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; ext σ
  have h := LinearMap.congr_fun (coboundary_comp_coboundary X n) φ.1
  exact congrFun h σ

noncomputable def relSumCoboundaryToKer (X : Type u) [TopologicalSpace X]
    (A B : Set X) (n : ℕ) :
    RelSumCochain X A B n →ₗ[ZMod 2] LinearMap.ker (relSumCoboundary X A B (n + 1)) where
  toFun φ := ⟨relSumCoboundary X A B n φ, by
    change ((relSumCoboundary X A B (n + 1)).comp (relSumCoboundary X A B n)) φ = 0
    rw [relSumCoboundary_comp_relSumCoboundary]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Cohomology of the cochain subcomplex `C*(X, A) ∩ C*(X, B)`. -/
noncomputable def RelSumCohomology (X : Type u) [TopologicalSpace X] (A B : Set X) :
    ℕ → Type u
  | 0 => LinearMap.ker (relSumCoboundary X A B 0)
  | n + 1 => LinearMap.ker (relSumCoboundary X A B (n + 1)) ⧸
      LinearMap.range (relSumCoboundaryToKer X A B n)

noncomputable instance instAddCommGroupRelSumCohomology (X : Type u) [TopologicalSpace X]
    (A B : Set X) : ∀ n : ℕ, AddCommGroup (RelSumCohomology X A B n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (relSumCoboundary X A B 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (relSumCoboundary X A B (n + 1)) ⧸
        LinearMap.range (relSumCoboundaryToKer X A B n)))

noncomputable instance instModuleRelSumCohomology (X : Type u) [TopologicalSpace X]
    (A B : Set X) : ∀ n : ℕ, Module (ZMod 2) (RelSumCohomology X A B n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (relSumCoboundary X A B 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (relSumCoboundary X A B (n + 1)) ⧸
        LinearMap.range (relSumCoboundaryToKer X A B n)))

noncomputable def toRelSumCohomologyClass (X : Type u) [TopologicalSpace X] (A B : Set X) :
    ∀ n : ℕ, LinearMap.ker (relSumCoboundary X A B n) →ₗ[ZMod 2] RelSumCohomology X A B n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (relSumCoboundaryToKer X A B n))

/-- Canonical map `H^n(X, A ∪ B; ℤ₂) → H^n(C*(X, A) ∩ C*(X, B); ℤ₂)` induced by inclusion. -/
noncomputable def relSumToRelMap (X : Type u) [TopologicalSpace X] (A B : Set X) :
    ∀ n : ℕ, RelSingCohomology X (A ∪ B) n →ₗ[ZMod 2] RelSumCohomology X A B n
  | 0 =>
      { toFun := fun φ =>
          ⟨⟨φ.1.1,
            ⟨fun σ hσ => φ.1.2 σ (hσ.trans Set.subset_union_left),
             fun σ hσ => φ.1.2 σ (hσ.trans Set.subset_union_right)⟩⟩,
           by
            apply Subtype.ext
            change coboundary X 0 φ.1.1 = 0
            have h : relCoboundary X (A ∪ B) 0 φ.1 = 0 := LinearMap.mem_ker.mp φ.2
            exact congrArg Subtype.val h⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer X (A ∪ B) n))
        ((toRelSumCohomologyClass X A B (n + 1)).comp
          ({ toFun := fun φ =>
              ⟨⟨φ.1.1,
                ⟨fun σ hσ => φ.1.2 σ (hσ.trans Set.subset_union_left),
                 fun σ hσ => φ.1.2 σ (hσ.trans Set.subset_union_right)⟩⟩,
               by
                apply Subtype.ext
                change coboundary X (n + 1) φ.1.1 = 0
                have h : relCoboundary X (A ∪ B) (n + 1) φ.1 = 0 := LinearMap.mem_ker.mp φ.2
                exact congrArg Subtype.val h⟩
             map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl } :
            LinearMap.ker (relCoboundary X (A ∪ B) (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relSumCoboundary X A B (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨⟨ψ.1,
            ⟨fun σ hσ => ψ.2 σ (hσ.trans Set.subset_union_left),
             fun σ hσ => ψ.2 σ (hσ.trans Set.subset_union_right)⟩⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; rfl)

/-- Forgetful map `H^n(C*(X, A) ∩ C*(X, B); ℤ₂) → H^n(X; ℤ₂)`. -/
noncomputable def relSumToAbsMap (X : Type u) [TopologicalSpace X] (A B : Set X) :
    ∀ n : ℕ, RelSumCohomology X A B n →ₗ[ZMod 2] SingCohomology X n
  | 0 =>
      { toFun := fun φ => ⟨φ.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relSumCoboundaryToKer X A B n))
        ((toCohomologyClass (n + 1)).comp
          ({ toFun := fun φ => ⟨φ.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (relSumCoboundary X A B (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (coboundary X (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨ψ.1, by apply Subtype.ext; rfl⟩)

theorem relSumToAbsMap_comp_relSumToRelMap (X : Type u) [TopologicalSpace X]
    (A B : Set X) (n : ℕ) (x : RelSingCohomology X (A ∪ B) n) :
    relSumToAbsMap X A B n (relSumToRelMap X A B n x) = relToAbsMap X (A ∪ B) n x := by
  cases n with
  | zero => rfl
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ φ => rfl

/-- Induced pullback `f* : H^n(C*(Y, B₁) ∩ C*(Y, B₂)) → H^n(C*(X, A₁) ∩ C*(X, A₂))`. -/
noncomputable def relSumCohomologyMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (f : C(X, Y)) (h₁ : Set.MapsTo f A₁ B₁) (h₂ : Set.MapsTo f A₂ B₂) :
    ∀ n : ℕ, RelSumCohomology Y B₁ B₂ n →ₗ[ZMod 2] RelSumCohomology X A₁ A₂ n
  | 0 =>
      { toFun := fun φ =>
          ⟨⟨cochainPullback f 0 φ.1.1,
            ⟨fun σ hσ => φ.1.2.1 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₁ (hσ ⟨x, rfl⟩)),
             fun σ hσ => φ.1.2.2 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₂ (hσ ⟨x, rfl⟩))⟩⟩,
           by
            apply Subtype.ext
            change coboundary X 0 (cochainPullback f 0 φ.1.1) = 0
            have h : coboundary Y 0 φ.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
            rw [coboundary_pullback, h, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relSumCoboundaryToKer Y B₁ B₂ n))
        ((toRelSumCohomologyClass X A₁ A₂ (n + 1)).comp
          ({ toFun := fun φ =>
              ⟨⟨cochainPullback f (n + 1) φ.1.1,
                ⟨fun σ hσ => φ.1.2.1 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₁ (hσ ⟨x, rfl⟩)),
                 fun σ hσ => φ.1.2.2 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₂ (hσ ⟨x, rfl⟩))⟩⟩,
               by
                apply Subtype.ext
                change coboundary X (n + 1) (cochainPullback f (n + 1) φ.1.1) = 0
                have h : coboundary Y (n + 1) φ.1.1 = 0 :=
                  congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
                rw [coboundary_pullback, h, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl } :
            LinearMap.ker (relSumCoboundary Y B₁ B₂ (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relSumCoboundary X A₁ A₂ (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨⟨cochainPullback f n ψ.1,
            ⟨fun σ hσ => ψ.2.1 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₁ (hσ ⟨x, rfl⟩)),
             fun σ hσ => ψ.2.2 (f.comp σ) (by rintro _ ⟨x, rfl⟩; exact h₂ (hσ ⟨x, rfl⟩))⟩⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; ext σ
          exact congrFun (coboundary_pullback f n ψ.1) σ)

/-! ### Relative cup product `H^{p+1}(X, A) × H^{q+1}(X, B) → H^{(p+1)+(q+1)}(C*(X,A) ∩ C*(X,B))` -/

noncomputable def relCupCochain {X : Type u} [TopologicalSpace X] {A B : Set X} (p q : ℕ) :
    RelSingCochain X A p →ₗ[ZMod 2] RelSingCochain X B q →ₗ[ZMod 2]
      RelSumCochain X A B (p + q) where
  toFun φ :=
    { toFun := fun ψ => ⟨cupCochain p q φ.1 ψ.1,
        ⟨fun σ hσ => by
          have hfront : φ.1 (σ.comp (frontFaceMap p q)) = 0 :=
            φ.2 _ (by rintro _ ⟨x, rfl⟩; exact hσ ⟨frontFaceMap p q x, rfl⟩)
          change φ.1 (σ.comp (frontFaceMap p q)) * ψ.1 (σ.comp (backFaceMap p q)) = 0
          rw [hfront, zero_mul],
         fun σ hσ => by
          have hback : ψ.1 (σ.comp (backFaceMap p q)) = 0 :=
            ψ.2 _ (by rintro _ ⟨x, rfl⟩; exact hσ ⟨backFaceMap p q x, rfl⟩)
          change φ.1 (σ.comp (frontFaceMap p q)) * ψ.1 (σ.comp (backFaceMap p q)) = 0
          rw [hback, mul_zero]⟩⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext; exact LinearMap.map_add (cupCochain p q φ.1) ψ₁.1 ψ₂.1
      map_smul' := fun r ψ => by
        apply Subtype.ext; exact LinearMap.map_smul (cupCochain p q φ.1) r ψ.1 }
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_add (cupCochain p q) φ₁.1 φ₂.1) ψ.1
  map_smul' r φ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_smul (cupCochain p q) r φ.1) ψ.1

private noncomputable def relCupCocycle {X : Type u} [TopologicalSpace X] {A B : Set X}
    (p q : ℕ) :
    LinearMap.ker (relCoboundary X A p) →ₗ[ZMod 2]
      LinearMap.ker (relCoboundary X B q) →ₗ[ZMod 2]
        LinearMap.ker (relSumCoboundary X A B (p + q)) where
  toFun φ :=
    { toFun := fun ψ => ⟨relCupCochain p q φ.1 ψ.1, by
        apply Subtype.ext
        change coboundary X (p + q) (cupCochain p q φ.1.1 ψ.1.1) = 0
        have hφ : coboundary X p φ.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
        have hψ : coboundary X q ψ.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ψ.2)
        rw [coboundary_cupCochain, hφ, hψ, LinearMap.map_zero, LinearMap.zero_apply,
          LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext; exact LinearMap.map_add (relCupCochain p q φ.1) ψ₁.1 ψ₂.1
      map_smul' := fun r ψ => by
        apply Subtype.ext; exact LinearMap.map_smul (relCupCochain p q φ.1) r ψ.1 }
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_add (relCupCochain p q) φ₁.1 φ₂.1) ψ.1
  map_smul' r φ := by
    apply LinearMap.ext; intro ψ; apply Subtype.ext
    exact LinearMap.congr_fun (LinearMap.map_smul (relCupCochain p q) r φ.1) ψ.1

private lemma toRelSumCohomologyClass_eq_zero_of_cast {X : Type u} [TopologicalSpace X]
    {A B : Set X} {k n : ℕ} (hn : n + 1 = k)
    (c : LinearMap.ker (relSumCoboundary X A B (n + 1)))
    (hc : c.1 ∈ LinearMap.range (relSumCoboundary X A B n)) :
    toRelSumCohomologyClass X A B k (hn ▸ c) = 0 := by
  subst hn
  rcases hc with ⟨β, hβ⟩
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨β, Subtype.ext hβ⟩

private lemma relCupCocycle_left_coboundary {X : Type u} [TopologicalSpace X] {A B : Set X}
    (p q : ℕ) (α : RelSingCochain X A p) (ψ : LinearMap.ker (relCoboundary X B q)) :
    toRelSumCohomologyClass X A B ((p + 1) + q)
      (relCupCocycle (p + 1) q (relCoboundaryToKer X A p α) ψ) = 0 := by
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  have hψ : coboundary X q ψ.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ψ.2)
  have hrel := coboundary_cupCochain p q α.1 ψ.1.1
  rw [hψ, LinearMap.map_zero, add_zero] at hrel
  have h2 : cupCochain (p + 1) q (coboundary X p α.1) ψ.1.1 =
      cochainCast h1.symm (coboundary X (p + q) (cupCochain p q α.1 ψ.1.1)) := by
    rw [hrel, cochainCast_symm_apply]
  have hcast_eq : ∀ {m k : ℕ} (hm : m = k) (z : LinearMap.ker (relSumCoboundary X A B m)),
      (hm ▸ z : LinearMap.ker (relSumCoboundary X A B k)).1.1 = cochainCast hm z.1.1 := by
    intro m k hm z; subst hm; rfl
  let c : LinearMap.ker (relSumCoboundary X A B (p + q + 1)) :=
    ⟨relSumCoboundary X A B (p + q) (relCupCochain p q α ψ.1), by
      change ((relSumCoboundary X A B (p + q + 1)).comp (relSumCoboundary X A B (p + q))) _ = 0
      rw [relSumCoboundary_comp_relSumCoboundary]; rfl⟩
  have hceq : (h1.symm ▸ c : LinearMap.ker (relSumCoboundary X A B ((p + 1) + q))) =
      relCupCocycle (p + 1) q (relCoboundaryToKer X A p α) ψ := by
    apply Subtype.ext; apply Subtype.ext
    rw [hcast_eq]
    exact h2.symm
  rw [← hceq]
  exact toRelSumCohomologyClass_eq_zero_of_cast h1.symm c ⟨relCupCochain p q α ψ.1, rfl⟩

private lemma relCupCocycle_right_coboundary {X : Type u} [TopologicalSpace X] {A B : Set X}
    (p q : ℕ) (φ : LinearMap.ker (relCoboundary X A p)) (β : RelSingCochain X B q) :
    toRelSumCohomologyClass X A B (p + (q + 1))
      (relCupCocycle p (q + 1) φ (relCoboundaryToKer X B q β)) = 0 := by
  have hφ : coboundary X p φ.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
  have hrel := coboundary_cupCochain p q φ.1.1 β.1
  rw [hφ, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add] at hrel
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨relCupCochain p q φ.1 β, Subtype.ext (Subtype.ext hrel)⟩

private noncomputable def relCupToSumSuccRight {X : Type u} [TopologicalSpace X]
    {A B : Set X} (p q : ℕ) (φ : LinearMap.ker (relCoboundary X A (p + 1))) :
    RelSingCohomology X B (q + 1) →ₗ[ZMod 2] RelSumCohomology X A B ((p + 1) + (q + 1)) :=
  Submodule.liftQ (LinearMap.range (relCoboundaryToKer X B q))
    ((toRelSumCohomologyClass X A B ((p + 1) + (q + 1))).comp
      (relCupCocycle (p + 1) (q + 1) φ))
    (by
      rintro y ⟨β, rfl⟩
      exact relCupCocycle_right_coboundary (p + 1) q φ β)

private lemma relCupToSumSuccRight_mk {X : Type u} [TopologicalSpace X] {A B : Set X}
    (p q : ℕ) (φ : LinearMap.ker (relCoboundary X A (p + 1)))
    (ψ : LinearMap.ker (relCoboundary X B (q + 1))) :
    relCupToSumSuccRight p q φ (Submodule.Quotient.mk ψ) =
      toRelSumCohomologyClass X A B ((p + 1) + (q + 1))
        (relCupCocycle (p + 1) (q + 1) φ ψ) := rfl

/-- Relative cup product `H^{p+1}(X, A; ℤ₂) × H^{q+1}(X, B; ℤ₂) → H^{(p+1)+(q+1)}(C*(X,A) ∩ C*(X,B))`. -/
noncomputable def relCupToSumSucc {X : Type u} [TopologicalSpace X] {A B : Set X} (p q : ℕ) :
    RelSingCohomology X A (p + 1) →ₗ[ZMod 2]
      RelSingCohomology X B (q + 1) →ₗ[ZMod 2]
        RelSumCohomology X A B ((p + 1) + (q + 1)) :=
  Submodule.liftQ (LinearMap.range (relCoboundaryToKer X A p))
    { toFun := relCupToSumSuccRight p q
      map_add' := fun φ₁ φ₂ => by
        apply LinearMap.ext; intro y
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          simp only [LinearMap.add_apply, relCupToSumSuccRight_mk, map_add]
      map_smul' := fun r φ => by
        apply LinearMap.ext; intro y
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          simp only [LinearMap.smul_apply, RingHom.id_apply, relCupToSumSuccRight_mk, map_smul] }
    (by
      rintro x ⟨α, rfl⟩
      apply LinearMap.ext; intro y
      induction y using Submodule.Quotient.induction_on with
      | _ ψ =>
        exact relCupCocycle_left_coboundary p (q + 1) α ψ)

theorem relSumToAbsMap_relCupToSumSucc {X : Type u} [TopologicalSpace X] {A B : Set X}
    (p q : ℕ) (x : RelSingCohomology X A (p + 1)) (y : RelSingCohomology X B (q + 1)) :
    relSumToAbsMap X A B ((p + 1) + (q + 1)) (relCupToSumSucc p q x y) =
      cupProduct (p + 1) (q + 1) (relToAbsMap X A (p + 1) x) (relToAbsMap X B (q + 1) y) := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ => rfl

theorem relSumCohomologyMap_relCupToSumSucc {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (f : C(X, Y)) (h₁ : Set.MapsTo f A₁ B₁) (h₂ : Set.MapsTo f A₂ B₂)
    (p q : ℕ) (x : RelSingCohomology Y B₁ (p + 1)) (y : RelSingCohomology Y B₂ (q + 1)) :
    relSumCohomologyMap f h₁ h₂ ((p + 1) + (q + 1)) (relCupToSumSucc p q x y) =
      relCupToSumSucc p q (relCohomologyMap f h₁ (p + 1) x) (relCohomologyMap f h₂ (q + 1) y) := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ => rfl

/-! ### Disk-product boundary faces and child `Prop`-bundles -/

/-- The right boundary face `D^n × ∂D^n ⊆ D^n × D^n`. -/
def diskProdRightBdry (n : ℕ) : Set (ClosedBall n × ClosedBall n) :=
  { p | p.2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 }

/-- The left boundary face `∂D^n × D^n ⊆ D^n × D^n`. -/
def diskProdLeftBdry (n : ℕ) : Set (ClosedBall n × ClosedBall n) :=
  { p | p.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 }

/-- Sub-goal 1 (`M3H3C2A`): for open `U, V ⊆ X`, the inclusion `C*(X, U ∪ V) ↪ C*(X, U) ∩ C*(X, V)`
induces an isomorphism in cohomology. -/
structure OpenTriadSmallBundle : Prop where
  bijective_relSumToRel :
    ∀ (X : Type) [TopologicalSpace X] (U V : Set X),
      IsOpen U → IsOpen V → ∀ k : ℕ,
        Function.Bijective (relSumToRelMap X U V k)

/-- Sub-goal 2 (`M3H3C2B`): the relative cup product on `(D^n × D^n; D^n × ∂D^n, ∂D^n × D^n)`
sends any pair of nonzero degree-`n` classes to a nonzero class. -/
structure DiskProdCupNonzeroBundle : Prop where
  cup_nonzero :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (α : RelSingCohomology (ClosedBall (m + 1) × ClosedBall (m + 1))
            (diskProdRightBdry (m + 1)) (m + 1))
        (β : RelSingCohomology (ClosedBall (m + 1) × ClosedBall (m + 1))
            (diskProdLeftBdry (m + 1)) (m + 1)),
        α ≠ 0 → β ≠ 0 → relCupToSumSucc m m α β ≠ 0

/-- Sub-goal 3 (`M3H3C2C`): open triad neighborhoods `B₁, B₂ ⊆ M_f`, a triad map
`Φ : (D^n × D^n; D^n × ∂D^n, ∂D^n × D^n) → (M_f; B₁, B₂)`, and relative lifts `u₁, u₂` of `u`. -/
structure HopfTriadLiftBundle : Prop where
  exists_triad :
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (μ : ContinuousProductWithUnit (Sphere ((m + 1) - 1)))
      (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1))),
      IsHopfConstruction (m + 1) μ f →
      UnitalSliceModel (m + 1) (by omega) μ f →
      ∀ (u : SingCohomology (MappingCone f) (m + 1)),
        RestrictsToBottomCell (m + 1) f u →
        ∃ (B₁ B₂ : Set (MappingCone f))
          (Φ : C(ClosedBall (m + 1) × ClosedBall (m + 1), MappingCone f))
          (h₁ : Set.MapsTo Φ (diskProdRightBdry (m + 1)) B₁)
          (h₂ : Set.MapsTo Φ (diskProdLeftBdry (m + 1)) B₂)
          (u₁ : RelSingCohomology (MappingCone f) B₁ (m + 1))
          (u₂ : RelSingCohomology (MappingCone f) B₂ (m + 1)),
          IsOpen B₁ ∧ IsOpen B₂ ∧
          relToAbsMap (MappingCone f) B₁ (m + 1) u₁ = u ∧
          relToAbsMap (MappingCone f) B₂ (m + 1) u₂ = u ∧
          Function.Injective (relToAbsMap (MappingCone f) (B₁ ∪ B₂) ((m + 1) + (m + 1))) ∧
          relCohomologyMap Φ h₁ (m + 1) u₁ ≠ 0 ∧
          relCohomologyMap Φ h₂ (m + 1) u₂ ≠ 0

end HopfInvariantOne.Specs.CupSquareFromSlicesAux

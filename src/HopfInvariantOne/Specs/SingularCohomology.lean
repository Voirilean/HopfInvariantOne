import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Mod 2 Singular Cohomology Ring Specifications

Strict formalization of mod 2 singular cochains `C*(X; ℤ₂)`, coboundary `δ`,
singular cohomology `H*(X; ℤ₂)`, relative singular cohomology `H*(X, A; ℤ₂)`,
and the Alexander–Whitney cup product `⌣`, built directly on Mathlib's
standard topological simplex `SimplexCategory.toTopObj`.

Matches the standard singular cohomology convention in
J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics, Vol. 72, No. 1 (1960), §1.1 (p. 20, citing [15]).
-/

namespace HopfInvariantOne.Specs.SingularCohomology

open CategoryTheory

universe u v

/-- The standard topological `n`-simplex `Δⁿ` from Mathlib's `SimplexCategory.toTopObj`. -/
abbrev StdSimplex (n : ℕ) : Type :=
  SimplexCategory.toTopObj (SimplexCategory.mk n)

/-- A singular `n`-simplex in `X` is a continuous map `Δⁿ → X`. -/
abbrev SingSimplex (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(StdSimplex n, X)

/-- The `i`-th face inclusion `Δⁿ → Δ^{n+1}`. -/
noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(StdSimplex n, StdSimplex (n + 1)) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

/-- The front `p`-face morphism `[p] → [p + q]` in `SimplexCategory`. -/
def frontSimplexHom (p q : ℕ) : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + q) :=
  SimplexCategory.mkHom ⟨fun i : Fin (p + 1) => ⟨i.1, by omega⟩, fun _ _ h => h⟩

/-- The back `q`-face morphism `[q] → [p + q]` in `SimplexCategory`. -/
def backSimplexHom (p q : ℕ) : SimplexCategory.mk q ⟶ SimplexCategory.mk (p + q) :=
  SimplexCategory.mkHom ⟨fun j : Fin (q + 1) => ⟨p + j.1, by omega⟩,
    fun _ _ h => Nat.add_le_add_left h p⟩

/-- The front `p`-face inclusion `Δ^p → Δ^{p+q}`. -/
noncomputable def frontFaceMap (p q : ℕ) : C(StdSimplex p, StdSimplex (p + q)) :=
  SimplexCategory.toTop.map (frontSimplexHom p q)

/-- The back `q`-face inclusion `Δ^q → Δ^{p+q}`. -/
noncomputable def backFaceMap (p q : ℕ) : C(StdSimplex q, StdSimplex (p + q)) :=
  SimplexCategory.toTop.map (backSimplexHom p q)

/-- Mod 2 singular `n`-cochains `C^n(X; ℤ₂) = Hom(Sing_n(X), ℤ₂)`. -/
abbrev SingCochain (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  SingSimplex X n → ZMod 2

/-- Cast a singular cochain along a degree equality `m = n`. -/
def cochainCast {X : Type u} [TopologicalSpace X] {m n : ℕ} (h : m = n) :
    SingCochain X m ≃ₗ[ZMod 2] SingCochain X n :=
  h ▸ LinearEquiv.refl (ZMod 2) (SingCochain X m)

theorem cochainCast_symm_apply {X : Type u} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : SingCochain X m) :
    cochainCast h.symm (cochainCast h φ) = φ := by
  subst h; rfl

theorem cochainCast_apply {X : Type u} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : SingCochain X m) (σ : SingSimplex X n) :
    cochainCast h φ σ =
      φ (σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)))) := by
  subst h
  simp only [cochainCast, LinearEquiv.refl_apply, eqToHom_refl]
  rw [SimplexCategory.toTop.map_id]
  rfl

/-- Pullback of singular cochains along a continuous map `f : X → Y`. -/
def cochainPullback {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingCochain Y n →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := φ (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The mod 2 singular coboundary operator `δ^n : C^n(X; ℤ₂) → C^{n+1}(X; ℤ₂)`. -/
noncomputable def coboundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingCochain X n →ₗ[ZMod 2] SingCochain X (n + 1) where
  toFun φ σ := ∑ i : Fin (n + 2), φ (σ.comp (faceMap i))
  map_add' φ ψ := by
    ext σ
    simp [Finset.sum_add_distrib]
  map_smul' r φ := by
    ext σ
    simp [Finset.mul_sum]

theorem coboundary_pullback {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : SingCochain Y n) :
    coboundary X n (cochainPullback f n φ) = cochainPullback f (n + 1) (coboundary Y n φ) := by
  ext σ
  simp [coboundary, cochainPullback, ContinuousMap.comp_assoc]

theorem faceMap_comp_faceMap {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    (faceMap j.succ).comp (faceMap i) = (faceMap i.castSucc).comp (faceMap j) := by
  change (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.δ j.succ)) =
    (SimplexCategory.toTop.map (SimplexCategory.δ j) ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i.castSucc))
  rw [← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_δ hij]

/-- Fundamental identity `δ^{n+1} ∘ δ^n = 0` on mod 2 singular cochains. -/
theorem coboundary_comp_coboundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (coboundary X (n + 1)).comp (coboundary X n) = 0 := by
  ext φ σ
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, coboundary,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), φ ((σ.comp (faceMap j)).comp (faceMap i))) =
      ∑ p : Fin (n + 3) × Fin (n + 2), φ (σ.comp ((faceMap p.1).comp (faceMap p.2))) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)]
  have heq :
      (∑ p ∈ S₁, φ (σ.comp ((faceMap p.1).comp (faceMap p.2)))) =
      (∑ p ∈ S₂, φ (σ.comp ((faceMap p.1).comp (faceMap p.2)))) := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        intro h0
        have hlt := (Finset.mem_filter.mp hp).2
        rw [h0] at hlt
        simp at hlt)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.coe_castSucc, Fin.coe_pred]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq_pair
      have h1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
      rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
      ext
      · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
    · intro q hq
      have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_succ]
        omega
      · ext <;> simp
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
      let j : Fin (n + 2) := p.1.pred hpne
      have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
      have hij : p.2 ≤ j := by
        show p.2.1 ≤ p.1.1 - 1
        omega
      have hface := faceMap_comp_faceMap hij
      rw [hj] at hface
      rw [hface]
  rw [heq]
  exact CharTwo.add_self_eq_zero _

/-- The coboundary map restricted into the submodule of `(n+1)`-cocycles. -/
noncomputable def coboundaryToKer (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingCochain X n →ₗ[ZMod 2] LinearMap.ker (coboundary X (n + 1)) where
  toFun φ := ⟨coboundary X n φ, by
    change ((coboundary X (n + 1)).comp (coboundary X n)) φ = 0
    rw [coboundary_comp_coboundary]; rfl⟩
  map_add' φ ψ := by apply Subtype.ext; simp
  map_smul' r φ := by apply Subtype.ext; simp

/-- The `n`-th mod 2 singular cohomology group `H^n(X; ℤ₂)`. -/
noncomputable def SingCohomology (X : Type u) [TopologicalSpace X] : ℕ → Type u
  | 0 => LinearMap.ker (coboundary X 0)
  | n + 1 => LinearMap.ker (coboundary X (n + 1)) ⧸ LinearMap.range (coboundaryToKer X n)

noncomputable instance instAddCommGroupSingCohomology (X : Type u) [TopologicalSpace X] :
    ∀ n : ℕ, AddCommGroup (SingCohomology X n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (coboundary X 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (coboundary X (n + 1)) ⧸ LinearMap.range (coboundaryToKer X n)))

noncomputable instance instModuleSingCohomology (X : Type u) [TopologicalSpace X] :
    ∀ n : ℕ, Module (ZMod 2) (SingCohomology X n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (coboundary X 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (coboundary X (n + 1)) ⧸ LinearMap.range (coboundaryToKer X n)))

/-- Cast a singular cohomology class along a degree equality `m = n`. -/
noncomputable def cohomologyCast {X : Type u} [TopologicalSpace X] {m n : ℕ} (h : m = n) :
    SingCohomology X m ≃ₗ[ZMod 2] SingCohomology X n :=
  h ▸ LinearEquiv.refl (ZMod 2) (SingCohomology X m)

/-- Quotient projection sending a cocycle to its cohomology class. -/
noncomputable def toCohomologyClass {X : Type u} [TopologicalSpace X] :
    ∀ n : ℕ, LinearMap.ker (coboundary X n) →ₗ[ZMod 2] SingCohomology X n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (coboundaryToKer X n))

/-- Induced homomorphism `f* : H^n(Y; ℤ₂) → H^n(X; ℤ₂)` for a continuous map `f : X → Y`. -/
noncomputable def cohomologyMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ∀ n : ℕ, SingCohomology Y n →ₗ[ZMod 2] SingCohomology X n
  | 0 =>
      { toFun := fun φ => ⟨cochainPullback f 0 φ.1, by
          change coboundary X 0 (cochainPullback f 0 φ.1) = 0
          rw [coboundary_pullback, φ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; ext σ; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext σ; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer Y n))
        ((toCohomologyClass (n + 1)).comp
          ({ toFun := fun φ => ⟨cochainPullback f (n + 1) φ.1, by
              change coboundary X (n + 1) (cochainPullback f (n + 1) φ.1) = 0
              rw [coboundary_pullback, φ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; ext σ; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; ext σ; rfl } :
            LinearMap.ker (coboundary Y (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (coboundary X (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨cochainPullback f n ψ, ?_⟩
          apply Subtype.ext; ext σ
          exact congrFun (coboundary_pullback f n ψ) σ)

/-- The unit class `1 ∈ H^0(X; ℤ₂)`, represented by the constant `1` 0-cochain. -/
noncomputable def cohomologyOne (X : Type u) [TopologicalSpace X] : SingCohomology X 0 :=
  ⟨fun _ => (1 : ZMod 2), by
    ext σ
    change ∑ _ : Fin 2, (1 : ZMod 2) = 0
    rw [Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero 1⟩

/-! ### Alexander–Whitney Cup Product -/

/-- Chain-level Alexander–Whitney cup product `C^p(X; ℤ₂) × C^q(X; ℤ₂) → C^{p+q}(X; ℤ₂)`. -/
noncomputable def cupCochain {X : Type u} [TopologicalSpace X] (p q : ℕ) :
    SingCochain X p →ₗ[ZMod 2] SingCochain X q →ₗ[ZMod 2] SingCochain X (p + q) where
  toFun φ :=
    { toFun := fun ψ σ => φ (σ.comp (frontFaceMap p q)) * ψ (σ.comp (backFaceMap p q))
      map_add' := fun ψ₁ ψ₂ => by ext σ; simp [mul_add]
      map_smul' := fun r ψ => by ext σ; simp; ring }
  map_add' φ₁ φ₂ := by ext ψ σ; simp [add_mul]
  map_smul' r φ := by ext ψ σ; simp; ring

private lemma eqToHom_simplex_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.1 := by
  subst h; rfl

private lemma succAboveOrderEmb_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    ((Fin.succAboveOrderEmb p).toOrderHom x : ℕ) = if x.1 < p.1 then x.1 else x.1 + 1 := by
  change (p.succAbove x : ℕ) = _
  by_cases h : x.1 < p.1
  · have hlt : x.castSucc < p := h
    rw [Fin.succAbove_of_castSucc_lt p x hlt, if_pos h]
    rfl
  · have hle : p ≤ x.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc p x hle, if_neg h]
    rfl

private lemma frontSimplexHom_val (p q : ℕ) (x : Fin (p + 1)) :
    ((frontSimplexHom p q).toOrderHom x : ℕ) = x.1 := rfl

private lemma backSimplexHom_val (p q : ℕ) (x : Fin (q + 1)) :
    ((backSimplexHom p q).toOrderHom x : ℕ) = p + x.1 := rfl

private lemma delta_val {n : ℕ} (p : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ p).toOrderHom x : ℕ) = if x.1 < p.1 then x.1 else x.1 + 1 :=
  succAboveOrderEmb_val p x

private lemma simplexHom_front_δ_le {p q : ℕ} (i : Fin (p + 2)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      SimplexCategory.δ i ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val (by omega : (p + 1) + q = p + (q + 1)),
    frontSimplexHom_val (p + 1) q ((SimplexCategory.δ i).toOrderHom x),
    delta_val, delta_val, frontSimplexHom_val p q x]

private lemma simplexHom_back_δ_le {p q : ℕ} (i : Fin (p + 1)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  have hi : i.1 < p + 1 := i.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val (by omega : (p + 1) + q = p + (q + 1)),
    backSimplexHom_val (p + 1) q, delta_val, backSimplexHom_val p q]
  dsimp only
  split_ifs <;> omega

private lemma simplexHom_front_δ_ge {p q : ℕ} (j : Fin (q + 1)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨p + 1 + j.1, by omega⟩ =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [delta_val, frontSimplexHom_val p q, frontSimplexHom_val p (q + 1)]
  dsimp only
  split_ifs <;> omega

private lemma simplexHom_back_δ_ge {p q : ℕ} (j : Fin (q + 2)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨p + j.1, by omega⟩ =
      SimplexCategory.δ j ≫ backSimplexHom p (q + 1) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [backSimplexHom_val p (q + 1), delta_val, backSimplexHom_val p q, delta_val]
  dsimp only
  split_ifs <;> omega

private lemma simplexHom_front_last {p q : ℕ} :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val (by omega : (p + 1) + q = p + (q + 1)),
    frontSimplexHom_val (p + 1) q, delta_val, frontSimplexHom_val p (q + 1)]
  simp only [Fin.val_last]
  split_ifs <;> omega

private lemma simplexHom_back_zero {p q : ℕ} :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ backSimplexHom p (q + 1) =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val (by omega : (p + 1) + q = p + (q + 1)),
    backSimplexHom_val (p + 1) q x,
    backSimplexHom_val p (q + 1) ((SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom x),
    delta_val]
  simp only [Fin.val_zero]
  split_ifs <;> omega

/-- Leibniz rule for the mod 2 Alexander–Whitney cup product:
`δ(φ ⌣ ψ) = (δ φ) ⌣ ψ + φ ⌣ (δ ψ)` (up to `(p + 1) + q = p + (q + 1)`). -/
theorem coboundary_cupCochain {X : Type u} [TopologicalSpace X] (p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    coboundary X (p + q) (cupCochain p q φ ψ) =
      cochainCast (by omega : (p + 1) + q = p + (q + 1))
        (cupCochain (p + 1) q (coboundary X p φ) ψ) +
      cupCochain p (q + 1) φ (coboundary X q ψ) := by
  ext σ
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  simp only [Pi.add_apply, coboundary, cupCochain, LinearMap.coe_mk, AddHom.coe_mk,
    cochainCast_apply]
  let e := SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h1))
  let F : Fin (p + q + 2) → ZMod 2 := fun k =>
    φ ((σ.comp (faceMap k)).comp (frontFaceMap p q)) *
      ψ ((σ.comp (faceMap k)).comp (backFaceMap p q))
  have hlhs :
      (∑ k : Fin (p + q + 2), F k) =
      (∑ i : Fin (p + 1), F ⟨i.1, by omega⟩) +
      (∑ j : Fin (q + 1), F ⟨p + 1 + j.1, by omega⟩) := by
    have hsplit := Fin.sum_univ_add (a := p + 1) (b := q + 1)
      (fun k : Fin ((p + 1) + (q + 1)) => F ⟨k.1, by omega⟩)
    have hreindex : (∑ k : Fin (p + q + 2), F k) =
        ∑ k : Fin ((p + 1) + (q + 1)), F ⟨k.1, by omega⟩ := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ ?_
      intro k; rfl
    rw [hreindex, hsplit]
    rfl
  have htermL : ∀ i : Fin (p + 1),
      F ⟨i.1, by omega⟩ =
        φ (((σ.comp e).comp (frontFaceMap (p + 1) q)).comp (faceMap i.castSucc)) *
        ψ ((σ.comp e).comp (backFaceMap (p + 1) q)) := by
    intro i
    dsimp only [F]
    congr 1
    · congr 1
      have hf := congrArg SimplexCategory.toTop.map
        (simplexHom_front_δ_le (p := p) (q := q) i.castSucc)
      simp only [Functor.map_comp, Fin.coe_castSucc] at hf
      change σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) =
        σ.comp ((SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) ≫
          SimplexCategory.toTop.map _)
      rw [hf, Category.assoc]
    · congr 1
      have hb := congrArg SimplexCategory.toTop.map (simplexHom_back_δ_le (p := p) (q := q) i)
      simp only [Functor.map_comp] at hb
      change σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) =
        σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _)
      rw [hb]
  have htermR : ∀ j : Fin (q + 1),
      F ⟨p + 1 + j.1, by omega⟩ =
        φ (σ.comp (frontFaceMap p (q + 1))) *
        ψ ((σ.comp (backFaceMap p (q + 1))).comp (faceMap j.succ)) := by
    intro j
    dsimp only [F]
    congr 1
    · congr 1
      have hf := congrArg SimplexCategory.toTop.map (simplexHom_front_δ_ge (p := p) (q := q) j)
      simp only [Functor.map_comp] at hf
      change σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) =
        σ.comp (SimplexCategory.toTop.map _)
      rw [hf]
    · congr 1
      have hb := congrArg SimplexCategory.toTop.map
        (simplexHom_back_δ_ge (p := p) (q := q) j.succ)
      simp only [Functor.map_comp] at hb
      change σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) =
        σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _)
      have hidx : (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) = ⟨p + j.succ.1, by omega⟩ := by
        ext; simp [Fin.val_succ]; omega
      rw [hidx, hb]
  have hmid :
      φ (((σ.comp e).comp (frontFaceMap (p + 1) q)).comp (faceMap (Fin.last (p + 1)))) *
        ψ ((σ.comp e).comp (backFaceMap (p + 1) q)) =
      φ (σ.comp (frontFaceMap p (q + 1))) *
        ψ ((σ.comp (backFaceMap p (q + 1))).comp (faceMap (0 : Fin (q + 2)))) := by
    congr 1
    · congr 1
      have hf := congrArg SimplexCategory.toTop.map (simplexHom_front_last (p := p) (q := q))
      simp only [Functor.map_comp] at hf
      change σ.comp ((SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) ≫
        SimplexCategory.toTop.map _) = σ.comp (SimplexCategory.toTop.map _)
      rw [Category.assoc, hf]
    · congr 1
      have hb := congrArg SimplexCategory.toTop.map (simplexHom_back_zero (p := p) (q := q))
      simp only [Functor.map_comp] at hb
      change σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _) =
        σ.comp (SimplexCategory.toTop.map _ ≫ SimplexCategory.toTop.map _)
      rw [hb]
  let Lsum : ZMod 2 := ∑ i : Fin (p + 1),
    φ (((σ.comp e).comp (frontFaceMap (p + 1) q)).comp (faceMap i.castSucc)) *
      ψ ((σ.comp e).comp (backFaceMap (p + 1) q))
  let Rsum : ZMod 2 := ∑ j : Fin (q + 1),
    φ (σ.comp (frontFaceMap p (q + 1))) *
      ψ ((σ.comp (backFaceMap p (q + 1))).comp (faceMap j.succ))
  let M : ZMod 2 :=
    φ (σ.comp (frontFaceMap p (q + 1))) *
      ψ ((σ.comp (backFaceMap p (q + 1))).comp (faceMap (0 : Fin (q + 2))))
  have hL_eq : (∑ k : Fin (p + q + 2), F k) = Lsum + Rsum := by
    rw [hlhs]; simp_rw [htermL, htermR]; rfl
  have hR_eq :
      (∑ i : Fin (p + 2),
        φ (((σ.comp e).comp (frontFaceMap (p + 1) q)).comp (faceMap i))) *
        ψ ((σ.comp e).comp (backFaceMap (p + 1) q)) +
      φ (σ.comp (frontFaceMap p (q + 1))) *
        (∑ j : Fin (q + 2),
          ψ ((σ.comp (backFaceMap p (q + 1))).comp (faceMap j))) =
      (Lsum + M) + (M + Rsum) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Fin.sum_univ_castSucc, hmid]
    · rw [Fin.sum_univ_succ]
  change (∑ k : Fin (p + q + 2), F k) = _
  rw [hL_eq, hR_eq]
  have hMM : M + M = 0 := CharTwo.add_self_eq_zero M
  calc Lsum + Rsum = Lsum + (M + M) + Rsum := by rw [hMM, add_zero]
    _ = (Lsum + M) + (M + Rsum) := by abel

private noncomputable def cupCocycle {X : Type u} [TopologicalSpace X] (p q : ℕ) :
    LinearMap.ker (coboundary X p) →ₗ[ZMod 2]
      LinearMap.ker (coboundary X q) →ₗ[ZMod 2]
        LinearMap.ker (coboundary X (p + q)) where
  toFun φ :=
    { toFun := fun ψ => ⟨cupCochain p q φ.1 ψ.1, by
        change coboundary X (p + q) (cupCochain p q φ.1 ψ.1) = 0
        rw [coboundary_cupCochain, φ.2, ψ.2, LinearMap.map_zero, LinearMap.zero_apply,
          LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩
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

private lemma toCohomologyClass_eq_zero_of_cast {X : Type u} [TopologicalSpace X]
    {k n : ℕ} (hn : n + 1 = k) (c : LinearMap.ker (coboundary X (n + 1)))
    (hc : c.1 ∈ LinearMap.range (coboundary X n)) :
    toCohomologyClass k (hn ▸ c) = 0 := by
  subst hn
  rcases hc with ⟨β, hβ⟩
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨β, Subtype.ext hβ⟩

private lemma cupCocycle_left_coboundary {X : Type u} [TopologicalSpace X] (p q : ℕ)
    (α : SingCochain X p) (ψ : LinearMap.ker (coboundary X q)) :
    toCohomologyClass ((p + 1) + q) (cupCocycle (p + 1) q (coboundaryToKer X p α) ψ) = 0 := by
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  have hrel := coboundary_cupCochain p q α ψ.1
  rw [ψ.2, LinearMap.map_zero, add_zero] at hrel
  have h2 : cupCochain (p + 1) q (coboundary X p α) ψ.1 =
      cochainCast h1.symm (coboundary X (p + q) (cupCochain p q α ψ.1)) := by
    rw [hrel, cochainCast_symm_apply]
  have hcast_eq : ∀ {m k : ℕ} (hm : m = k) (z : LinearMap.ker (coboundary X m)),
      (hm ▸ z : LinearMap.ker (coboundary X k)).1 = cochainCast hm z.1 := by
    intro m k hm z; subst hm; rfl
  let c : LinearMap.ker (coboundary X (p + q + 1)) :=
    ⟨coboundary X (p + q) (cupCochain p q α ψ.1), by
      change ((coboundary X (p + q + 1)).comp (coboundary X (p + q))) _ = 0
      rw [coboundary_comp_coboundary]; rfl⟩
  have hceq : (h1.symm ▸ c : LinearMap.ker (coboundary X ((p + 1) + q))) =
      cupCocycle (p + 1) q (coboundaryToKer X p α) ψ := by
    apply Subtype.ext
    rw [hcast_eq]
    exact h2.symm
  rw [← hceq]
  exact toCohomologyClass_eq_zero_of_cast h1.symm c ⟨cupCochain p q α ψ.1, rfl⟩

private lemma cupCocycle_right_coboundary {X : Type u} [TopologicalSpace X] (p q : ℕ)
    (φ : LinearMap.ker (coboundary X p)) (β : SingCochain X q) :
    toCohomologyClass (p + (q + 1)) (cupCocycle p (q + 1) φ (coboundaryToKer X q β)) = 0 := by
  have hrel := coboundary_cupCochain p q φ.1 β
  rw [φ.2, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add] at hrel
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨cupCochain p q φ.1 β, Subtype.ext hrel⟩

/-- The cup product `⌣ : H^p(X; ℤ₂) →ₗ H^q(X; ℤ₂) →ₗ H^{p+q}(X; ℤ₂)` on mod 2
singular cohomology. -/
noncomputable def cupProduct {X : Type u} [TopologicalSpace X] :
    ∀ (p q : ℕ), SingCohomology X p →ₗ[ZMod 2] SingCohomology X q →ₗ[ZMod 2]
      SingCohomology X (p + q)
  | 0, 0 =>
      (LinearMap.llcomp (ZMod 2) _ _ _ (toCohomologyClass 0)).comp (cupCocycle 0 0)
  | 0, q + 1 =>
      { toFun := fun φ =>
          Submodule.liftQ (LinearMap.range (coboundaryToKer X q))
            ((toCohomologyClass (0 + (q + 1))).comp (cupCocycle 0 (q + 1) φ))
            (by
              rintro y ⟨β, rfl⟩
              exact cupCocycle_right_coboundary 0 q φ β)
        map_add' := fun φ₁ φ₂ => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro ψ
          change toCohomologyClass _ (cupCocycle 0 (q + 1) (φ₁ + φ₂) ψ) =
            toCohomologyClass _ (cupCocycle 0 (q + 1) φ₁ ψ) +
            toCohomologyClass _ (cupCocycle 0 (q + 1) φ₂ ψ)
          rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add]
        map_smul' := fun r φ => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro ψ
          change toCohomologyClass _ (cupCocycle 0 (q + 1) (r • φ) ψ) =
            r • toCohomologyClass _ (cupCocycle 0 (q + 1) φ ψ)
          rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul] }
  | p + 1, 0 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer X p))
        ((LinearMap.llcomp (ZMod 2) _ _ _ (toCohomologyClass ((p + 1) + 0))).comp
          (cupCocycle (p + 1) 0))
        (by
          rintro x ⟨α, rfl⟩
          apply LinearMap.ext; intro ψ
          exact cupCocycle_left_coboundary p 0 α ψ)
  | p + 1, q + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer X p))
        { toFun := fun φ =>
            Submodule.liftQ (LinearMap.range (coboundaryToKer X q))
              ((toCohomologyClass ((p + 1) + (q + 1))).comp (cupCocycle (p + 1) (q + 1) φ))
              (by
                rintro y ⟨β, rfl⟩
                exact cupCocycle_right_coboundary (p + 1) q φ β)
          map_add' := fun φ₁ φ₂ => by
            apply Submodule.linearMap_qext; apply LinearMap.ext; intro ψ
            change toCohomologyClass _ (cupCocycle (p + 1) (q + 1) (φ₁ + φ₂) ψ) =
              toCohomologyClass _ (cupCocycle (p + 1) (q + 1) φ₁ ψ) +
              toCohomologyClass _ (cupCocycle (p + 1) (q + 1) φ₂ ψ)
            rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add]
          map_smul' := fun r φ => by
            apply Submodule.linearMap_qext; apply LinearMap.ext; intro ψ
            change toCohomologyClass _ (cupCocycle (p + 1) (q + 1) (r • φ) ψ) =
              r • toCohomologyClass _ (cupCocycle (p + 1) (q + 1) φ ψ)
            rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul] }
        (by
          rintro x ⟨α, rfl⟩
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro ψ
          exact cupCocycle_left_coboundary p (q + 1) α ψ)

/-! ### Relative Singular Cohomology `H^n(X, A; ℤ₂)` -/

/-- Canonical continuous inclusion `A ↪ X` of a subspace `A : Set X`. -/
def subtypeIncl {X : Type u} [TopologicalSpace X] (A : Set X) : C(A, X) where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val

/-- Relative mod 2 singular `n`-cochains `C^n(X, A; ℤ₂)`: cochains vanishing on all simplices
whose image lies in `A`. -/
def RelSingCochain (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Submodule (ZMod 2) (SingCochain X n) where
  carrier := { φ | ∀ σ : SingSimplex X n, Set.range σ ⊆ A → φ σ = 0 }
  add_mem' hφ hψ σ hσ := by simp [hφ σ hσ, hψ σ hσ]
  zero_mem' _ _ := rfl
  smul_mem' r φ hφ σ hσ := by simp [hφ σ hσ]

/-- Relative coboundary operator `δ^n : C^n(X, A; ℤ₂) → C^{n+1}(X, A; ℤ₂)`. -/
noncomputable def relCoboundary (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    RelSingCochain X A n →ₗ[ZMod 2] RelSingCochain X A (n + 1) where
  toFun φ := ⟨coboundary X n φ.1, by
    intro σ hσ
    change ∑ i : Fin (n + 2), φ.1 (σ.comp (faceMap i)) = 0
    apply Finset.sum_eq_zero
    intro i _
    apply φ.2
    rintro _ ⟨x, rfl⟩
    exact hσ ⟨faceMap i x, rfl⟩⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

theorem relCoboundary_comp_relCoboundary (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    (relCoboundary X A (n + 1)).comp (relCoboundary X A n) = 0 := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; ext σ
  have h := LinearMap.congr_fun (coboundary_comp_coboundary X n) φ.1
  exact congrFun h σ

noncomputable def relCoboundaryToKer (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    RelSingCochain X A n →ₗ[ZMod 2] LinearMap.ker (relCoboundary X A (n + 1)) where
  toFun φ := ⟨relCoboundary X A n φ, by
    change ((relCoboundary X A (n + 1)).comp (relCoboundary X A n)) φ = 0
    rw [relCoboundary_comp_relCoboundary]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- The `n`-th relative mod 2 singular cohomology group `H^n(X, A; ℤ₂)`. -/
noncomputable def RelSingCohomology (X : Type u) [TopologicalSpace X] (A : Set X) : ℕ → Type u
  | 0 => LinearMap.ker (relCoboundary X A 0)
  | n + 1 => LinearMap.ker (relCoboundary X A (n + 1)) ⧸ LinearMap.range (relCoboundaryToKer X A n)

noncomputable instance instAddCommGroupRelSingCohomology (X : Type u) [TopologicalSpace X]
    (A : Set X) : ∀ n : ℕ, AddCommGroup (RelSingCohomology X A n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (relCoboundary X A 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (relCoboundary X A (n + 1)) ⧸ LinearMap.range (relCoboundaryToKer X A n)))

noncomputable instance instModuleRelSingCohomology (X : Type u) [TopologicalSpace X]
    (A : Set X) : ∀ n : ℕ, Module (ZMod 2) (RelSingCohomology X A n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (relCoboundary X A 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (relCoboundary X A (n + 1)) ⧸ LinearMap.range (relCoboundaryToKer X A n)))

/-- Natural homomorphism `j* : H^n(X, A; ℤ₂) → H^n(X; ℤ₂)`. -/
noncomputable def relToAbsMap (X : Type u) [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, RelSingCohomology X A n →ₗ[ZMod 2] SingCohomology X n
  | 0 =>
      { toFun := fun φ => ⟨φ.1.1, by exact congrArg Subtype.val φ.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer X A n))
        ((toCohomologyClass (n + 1)).comp
          ({ toFun := fun φ => ⟨φ.1.1, by exact congrArg Subtype.val φ.2⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (relCoboundary X A (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (coboundary X (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨ψ.1, by apply Subtype.ext; rfl⟩)

/-- Induced homomorphism on relative cohomology `f* : H^n(Y, B; ℤ₂) → H^n(X, A; ℤ₂)`. -/
noncomputable def relCohomologyMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    ∀ n : ℕ, RelSingCohomology Y B n →ₗ[ZMod 2] RelSingCohomology X A n
  | 0 =>
      { toFun := fun φ => ⟨⟨cochainPullback f 0 φ.1.1, by
          intro σ hσ
          apply φ.1.2
          rintro _ ⟨x, rfl⟩
          exact hf (hσ ⟨x, rfl⟩)⟩, by
          apply Subtype.ext
          change coboundary X 0 (cochainPullback f 0 φ.1.1) = 0
          have h : coboundary Y 0 φ.1.1 = 0 := congrArg Subtype.val φ.2
          rw [coboundary_pullback, h, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer Y B n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))).comp
          ({ toFun := fun φ => ⟨⟨cochainPullback f (n + 1) φ.1.1, by
              intro σ hσ
              apply φ.1.2
              rintro _ ⟨x, rfl⟩
              exact hf (hσ ⟨x, rfl⟩)⟩, by
              apply Subtype.ext
              change coboundary X (n + 1) (cochainPullback f (n + 1) φ.1.1) = 0
              have h : coboundary Y (n + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
              rw [coboundary_pullback, h, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl } :
            LinearMap.ker (relCoboundary Y B (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relCoboundary X A (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨⟨cochainPullback f n ψ.1, by
            intro σ hσ
            apply ψ.2
            rintro _ ⟨x, rfl⟩
            exact hf (hσ ⟨x, rfl⟩)⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; ext σ
          exact congrFun (coboundary_pullback f n ψ.1) σ)

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: `1 ∈ H^0(PUnit; ℤ₂)` is nonzero. -/
theorem cohomologyOne_punit_ne_zero : cohomologyOne PUnit.{1} ≠ 0 := by
  intro h
  have h0 : (cohomologyOne PUnit.{1}).1 (ContinuousMap.const _ PUnit.unit) = 0 := by
    simpa using congrFun (congrArg Subtype.val h) (ContinuousMap.const _ PUnit.unit)
  simp [cohomologyOne] at h0

/-- Negative/vanishing witness: `H^1(PUnit; ℤ₂)` is trivial. -/
theorem singCohomology_punit_one_subsingleton : Subsingleton (SingCohomology PUnit.{1} 1) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      have hzero : ∀ z : LinearMap.ker (coboundary PUnit.{1} 1), z = 0 := by
        intro z
        apply Subtype.ext
        ext σ
        have h := congrFun z.2 (ContinuousMap.const (StdSimplex 2) PUnit.unit)
        have hσ : σ = ContinuousMap.const (StdSimplex 1) PUnit.unit := by ext t
        rw [hσ]
        change ∑ i : Fin 3, z.1 ((ContinuousMap.const (StdSimplex 2) PUnit.unit).comp (faceMap i)) = 0 at h
        rw [Fin.sum_univ_three] at h
        have hcomp : ∀ i : Fin 3,
            (ContinuousMap.const (StdSimplex 2) PUnit.unit).comp (faceMap i) =
            ContinuousMap.const (StdSimplex 1) PUnit.unit := fun _ => by ext t
        rw [hcomp 0, hcomp 1, hcomp 2] at h
        have h2 : z.1 (ContinuousMap.const (StdSimplex 1) PUnit.unit) +
            z.1 (ContinuousMap.const (StdSimplex 1) PUnit.unit) = 0 :=
          CharTwo.add_self_eq_zero _
        rw [h2, zero_add] at h
        exact h
      rw [hzero x, hzero y]

/-- Vanishing witness: `H^0(Empty; ℤ₂)` is trivial. -/
theorem singCohomology_empty_zero_subsingleton : Subsingleton (SingCohomology Empty 0) :=
  ⟨fun a b => by
    apply Subtype.ext
    ext σ
    exact Empty.elim (σ ⟨fun _ => 1, by
      simp only [SimplexCategory.toTopObj, Set.mem_setOf_eq, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
      exact Fintype.card_fin 1⟩)⟩

end HopfInvariantOne.Specs.SingularCohomology

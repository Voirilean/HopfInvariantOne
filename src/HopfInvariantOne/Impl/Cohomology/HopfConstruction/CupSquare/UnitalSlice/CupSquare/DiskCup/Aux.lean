import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.UnitInterval

/-!
# Auxiliary Definitions for `M3H3C2B` (Relative Cup Product on `D^n × D^n`)

Defines the unit cube `UnitCube d`, its open and closed faces, finite-family
relative cohomology `RelFamilyCohomology`, the explicit coordinate 1-cocycle
`cubeCoordCochain`, and the iterated cup-product cocycle `cubeProdCochain`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux

universe u

/-! ### The unit cube `I^d` and its open/closed faces -/

/-- The `d`-dimensional unit cube `[0, 1]^d`. -/
abbrev UnitCube (d : ℕ) : Type := Fin d → unitInterval

/-- The `i`-th thickened open boundary face `{ x ∈ I^d | x_i < 1/4 ∨ x_i > 3/4 }`. -/
def cubeOpenFace (d : ℕ) (i : Fin d) : Set (UnitCube d) :=
  { x | (x i : ℝ) < 1 / 4 ∨ 3 / 4 < (x i : ℝ) }

/-- The `i`-th closed boundary face `{ x ∈ I^d | x_i = 0 ∨ x_i = 1 }`. -/
def cubeClosedFace (d : ℕ) (i : Fin d) : Set (UnitCube d) :=
  { x | (x i : ℝ) = 0 ∨ (x i : ℝ) = 1 }

/-- The open collar neighborhood `⋃ i, cubeOpenFace d i` of `∂(I^d)`. -/
def cubeOpenCollar (d : ℕ) : Set (UnitCube d) :=
  ⋃ i : Fin d, cubeOpenFace d i

/-- The boundary `∂(I^d) = ⋃ i, cubeClosedFace d i`. -/
def cubeBdry (d : ℕ) : Set (UnitCube d) :=
  ⋃ i : Fin d, cubeClosedFace d i

/-- The right boundary face `I^n × ∂I^n ⊆ I^n × I^n`. -/
def cubeProdRightBdry (n : ℕ) : Set (UnitCube n × UnitCube n) :=
  { p | p.2 ∈ cubeBdry n }

/-- The left boundary face `∂I^n × I^n ⊆ I^n × I^n`. -/
def cubeProdLeftBdry (n : ℕ) : Set (UnitCube n × UnitCube n) :=
  { p | p.1 ∈ cubeBdry n }

theorem cubeClosedFace_subset_openFace (d : ℕ) (i : Fin d) :
    cubeClosedFace d i ⊆ cubeOpenFace d i := by
  intro x hx
  rcases hx with h0 | h1
  · left; linarith
  · right; linarith

theorem cubeBdry_subset_openCollar (d : ℕ) : cubeBdry d ⊆ cubeOpenCollar d := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, cubeClosedFace_subset_openFace d i hi⟩

/-- First-half coordinate projection `I^{n+n} → I^n`. -/
def cubeProj1 (n : ℕ) : C(UnitCube (n + n), UnitCube n) where
  toFun z i := z (Fin.castAdd n i)
  continuous_toFun := continuous_pi fun i => continuous_apply (Fin.castAdd n i)

/-- Second-half coordinate projection `I^{n+n} → I^n`. -/
def cubeProj2 (n : ℕ) : C(UnitCube (n + n), UnitCube n) where
  toFun z j := z (Fin.natAdd n j)
  continuous_toFun := continuous_pi fun j => continuous_apply (Fin.natAdd n j)

/-- Canonical identification `I^{n+n} → I^n × I^n`. -/
def cubeProdToDouble (n : ℕ) : C(UnitCube (n + n), UnitCube n × UnitCube n) where
  toFun z := (cubeProj1 n z, cubeProj2 n z)
  continuous_toFun := (cubeProj1 n).continuous.prod_mk (cubeProj2 n).continuous

/-! ### Finite-family relative cochains `⋂ i, C*(X, F i)` and cohomology -/

/-- Mod 2 singular `k`-cochains vanishing on simplices lying in any `F i`. -/
def RelFamilyCochain (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) (k : ℕ) : Submodule (ZMod 2) (SingCochain X k) where
  carrier := { φ | ∀ i : Fin d, ∀ σ : SingSimplex X k, Set.range σ ⊆ F i → φ σ = 0 }
  add_mem' hφ hψ i σ hσ := by simp [hφ i σ hσ, hψ i σ hσ]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hφ i σ hσ := by simp [hφ i σ hσ]

/-- Coboundary operator on `RelFamilyCochain X F`. -/
noncomputable def relFamilyCoboundary (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) (k : ℕ) :
    RelFamilyCochain X F k →ₗ[ZMod 2] RelFamilyCochain X F (k + 1) where
  toFun φ := ⟨coboundary X k φ.1, fun i σ hσ => by
    change ∑ j : Fin (k + 2), φ.1 (σ.comp (faceMap j)) = 0
    apply Finset.sum_eq_zero; intro j _
    apply φ.2 i
    rintro _ ⟨t, rfl⟩; exact hσ ⟨faceMap j t, rfl⟩⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

theorem relFamilyCoboundary_comp_relFamilyCoboundary (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) (k : ℕ) :
    (relFamilyCoboundary X F (k + 1)).comp (relFamilyCoboundary X F k) = 0 := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; ext σ
  have h := LinearMap.congr_fun (coboundary_comp_coboundary X k) φ.1
  exact congrFun h σ

noncomputable def relFamilyCoboundaryToKer (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) (k : ℕ) :
    RelFamilyCochain X F k →ₗ[ZMod 2] LinearMap.ker (relFamilyCoboundary X F (k + 1)) where
  toFun φ := ⟨relFamilyCoboundary X F k φ, by
    change ((relFamilyCoboundary X F (k + 1)).comp (relFamilyCoboundary X F k)) φ = 0
    rw [relFamilyCoboundary_comp_relFamilyCoboundary]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Cohomology of the cochain subcomplex `⋂ i, C*(X, F i)`. -/
noncomputable def RelFamilyCohomology (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) : ℕ → Type u
  | 0 => LinearMap.ker (relFamilyCoboundary X F 0)
  | k + 1 => LinearMap.ker (relFamilyCoboundary X F (k + 1)) ⧸
      LinearMap.range (relFamilyCoboundaryToKer X F k)

noncomputable instance instAddCommGroupRelFamilyCohomology (X : Type u) [TopologicalSpace X]
    {d : ℕ} (F : Fin d → Set X) : ∀ k : ℕ, AddCommGroup (RelFamilyCohomology X F k)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (relFamilyCoboundary X F 0)))
  | k + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (relFamilyCoboundary X F (k + 1)) ⧸
        LinearMap.range (relFamilyCoboundaryToKer X F k)))

noncomputable instance instModuleRelFamilyCohomology (X : Type u) [TopologicalSpace X]
    {d : ℕ} (F : Fin d → Set X) : ∀ k : ℕ, Module (ZMod 2) (RelFamilyCohomology X F k)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (relFamilyCoboundary X F 0)))
  | k + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (relFamilyCoboundary X F (k + 1)) ⧸
        LinearMap.range (relFamilyCoboundaryToKer X F k)))

noncomputable def toRelFamilyCohomologyClass (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) :
    ∀ k : ℕ, LinearMap.ker (relFamilyCoboundary X F k) →ₗ[ZMod 2] RelFamilyCohomology X F k
  | 0 => LinearMap.id
  | k + 1 => Submodule.mkQ (LinearMap.range (relFamilyCoboundaryToKer X F k))

/-- Canonical map `H^k(X, ⋃ i, F i; ℤ₂) → H^k(⋂ i, C*(X, F i); ℤ₂)` induced by inclusion. -/
noncomputable def relFamilyToRelMap (X : Type u) [TopologicalSpace X] {d : ℕ}
    (F : Fin d → Set X) :
    ∀ k : ℕ, RelSingCohomology X (⋃ i, F i) k →ₗ[ZMod 2] RelFamilyCohomology X F k
  | 0 =>
      { toFun := fun φ =>
          ⟨⟨φ.1.1, fun i σ hσ => φ.1.2 σ (hσ.trans (Set.subset_iUnion F i))⟩, by
            apply Subtype.ext
            change coboundary X 0 φ.1.1 = 0
            exact congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  | k + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer X (⋃ i, F i) k))
        ((toRelFamilyCohomologyClass X F (k + 1)).comp
          ({ toFun := fun φ =>
              ⟨⟨φ.1.1, fun i σ hσ => φ.1.2 σ (hσ.trans (Set.subset_iUnion F i))⟩, by
                apply Subtype.ext
                change coboundary X (k + 1) φ.1.1 = 0
                exact congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)⟩
             map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl } :
            LinearMap.ker (relCoboundary X (⋃ i, F i) (k + 1)) →ₗ[ZMod 2]
              LinearMap.ker (relFamilyCoboundary X F (k + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨⟨ψ.1, fun i σ hσ => ψ.2 σ (hσ.trans (Set.subset_iUnion F i))⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; rfl)

/-! ### Explicit coordinate 1-cocycle and ordered cup-product cocycle on `I^d` -/

/-- Canonical point of `StdSimplex 0`. -/
def stdSimplexZeroPt : StdSimplex 0 :=
  ⟨fun _ => 1, by
    change ∑ _ : Fin 1, (1 : NNReal) = 1
    simp⟩

/-- Explicit 1-cocycle `ω_i = δ(1_{x_i < 1/4})` on `UnitCube d`. -/
noncomputable def cubeCoordCochain (d : ℕ) (i : Fin d) : SingCochain (UnitCube d) 1 :=
  coboundary (UnitCube d) 0 (fun σ =>
    if (σ stdSimplexZeroPt i : ℝ) < 1 / 4 then 1 else 0)

theorem coboundary_cubeCoordCochain (d : ℕ) (i : Fin d) :
    coboundary (UnitCube d) 1 (cubeCoordCochain d i) = 0 := by
  change ((coboundary (UnitCube d) 1).comp (coboundary (UnitCube d) 0)) _ = 0
  rw [coboundary_comp_coboundary]
  rfl

/-- Iterated Alexander–Whitney cup product `ω_{f 0} ⌣ … ⌣ ω_{f (p-1)}` on `UnitCube d`. -/
noncomputable def cubeProdCochain (d : ℕ) :
    ∀ (p : ℕ), (Fin p → Fin d) → SingCochain (UnitCube d) p
  | 0, _ => fun _ => 1
  | p + 1, f =>
      cupCochain p 1 (cubeProdCochain d p (fun j => f j.castSucc))
        (cubeCoordCochain d (f (Fin.last p)))

theorem coboundary_cubeProdCochain (d : ℕ) :
    ∀ (p : ℕ) (f : Fin p → Fin d), coboundary (UnitCube d) p (cubeProdCochain d p f) = 0
  | 0, _ => by
      ext σ
      change ∑ _ : Fin 2, (1 : ZMod 2) = 0
      rw [Fin.sum_univ_two]
      exact CharTwo.add_self_eq_zero 1
  | p + 1, f => by
      change coboundary (UnitCube d) (p + 1)
        (cupCochain p 1 (cubeProdCochain d p (fun j => f j.castSucc))
          (cubeCoordCochain d (f (Fin.last p)))) = 0
      rw [coboundary_cupCochain, coboundary_cubeProdCochain d p _, coboundary_cubeCoordCochain,
        map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, map_zero, add_zero]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux

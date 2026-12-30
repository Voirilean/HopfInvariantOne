import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SkeletonCompact
import HopfInvariantOne.Impl.Cohomology.PairLES.Main

/-!
# Skeletal Stabilization for Singular Cohomology of `DeltaSetReal D`

Proves that if the relative cohomology `H^q(Skel D (k + 1), Skel D k; ℤ₂)` vanishes for all
`q ≠ k + 1`, then the restriction map
`cohomologyMap (subtypeIncl (Skel D (m + 1))) m : H^m(|D|; ℤ₂) →ₗ[ZMod 2] H^m(Skel D (m + 1); ℤ₂)`
is bijective. The proof works directly at the cochain level using `extendCochain` and the
compactness lemma `singSimplex_range_subset_skel`, avoiding `lim¹` and UCT machinery.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.PairLES
open scoped Classical

/-- Inclusion `Skel D k → Skel D (k + 1)` as a continuous map. -/
def skelIncl (D : DeltaSet) (k : ℕ) : C(Skel D k, Skel D (k + 1)) where
  toFun x := ⟨x.1, skel_mono D (Nat.le_succ k) x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Inclusion `Skel D k → Skel D l` for `k ≤ l`. -/
def skelInclLe (D : DeltaSet) {k l : ℕ} (h : k ≤ l) : C(Skel D k, Skel D l) where
  toFun x := ⟨x.1, skel_mono D h x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- `Skel D k` viewed as a subset of `Skel D (k + 1)`. -/
def skelSub (D : DeltaSet) (k : ℕ) : Set (Skel D (k + 1)) :=
  {x | x.1 ∈ Skel D k}

/-- Homeomorphism between `Skel D k` and the subtype `↑(skelSub D k)` of `Skel D (k + 1)`. -/
def skelSubHomeomorph (D : DeltaSet) (k : ℕ) : Skel D k ≃ₜ ↑(skelSub D k) where
  toFun x := ⟨⟨x.1, skel_mono D (Nat.le_succ k) x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- One-step cocycle extension: if `H^{m+1}(Skel D (k+1), Skel D k) = 0`, every `m`-cocycle on
`Skel D k` extends on the nose to an `m`-cocycle on `Skel D (k + 1)`. -/
lemma extend_cocycle_step (D : DeltaSet) (k m : ℕ)
    (hvan : Subsingleton (RelSingCohomology (Skel D (k + 1)) (skelSub D k) (m + 1)))
    (φ : SingCochain (Skel D k) m) (hφ : coboundary (Skel D k) m φ = 0) :
    ∃ φ' : SingCochain (Skel D (k + 1)) m,
      coboundary (Skel D (k + 1)) m φ' = 0 ∧
      cochainPullback (skelIncl D k) m φ' = φ := by
  let e : C(Skel D k, skelSub D k) := (skelSubHomeomorph D k : C(Skel D k, skelSub D k))
  let eInv : C(skelSub D k, Skel D k) := ((skelSubHomeomorph D k).symm : C(skelSub D k, Skel D k))
  let φ_sub : SingCochain (skelSub D k) m := cochainPullback eInv m φ
  let φ_ext : SingCochain (Skel D (k + 1)) m := extendCochain (Skel D (k + 1)) (skelSub D k) m φ_sub
  have hrel_δ : coboundary (Skel D (k + 1)) m φ_ext ∈
      RelSingCochain (Skel D (k + 1)) (skelSub D k) (m + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, pullback_extendCochain]
    change coboundary (skelSub D k) m (cochainPullback eInv m φ) = 0
    rw [coboundary_pullback, hφ, map_zero]
  have hcoc_δ : relCoboundary (Skel D (k + 1)) (skelSub D k) (m + 1)
      ⟨coboundary (Skel D (k + 1)) m φ_ext, hrel_δ⟩ = 0 := by
    apply Subtype.ext
    change ((coboundary (Skel D (k + 1)) (m + 1)).comp (coboundary (Skel D (k + 1)) m)) φ_ext = 0
    rw [coboundary_comp_coboundary]; rfl
  have hzero : Submodule.Quotient.mk
      (p := LinearMap.range (relCoboundaryToKer (Skel D (k + 1)) (skelSub D k) m))
      ⟨⟨coboundary (Skel D (k + 1)) m φ_ext, hrel_δ⟩, hcoc_δ⟩ = 0 :=
    hvan.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨ψ, hψ⟩
  refine ⟨φ_ext - ψ.1, ?_, ?_⟩
  · rw [map_sub]
    have hψ' : coboundary (Skel D (k + 1)) m ψ.1 = coboundary (Skel D (k + 1)) m φ_ext :=
      congrArg Subtype.val (congrArg Subtype.val hψ)
    rw [hψ', sub_self]
  · rw [map_sub]
    have hψ0 : cochainPullback (skelIncl D k) m ψ.1 = 0 := by
      ext τ
      exact ψ.2 ((skelIncl D k).comp τ) (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
    rw [hψ0, sub_zero]
    ext τ
    have h1 : (skelIncl D k).comp τ = (subtypeIncl (skelSub D k)).comp (e.comp τ) := by
      ext t; rfl
    change φ_ext ((skelIncl D k).comp τ) = φ τ
    rw [h1]
    have h2 := congrFun (pullback_extendCochain (Skel D (k + 1)) (skelSub D k) m φ_sub) (e.comp τ)
    simpa [cochainPullback, φ_sub, ContinuousMap.comp_assoc] using h2

/-- One-step coboundary primitive extension: if `H^{m+1}(Skel D (k+1), Skel D k) = 0`, any
`m`-cochain `α` on `Skel D k` with `δ α = i_k* Φ` extends on the nose to `α'` on `Skel D (k + 1)`
with `δ α' = i_{k+1}* Φ`. -/
lemma extend_primitive_step (D : DeltaSet) (k m : ℕ)
    (hvan : Subsingleton (RelSingCohomology (Skel D (k + 1)) (skelSub D k) (m + 1)))
    (Φ : SingCochain (Skel D (k + 1)) (m + 1)) (hΦ : coboundary (Skel D (k + 1)) (m + 1) Φ = 0)
    (α : SingCochain (Skel D k) m)
    (hα : coboundary (Skel D k) m α = cochainPullback (skelIncl D k) (m + 1) Φ) :
    ∃ α' : SingCochain (Skel D (k + 1)) m,
      coboundary (Skel D (k + 1)) m α' = Φ ∧
      cochainPullback (skelIncl D k) m α' = α := by
  let e : C(Skel D k, skelSub D k) := (skelSubHomeomorph D k : C(Skel D k, skelSub D k))
  let eInv : C(skelSub D k, Skel D k) := ((skelSubHomeomorph D k).symm : C(skelSub D k, Skel D k))
  let α_sub : SingCochain (skelSub D k) m := cochainPullback eInv m α
  let α_ext : SingCochain (Skel D (k + 1)) m := extendCochain (Skel D (k + 1)) (skelSub D k) m α_sub
  let diff : SingCochain (Skel D (k + 1)) (m + 1) := Φ - coboundary (Skel D (k + 1)) m α_ext
  have hrel_diff : diff ∈ RelSingCochain (Skel D (k + 1)) (skelSub D k) (m + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero]
    simp only [diff, map_sub, ← coboundary_pullback]
    rw [pullback_extendCochain, sub_eq_zero]
    change cochainPullback (subtypeIncl (skelSub D k)) (m + 1) Φ =
      coboundary (skelSub D k) m (cochainPullback eInv m α)
    rw [coboundary_pullback, hα]
    ext τ
    rfl
  have hcoc_diff : relCoboundary (Skel D (k + 1)) (skelSub D k) (m + 1) ⟨diff, hrel_diff⟩ = 0 := by
    apply Subtype.ext
    change coboundary (Skel D (k + 1)) (m + 1) (Φ - coboundary (Skel D (k + 1)) m α_ext) = 0
    rw [map_sub, hΦ]
    have hdd : coboundary (Skel D (k + 1)) (m + 1) (coboundary (Skel D (k + 1)) m α_ext) = 0 := by
      change ((coboundary (Skel D (k + 1)) (m + 1)).comp (coboundary (Skel D (k + 1)) m)) α_ext = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [hdd, sub_self]
  have hzero : Submodule.Quotient.mk
      (p := LinearMap.range (relCoboundaryToKer (Skel D (k + 1)) (skelSub D k) m))
      ⟨⟨diff, hrel_diff⟩, hcoc_diff⟩ = 0 :=
    hvan.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨β, hβ⟩
  refine ⟨α_ext + β.1, ?_, ?_⟩
  · rw [map_add]
    have hβ' : coboundary (Skel D (k + 1)) m β.1 = diff :=
      congrArg Subtype.val (congrArg Subtype.val hβ)
    rw [hβ']
    simp [diff]
  · rw [map_add]
    have hβ0 : cochainPullback (skelIncl D k) m β.1 = 0 := by
      ext τ
      exact β.2 ((skelIncl D k).comp τ) (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
    rw [hβ0, add_zero]
    ext τ
    have h1 : (skelIncl D k).comp τ = (subtypeIncl (skelSub D k)).comp (e.comp τ) := by
      ext t; rfl
    change α_ext ((skelIncl D k).comp τ) = α τ
    rw [h1]
    have h2 := congrFun (pullback_extendCochain (Skel D (k + 1)) (skelSub D k) m α_sub) (e.comp τ)
    simpa [cochainPullback, α_sub, ContinuousMap.comp_assoc] using h2

/-- Assemble a compatible family of cochains on `Skel D (N₀ + r)` into a global cochain on `|D|`. -/
noncomputable def glueSkelCochain (D : DeltaSet) (N₀ m : ℕ)
    (c : ∀ r : ℕ, SingCochain (Skel D (N₀ + r)) m) : SingCochain (DeltaSetReal D) m :=
  fun σ =>
    let N := Classical.choose (singSimplex_range_subset_skel D σ)
    have hN : Set.range σ ⊆ Skel D (N₀ + N) :=
      (Classical.choose_spec (singSimplex_range_subset_skel D σ)).trans
        (skel_mono D (Nat.le_add_left N N₀))
    c N (liftSimplex (Skel D (N₀ + N)) σ hN)

lemma glueSkelCochain_compat (D : DeltaSet) (N₀ m : ℕ)
    (c : ∀ r : ℕ, SingCochain (Skel D (N₀ + r)) m)
    (hcompat : ∀ r, cochainPullback (skelIncl D (N₀ + r)) m (c (r + 1)) = c r) :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂),
      cochainPullback (skelInclLe D (Nat.add_le_add_left h N₀)) m (c r₂) = c r₁ := by
  intro r₁ r₂ h
  induction h with
  | refl => ext τ; rfl
  | @step r₂' hle ih =>
    rw [← ih, ← hcompat r₂']
    ext τ
    rfl

lemma glueSkelCochain_apply (D : DeltaSet) (N₀ m : ℕ)
    (c : ∀ r : ℕ, SingCochain (Skel D (N₀ + r)) m)
    (hcompat : ∀ r, cochainPullback (skelIncl D (N₀ + r)) m (c (r + 1)) = c r)
    {r : ℕ} (σ : SingSimplex (DeltaSetReal D) m) (hσ : Set.range σ ⊆ Skel D (N₀ + r)) :
    glueSkelCochain D N₀ m c σ = c r (liftSimplex (Skel D (N₀ + r)) σ hσ) := by
  unfold glueSkelCochain
  dsimp only
  set N := Classical.choose (singSimplex_range_subset_skel D σ)
  have hN : Set.range σ ⊆ Skel D (N₀ + N) :=
    (Classical.choose_spec (singSimplex_range_subset_skel D σ)).trans
      (skel_mono D (Nat.le_add_left N N₀))
  have h1 := congrFun (glueSkelCochain_compat D N₀ m c hcompat (le_max_left N r))
    (liftSimplex (Skel D (N₀ + N)) σ hN)
  have h2 := congrFun (glueSkelCochain_compat D N₀ m c hcompat (le_max_right N r))
    (liftSimplex (Skel D (N₀ + r)) σ hσ)
  rw [← h1, ← h2]
  rfl

lemma glueSkelCochain_coboundary (D : DeltaSet) (N₀ m : ℕ)
    (c : ∀ r : ℕ, SingCochain (Skel D (N₀ + r)) m)
    (hcompat : ∀ r, cochainPullback (skelIncl D (N₀ + r)) m (c (r + 1)) = c r)
    {r : ℕ} (σ : SingSimplex (DeltaSetReal D) (m + 1)) (hσ : Set.range σ ⊆ Skel D (N₀ + r)) :
    coboundary (DeltaSetReal D) m (glueSkelCochain D N₀ m c) σ =
      coboundary (Skel D (N₀ + r)) m (c r) (liftSimplex (Skel D (N₀ + r)) σ hσ) := by
  change ∑ i : Fin (m + 2), glueSkelCochain D N₀ m c (σ.comp (faceMap i)) =
    ∑ i : Fin (m + 2), c r ((liftSimplex (Skel D (N₀ + r)) σ hσ).comp (faceMap i))
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : Set.range (σ.comp (faceMap i)) ⊆ Skel D (N₀ + r) := by
    rintro _ ⟨t, rfl⟩; exact hσ ⟨faceMap i t, rfl⟩
  rw [glueSkelCochain_apply D N₀ m c hcompat (σ.comp (faceMap i)) hi]
  congr 1

/-- Skeletal stabilization theorem: if `H^q(Skel D (k + 1), Skel D k; ℤ₂) = 0` for all `q ≠ k + 1`,
then `cohomologyMap (subtypeIncl (Skel D (m + 1))) m : H^m(|D|; ℤ₂) → H^m(Skel D (m + 1); ℤ₂)`
is bijective. -/
theorem cohomologyMap_skel_bijective (D : DeltaSet) (m : ℕ)
    (hrel : ∀ k q : ℕ, q ≠ k + 1 →
      Subsingleton (RelSingCohomology (Skel D (k + 1)) (skelSub D k) q)) :
    Function.Bijective (cohomologyMap (subtypeIncl (Skel D (m + 1))) m) := by
  constructor
  · -- Injectivity
    rw [injective_iff_map_eq_zero]
    intro x hx
    cases m with
    | zero =>
      apply Subtype.ext; ext σ
      obtain ⟨N, hN⟩ := singSimplex_range_subset_skel D σ
      have hsub : Set.range σ ⊆ Skel D (1 + N) := hN.trans (skel_mono D (Nat.le_add_left N 1))
      have hzero_all : ∀ r : ℕ, cochainPullback (subtypeIncl (Skel D (1 + r))) 0 x.1 = 0 := by
        intro r
        induction r with
        | zero => exact congrArg Subtype.val hx
        | succ r ih =>
          have hrel_x : cochainPullback (subtypeIncl (Skel D (1 + r + 1))) 0 x.1 ∈
              RelSingCochain (Skel D (1 + r + 1)) (skelSub D (1 + r)) 0 := by
            rw [mem_relSingCochain_iff_pullback_eq_zero]
            ext τ
            let eInv : C(skelSub D (1 + r), Skel D (1 + r)) :=
              ((skelSubHomeomorph D (1 + r)).symm : C(skelSub D (1 + r), Skel D (1 + r)))
            exact congrFun ih (eInv.comp τ)
          have hcoc_x : relCoboundary (Skel D (1 + r + 1)) (skelSub D (1 + r)) 0 ⟨_, hrel_x⟩ = 0 := by
            apply Subtype.ext
            change coboundary _ 0 (cochainPullback (subtypeIncl _) 0 x.1) = 0
            rw [coboundary_pullback, x.2, map_zero]
          have hsub0 : Subsingleton (RelSingCohomology (Skel D (1 + r + 1)) (skelSub D (1 + r)) 0) :=
            hrel (1 + r) 0 (by omega)
          have h0 : (⟨⟨cochainPullback (subtypeIncl (Skel D (1 + r + 1))) 0 x.1, hrel_x⟩, hcoc_x⟩ :
              RelSingCohomology (Skel D (1 + r + 1)) (skelSub D (1 + r)) 0) = 0 :=
            hsub0.elim _ _
          exact congrArg Subtype.val (congrArg Subtype.val h0)
      have := congrFun (hzero_all N) (liftSimplex (Skel D (1 + N)) σ hsub)
      simpa [cochainPullback, subtypeIncl_comp_liftSimplex] using this
    | succ m' =>
      induction x using Submodule.Quotient.induction_on with
      | H Φ =>
        change Submodule.Quotient.mk _ = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero] at hx
        rcases hx with ⟨α₀, hα₀⟩
        have hα₀' : coboundary (Skel D (m' + 2)) m' α₀ =
            cochainPullback (subtypeIncl (Skel D (m' + 2))) (m' + 1) Φ.1 :=
          congrArg Subtype.val hα₀
        let step : ∀ (r : ℕ) (cur :
            {α : SingCochain (Skel D (m' + 2 + r)) m' //
              coboundary (Skel D (m' + 2 + r)) m' α =
                cochainPullback (subtypeIncl (Skel D (m' + 2 + r))) (m' + 1) Φ.1}),
            {α' : SingCochain (Skel D (m' + 2 + r + 1)) m' //
              coboundary (Skel D (m' + 2 + r + 1)) m' α' =
                cochainPullback (subtypeIncl (Skel D (m' + 2 + r + 1))) (m' + 1) Φ.1 ∧
              cochainPullback (skelIncl D (m' + 2 + r)) m' α' = cur.1} := fun r cur => by
          have hex := extend_primitive_step D (m' + 2 + r) m'
            (hrel (m' + 2 + r) (m' + 1) (by omega))
            (cochainPullback (subtypeIncl (Skel D (m' + 2 + r + 1))) (m' + 1) Φ.1)
            (by rw [coboundary_pullback, Φ.2, map_zero])
            cur.1 cur.2
          exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
        let fam : ∀ r : ℕ,
            {α : SingCochain (Skel D (m' + 2 + r)) m' //
              coboundary (Skel D (m' + 2 + r)) m' α =
                cochainPullback (subtypeIncl (Skel D (m' + 2 + r))) (m' + 1) Φ.1} :=
          Nat.rec ⟨α₀, hα₀'⟩ (fun r prev => ⟨(step r prev).1, (step r prev).2.1⟩)
        have hcompat : ∀ r, cochainPullback (skelIncl D (m' + 2 + r)) m' (fam (r + 1)).1 =
            (fam r).1 := fun r => (step r (fam r)).2.2
        change Submodule.Quotient.mk Φ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨glueSkelCochain D (m' + 2) m' (fun r => (fam r).1), ?_⟩
        apply Subtype.ext; ext σ
        obtain ⟨N, hN⟩ := singSimplex_range_subset_skel D σ
        have hsub : Set.range σ ⊆ Skel D (m' + 2 + N) :=
          hN.trans (skel_mono D (Nat.le_add_left N (m' + 2)))
        change coboundary (DeltaSetReal D) m' (glueSkelCochain D (m' + 2) m' (fun r => (fam r).1)) σ = Φ.1 σ
        rw [glueSkelCochain_coboundary D (m' + 2) m' (fun r => (fam r).1) hcompat σ hsub, (fam N).2]
        simp [cochainPullback, subtypeIncl_comp_liftSimplex]
  · -- Surjectivity
    intro y
    have hrep : ∃ φ₀ : LinearMap.ker (coboundary (Skel D (m + 1)) m),
        toCohomologyClass m φ₀ = y := by
      cases m with
      | zero => exact ⟨y, rfl⟩
      | succ m' =>
        induction y using Submodule.Quotient.induction_on with
        | H φ₀ => exact ⟨φ₀, rfl⟩
    rcases hrep with ⟨φ₀, rfl⟩
    let step : ∀ (r : ℕ) (cur :
        {φ : SingCochain (Skel D (m + 1 + r)) m // coboundary (Skel D (m + 1 + r)) m φ = 0}),
        {φ' : SingCochain (Skel D (m + 1 + r + 1)) m //
          coboundary (Skel D (m + 1 + r + 1)) m φ' = 0 ∧
          cochainPullback (skelIncl D (m + 1 + r)) m φ' = cur.1} := fun r cur => by
      have hex := extend_cocycle_step D (m + 1 + r) m
        (hrel (m + 1 + r) (m + 1) (by omega)) cur.1 cur.2
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let fam : ∀ r : ℕ,
        {φ : SingCochain (Skel D (m + 1 + r)) m // coboundary (Skel D (m + 1 + r)) m φ = 0} :=
      Nat.rec ⟨φ₀.1, φ₀.2⟩ (fun r prev => ⟨(step r prev).1, (step r prev).2.1⟩)
    have hcompat : ∀ r, cochainPullback (skelIncl D (m + 1 + r)) m (fam (r + 1)).1 = (fam r).1 :=
      fun r => (step r (fam r)).2.2
    let Φ : SingCochain (DeltaSetReal D) m := glueSkelCochain D (m + 1) m (fun r => (fam r).1)
    have hΦ : coboundary (DeltaSetReal D) m Φ = 0 := by
      ext σ
      obtain ⟨N, hN⟩ := singSimplex_range_subset_skel D σ
      have hsub : Set.range σ ⊆ Skel D (m + 1 + N) :=
        hN.trans (skel_mono D (Nat.le_add_left N (m + 1)))
      rw [glueSkelCochain_coboundary D (m + 1) m (fun r => (fam r).1) hcompat σ hsub, (fam N).2]
      rfl
    refine ⟨toCohomologyClass m ⟨Φ, hΦ⟩, ?_⟩
    have hpull : cochainPullback (subtypeIncl (Skel D (m + 1))) m Φ = φ₀.1 := by
      ext τ
      have hsub : Set.range ((subtypeIncl (Skel D (m + 1))).comp τ) ⊆ Skel D (m + 1 + 0) :=
        range_subtypeIncl_comp (Skel D (m + 1)) τ
      change glueSkelCochain D (m + 1) m (fun r => (fam r).1)
        ((subtypeIncl (Skel D (m + 1))).comp τ) = φ₀.1 τ
      rw [glueSkelCochain_apply D (m + 1) m (fun r => (fam r).1) hcompat _ hsub]
      rfl
    cases m with
    | zero => exact Subtype.ext hpull
    | succ m' => exact congrArg Submodule.Quotient.mk (Subtype.ext hpull)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

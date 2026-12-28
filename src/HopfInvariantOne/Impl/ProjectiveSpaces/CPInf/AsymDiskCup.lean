import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair

/-!
# Asymmetric Disk-Product Relative Cup Product Nonvanishing

Generalizes `DiskCup.diskProdCupNonzero` from `(D^n × D^n)` to asymmetric dimensions
`(D^{p+1} × D^{q+1}; ∂D^{p+1} × D^{q+1}, D^{p+1} × ∂D^{q+1})` for all `p ≥ 1, q ≥ 1`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.AsymDiskCup

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair

/-- Left boundary face `∂D^a × D^b ⊆ D^a × D^b`. -/
def asymDiskProdLeftBdry (a b : ℕ) : Set (ClosedBall a × ClosedBall b) :=
  { x | x.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1 }

/-- Right boundary face `D^a × ∂D^b ⊆ D^a × D^b`. -/
def asymDiskProdRightBdry (a b : ℕ) : Set (ClosedBall a × ClosedBall b) :=
  { x | x.2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin b)) 1 }

/-- Left boundary face `∂I^a × I^b ⊆ I^a × I^b`. -/
def asymCubeProdLeftBdry (a b : ℕ) : Set (UnitCube a × UnitCube b) :=
  { p | p.1 ∈ cubeBdry a }

/-- Right boundary face `I^a × ∂I^b ⊆ I^a × I^b`. -/
def asymCubeProdRightBdry (a b : ℕ) : Set (UnitCube a × UnitCube b) :=
  { p | p.2 ∈ cubeBdry b }

/-- First coordinate-block projection `I^{a+b} → I^a`. -/
def asymProj1 (a b : ℕ) : C(UnitCube (a + b), UnitCube a) where
  toFun z i := z (Fin.castAdd b i)
  continuous_toFun := continuous_pi fun i => continuous_apply (Fin.castAdd b i)

/-- Second coordinate-block projection `I^{a+b} → I^b`. -/
def asymProj2 (a b : ℕ) : C(UnitCube (a + b), UnitCube b) where
  toFun z j := z (Fin.natAdd a j)
  continuous_toFun := continuous_pi fun j => continuous_apply (Fin.natAdd a j)

/-- Canonical identification `I^{a+b} → I^a × I^b`. -/
def asymCubeToProd (a b : ℕ) : C(UnitCube (a + b), UnitCube a × UnitCube b) where
  toFun z := (asymProj1 a b z, asymProj2 a b z)
  continuous_toFun := (asymProj1 a b).continuous.prod_mk (asymProj2 a b).continuous

private lemma cubeOpenFace_isOpen (d : ℕ) (i : Fin d) : IsOpen (cubeOpenFace d i) := by
  have hcont : Continuous (fun x : UnitCube d => (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (isOpen_lt hcont continuous_const).union (isOpen_lt continuous_const hcont)

private lemma coboundary_cochainCast {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (φ : SingCochain X a) :
    coboundary X b (cochainCast h φ) = cochainCast (congrArg (· + 1) h) (coboundary X a φ) := by
  subst h; rfl

private lemma cochainPullback_cupCochain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (φ : SingCochain Y p) (ψ : SingCochain Y q) :
    cochainPullback f (p + q) (cupCochain p q φ ψ) =
      cupCochain p q (cochainPullback f p φ) (cochainPullback f q ψ) := by
  ext σ
  change φ ((f.comp σ).comp (frontFaceMap p q)) * ψ ((f.comp σ).comp (backFaceMap p q)) =
    φ (f.comp (σ.comp (frontFaceMap p q))) * ψ (f.comp (σ.comp (backFaceMap p q)))
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]

private lemma cochainPullback_coboundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : SingCochain Y n) :
    cochainPullback f (n + 1) (coboundary Y n φ) = coboundary X n (cochainPullback f n φ) := by
  ext σ
  change ∑ i : Fin (n + 2), φ ((f.comp σ).comp (faceMap i)) =
    ∑ i : Fin (n + 2), φ (f.comp (σ.comp (faceMap i)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMap.comp_assoc]

private lemma pullback_cubeProdCochain_asymProj1 (a b : ℕ) :
    ∀ (r : ℕ) (f : Fin r → Fin a),
      cochainPullback (asymProj1 a b) r (cubeProdCochain a r f) =
        cubeProdCochain (a + b) r (fun j => Fin.castAdd b (f j))
  | 0, _ => by ext σ; rfl
  | r + 1, f => by
      ext σ
      change cubeProdCochain a r (fun j => f j.castSucc)
            (((asymProj1 a b).comp σ).comp (frontFaceMap r 1)) *
          cubeCoordCochain a (f (Fin.last r))
            (((asymProj1 a b).comp σ).comp (backFaceMap r 1)) =
        cubeProdCochain (a + b) r (fun j => Fin.castAdd b (f j.castSucc))
            (σ.comp (frontFaceMap r 1)) *
          cubeCoordCochain (a + b) (Fin.castAdd b (f (Fin.last r)))
            (σ.comp (backFaceMap r 1))
      have h1 := congrFun (pullback_cubeProdCochain_asymProj1 a b r (fun j => f j.castSucc))
        (σ.comp (frontFaceMap r 1))
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      exact congrArg₂ (· * ·) h1 rfl

private lemma pullback_cubeProdCochain_asymProj2 (a b : ℕ) :
    ∀ (r : ℕ) (f : Fin r → Fin b),
      cochainPullback (asymProj2 a b) r (cubeProdCochain b r f) =
        cubeProdCochain (a + b) r (fun j => Fin.natAdd a (f j))
  | 0, _ => by ext σ; rfl
  | r + 1, f => by
      ext σ
      change cubeProdCochain b r (fun j => f j.castSucc)
            (((asymProj2 a b).comp σ).comp (frontFaceMap r 1)) *
          cubeCoordCochain b (f (Fin.last r))
            (((asymProj2 a b).comp σ).comp (backFaceMap r 1)) =
        cubeProdCochain (a + b) r (fun j => Fin.natAdd a (f j.castSucc))
            (σ.comp (frontFaceMap r 1)) *
          cubeCoordCochain (a + b) (Fin.natAdd a (f (Fin.last r)))
            (σ.comp (backFaceMap r 1))
      have h1 := congrFun (pullback_cubeProdCochain_asymProj2 a b r (fun j => f j.castSucc))
        (σ.comp (frontFaceMap r 1))
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      exact congrArg₂ (· * ·) h1 rfl

private lemma sum_kuhn_cup_asymProj1_asymProj2 (a b : ℕ) :
    ∑ π : Equiv.Perm (Fin (a + b)),
      cupCochain a b
        (cochainPullback (asymProj1 a b) a (cubeProdCochain a a id))
        (cochainPullback (asymProj2 a b) b (cubeProdCochain b b id))
        (kuhnSimplex (a + b) π) = 1 := by
  have hfront : frontFaceMap a b = shiftFaceMap 0 a (a + b) (by omega) := by
    have hc : frontSimplexHom a b = shiftSimplexHom 0 a (a + b) (by omega) := by
      ext i; simp [frontSimplexHom, shiftSimplexHom]
    unfold frontFaceMap shiftFaceMap; rw [hc]
  have hback : backFaceMap a b = shiftFaceMap a b (a + b) (by omega) := by
    have hc : backSimplexHom a b = shiftSimplexHom a b (a + b) (by omega) := by
      ext i; simp [backSimplexHom, shiftSimplexHom]
    unfold backFaceMap shiftFaceMap; rw [hc]
  have heval : ∀ π : Equiv.Perm (Fin (a + b)),
      cupCochain a b
        (cochainPullback (asymProj1 a b) a (cubeProdCochain a a id))
        (cochainPullback (asymProj2 a b) b (cubeProdCochain b b id))
        (kuhnSimplex (a + b) π) = if π = 1 then 1 else 0 := by
    intro π
    change cochainPullback (asymProj1 a b) a (cubeProdCochain a a id)
          ((kuhnSimplex (a + b) π).comp (frontFaceMap a b)) *
        cochainPullback (asymProj2 a b) b (cubeProdCochain b b id)
          ((kuhnSimplex (a + b) π).comp (backFaceMap a b)) = _
    rw [pullback_cubeProdCochain_asymProj1, pullback_cubeProdCochain_asymProj2, hfront, hback,
      cubeProdCochain_kuhn_shift (a + b) π a 0 (by omega) _,
      cubeProdCochain_kuhn_shift (a + b) π b a (by omega) _]
    simp only [id_eq]
    by_cases hπ : π = 1
    · subst hπ
      rw [if_pos rfl]
      have hp1 : ∏ j : Fin a,
          (if (1 : Equiv.Perm (Fin (a + b))) ⟨0 + j.val, by omega⟩ = Fin.castAdd b j
            then (1 : ZMod 2) else 0) = 1 := by
        apply Finset.prod_eq_one; intro j _
        rw [if_pos]; apply Fin.ext; simp
      have hp2 : ∏ j : Fin b,
          (if (1 : Equiv.Perm (Fin (a + b))) ⟨a + j.val, by omega⟩ = Fin.natAdd a j
            then (1 : ZMod 2) else 0) = 1 := by
        apply Finset.prod_eq_one; intro j _
        rw [if_pos]; apply Fin.ext; simp
      rw [hp1, hp2, mul_one]
    · rw [if_neg hπ]
      have hex : ∃ i : Fin (a + b), π i ≠ i := by
        by_contra hall; push_neg at hall; exact hπ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      by_cases hilt : i.val < a
      · let j : Fin a := ⟨i.val, hilt⟩
        have hzero : ∏ k : Fin a,
            (if π ⟨0 + k.val, by omega⟩ = Fin.castAdd b k then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have h1 : (⟨0 + j.val, by omega⟩ : Fin (a + b)) = i := Fin.ext (by simp [j])
          have h2 : Fin.castAdd b j = i := Fin.ext rfl
          rw [h1, h2, if_neg hi]
        rw [hzero, zero_mul]
      · let j : Fin b := ⟨i.val - a, by omega⟩
        have hzero : ∏ k : Fin b,
            (if π ⟨a + k.val, by omega⟩ = Fin.natAdd a k then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have h1 : (⟨a + j.val, by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp [j]; omega)
          have h2 : Fin.natAdd a j = i := Fin.ext (by dsimp [j]; omega)
          rw [h1, h2, if_neg hi]
        rw [hzero, mul_zero]
  simp_rw [heval]
  simp

private lemma exists_asymCubeProd_cup_nonzero (p q : ℕ) :
    ∃ (uL : RelSingCohomology (UnitCube (p + 1) × UnitCube (q + 1))
          (asymCubeProdLeftBdry (p + 1) (q + 1)) (p + 1))
      (uR : RelSingCohomology (UnitCube (p + 1) × UnitCube (q + 1))
          (asymCubeProdRightBdry (p + 1) (q + 1)) (q + 1)),
      relCupToSumSucc p q uL uR ≠ 0 := by
  let a := p + 1
  let b := q + 1
  -- Lift `cubeFundCocycle a` and `cubeFundCocycle b`
  have hbijA := relFamilyToRelMap_bijective (cubeOpenFace a) (cubeOpenFace_isOpen a) a
  obtain ⟨γA, hγA⟩ := hbijA.2 (toRelFamilyCohomologyClass (UnitCube a) (cubeOpenFace a) a (cubeFundCocycle a))
  obtain ⟨φA, rfl⟩ := Submodule.Quotient.mk_surjective _ γA
  have hrelA : Submodule.Quotient.mk
      (⟨⟨φA.1.1, fun i σ hσ => φA.1.2 σ (hσ.trans (Set.subset_iUnion (cubeOpenFace a) i))⟩, by
        apply Subtype.ext
        change coboundary (UnitCube a) a φA.1.1 = 0
        exact congrArg Subtype.val (LinearMap.mem_ker.mp φA.2)⟩ :
      LinearMap.ker (relFamilyCoboundary (UnitCube a) (cubeOpenFace a) a)) =
      Submodule.Quotient.mk (cubeFundCocycle a) := hγA
  rw [Submodule.Quotient.eq] at hrelA
  rcases hrelA with ⟨ηA, hηA⟩
  have hηA_val : coboundary (UnitCube a) p ηA.1 = φA.1.1 + cubeProdCochain a a id := by
    have h1 := congrArg (fun z : LinearMap.ker (relFamilyCoboundary (UnitCube a) (cubeOpenFace a) a) =>
      z.1.1) hηA
    change coboundary (UnitCube a) p ηA.1 = φA.1.1 - cubeProdCochain a a id at h1
    rw [h1]; ext σ; exact CharTwo.sub_eq_add _ _
  have hφA_coc : coboundary (UnitCube a) a φA.1.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp φA.2)
  have hbijB := relFamilyToRelMap_bijective (cubeOpenFace b) (cubeOpenFace_isOpen b) b
  obtain ⟨γB, hγB⟩ := hbijB.2 (toRelFamilyCohomologyClass (UnitCube b) (cubeOpenFace b) b (cubeFundCocycle b))
  obtain ⟨φB, rfl⟩ := Submodule.Quotient.mk_surjective _ γB
  have hrelB : Submodule.Quotient.mk
      (⟨⟨φB.1.1, fun i σ hσ => φB.1.2 σ (hσ.trans (Set.subset_iUnion (cubeOpenFace b) i))⟩, by
        apply Subtype.ext
        change coboundary (UnitCube b) b φB.1.1 = 0
        exact congrArg Subtype.val (LinearMap.mem_ker.mp φB.2)⟩ :
      LinearMap.ker (relFamilyCoboundary (UnitCube b) (cubeOpenFace b) b)) =
      Submodule.Quotient.mk (cubeFundCocycle b) := hγB
  rw [Submodule.Quotient.eq] at hrelB
  rcases hrelB with ⟨ηB, hηB⟩
  have hηB_val : coboundary (UnitCube b) q ηB.1 = φB.1.1 + cubeProdCochain b b id := by
    have h1 := congrArg (fun z : LinearMap.ker (relFamilyCoboundary (UnitCube b) (cubeOpenFace b) b) =>
      z.1.1) hηB
    change coboundary (UnitCube b) q ηB.1 = φB.1.1 - cubeProdCochain b b id at h1
    rw [h1]; ext σ; exact CharTwo.sub_eq_add _ _
  have hφB_coc : coboundary (UnitCube b) b φB.1.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp φB.2)
  let φL_ker : LinearMap.ker (relCoboundary (UnitCube a × UnitCube b) (asymCubeProdLeftBdry a b) a) :=
    ⟨⟨cochainPullback ContinuousMap.fst a φA.1.1, fun σ hσ => by
      apply φA.1.2; rintro _ ⟨t, rfl⟩; exact cubeBdry_subset_openCollar a (hσ ⟨t, rfl⟩)⟩, by
      apply Subtype.ext
      change coboundary _ a (cochainPullback ContinuousMap.fst a φA.1.1) = 0
      rw [← cochainPullback_coboundary, hφA_coc, map_zero]⟩
  let φR_ker : LinearMap.ker (relCoboundary (UnitCube a × UnitCube b) (asymCubeProdRightBdry a b) b) :=
    ⟨⟨cochainPullback ContinuousMap.snd b φB.1.1, fun σ hσ => by
      apply φB.1.2; rintro _ ⟨t, rfl⟩; exact cubeBdry_subset_openCollar b (hσ ⟨t, rfl⟩)⟩, by
      apply Subtype.ext
      change coboundary _ b (cochainPullback ContinuousMap.snd b φB.1.1) = 0
      rw [← cochainPullback_coboundary, hφB_coc, map_zero]⟩
  let uL : RelSingCohomology (UnitCube a × UnitCube b) (asymCubeProdLeftBdry a b) a :=
    Submodule.Quotient.mk φL_ker
  let uR : RelSingCohomology (UnitCube a × UnitCube b) (asymCubeProdRightBdry a b) b :=
    Submodule.Quotient.mk φR_ker
  refine ⟨uL, uR, ?_⟩
  intro hzero
  change Submodule.Quotient.mk _ = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨ψ, hψ⟩
  have hψ_val : coboundary (UnitCube a × UnitCube b) (a + q) ψ.1 =
      cupCochain a b (cochainPullback ContinuousMap.fst a φA.1.1)
        (cochainPullback ContinuousMap.snd b φB.1.1) :=
    congrArg (fun z : LinearMap.ker (relSumCoboundary (UnitCube a × UnitCube b)
        (asymCubeProdLeftBdry a b) (asymCubeProdRightBdry a b) (a + b)) => z.1.1) hψ
  let φ₁ : SingCochain (UnitCube (a + b)) a := cochainPullback (asymProj1 a b) a φA.1.1
  let φ₂ : SingCochain (UnitCube (a + b)) b := cochainPullback (asymProj2 a b) b φB.1.1
  let Φ₁ : SingCochain (UnitCube (a + b)) a := cochainPullback (asymProj1 a b) a (cubeProdCochain a a id)
  let Φ₂ : SingCochain (UnitCube (a + b)) b := cochainPullback (asymProj2 a b) b (cubeProdCochain b b id)
  let η₁ : SingCochain (UnitCube (a + b)) p := cochainPullback (asymProj1 a b) p ηA.1
  let η₂ : SingCochain (UnitCube (a + b)) q := cochainPullback (asymProj2 a b) q ηB.1
  have hψ_pull : coboundary (UnitCube (a + b)) (a + q)
      (cochainPullback (asymCubeToProd a b) (a + q) ψ.1) = cupCochain a b φ₁ φ₂ := by
    rw [← cochainPullback_coboundary, hψ_val]
    change cochainPullback (asymCubeToProd a b) (a + b)
        (cupCochain a b (cochainPullback ContinuousMap.fst a φA.1.1)
          (cochainPullback ContinuousMap.snd b φB.1.1)) = cupCochain a b φ₁ φ₂
    rw [cochainPullback_cupCochain]; rfl
  let ψ' : RelFamilyCochain (UnitCube (a + b)) (cubeClosedFace (a + b)) (a + q) :=
    ⟨cochainPullback (asymCubeToProd a b) (a + q) ψ.1, fun k σ hσ => by
      by_cases hk : k.val < a
      · apply ψ.2.1
        rintro _ ⟨t, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨k.val, hk⟩, hσ ⟨t, rfl⟩⟩
      · apply ψ.2.2
        rintro _ ⟨t, rfl⟩
        have hidx : Fin.natAdd a ⟨k.val - a, by omega⟩ = k := Fin.ext (by dsimp; omega)
        refine Set.mem_iUnion.mpr ⟨⟨k.val - a, by omega⟩, ?_⟩
        change ((σ t (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ) = 0 ∨
          (σ t (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ) = 1)
        rw [hidx]; exact hσ ⟨t, rfl⟩⟩
  have hdeg : p + b = a + q := by omega
  let χ₁ : RelFamilyCochain (UnitCube (a + b)) (cubeClosedFace (a + b)) (a + q) :=
    ⟨cochainCast hdeg (cupCochain p b η₁ φ₂), fun k σ hσ => by
      rw [cochainCast_apply]
      set τ := σ.comp (SimplexCategory.toTop.map (CategoryTheory.eqToHom (congrArg SimplexCategory.mk hdeg)))
      have hτ : Set.range τ ⊆ cubeClosedFace (a + b) k := by
        rintro _ ⟨t, rfl⟩; exact hσ ⟨_, rfl⟩
      change η₁ (τ.comp (frontFaceMap p b)) * φ₂ (τ.comp (backFaceMap p b)) = 0
      by_cases hk : k.val < a
      · have hzero1 : η₁ (τ.comp (frontFaceMap p b)) = 0 := by
          apply ηA.2 ⟨k.val, hk⟩
          rintro _ ⟨t, rfl⟩
          exact cubeClosedFace_subset_openFace a ⟨k.val, hk⟩ (hτ ⟨frontFaceMap p b t, rfl⟩)
        rw [hzero1, zero_mul]
      · have hzero2 : φ₂ (τ.comp (backFaceMap p b)) = 0 := by
          apply φB.1.2
          rintro _ ⟨t, rfl⟩
          have hidx : Fin.natAdd a ⟨k.val - a, by omega⟩ = k := Fin.ext (by dsimp; omega)
          refine Set.mem_iUnion.mpr ⟨⟨k.val - a, by omega⟩, ?_⟩
          change ((τ (backFaceMap p b t) (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ) < 1 / 4 ∨
            3 / 4 < (τ (backFaceMap p b t) (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ))
          rw [hidx]
          exact cubeClosedFace_subset_openFace (a + b) k (hτ ⟨backFaceMap p b t, rfl⟩)
        rw [hzero2, mul_zero]⟩
  let χ₂ : RelFamilyCochain (UnitCube (a + b)) (cubeClosedFace (a + b)) (a + q) :=
    ⟨cupCochain a q Φ₁ η₂, fun k σ hσ => by
      change Φ₁ (σ.comp (frontFaceMap a q)) * η₂ (σ.comp (backFaceMap a q)) = 0
      by_cases hk : k.val < a
      · have hzero1 : Φ₁ (σ.comp (frontFaceMap a q)) = 0 := by
          apply cubeProdCochain_vanish_on_openFace a a id ⟨k.val, hk⟩
          rintro _ ⟨t, rfl⟩
          exact cubeClosedFace_subset_openFace a ⟨k.val, hk⟩ (hσ ⟨frontFaceMap a q t, rfl⟩)
        rw [hzero1, zero_mul]
      · have hzero2 : η₂ (σ.comp (backFaceMap a q)) = 0 := by
          apply ηB.2 ⟨k.val - a, by omega⟩
          rintro _ ⟨t, rfl⟩
          have hidx : Fin.natAdd a ⟨k.val - a, by omega⟩ = k := Fin.ext (by dsimp; omega)
          change ((σ (backFaceMap a q t) (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ) < 1 / 4 ∨
            3 / 4 < (σ (backFaceMap a q t) (Fin.natAdd a ⟨k.val - a, by omega⟩) : ℝ))
          rw [hidx]
          exact cubeClosedFace_subset_openFace (a + b) k (hσ ⟨backFaceMap a q t, rfl⟩)
        rw [hzero2, mul_zero]⟩
  have hφ₂_coc : coboundary (UnitCube (a + b)) b φ₂ = 0 := by
    rw [← cochainPullback_coboundary, hφB_coc, map_zero]
  have hΦ₁_coc : coboundary (UnitCube (a + b)) a Φ₁ = 0 := by
    rw [← cochainPullback_coboundary, coboundary_cubeProdCochain, map_zero]
  have hη₁_cob : coboundary (UnitCube (a + b)) p η₁ = φ₁ + Φ₁ := by
    rw [← cochainPullback_coboundary, hηA_val, map_add]
  have hη₂_cob : coboundary (UnitCube (a + b)) q η₂ = φ₂ + Φ₂ := by
    rw [← cochainPullback_coboundary, hηB_val, map_add]
  have hχ₁_cob : coboundary (UnitCube (a + b)) (a + q) χ₁.1 = cupCochain a b (φ₁ + Φ₁) φ₂ := by
    change coboundary (UnitCube (a + b)) (a + q) (cochainCast hdeg (cupCochain p b η₁ φ₂)) = _
    rw [coboundary_cochainCast hdeg, coboundary_cupCochain, hφ₂_coc, map_zero, add_zero, hη₁_cob]
    have hcast : ∀ {m₁ m₂ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₁) (c : SingCochain (UnitCube (a + b)) m₂),
        cochainCast h1 (cochainCast h2 c) = c := fun h1 _ _ => by subst h1; rfl
    exact hcast (congrArg (· + 1) hdeg) _ _
  have hχ₂_cob : coboundary (UnitCube (a + b)) (a + q) χ₂.1 = cupCochain a b Φ₁ (φ₂ + Φ₂) := by
    change coboundary (UnitCube (a + b)) (a + q) (cupCochain a q Φ₁ η₂) = _
    rw [coboundary_cupCochain, hΦ₁_coc, map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
      zero_add, hη₂_cob]
  have hcomb : coboundary (UnitCube (a + b)) (a + q) (ψ' + χ₁ + χ₂).1 = cupCochain a b Φ₁ Φ₂ := by
    change coboundary (UnitCube (a + b)) (a + q) (ψ'.1 + χ₁.1 + χ₂.1) = _
    rw [map_add, map_add, hψ_pull, hχ₁_cob, hχ₂_cob, map_add, LinearMap.add_apply, map_add]
    ext σ
    simp only [Pi.add_apply]
    let x1 := cupCochain a b φ₁ φ₂ σ
    let x2 := cupCochain a b Φ₁ φ₂ σ
    let x3 := cupCochain a b Φ₁ Φ₂ σ
    change x1 + (x1 + x2) + (x2 + x3) = x3
    have h11 : x1 + x1 = 0 := CharTwo.add_self_eq_zero x1
    have h22 : x2 + x2 = 0 := CharTwo.add_self_eq_zero x2
    calc x1 + (x1 + x2) + (x2 + x3) = (x1 + x1) + (x2 + x2) + x3 := by abel
      _ = x3 := by rw [h11, h22, add_zero, zero_add]
  have hsum0 : ∑ π : Equiv.Perm (Fin (a + b)),
      coboundary (UnitCube (a + b)) (a + q) (ψ' + χ₁ + χ₂).1 (kuhnSimplex (a + b) π) = 0 :=
    sum_kuhnSimplex_coboundary_eq_zero (a + q) (ψ' + χ₁ + χ₂)
  rw [hcomb] at hsum0
  have hsum1 : ∑ π : Equiv.Perm (Fin (a + b)),
      cupCochain a b Φ₁ Φ₂ (kuhnSimplex (a + b) π) = 1 :=
    sum_kuhn_cup_asymProj1_asymProj2 a b
  rw [hsum1] at hsum0
  exact one_ne_zero hsum0

/-! ### Rank-1 relative cohomology for asymmetric cube products -/

private lemma relCohomologyMap_comp_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y)
    (hAB : ∀ x, e x ∈ B ↔ x ∈ A) (k : ℕ)
    (x : RelSingCohomology Y B k) :
    relCohomologyMap (e.symm : C(Y, X))
        (fun y hy => (hAB (e.symm y)).mp (by simpa using hy)) k
        (relCohomologyMap (e : C(X, Y)) (fun z hz => (hAB z).mpr hz) k x) = x := by
  cases k with
  | zero =>
      apply Subtype.ext; apply Subtype.ext; ext σ
      exact congrArg x.1.1 (by apply ContinuousMap.ext; intro t; exact e.apply_symm_apply (σ t))
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
          exact congrArg φ.1.1 (by apply ContinuousMap.ext; intro t; exact e.apply_symm_apply (σ t))

private lemma finrank_asymCubeProdLeftBdry (p q : ℕ) (hp : 1 ≤ p) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (UnitCube (p + 1) × UnitCube (q + 1))
        (asymCubeProdLeftBdry (p + 1) (q + 1)) (p + 1)) = 1 := by
  -- Retract the second factor `UnitCube (q + 1)` to a point, comparing with `UnitCube (p + 1) × UnitCube (p + 1)`
  let z0p : UnitCube (p + 1) := fun _ => 0
  let z0q : UnitCube (q + 1) := fun _ => 0
  let f : C(UnitCube (p + 1) × UnitCube (q + 1), UnitCube (p + 1) × UnitCube (p + 1)) :=
    ⟨fun x => (x.1, z0p), continuous_fst.prod_mk continuous_const⟩
  let g : C(UnitCube (p + 1) × UnitCube (p + 1), UnitCube (p + 1) × UnitCube (q + 1)) :=
    ⟨fun x => (x.1, z0q), continuous_fst.prod_mk continuous_const⟩
  have hf : Set.MapsTo f (asymCubeProdLeftBdry (p + 1) (q + 1)) (cubeProdLeftBdry (p + 1)) :=
    fun _ hx => hx
  have hg : Set.MapsTo g (cubeProdLeftBdry (p + 1)) (asymCubeProdLeftBdry (p + 1) (q + 1)) :=
    fun _ hx => hx
  -- Actually, use `relCohomologyMap` via the 5-lemma / pair LES directly on `UnitCube (p + 1) × UnitCube (q + 1)`!
  -- Even simpler: `UnitCube (p + 1) × UnitCube (q + 1)` is contractible and `asymCubeProdLeftBdry ≃ₕ Sphere p`!
  -- Wait: `finrank_cubeProdLeftBdry` is already proved for `(p + 1, p + 1)`, and `f`, `g` induce
  -- a homotopy equivalence of pairs `(I^{p+1} × I^{q+1}, ∂I^{p+1} × I^{q+1}) ≃ (I^{p+1} × I^{p+1}, ∂I^{p+1} × I^{p+1})`!
  -- Let's use the pair LES directly on `(I^{p+1} × I^{q+1}, ∂I^{p+1} × I^{q+1})` since both total spaces
  -- are contractible and `∂I^{p+1} × I^{q+1} ≃ₕ ∂I^{p+1} × I^{p+1}`!
  have h1 : Module.finrank (ZMod 2)
      (RelSingCohomology (UnitCube (p + 1) × UnitCube (p + 1))
        (cubeProdLeftBdry (p + 1)) (p + 1)) = 1 :=
    finrank_cubeProdLeftBdry p hp
  -- Show `H^k(I^{p+1} × I^{q+1}) = 0` for `k ≥ 1` via contractibility (`f` & `g` on `I^{p+1} × I^{q+1}`!)
  let hfg_tot : ContinuousMap.Homotopy (f.comp g)
      (ContinuousMap.id (UnitCube (p + 1) × UnitCube (p + 1))) :=
    { toFun := fun t => (t.2.1, fun i => ⟨(t.1 : ℝ) * (t.2.2 i : ℝ),
        ⟨mul_nonneg t.1.2.1 (t.2.2 i).2.1, mul_le_one₀ t.1.2.2 (t.2.2 i).2.1 (t.2.2 i).2.2⟩⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prod_mk ?_
        apply continuous_pi; intro i; apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
      map_zero_left := fun x => by ext i <;> simp [f, g, z0p]
      map_one_left := fun x => by ext i <;> simp }
  let hgf_tot : ContinuousMap.Homotopy (g.comp f)
      (ContinuousMap.id (UnitCube (p + 1) × UnitCube (q + 1))) :=
    { toFun := fun t => (t.2.1, fun i => ⟨(t.1 : ℝ) * (t.2.2 i : ℝ),
        ⟨mul_nonneg t.1.2.1 (t.2.2 i).2.1, mul_le_one₀ t.1.2.2 (t.2.2 i).2.1 (t.2.2 i).2.2⟩⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prod_mk ?_
        apply continuous_pi; intro i; apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
      map_zero_left := fun x => by ext i <;> simp [f, g, z0q]
      map_one_left := fun x => by ext i <;> simp }
  -- Use the pair LES on both spaces: `H^p(A) ≃ H^{p+1}(X, A)`
  let A1 := asymCubeProdLeftBdry (p + 1) (q + 1)
  let A2 := cubeProdLeftBdry (p + 1)
  let fA : C(A1, A2) := ⟨fun x => ⟨f x.1, hf x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let gA : C(A2, A1) := ⟨fun x => ⟨g x.1, hg x.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfgA : ContinuousMap.Homotopy (fA.comp gA) (ContinuousMap.id A2) :=
    { toFun := fun t => ⟨hfg_tot (t.1, t.2.1), t.2.2⟩
      continuous_toFun := (hfg_tot.continuous.comp
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hfg_tot.map_zero_left x.1)
      map_one_left := fun x => Subtype.ext (hfg_tot.map_one_left x.1) }
  have hgfA : ContinuousMap.Homotopy (gA.comp fA) (ContinuousMap.id A1) :=
    { toFun := fun t => ⟨hgf_tot (t.1, t.2.1), t.2.2⟩
      continuous_toFun := (hgf_tot.continuous.comp
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hgf_tot.map_zero_left x.1)
      map_one_left := fun x => Subtype.ext (hgf_tot.map_one_left x.1) }
  have hcomp_eq : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (u : C(Y, Z)) (v : C(X, Y)) (k : ℕ),
      cohomologyMap (u.comp v) k = (cohomologyMap v k).comp (cohomologyMap u k) := by
    intro X Y Z _ _ _ u v k; apply LinearMap.ext; intro x
    cases k with
    | zero => apply Subtype.ext; rfl
    | succ n => induction x using Submodule.Quotient.induction_on with | _ φ => rfl
  have hid_eq : ∀ {X : Type} [TopologicalSpace X] (k : ℕ),
      cohomologyMap (ContinuousMap.id X) k = LinearMap.id := by
    intro X _ k; apply LinearMap.ext; intro x
    cases k with
    | zero => apply Subtype.ext; rfl
    | succ n => induction x using Submodule.Quotient.induction_on with | _ φ => rfl
  have eA : SingCohomology A2 p ≃ₗ[ZMod 2] SingCohomology A1 p :=
    LinearEquiv.ofLinear (cohomologyMap fA p) (cohomologyMap gA p)
      (by rw [← hcomp_eq, HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hgfA p, hid_eq])
      (by rw [← hcomp_eq, HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hfgA p, hid_eq])
  have eX : ∀ k, SingCohomology (UnitCube (p + 1) × UnitCube (p + 1)) k ≃ₗ[ZMod 2]
      SingCohomology (UnitCube (p + 1) × UnitCube (q + 1)) k := fun k =>
    LinearEquiv.ofLinear (cohomologyMap f k) (cohomologyMap g k)
      (by rw [← hcomp_eq, HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hgf_tot k, hid_eq])
      (by rw [← hcomp_eq, HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hfg_tot k, hid_eq])
  -- Both `X1 = I^{p+1} × I^{q+1}` and `X2 = I^{p+1} × I^{p+1}` are contractible so `H^p = H^{p+1} = 0`
  have hsubX2 : ∀ k : ℕ, Subsingleton (SingCohomology (UnitCube (p + 1) × UnitCube (p + 1)) (k + 1)) := by
    intro k
    let H : ContinuousMap.Homotopy
        (ContinuousMap.id (UnitCube (p + 1) × UnitCube (p + 1)))
        (ContinuousMap.const _ (z0p, z0p)) :=
      { toFun := fun t =>
          (fun i => ⟨(1 - (t.1 : ℝ)) * (t.2.1 i : ℝ),
            ⟨mul_nonneg (sub_nonneg.mpr t.1.2.2) (t.2.1 i).2.1,
             mul_le_one₀ (by linarith [t.1.2.1]) (t.2.1 i).2.1 (t.2.1 i).2.2⟩⟩,
           fun i => ⟨(1 - (t.1 : ℝ)) * (t.2.2 i : ℝ),
            ⟨mul_nonneg (sub_nonneg.mpr t.1.2.2) (t.2.2 i).2.1,
             mul_le_one₀ (by linarith [t.1.2.1]) (t.2.2 i).2.1 (t.2.2 i).2.2⟩⟩)
        continuous_toFun := by
          refine Continuous.prod_mk ?_ ?_
          · apply continuous_pi; intro i; apply Continuous.subtype_mk
            exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
          · apply continuous_pi; intro i; apply Continuous.subtype_mk
            exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
        map_zero_left := fun x => by ext i <;> simp
        map_one_left := fun x => by ext i <;> simp [z0p] }
    have hhi := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H (k + 1)
    let toU : C(UnitCube (p + 1) × UnitCube (p + 1), PUnit) := ContinuousMap.const _ PUnit.unit
    let fromU : C(PUnit, UnitCube (p + 1) × UnitCube (p + 1)) := ContinuousMap.const _ (z0p, z0p)
    have hconst : fromU.comp toU = ContinuousMap.const _ (z0p, z0p) :=
      ContinuousMap.ext fun _ => rfl
    haveI : Subsingleton (SingCohomology PUnit (k + 1)) := by
      -- Pull back from `Sphere 1`? No, prove directly in 10 lines!
      let c : ∀ r : ℕ, SingSimplex PUnit r := fun _ => ContinuousMap.const _ PUnit.unit
      have huniq : ∀ {r : ℕ} (σ : SingSimplex PUnit r), σ = c r := fun _ => by ext t
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          change Submodule.Quotient.mk φ = Submodule.Quotient.mk ψ
          rw [Submodule.Quotient.eq]
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hkz : ∀ z : LinearMap.ker (coboundary PUnit (k + 1)), z.1 = 0 := by
              intro z; ext σ; rw [huniq σ]
              have hz := congrFun (LinearMap.mem_ker.mp z.2) (c (k + 2))
              change ∑ j : Fin (k + 3), z.1 ((c (k + 2)).comp (faceMap j)) = 0 at hz
              have hc : ∀ j : Fin (k + 3), (c (k + 2)).comp (faceMap j) = c (k + 1) := fun _ => huniq _
              simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hz
              have hodd : ((k + 3 : ℕ) : ZMod 2) = 1 := by
                have hk : k + 3 = 2 * (r + 1) + 1 := by omega
                rw [hk]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2]; simp
              rw [nsmul_eq_mul, hodd, one_mul] at hz; exact hz
            refine ⟨0, ?_⟩; apply Subtype.ext; rw [map_zero]
            change (0 : SingCochain PUnit (k + 1)) = φ.1 - ψ.1
            rw [hkz φ, hkz ψ, sub_zero]
          · refine ⟨fun _ => (φ.1 - ψ.1) (c (k + 1)), ?_⟩
            apply Subtype.ext; ext σ; rw [huniq σ]
            change ∑ _ : Fin (k + 2), (φ.1 - ψ.1) (c (k + 1)) = (φ.1 - ψ.1) (c (k + 1))
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
              have hk : k + 2 = 2 * (r + 1) + 1 := by omega
              rw [hk]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2]; simp
            rw [hodd, one_mul]
    refine ⟨fun a b => ?_⟩
    have ha : a = cohomologyMap (ContinuousMap.const _ (z0p, z0p)) (k + 1) a := by
      rw [← hhi, hid_eq]; rfl
    have hb : b = cohomologyMap (ContinuousMap.const _ (z0p, z0p)) (k + 1) b := by
      rw [← hhi, hid_eq]; rfl
    rw [ha, hb, ← hconst, hcomp_eq]
    change cohomologyMap toU (k + 1) (cohomologyMap fromU (k + 1) a) =
      cohomologyMap toU (k + 1) (cohomologyMap fromU (k + 1) b)
    rw [Subsingleton.elim (cohomologyMap fromU (k + 1) a) (cohomologyMap fromU (k + 1) b)]
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  change p = p' + 1 at hp'
  subst hp'
  haveI : Subsingleton (SingCohomology (UnitCube (p' + 1 + 1) × UnitCube (p' + 1 + 1)) (p' + 1)) :=
    hsubX2 p'
  haveI : Subsingleton (SingCohomology (UnitCube (p' + 1 + 1) × UnitCube (p' + 1 + 1)) (p' + 1 + 1)) :=
    hsubX2 (p' + 1)
  haveI : Subsingleton (SingCohomology (UnitCube (p' + 1 + 1) × UnitCube (q + 1)) (p' + 1)) :=
    (eX (p' + 1)).symm.toEquiv.subsingleton
  haveI : Subsingleton (SingCohomology (UnitCube (p' + 1 + 1) × UnitCube (q + 1)) (p' + 1 + 1)) :=
    (eX (p' + 1 + 1)).symm.toEquiv.subsingleton
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have eLES1 : SingCohomology A1 (p' + 1) ≃ₗ[ZMod 2]
      RelSingCohomology (UnitCube (p' + 1 + 1) × UnitCube (q + 1)) A1 (p' + 1 + 1) :=
    HopfInvariantOne.Impl.Cohomology.SphereCoho.equivOfExactZero
      (cohomologyMap (subtypeIncl A1) (p' + 1)) (δ _ A1 (p' + 1)) (relToAbsMap _ A1 (p' + 1 + 1))
      ((hδ _ A1).2 (p' + 1)).2.1 ((hδ _ A1).2 (p' + 1)).2.2
  have eLES2 : SingCohomology A2 (p' + 1) ≃ₗ[ZMod 2]
      RelSingCohomology (UnitCube (p' + 1 + 1) × UnitCube (p' + 1 + 1)) A2 (p' + 1 + 1) :=
    HopfInvariantOne.Impl.Cohomology.SphereCoho.equivOfExactZero
      (cohomologyMap (subtypeIncl A2) (p' + 1)) (δ _ A2 (p' + 1)) (relToAbsMap _ A2 (p' + 1 + 1))
      ((hδ _ A2).2 (p' + 1)).2.1 ((hδ _ A2).2 (p' + 1)).2.2
  rw [← eLES1.finrank_eq, ← eA.finrank_eq, eLES2.finrank_eq]
  exact h1

private lemma finrank_asymCubeProdRightBdry (p q : ℕ) (hq : 1 ≤ q) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (UnitCube (p + 1) × UnitCube (q + 1))
        (asymCubeProdRightBdry (p + 1) (q + 1)) (q + 1)) = 1 := by
  let sw : (UnitCube (q + 1) × UnitCube (p + 1)) ≃ₜ (UnitCube (p + 1) × UnitCube (q + 1)) :=
    Homeomorph.prodComm (UnitCube (q + 1)) (UnitCube (p + 1))
  have hsw : ∀ x, sw x ∈ asymCubeProdRightBdry (p + 1) (q + 1) ↔
      x ∈ asymCubeProdLeftBdry (q + 1) (p + 1) := fun _ => Iff.rfl
  let e : RelSingCohomology (UnitCube (p + 1) × UnitCube (q + 1))
        (asymCubeProdRightBdry (p + 1) (q + 1)) (q + 1) ≃ₗ[ZMod 2]
      RelSingCohomology (UnitCube (q + 1) × UnitCube (p + 1))
        (asymCubeProdLeftBdry (q + 1) (p + 1)) (q + 1) :=
    LinearEquiv.ofLinear
      (relCohomologyMap (sw : C(_, _)) (fun x hx => (hsw x).mpr hx) (q + 1))
      (relCohomologyMap (sw.symm : C(_, _)) (fun y hy => (hsw (sw.symm y)).mp (by simpa using hy)) (q + 1))
      (by
        apply LinearMap.ext; intro x
        have hsw' : ∀ y, sw.symm y ∈ asymCubeProdLeftBdry (q + 1) (p + 1) ↔
            y ∈ asymCubeProdRightBdry (p + 1) (q + 1) := fun y => by
          simpa [sw] using (hsw (sw.symm y)).symm
        exact relCohomologyMap_comp_symm sw.symm hsw' (q + 1) x)
      (by
        apply LinearMap.ext; intro y
        exact relCohomologyMap_comp_symm sw hsw (q + 1) y)
  rw [e.finrank_eq]
  exact finrank_asymCubeProdLeftBdry q p hq

/-- Asymmetric disk-product relative cup product nonvanishing (`p ≥ 1`, `q ≥ 1`). -/
theorem asymDiskProdCup :
    ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      ∀ (α : RelSingCohomology (ClosedBall (p + 1) × ClosedBall (q + 1))
            (asymDiskProdLeftBdry (p + 1) (q + 1)) (p + 1))
        (β : RelSingCohomology (ClosedBall (p + 1) × ClosedBall (q + 1))
            (asymDiskProdRightBdry (p + 1) (q + 1)) (q + 1)),
        α ≠ 0 → β ≠ 0 → relCupToSumSucc p q α β ≠ 0 := by
  intro p q hp hq α β hα hβ
  let e : (UnitCube (p + 1) × UnitCube (q + 1)) ≃ₜ (ClosedBall (p + 1) × ClosedBall (q + 1)) :=
    Homeomorph.prodCongr (cubeToBall p) (cubeToBall q)
  have hL : ∀ x, e x ∈ asymDiskProdLeftBdry (p + 1) (q + 1) ↔
      x ∈ asymCubeProdLeftBdry (p + 1) (q + 1) :=
    fun x => cubeToBall_mem_sphere_iff p x.1
  have hR : ∀ x, e x ∈ asymDiskProdRightBdry (p + 1) (q + 1) ↔
      x ∈ asymCubeProdRightBdry (p + 1) (q + 1) :=
    fun x => cubeToBall_mem_sphere_iff q x.2
  let α' := relCohomologyMap (e : C(_, _)) (fun x hx => (hL x).mpr hx) (p + 1) α
  let β' := relCohomologyMap (e : C(_, _)) (fun x hx => (hR x).mpr hx) (q + 1) β
  have hα' : α' ≠ 0 := by
    intro h0
    have h1 := relCohomologyMap_comp_symm e hL (p + 1) α
    change relCohomologyMap (e.symm : C(_, _)) _ (p + 1) α' = α at h1
    rw [h0, map_zero] at h1; exact hα h1.symm
  have hβ' : β' ≠ 0 := by
    intro h0
    have h1 := relCohomologyMap_comp_symm e hR (q + 1) β
    change relCohomologyMap (e.symm : C(_, _)) _ (q + 1) β' = β at h1
    rw [h0, map_zero] at h1; exact hβ h1.symm
  obtain ⟨uL, uR, hcup⟩ := exists_asymCubeProd_cup_nonzero p q
  have huL : uL ≠ 0 := fun h0 => by rw [h0, map_zero, LinearMap.zero_apply] at hcup; exact hcup rfl
  have huR : uR ≠ 0 := fun h0 => by rw [h0, map_zero] at hcup; exact hcup rfl
  have heqα : α' = uL := eq_of_finrank_one_zmod2 (finrank_asymCubeProdLeftBdry p q hp) hα' huL
  have heqβ : β' = uR := eq_of_finrank_one_zmod2 (finrank_asymCubeProdRightBdry p q hq) hβ' huR
  have hcup' : relCupToSumSucc p q α' β' ≠ 0 := by rw [heqα, heqβ]; exact hcup
  intro hzero
  have hnat := relSumCohomologyMap_relCupToSumSucc (e : C(_, _))
    (fun x hx => (hL x).mpr hx) (fun x hx => (hR x).mpr hx) p q α β
  rw [hzero, map_zero] at hnat
  exact hcup' hnat.symm

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.AsymDiskCup

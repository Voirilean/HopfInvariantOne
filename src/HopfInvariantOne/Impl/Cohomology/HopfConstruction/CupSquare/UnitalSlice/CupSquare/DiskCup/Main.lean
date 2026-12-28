import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair

/-!
# Nonvanishing of the Relative Cup Product on `D^n × D^n` (`M3H3C2B`)

Delivers
`HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.diskProdCupNonzero : DiskProdCupNonzeroBundle`.

## Proof Outline
1. Using `MultiOpenSmall.relFamilyToRelMap_bijective`, lift the explicit fundamental
   family cocycle `Φ_{m+1} = ω_0 ⌣ … ⌣ ω_m` from `RelFamilyCohomology (I^{m+1}) (cubeOpenFace (m+1))`
   to `RelSingCohomology (I^{m+1}) (cubeOpenCollar (m+1)) (m+1)`.
2. Pull back along `snd` and `fst` to obtain relative classes `uR, uL` on
   `(I^{m+1} × I^{m+1}; I^{m+1} × ∂I^{m+1}, ∂I^{m+1} × I^{m+1})`.
3. Pull back `relCupToSumSucc m m uR uL` along `cubeProdToDouble (m+1) : I^{2m+2} → I^{m+1} × I^{m+1}`,
   compare with `(cubeProj2)* Φ_{m+1} ⌣ (cubeProj1)* Φ_{m+1}` via Leibniz's rule, and evaluate
   on the Kuhn triangulation (`KuhnCup.sum_kuhn_cup_proj2_proj1` and
   `KuhnCup.sum_kuhnSimplex_coboundary_eq_zero`) to show `relCupToSumSucc m m uR uL ≠ 0`.
4. Hence `uR ≠ 0` and `uL ≠ 0`. By `CubePair.finrank_cubeProdRightBdry`,
   `CubePair.finrank_cubeProdLeftBdry`, and `CubePair.eq_of_finrank_one_zmod2`, any nonzero
   classes on `I^{m+1} × I^{m+1}` equal `uR` and `uL`.
5. Transport across the pair homeomorphism `CubePair.cubeProdToBallProd m` to conclude
   `DiskProdCupNonzeroBundle`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.MultiOpenSmall
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair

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

private lemma relSumCohomologyMap_relCupToSumSucc
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ B₁ : Set X} {A₂ B₂ : Set Y}
    (f : C(X, Y)) (hA : Set.MapsTo f A₁ A₂) (hB : Set.MapsTo f B₁ B₂)
    (p q : ℕ)
    (x : RelSingCohomology Y A₂ (p + 1)) (y : RelSingCohomology Y B₂ (q + 1)) :
    relSumCohomologyMap f hA hB ((p + 1) + (q + 1)) (relCupToSumSucc p q x y) =
      relCupToSumSucc p q
        (relCohomologyMap f hA (p + 1) x)
        (relCohomologyMap f hB (q + 1) y) := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; apply Subtype.ext
      exact cochainPullback_cupCochain f (p + 1) (q + 1) φ.1.1 ψ.1.1

/-- Explicit pair of classes `(uR, uL)` on `UnitCube (m + 1) × UnitCube (m + 1)`
whose relative cup product is nonzero. -/
private lemma exists_cubeProd_cup_nonzero (m : ℕ) :
    ∃ (uR : RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1))
          (cubeProdRightBdry (m + 1)) (m + 1))
      (uL : RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1))
          (cubeProdLeftBdry (m + 1)) (m + 1)),
      relCupToSumSucc m m uR uL ≠ 0 := by
  let n := m + 1
  -- Lift `cubeFundCocycle n` along `relFamilyToRelMap`
  have hbij := relFamilyToRelMap_bijective (cubeOpenFace n) (cubeOpenFace_isOpen n) n
  obtain ⟨γ, hγ⟩ := hbij.2 (toRelFamilyCohomologyClass (UnitCube n) (cubeOpenFace n) n (cubeFundCocycle n))
  have hγ_surj : ∃ φ : LinearMap.ker (relCoboundary (UnitCube (m + 1)) (cubeOpenCollar (m + 1)) (m + 1)),
      Submodule.Quotient.mk φ = γ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨φ, rfl⟩ := hγ_surj
  have hrel_eq : Submodule.Quotient.mk
      (⟨⟨φ.1.1, fun i σ hσ => φ.1.2 σ (hσ.trans (Set.subset_iUnion (cubeOpenFace n) i))⟩, by
        apply Subtype.ext
        change coboundary (UnitCube n) n φ.1.1 = 0
        exact congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)⟩ :
      LinearMap.ker (relFamilyCoboundary (UnitCube n) (cubeOpenFace n) n)) =
      Submodule.Quotient.mk (cubeFundCocycle n) := hγ
  rw [Submodule.Quotient.eq] at hrel_eq
  rcases hrel_eq with ⟨η, hη⟩
  have hη_val : coboundary (UnitCube n) m η.1 = φ.1.1 + cubeProdCochain n n id := by
    have h1 := congrArg (fun z : LinearMap.ker (relFamilyCoboundary (UnitCube n) (cubeOpenFace n) n) =>
      z.1.1) hη
    change coboundary (UnitCube n) m η.1 = φ.1.1 - cubeProdCochain n n id at h1
    rw [h1]
    ext σ
    exact CharTwo.sub_eq_add _ _
  have hφ_coc : coboundary (UnitCube n) n φ.1.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp φ.2)
  -- Define `uR` and `uL` on `UnitCube n × UnitCube n`
  let φR_ker : LinearMap.ker (relCoboundary (UnitCube n × UnitCube n) (cubeProdRightBdry n) n) :=
    ⟨⟨cochainPullback ContinuousMap.snd n φ.1.1, fun σ hσ => by
      apply φ.1.2
      rintro _ ⟨t, rfl⟩
      exact cubeBdry_subset_openCollar n (hσ ⟨t, rfl⟩)⟩, by
      apply Subtype.ext
      change coboundary _ n (cochainPullback ContinuousMap.snd n φ.1.1) = 0
      rw [← cochainPullback_coboundary, hφ_coc, map_zero]⟩
  let φL_ker : LinearMap.ker (relCoboundary (UnitCube n × UnitCube n) (cubeProdLeftBdry n) n) :=
    ⟨⟨cochainPullback ContinuousMap.fst n φ.1.1, fun σ hσ => by
      apply φ.1.2
      rintro _ ⟨t, rfl⟩
      exact cubeBdry_subset_openCollar n (hσ ⟨t, rfl⟩)⟩, by
      apply Subtype.ext
      change coboundary _ n (cochainPullback ContinuousMap.fst n φ.1.1) = 0
      rw [← cochainPullback_coboundary, hφ_coc, map_zero]⟩
  let uR : RelSingCohomology (UnitCube n × UnitCube n) (cubeProdRightBdry n) n :=
    Submodule.Quotient.mk φR_ker
  let uL : RelSingCohomology (UnitCube n × UnitCube n) (cubeProdLeftBdry n) n :=
    Submodule.Quotient.mk φL_ker
  refine ⟨uR, uL, ?_⟩
  intro hzero
  -- Unpack `relCupToSumSucc m m uR uL = 0` as a coboundary on `UnitCube n × UnitCube n`
  change Submodule.Quotient.mk _ = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨ψ, hψ⟩
  have hψ_val : coboundary (UnitCube n × UnitCube n) (n + m) ψ.1 =
      cupCochain n n (cochainPullback ContinuousMap.snd n φ.1.1)
        (cochainPullback ContinuousMap.fst n φ.1.1) :=
    congrArg (fun z : LinearMap.ker (relSumCoboundary (UnitCube n × UnitCube n)
        (cubeProdRightBdry n) (cubeProdLeftBdry n) (n + n)) => z.1.1) hψ
  -- Pull back along `cubeProdToDouble n : UnitCube (n + n) → UnitCube n × UnitCube n`
  let φ₂ : SingCochain (UnitCube (n + n)) n := cochainPullback (cubeProj2 n) n φ.1.1
  let φ₁ : SingCochain (UnitCube (n + n)) n := cochainPullback (cubeProj1 n) n φ.1.1
  let Φ₂ : SingCochain (UnitCube (n + n)) n := cochainPullback (cubeProj2 n) n (cubeProdCochain n n id)
  let Φ₁ : SingCochain (UnitCube (n + n)) n := cochainPullback (cubeProj1 n) n (cubeProdCochain n n id)
  let η₂ : SingCochain (UnitCube (n + n)) m := cochainPullback (cubeProj2 n) m η.1
  let η₁ : SingCochain (UnitCube (n + n)) m := cochainPullback (cubeProj1 n) m η.1
  have hψ_pull : coboundary (UnitCube (n + n)) (n + m)
      (cochainPullback (cubeProdToDouble n) (n + m) ψ.1) =
      cupCochain n n φ₂ φ₁ := by
    rw [← cochainPullback_coboundary, hψ_val]
    change cochainPullback (cubeProdToDouble n) (n + n)
        (cupCochain n n (cochainPullback ContinuousMap.snd n φ.1.1)
          (cochainPullback ContinuousMap.fst n φ.1.1)) =
      cupCochain n n φ₂ φ₁
    rw [cochainPullback_cupCochain]
    rfl
  -- Check that `ψ'`, `χ₁`, `χ₂` all lie in `RelFamilyCochain (UnitCube (n + n)) (cubeClosedFace (n + n)) (n + m)`
  let ψ' : RelFamilyCochain (UnitCube (n + n)) (cubeClosedFace (n + n)) (n + m) :=
    ⟨cochainPullback (cubeProdToDouble n) (n + m) ψ.1, fun k σ hσ => by
      by_cases hk : k.val < n
      · apply ψ.2.2
        rintro _ ⟨t, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨k.val, hk⟩, hσ ⟨t, rfl⟩⟩
      · apply ψ.2.1
        rintro _ ⟨t, rfl⟩
        have hidx : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by dsimp; omega)
        refine Set.mem_iUnion.mpr ⟨⟨k.val - n, by omega⟩, ?_⟩
        change ((σ t (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ) = 0 ∨
          (σ t (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ) = 1)
        rw [hidx]
        exact hσ ⟨t, rfl⟩⟩
  have hdeg : m + n = n + m := by omega
  let χ₁ : RelFamilyCochain (UnitCube (n + n)) (cubeClosedFace (n + n)) (n + m) :=
    ⟨cochainCast hdeg (cupCochain m n η₂ φ₁), fun k σ hσ => by
      rw [cochainCast_apply]
      set τ := σ.comp (SimplexCategory.toTop.map (CategoryTheory.eqToHom (congrArg SimplexCategory.mk hdeg)))
      have hτ : Set.range τ ⊆ cubeClosedFace (n + n) k := by
        rintro _ ⟨t, rfl⟩; exact hσ ⟨_, rfl⟩
      change η₂ (τ.comp (frontFaceMap m n)) * φ₁ (τ.comp (backFaceMap m n)) = 0
      by_cases hk : k.val < n
      · have hzero1 : φ₁ (τ.comp (backFaceMap m n)) = 0 := by
          apply φ.1.2
          rintro _ ⟨t, rfl⟩
          exact Set.mem_iUnion.mpr ⟨⟨k.val, hk⟩, cubeClosedFace_subset_openFace n ⟨k.val, hk⟩
            (hτ ⟨backFaceMap m n t, rfl⟩)⟩
        rw [hzero1, mul_zero]
      · have hzero2 : η₂ (τ.comp (frontFaceMap m n)) = 0 := by
          apply η.2 ⟨k.val - n, by omega⟩
          rintro _ ⟨t, rfl⟩
          have hidx : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by dsimp; omega)
          change ((τ (frontFaceMap m n t) (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ) < 1 / 4 ∨
            3 / 4 < (τ (frontFaceMap m n t) (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ))
          rw [hidx]
          exact cubeClosedFace_subset_openFace (n + n) k (hτ ⟨frontFaceMap m n t, rfl⟩)
        rw [hzero2, zero_mul]⟩
  let χ₂ : RelFamilyCochain (UnitCube (n + n)) (cubeClosedFace (n + n)) (n + m) :=
    ⟨cupCochain n m Φ₂ η₁, fun k σ hσ => by
      change Φ₂ (σ.comp (frontFaceMap n m)) * η₁ (σ.comp (backFaceMap n m)) = 0
      by_cases hk : k.val < n
      · have hzero1 : η₁ (σ.comp (backFaceMap n m)) = 0 := by
          apply η.2 ⟨k.val, hk⟩
          rintro _ ⟨t, rfl⟩
          exact cubeClosedFace_subset_openFace n ⟨k.val, hk⟩ (hσ ⟨backFaceMap n m t, rfl⟩)
        rw [hzero1, mul_zero]
      · have hzero2 : Φ₂ (σ.comp (frontFaceMap n m)) = 0 := by
          apply cubeProdCochain_vanish_on_openFace n n id ⟨k.val - n, by omega⟩
          rintro _ ⟨t, rfl⟩
          have hidx : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by dsimp; omega)
          change ((σ (frontFaceMap n m t) (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ) < 1 / 4 ∨
            3 / 4 < (σ (frontFaceMap n m t) (Fin.natAdd n ⟨k.val - n, by omega⟩) : ℝ))
          rw [hidx]
          exact cubeClosedFace_subset_openFace (n + n) k (hσ ⟨frontFaceMap n m t, rfl⟩)
        rw [hzero2, zero_mul]⟩
  -- Compute coboundaries of `χ₁` and `χ₂`
  have hφ₁_coc : coboundary (UnitCube (n + n)) n φ₁ = 0 := by
    rw [← cochainPullback_coboundary, hφ_coc, map_zero]
  have hΦ₂_coc : coboundary (UnitCube (n + n)) n Φ₂ = 0 := by
    rw [← cochainPullback_coboundary, coboundary_cubeProdCochain, map_zero]
  have hη₂_cob : coboundary (UnitCube (n + n)) m η₂ = φ₂ + Φ₂ := by
    rw [← cochainPullback_coboundary, hη_val, map_add]
  have hη₁_cob : coboundary (UnitCube (n + n)) m η₁ = φ₁ + Φ₁ := by
    rw [← cochainPullback_coboundary, hη_val, map_add]
  have hχ₁_cob : coboundary (UnitCube (n + n)) (n + m) χ₁.1 =
      cupCochain n n (φ₂ + Φ₂) φ₁ := by
    change coboundary (UnitCube (n + n)) (n + m) (cochainCast hdeg (cupCochain m n η₂ φ₁)) = _
    rw [coboundary_cochainCast hdeg, coboundary_cupCochain, hφ₁_coc, map_zero, add_zero, hη₂_cob]
    have hcast : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (c : SingCochain (UnitCube (n + n)) b),
        cochainCast h1 (cochainCast h2 c) = c := by
      intro a b h1 h2 c; subst h1; rfl
    exact hcast (congrArg (· + 1) hdeg) _ _
  have hχ₂_cob : coboundary (UnitCube (n + n)) (n + m) χ₂.1 =
      cupCochain n n Φ₂ (φ₁ + Φ₁) := by
    change coboundary (UnitCube (n + n)) (n + m) (cupCochain n m Φ₂ η₁) = _
    rw [coboundary_cupCochain, hΦ₂_coc, map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
      zero_add, hη₁_cob]
  -- Combine `ψ' + χ₁ + χ₂`: its coboundary equals `cupCochain n n Φ₂ Φ₁`
  have hcomb : coboundary (UnitCube (n + n)) (n + m) (ψ' + χ₁ + χ₂).1 =
      cupCochain n n Φ₂ Φ₁ := by
    change coboundary (UnitCube (n + n)) (n + m) (ψ'.1 + χ₁.1 + χ₂.1) = _
    rw [map_add, map_add, hψ_pull, hχ₁_cob, hχ₂_cob, map_add, LinearMap.add_apply, map_add]
    ext σ
    simp only [Pi.add_apply]
    let a := cupCochain n n φ₂ φ₁ σ
    let b := cupCochain n n Φ₂ φ₁ σ
    let c := cupCochain n n Φ₂ Φ₁ σ
    change a + (a + b) + (b + c) = c
    have haa : a + a = 0 := CharTwo.add_self_eq_zero a
    have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
    calc a + (a + b) + (b + c) = (a + a) + (b + b) + c := by abel
      _ = c := by rw [haa, hbb, add_zero, zero_add]
  -- Evaluate on the Kuhn triangulation: `0 = 1` in `ZMod 2`, contradiction!
  have hsum0 : ∑ π : Equiv.Perm (Fin (n + n)),
      coboundary (UnitCube (n + n)) (n + m) (ψ' + χ₁ + χ₂).1 (kuhnSimplex (n + n) π) = 0 :=
    sum_kuhnSimplex_coboundary_eq_zero (n + m) (ψ' + χ₁ + χ₂)
  rw [hcomb] at hsum0
  have hsum1 : ∑ π : Equiv.Perm (Fin (n + n)),
      cupCochain n n Φ₂ Φ₁ (kuhnSimplex (n + n) π) = 1 :=
    sum_kuhn_cup_proj2_proj1 n
  rw [hsum1] at hsum0
  exact one_ne_zero hsum0

/-- Card `M3H3C2B` contract: relative cup product of nonzero degree-`(m+1)` classes on
`(D^{m+1} × D^{m+1}; D^{m+1} × ∂D^{m+1}, ∂D^{m+1} × D^{m+1})` is nonzero for `m ≥ 1`. -/
theorem diskProdCupNonzero : DiskProdCupNonzeroBundle where
  cup_nonzero := by
    intro m hm α β hα hβ
    let e := cubeProdToBallProd m
    have hR : ∀ p, e p ∈ diskProdRightBdry (m + 1) ↔ p ∈ cubeProdRightBdry (m + 1) :=
      cubeProdToBallProd_mem_rightBdry_iff m
    have hL : ∀ p, e p ∈ diskProdLeftBdry (m + 1) ↔ p ∈ cubeProdLeftBdry (m + 1) :=
      cubeProdToBallProd_mem_leftBdry_iff m
    let α' := relCohomologyMap (e : C(_, _)) (fun p hp => (hR p).mpr hp) (m + 1) α
    let β' := relCohomologyMap (e : C(_, _)) (fun p hp => (hL p).mpr hp) (m + 1) β
    have hα' : α' ≠ 0 := by
      intro h0
      have h1 := relCohomologyMap_comp_symm e hR (m + 1) α
      change relCohomologyMap (e.symm : C(_, _)) _ (m + 1) α' = α at h1
      rw [h0, map_zero] at h1
      exact hα h1.symm
    have hβ' : β' ≠ 0 := by
      intro h0
      have h1 := relCohomologyMap_comp_symm e hL (m + 1) β
      change relCohomologyMap (e.symm : C(_, _)) _ (m + 1) β' = β at h1
      rw [h0, map_zero] at h1
      exact hβ h1.symm
    obtain ⟨uR, uL, hcup⟩ := exists_cubeProd_cup_nonzero m
    have huR : uR ≠ 0 := fun h0 => by rw [h0, map_zero, LinearMap.zero_apply] at hcup; exact hcup rfl
    have huL : uL ≠ 0 := fun h0 => by rw [h0, map_zero] at hcup; exact hcup rfl
    have heqα : α' = uR :=
      eq_of_finrank_one_zmod2 (finrank_cubeProdRightBdry m hm) hα' huR
    have heqβ : β' = uL :=
      eq_of_finrank_one_zmod2 (finrank_cubeProdLeftBdry m hm) hβ' huL
    have hcup' : relCupToSumSucc m m α' β' ≠ 0 := by
      rw [heqα, heqβ]; exact hcup
    intro hzero
    have hnat := relSumCohomologyMap_relCupToSumSucc (e : C(_, _))
      (fun p hp => (hR p).mpr hp) (fun p hp => (hL p).mpr hp) m m α β
    rw [hzero, map_zero] at hnat
    exact hcup' hnat.symm

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup

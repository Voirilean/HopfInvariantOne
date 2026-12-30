import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE`

Decomposes Adams Theorem 3.7.2 (`Step23StableRelation`) in stable degree `m = 24` into three
flat, parallel proof obligations on the universal 6-stage Postnikov fibration
`F'' -> E'' -> K(ℤ₂, 24)` classifying `(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})`:
1. `Step23StableMaps`: construction of the classifying map `k''` and the three fibration maps
   `f₁ : E'' → E_{d₂,24}`, `f₂ : E'' → E_{d₂,32}`, `f₃ : E'' → E_{d₃,32}`.
2. `Step23StableSerre`: stable Serre cycle lifting on `E''` (`2 ≤ N ≤ 16`) and primary
   factorization `ker(incl^* : H^{40}(E'') → H^{40}(F'')) ⊆ (p'')^*(A_{16} · ι_{24})`.
3. `Step23StablePullback`: pullback of the universal degree-40 relation on `E''` to
   `|Sing(Σ^{16} ℂP^∞)|` and 16-fold desuspension to `H^{24}(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split

lemma deg6_pos (i : Fin 6) : 1 ≤ deg6 i := by
  fin_cases i <;> decide

lemma deg6_le (i : Fin 6) : deg6 i ≤ 12 := by
  fin_cases i <;> decide

private lemma sqMonomial_append_spec (I J : List ℕ) :
    sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  simp [sqMonomial, List.map_append, List.prod_append]

lemma steenrodDegreePiece_mul_mem {d d' : ℕ} {a b : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece d) (hb : b ∈ steenrodDegreePiece d') :
    a * b ∈ steenrodDegreePiece (d + d') := by
  refine Submodule.span_induction (p := fun x _ => x * b ∈ steenrodDegreePiece (d + d'))
    ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => sqMonomial I * y ∈ steenrodDegreePiece (I.sum + d'))
      ?_ ?_ ?_ ?_ hb
    · rintro y ⟨J, rfl, rfl⟩
      rw [← sqMonomial_append_spec]
      exact Submodule.subset_span ⟨I ++ J, List.sum_append, rfl⟩
    · simp
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [mul_add]
      exact Submodule.add_mem _ hy₁ hy₂
    · intro c y _ hy
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [add_mul]
    exact Submodule.add_mem _ hx₁ hx₂
  · intro c x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

lemma iota2_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₂ : StdCycle S α 2) (i : Fin 6) :
    (5 < deg6 i → iota2 d₂.z i = 0) ∧ iota2 d₂.z i ∈ steenrodDegreePiece (5 - deg6 i) := by
  have hN : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by
    have h := (d₂.hN 0).2; rw [hN] at h; exact h
  have h1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by
    have h := (d₂.hN 1).2; rw [hN] at h; exact h
  have h2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by
    have h := (d₂.hN 2).2; rw [hN] at h; exact h
  fin_cases i
  · exact ⟨fun h => by exfalso; exact absurd h (by decide), h0⟩
  · exact ⟨fun h => by exfalso; exact absurd h (by decide), h1⟩
  · exact ⟨fun h => by exfalso; exact absurd h (by decide), h2⟩
  · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩

lemma rho2_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₂ : StdCycle S α 2) (i : Fin 6) :
    rho2 d₂.z i ∈ steenrodDegreePiece (13 - deg6 i) := by
  have hN : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by
    have h := (d₂.hN 0).2; rw [hN] at h; exact h
  have h1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by
    have h := (d₂.hN 1).2; rw [hN] at h; exact h
  have h2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by
    have h := (d₂.hN 2).2; rw [hN] at h; exact h
  match i with
  | 0 =>
    have hdeg : 13 - deg6 0 = 12 := by decide
    rw [hdeg]
    have hm1 := steenrodDegreePiece_mul_mem h1 (sq_mem_degreePiece 9)
    have hm2 := steenrodDegreePiece_mul_mem h2 (sq_mem_degreePiece 11)
    rw [show (3 : ℕ) + 9 = 12 by rfl] at hm1
    rw [show (1 : ℕ) + 11 = 12 by rfl] at hm2
    exact Submodule.add_mem _ hm1 hm2
  | 1 =>
    have hdeg : 13 - deg6 1 = 11 := by decide
    rw [hdeg]
    have hm := steenrodDegreePiece_mul_mem h2 (sq_mem_degreePiece 10)
    rw [show (1 : ℕ) + 10 = 11 by rfl] at hm
    exact hm
  | 2 => exact Submodule.zero_mem _
  | 3 => exact h0
  | 4 => exact h1
  | 5 => exact h2

lemma rho3_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₃ : StdCycle S α 3) (i : Fin 6) :
    rho3 d₃.z i ∈ steenrodDegreePiece (17 - deg6 i) := by
  have hN : d₃.N = 9 := by rw [d₃.hNk]; norm_num
  have h0 : d₃.z 0 ∈ steenrodDegreePiece 8 := by
    have h := (d₃.hN 0).2; rw [hN] at h; exact h
  have h1 : d₃.z 1 ∈ steenrodDegreePiece 7 := by
    have h := (d₃.hN 1).2; rw [hN] at h; exact h
  have h2 : d₃.z 2 ∈ steenrodDegreePiece 5 := by
    have h := (d₃.hN 2).2; rw [hN] at h; exact h
  have h3 : d₃.z 3 ∈ steenrodDegreePiece 1 := by
    have h := (d₃.hN 3).2; rw [hN] at h; exact h
  match i with
  | 0 =>
    have hdeg : 17 - deg6 0 = 16 := by decide
    rw [hdeg]
    have hm1 := steenrodDegreePiece_mul_mem h1 (sq_mem_degreePiece 9)
    have hm2 := steenrodDegreePiece_mul_mem h2 (sq_mem_degreePiece 11)
    have hm3 := steenrodDegreePiece_mul_mem h3 (sq_mem_degreePiece 15)
    rw [show (7 : ℕ) + 9 = 16 by rfl] at hm1
    rw [show (5 : ℕ) + 11 = 16 by rfl] at hm2
    rw [show (1 : ℕ) + 15 = 16 by rfl] at hm3
    exact Submodule.add_mem _ (Submodule.add_mem _ hm1 hm2) hm3
  | 1 =>
    have hdeg : 17 - deg6 1 = 15 := by decide
    rw [hdeg]
    have hm2 := steenrodDegreePiece_mul_mem h2 (sq_mem_degreePiece 10)
    have hm3 := steenrodDegreePiece_mul_mem h3 (sq_mem_degreePiece 14)
    rw [show (5 : ℕ) + 10 = 15 by rfl] at hm2
    rw [show (1 : ℕ) + 14 = 15 by rfl] at hm3
    exact Submodule.add_mem _ hm2 hm3
  | 2 =>
    have hdeg : 17 - deg6 2 = 13 := by decide
    rw [hdeg]
    have hm3 := steenrodDegreePiece_mul_mem h3 (sq_mem_degreePiece 12)
    rw [show (1 : ℕ) + 12 = 13 by rfl] at hm3
    exact hm3
  | 3 => exact h0
  | 4 => exact h1
  | 5 => exact h2

/-- Coordinate projection from the 6-fold Eilenberg–MacLane product `∏_{i<6} K(ℤ₂, m + deg6 i)`. -/
def emSixProdProj (m : ℕ) (i : Fin 6) :
    C(∀ j : Fin 6, emSpace (m + deg6 j), emSpace (m + deg6 i)) where
  toFun f := f i
  continuous_toFun := continuous_apply i

/-- The `i`-th canonical loop-space fiber class on `Ω(∏_{j<6} emSpace (m + deg6 j), b₀)`. -/
noncomputable def sixLoopClass (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m)
    (b₀ : ∀ j : Fin 6, emSpace (m + deg6 j)) (i : Fin 6) :
    SingCohomology (LoopSpace (∀ j : Fin 6, emSpace (m + deg6 j)) b₀) (m + deg6 i - 1) :=
  (σ.susp (m + deg6 i - 1) (by have := deg6_pos i; omega)).symm
    (cohomologyCast
      (by have := deg6_pos i; omega : m + deg6 i = (m + deg6 i - 1) + 1)
      (cohomologyMap
        ((emSixProdProj m i).comp (evalLoop (∀ j : Fin 6, emSpace (m + deg6 j)) b₀))
        (m + deg6 i) (ι.ι (m + deg6 i))))

/-- Action of a 6-coordinate homogeneous cycle coefficient `w i ∈ A_{N - deg6 i}` on a class of
degree `m + deg6 i - 1`, cast into degree `m + (N - 1)`. -/
noncomputable def sixCoefAct (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (m N : ℕ) (hN : 1 ≤ N)
    (w : Fin 6 → SteenrodAlgebra)
    (hw : ∀ i : Fin 6, (N < deg6 i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - deg6 i))
    {X : Type} [TopologicalSpace X] (i : Fin 6)
    (y : SingCohomology X (m + deg6 i - 1)) :
    SingCohomology X (m + (N - 1)) :=
  if hle : deg6 i ≤ N then
    cohomologyCast (by have := deg6_pos i; omega)
      (α.act (N - deg6 i) ⟨w i, (hw i).2⟩ (m + deg6 i - 1) y)
  else 0

/-- The 6-stage universal Postnikov classifying map `k'' : K(ℤ₂, m) → ∏_{i<6} K(ℤ₂, m + deg6 i)`
realizing `(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})`. -/
structure SixStageBase (S : SteenrodSquareOperations) (ι : EMFundClasses) (m : ℕ) : Type where
  kMap : C(emSpace m, ∀ i : Fin 6, emSpace (m + deg6 i))
  hkMap : ∀ i : Fin 6,
    cohomologyMap ((emSixProdProj m i).comp kMap) (m + deg6 i) (ι.ι (m + deg6 i)) =
      S.sq (deg6 i) m (ι.ι m)

/-- The three fibration maps `f₁ : E'' → E_{d₂,24}`, `f₂ : E'' → E_{d₂,32}`, `f₃ : E'' → E_{d₃,32}`
compatible with the base projections and inducing `iota2`, `rho2`, `rho3` on the fiber `F''`. -/
structure SixStageFibrationMaps (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
    (u₂ : UniversalCosetOpK2 S α σ ι d₂)
    (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃)
    (k'' : SixStageBase S ι 24) : Type where
  f₁ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
          HomotopyFiber (u₂.univ 24 (by omega)).kMap
            ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)))
  f₂ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
          HomotopyFiber (u₂.univ 32 (by omega)).kMap
            ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)))
  f₃ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
          HomotopyFiber (u₃.univ 32 (by omega)).kMap
            ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)))
  hf₁_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₁) 24 (ι.ι 24) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 24 (ι.ι 24)
  hf₂_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₂) 32 (ι.ι 32) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 32
        (S.sq 8 24 (ι.ι 24))
  hf₃_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₃) 32 (ι.ι 32) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 32
        (S.sq 8 24 (ι.ι 24))
  hf₁_fiber :
    cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (24 + (d₂.N - 1))
        (cohomologyMap f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ)) =
    ∑ i : Fin 6,
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) i
        (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i)
  hf₂_fiber :
    cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₂.N - 1))
        (cohomologyMap f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ)) =
    ∑ i : Fin 6,
      cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
          (24 + deg6 i - 1) + (13 - deg6 i) = 36)
        (α.act (13 - deg6 i) ⟨rho2 d₂.z i, rho2_deg d₂ i⟩ (24 + deg6 i - 1)
          (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i))
  hf₃_fiber :
    cohomologyCast (by have h3 : d₃.N = 9 := (by rw [d₃.hNk]; norm_num); omega)
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₃.N - 1))
        (cohomologyMap f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ)) =
    ∑ i : Fin 6,
      cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
          (24 + deg6 i - 1) + (17 - deg6 i) = 40)
        (α.act (17 - deg6 i) ⟨rho3 d₃.z i, rho3_deg d₃ i⟩ (24 + deg6 i - 1)
          (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i))

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_MAPS`): existence of `k''` and the three
fibration maps `f₁, f₂, f₃`. -/
def Step23StableMaps : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses),
      Nonempty (SixStageBase S ι 24) ∧
      ∀ (k'' : SixStageBase S ι 24) (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
        (u₂ : UniversalCosetOpK2 S α σ ι d₂)
        (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃),
        Nonempty (SixStageFibrationMaps S α σ ι d₂ d₃ u₂ u₃ k'')

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE`): stable Serre cycle lifting on `E''`
for `2 ≤ N ≤ 16` and primary factorization in degree 40. -/
def Step23StableSerre : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k'' : SixStageBase S ι 24),
      (∀ (N : ℕ) (hN_lo : 2 ≤ N) (_hN_hi : N ≤ 16)
        (w : Fin 6 → SteenrodAlgebra)
        (hw_deg : ∀ i : Fin 6, (N < deg6 i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - deg6 i)),
        ∑ i : Fin 6, w i * Specs.SteenrodAlgebra.sq (deg6 i) = 0 →
        ∃ ψ : SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))) (24 + (N - 1)),
          cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (24 + (N - 1)) ψ =
            ∑ i : Fin 6,
              sixCoefAct S α 24 N (by omega) w hw_deg i
                (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i)) ∧
      (∀ (D : SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))) 40),
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) 40 D = 0 →
        ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16),
          D = cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 40
            (cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 ⟨c, hc⟩ 24 (ι.ι 24))))

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK`): pullback of the universal
degree-40 relation on `E''` to `|Sing(Σ^{16} ℂP^∞)|` and 16-fold desuspension to `ℂP^∞`. -/
def Step23StablePullback : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
      (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (k'' : SixStageBase S ι 24)
        (maps : SixStageFibrationMaps S α σ ι d₂ d₃ u₂ u₃ k'')
        (alg : Step23AlgData S α d₂ d₃)
        (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16)
        (ψ_univ : (j : Fin alg.M) →
          SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)))
            (24 + (alg.N j - 1))),
        cohomologyCast (by have h3 : d₃.N = 9 := (by rw [d₃.hNk]; norm_num); omega)
          (cohomologyMap maps.f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ) =
        cohomologyCast (by omega : 28 + 12 = 40)
          (α.act 12 ⟨alg.a02, alg.ha02⟩ 28
            (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
              (cohomologyMap maps.f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ))) +
        cohomologyCast (by omega : 36 + 4 = 40)
          (α.act 4 ⟨alg.a02', alg.ha02'⟩ 36
            (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
              (cohomologyMap maps.f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ))) +
        (∑ j : Fin alg.M,
          cohomologyCast
            (by have := alg.hN_range j; omega : (24 + (alg.N j - 1)) + (17 - alg.N j) = 40)
            (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (24 + (alg.N j - 1)) (ψ_univ j))) +
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 40
          (cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 ⟨c, hc⟩ 24 (ι.ι 24))) →
        ∃ (ψ : (j : Fin alg.M) → SingCohomology CP.space (8 + (alg.N j - 1))),
          cohomologyCast (by have h3 : d₃.N - 1 = 8 := (by rw [d₃.hNk]; simp); omega)
            (u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))) =
          cohomologyCast (by omega : 12 + 12 = 24)
            (α.act 12 ⟨alg.a02, alg.ha02⟩ 12
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2))))) +
          cohomologyCast (by omega : 20 + 4 = 24)
            (α.act 4 ⟨alg.a02', alg.ha02'⟩ 20
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))) +
          (∑ j : Fin alg.M,
            cohomologyCast
              (by have := alg.hN_range j; omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24)
              (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j))) +
          cohomologyCast (by omega : 8 + 16 = 24)
            (α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

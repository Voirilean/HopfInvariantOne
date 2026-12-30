import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-!
# Split contracts for `M10M_SQFAM_EM_HOM_PIN`

Decomposes `EMSpacePiNIsoStatement` (cohomological classification of `[S^n, |emSimpSet n|]`) into
two independent `PROOF` subcards via the explicit fundamental sphere map
`emFundSphereMap n hn : C(Sphere n, emSpace n)`:

1. `EMSpacePiNCellApproxStatement` (`M10M_SQFAM_EM_HOM_PIN_CELL`):
   every continuous map `f : S^n → |emSimpSet n|` is homotopic to `emFundSphereMap n hn ∘ φ`
   for some self-map `φ : S^n → S^n`.
2. `EMSpacePiNDegModTwoStatement` (`M10M_SQFAM_EM_HOM_PIN_DEG`):
   for every `φ : S^n → S^n`, `emFundSphereMap n hn ∘ φ` is homotopic to either the constant
   basepoint map or `emFundSphereMap n hn`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-! ### Basepoint and non-degenerate fundamental `n`-simplex of `emSimpSet n` -/

/-- Vertex `0` of the standard `m`-simplex `Δ^m`. -/
noncomputable def stdSimplexVertex0 (m : ℕ) : StdSimplex m :=
  ⟨fun i : Fin (m + 1) => if i = 0 then (1 : NNReal) else 0, by
    change ∑ i : Fin (m + 1), (if i = (0 : Fin (m + 1)) then (1 : NNReal) else 0) = 1
    simp⟩

/-- The zero cocycle in `(emSimpSet n).obj m = EMCocycle n m`. -/
def zeroEMCocycle (n m : ℕ) : EMCocycle n m :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- Canonical basepoint of `emSpace n = |emSimpSet n|`. -/
noncomputable def emBasepoint (n : ℕ) : emSpace n :=
  Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, zeroEMCocycle n 0⟩, stdSimplexVertex0 0⟩

/-- Characteristic singular `m`-simplex `Δ^m → |emSimpSet n|` of an `m`-simplex `x` of `emSimpSet n`. -/
noncomputable def emSimplexMap {n m : ℕ} (x : EMCocycle n m) : C(StdSimplex m, emSpace n) :=
  (geomRealUnit (emSimpSet n)).toFun m x

lemma stdSimplex_zero_eq_vertex0 (t : StdSimplex 0) : t = stdSimplexVertex0 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
  simp only [Fin.sum_univ_one] at hsum
  simp [stdSimplexVertex0, hsum]

/-- Every point of the image of `zeroEMCocycle n m` in `emSpace n` equals `emBasepoint n`. -/
theorem geomRealUnit_zeroEMCocycle (n m : ℕ) (t : StdSimplex m) :
    emSimplexMap (zeroEMCocycle n m) t = emBasepoint n := by
  let α : SimplexCategory.mk m ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hmap : (emSimpSet n).map α (zeroEMCocycle n 0) = zeroEMCocycle n m :=
    Subtype.ext (funext fun _ => rfl)
  change Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨m, zeroEMCocycle n m⟩, t⟩ = emBasepoint n
  rw [← hmap]
  have hrel := Quot.sound (GeomRealRel.glue (S := emSimpSet n) α (zeroEMCocycle n 0) t)
  rw [stdSimplex_zero_eq_vertex0 (SimplexCategory.toTop.map α t)] at hrel
  exact hrel

/-- The unique non-degenerate `n`-simplex of `emSimpSet n`, sending `𝟙 [n]` to `1` and all other
morphisms to `0`. -/
noncomputable def oneEMSimplex (n : ℕ) : EMCocycle n n := by
  classical
  refine ⟨fun α => if α = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0, ?_, ?_⟩
  · intro α hα
    dsimp only
    rw [if_neg]
    intro hid
    subst hid
    exact hα Function.injective_id
  · intro γ
    by_cases hex : ∃ i₀ : Fin (n + 2), SimplexCategory.δ i₀ ≫ γ = 𝟙 (SimplexCategory.mk n)
    · rcases hex with ⟨i₀, hi₀⟩
      have hγδ : ∀ x : Fin (n + 1), γ.toOrderHom (i₀.succAbove x) = x := by
        intro x
        have h := congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n =>
          f.toOrderHom x) hi₀
        simpa [SimplexCategory.comp_toOrderHom, SimplexCategory.δ] using h
      let j : Fin (n + 1) := γ.toOrderHom i₀
      let i₁ : Fin (n + 2) := i₀.succAbove j
      have hne : i₁ ≠ i₀ := Fin.succAbove_ne i₀ j
      have hγ_eq : γ.toOrderHom i₁ = γ.toOrderHom i₀ := hγδ j
      have hi₁ : SimplexCategory.δ i₁ ≫ γ = 𝟙 (SimplexCategory.mk n) := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext x
        change γ.toOrderHom (i₁.succAbove x) = x
        by_cases hlt : j.castSucc < i₀
        · have hi₁_val : i₁ = j.castSucc := Fin.succAbove_of_castSucc_lt i₀ j hlt
          have hadj : i₀.1 = j.1 + 1 := by
            by_contra hne_adj
            have hle : j.1 + 1 < i₀.1 := by
              have : j.1 < i₀.1 := hlt
              omega
            let j' : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
            have hj'lt : j'.castSucc < i₀ := hle
            have hval : i₀.succAbove j' = j'.castSucc := Fin.succAbove_of_castSucc_lt i₀ j' hj'lt
            have hmono1 : γ.toOrderHom i₁ ≤ γ.toOrderHom j'.castSucc :=
              γ.toOrderHom.monotone (by rw [hi₁_val]; show j.1 ≤ j.1 + 1; omega)
            have hmono2 : γ.toOrderHom j'.castSucc ≤ γ.toOrderHom i₀ :=
              γ.toOrderHom.monotone (le_of_lt hj'lt)
            rw [hγ_eq] at hmono1
            have hEq : γ.toOrderHom j'.castSucc = j := le_antisymm hmono2 hmono1
            have hEq2 : γ.toOrderHom j'.castSucc = j' := by
              rw [← hval]; exact hγδ j'
            have : j'.1 = j.1 := congrArg Fin.val (hEq2.symm.trans hEq)
            dsimp [j'] at this; omega
          by_cases hx : x.1 < j.1
          · have hx1 : x.castSucc < i₁ := by rw [hi₁_val]; exact hx
            have hx0 : x.castSucc < i₀ := by show x.1 < i₀.1; omega
            rw [Fin.succAbove_of_castSucc_lt i₁ x hx1,
                ← Fin.succAbove_of_castSucc_lt i₀ x hx0]
            exact hγδ x
          · by_cases hxeq : x.1 = j.1
            · have hxj : x = j := Fin.ext hxeq
              subst hxj
              have hle1 : i₁ ≤ j.castSucc := by rw [hi₁_val]
              rw [Fin.succAbove_of_le_castSucc i₁ j hle1]
              have hsucc : j.succ = i₀ := Fin.ext (by simp [Fin.val_succ, hadj])
              rw [hsucc]
            · have hx1 : i₁ ≤ x.castSucc := by rw [hi₁_val]; show j.1 ≤ x.1; omega
              have hx0 : i₀ ≤ x.castSucc := by show i₀.1 ≤ x.1; omega
              rw [Fin.succAbove_of_le_castSucc i₁ x hx1,
                  ← Fin.succAbove_of_le_castSucc i₀ x hx0]
              exact hγδ x
        · have hle_j : i₀ ≤ j.castSucc := le_of_not_lt hlt
          have hi₁_val : i₁ = j.succ := Fin.succAbove_of_le_castSucc i₀ j hle_j
          have hadj : j.1 = i₀.1 := by
            by_contra hne_adj
            have hlt0 : i₀.1 < j.1 := by
              have : i₀.1 ≤ j.1 := hle_j
              omega
            have hj_lt : j.1 < n + 1 := j.isLt
            let j' : Fin (n + 1) := ⟨i₀.1, by omega⟩
            have hj'ge : i₀ ≤ j'.castSucc := by show i₀.1 ≤ i₀.1; omega
            have hval : i₀.succAbove j' = j'.succ := Fin.succAbove_of_le_castSucc i₀ j' hj'ge
            have hmono1 : γ.toOrderHom i₀ ≤ γ.toOrderHom j'.succ :=
              γ.toOrderHom.monotone (by show i₀.1 ≤ i₀.1 + 1; omega)
            have hmono2 : γ.toOrderHom j'.succ ≤ γ.toOrderHom i₁ :=
              γ.toOrderHom.monotone (by rw [hi₁_val]; show i₀.1 + 1 ≤ j.1 + 1; omega)
            rw [hγ_eq] at hmono2
            have hEq : γ.toOrderHom j'.succ = j := le_antisymm hmono2 hmono1
            have hEq2 : γ.toOrderHom j'.succ = j' := by
              rw [← hval]; exact hγδ j'
            have : j'.1 = j.1 := congrArg Fin.val (hEq2.symm.trans hEq)
            dsimp [j'] at this; omega
          by_cases hx : x.1 < j.1
          · have hx1 : x.castSucc < i₁ := by rw [hi₁_val]; show x.1 < j.1 + 1; omega
            have hx0 : x.castSucc < i₀ := by show x.1 < i₀.1; omega
            rw [Fin.succAbove_of_castSucc_lt i₁ x hx1,
                ← Fin.succAbove_of_castSucc_lt i₀ x hx0]
            exact hγδ x
          · by_cases hxeq : x.1 = j.1
            · have hxj : x = j := Fin.ext hxeq
              subst hxj
              have hlt1 : j.castSucc < i₁ := by rw [hi₁_val]; show j.1 < j.1 + 1; omega
              rw [Fin.succAbove_of_castSucc_lt i₁ j hlt1]
              have hcast : j.castSucc = i₀ := Fin.ext (by simp [Fin.coe_castSucc, hadj])
              rw [hcast]
            · have hx1 : i₁ ≤ x.castSucc := by rw [hi₁_val]; show j.1 + 1 ≤ x.1; omega
              have hx0 : i₀ ≤ x.castSucc := by show i₀.1 ≤ x.1; omega
              rw [Fin.succAbove_of_le_castSucc i₁ x hx1,
                  ← Fin.succAbove_of_le_castSucc i₀ x hx0]
              exact hγδ x
      have honly : ∀ i : Fin (n + 2),
          SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) → i = i₀ ∨ i = i₁ := by
        intro i hi
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨h0, h1⟩
        rcases Fin.exists_succAbove_eq h0.symm with ⟨a, ha⟩
        rcases Fin.exists_succAbove_eq h1.symm with ⟨b, hb⟩
        have hγa : γ.toOrderHom i₀ = a := by
          have h := congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n =>
            f.toOrderHom a) hi
          simpa [SimplexCategory.comp_toOrderHom, SimplexCategory.δ, ha] using h
        have hγb : γ.toOrderHom i₁ = b := by
          have h := congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n =>
            f.toOrderHom b) hi
          simpa [SimplexCategory.comp_toOrderHom, SimplexCategory.δ, hb] using h
        have hab : a = b := hγa.symm.trans (hγ_eq.symm.trans hγb)
        subst hab
        exact hne (hb.symm.trans ha)
      have hterm : ∀ i : Fin (n + 2),
          (if SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0) =
            (if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0) := by
        intro i
        by_cases h : SimplexCategory.δ i ≫ γ = 𝟙 (SimplexCategory.mk n)
        · rw [if_pos h]
          rcases honly i h with rfl | rfl
          · simp [hne.symm]
          · simp [hne]
        · rw [if_neg h]
          have h0 : i ≠ i₀ := fun heq => h (heq ▸ hi₀)
          have h1 : i ≠ i₁ := fun heq => h (heq ▸ hi₁)
          simp [h0, h1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    · push_neg at hex
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (hex i)

theorem oneEMSimplex_id (n : ℕ) : (oneEMSimplex n).1 (𝟙 (SimplexCategory.mk n)) = 1 := by
  classical
  simp [oneEMSimplex]

theorem oneEMSimplex_face_eq_zero (n : ℕ) (i : Fin (n + 2)) :
    (emSimpSet (n + 1)).map (SimplexCategory.δ i) (oneEMSimplex (n + 1)) =
      zeroEMCocycle (n + 1) n := by
  classical
  apply Subtype.ext
  funext α
  change (if α ≫ SimplexCategory.δ i = 𝟙 (SimplexCategory.mk (n + 1)) then (1 : ZMod 2) else 0) = 0
  rw [if_neg]
  intro h
  have hinj : Function.Injective α.toOrderHom := by
    intro a b hab
    have ha := congrArg (fun f : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) =>
      f.toOrderHom a) h
    have hb := congrArg (fun f : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) =>
      f.toOrderHom b) h
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq] at ha hb
    rw [hab] at ha
    exact ha.symm.trans hb
  have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hcard
  change n + 2 ≤ n + 1 at hcard
  omega

/-! ### Quotient map `stdSimplexToSphere : Δ^n → S^n` collapsing `∂Δ^n` to the south pole -/

/-- The south pole `(0, ..., 0, -1)` of `Sphere n`. -/
noncomputable def sphereSouth (n : ℕ) : Sphere n :=
  ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (fun i => if i = Fin.last n then (-1 : ℝ) else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (n + 1),
        ‖if i = Fin.last n then (-1 : ℝ) else 0‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hsum]⟩

/-- The boundary `∂Δ^n` of the standard `n`-simplex: points with some vanishing coordinate. -/
def stdSimplexBoundary (n : ℕ) : Set (StdSimplex n) :=
  { t | ∃ i : Fin (n + 1), t.1 i = 0 }

theorem faceMap_mem_boundary {n : ℕ} (i : Fin (n + 2)) (s : StdSimplex n) :
    faceMap i s ∈ stdSimplexBoundary (n + 1) := by
  refine ⟨i, ?_⟩
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) s).1 i = 0
  simp only [SimplexCategory.toTopMap, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  exact Fin.succAbove_ne i j

/-- Minimum barycentric coordinate `min_i t_i ∈ [0, 1/(n+1)]`. -/
noncomputable def simplexMin {n : ℕ} (t : StdSimplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => (t.1 i : ℝ))

lemma simplexMin_nonneg {n : ℕ} (t : StdSimplex n) : 0 ≤ simplexMin t := by
  rw [simplexMin, Finset.le_inf'_iff]
  intro i _
  exact NNReal.coe_nonneg _

lemma simplexMin_le_coord {n : ℕ} (t : StdSimplex n) (i : Fin (n + 1)) :
    simplexMin t ≤ (t.1 i : ℝ) :=
  Finset.inf'_le (fun j : Fin (n + 1) => (t.1 j : ℝ)) (Finset.mem_univ i)

lemma simplexMin_le_inv {n : ℕ} (t : StdSimplex n) :
    simplexMin t ≤ (1 : ℝ) / (n + 1 : ℝ) := by
  have hsum_le : ∑ _i : Fin (n + 1), simplexMin t ≤ ∑ i : Fin (n + 1), (t.1 i : ℝ) :=
    Finset.sum_le_sum fun i _ => simplexMin_le_coord t i
  have hsum_eq : ∑ i : Fin (n + 1), (t.1 i : ℝ) = 1 := by
    exact_mod_cast t.2
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum_le
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  linarith

lemma simplexMin_eq_zero_iff {n : ℕ} (t : StdSimplex n) :
    simplexMin t = 0 ↔ t ∈ stdSimplexBoundary n := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) => (t.1 j : ℝ))
    refine ⟨i, ?_⟩
    have h0 : (t.1 i : ℝ) = 0 := hi.symm.trans h
    exact_mod_cast h0
  · rintro ⟨i, hi⟩
    apply le_antisymm _ (simplexMin_nonneg t)
    calc simplexMin t ≤ (t.1 i : ℝ) := simplexMin_le_coord t i
      _ = 0 := by exact_mod_cast hi

lemma continuous_simplexMin (n : ℕ) : Continuous (simplexMin (n := n)) := by
  unfold simplexMin
  have h : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
      Continuous (fun t : StdSimplex n => s.inf' hs (fun i => (t.1 i : ℝ))) := by
    intro s hs
    refine Finset.Nonempty.cons_induction ?_ ?_ hs
    · intro a
      simp only [Finset.inf'_singleton]
      exact NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)
    · intro a s' ha hs' ih
      have heq : (fun t : StdSimplex n =>
          (Finset.cons a s' ha).inf' (Finset.cons_nonempty ha) (fun i => (t.1 i : ℝ))) =
          (fun t : StdSimplex n => min (t.1 a : ℝ) (s'.inf' hs' (fun i => (t.1 i : ℝ)))) := by
        ext t; exact Finset.inf'_cons (f := fun i => (t.1 i : ℝ)) hs'
      rw [heq]
      exact (NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)).min ih
  exact h Finset.univ Finset.univ_nonempty

/-- Radial parameter `u(t) = 1 - (n+1) * simplexMin t ∈ [0, 1]`. -/
noncomputable def simplexRad {n : ℕ} (t : StdSimplex n) : ℝ :=
  1 - (n + 1 : ℝ) * simplexMin t

lemma simplexRad_nonneg {n : ℕ} (t : StdSimplex n) : 0 ≤ simplexRad t := by
  unfold simplexRad
  have h := simplexMin_le_inv t
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have : (n + 1 : ℝ) * simplexMin t ≤ 1 := by
    have := (le_div_iff₀ hpos).mp h
    linarith
  linarith

lemma simplexRad_le_one {n : ℕ} (t : StdSimplex n) : simplexRad t ≤ 1 := by
  unfold simplexRad
  have h := simplexMin_nonneg t
  have hpos : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  nlinarith

lemma continuous_simplexRad (n : ℕ) : Continuous (simplexRad (n := n)) :=
  continuous_const.sub (continuous_const.mul (continuous_simplexMin n))

lemma simplexRad_eq_one_iff {n : ℕ} (t : StdSimplex n) :
    simplexRad t = 1 ↔ t ∈ stdSimplexBoundary n := by
  rw [← simplexMin_eq_zero_iff]
  unfold simplexRad
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have : (n + 1 : ℝ) * simplexMin t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpos
  · intro h
    rw [h, mul_zero, sub_zero]

/-- Centered first-`n`-coordinates vector `φ(t) ∈ ℝ^n`. -/
noncomputable def simplexVec {n : ℕ} (t : StdSimplex n) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun j : Fin n => (t.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ))

lemma continuous_simplexVec (n : ℕ) : Continuous (simplexVec (n := n)) := by
  unfold simplexVec
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun j =>
    (NNReal.continuous_coe.comp ((continuous_apply j.castSucc).comp continuous_subtype_val)).sub
      continuous_const

lemma simplexRad_eq_zero_iff_vec_eq_zero {n : ℕ} (t : StdSimplex n) :
    simplexRad t = 0 ↔ simplexVec t = 0 := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsum : ∑ i : Fin (n + 1), (t.1 i : ℝ) = 1 := by exact_mod_cast t.2
  constructor
  · intro hrad
    have hmin : simplexMin t = (1 : ℝ) / (n + 1 : ℝ) := by
      unfold simplexRad at hrad
      rw [eq_div_iff hpos.ne']
      linarith
    have hall : ∀ i : Fin (n + 1), (t.1 i : ℝ) = (1 : ℝ) / (n + 1 : ℝ) := by
      intro i
      have hge : ∀ j : Fin (n + 1), (1 : ℝ) / (n + 1 : ℝ) ≤ (t.1 j : ℝ) := fun j =>
        hmin ▸ simplexMin_le_coord t j
      by_contra hne
      have hgt : (1 : ℝ) / (n + 1 : ℝ) < (t.1 i : ℝ) := lt_of_le_of_ne (hge i) (Ne.symm hne)
      have hstrict : ∑ _j : Fin (n + 1), ((1 : ℝ) / (n + 1 : ℝ)) < ∑ j : Fin (n + 1), (t.1 j : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_one_div_cancel hpos.ne'] at hstrict
      exact lt_irrefl 1 hstrict
    ext j
    simp [simplexVec, hall j.castSucc]
  · intro hvec
    have hcast : ∀ j : Fin n, (t.1 j.castSucc : ℝ) = (1 : ℝ) / (n + 1 : ℝ) := by
      intro j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hvec
      change (t.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ) = 0 at hj
      linarith
    have hlast : (t.1 (Fin.last n) : ℝ) = (1 : ℝ) / (n + 1 : ℝ) := by
      rw [Fin.sum_univ_castSucc] at hsum
      simp_rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul : (n : ℝ) * (1 / (n + 1 : ℝ)) + 1 / (n + 1 : ℝ) = 1 := by
        field_simp [hpos.ne']
      linarith
    have hall : ∀ i : Fin (n + 1), (t.1 i : ℝ) = (1 : ℝ) / (n + 1 : ℝ) := by
      intro i
      refine Fin.lastCases hlast hcast i
    have hmin : simplexMin t = (1 : ℝ) / (n + 1 : ℝ) := by
      unfold simplexMin
      simp_rw [hall]
      exact Finset.inf'_const Finset.univ_nonempty _
    unfold simplexRad
    rw [hmin, mul_one_div_cancel hpos.ne', sub_self]

/-- Continuous map `Δ^n → S^n` collapsing `∂Δ^n` to `sphereSouth n` and homeomorphic on the interior. -/
noncomputable def stdSimplexToSphere (n : ℕ) : C(StdSimplex n, Sphere n) where
  toFun t :=
    let u := simplexRad t
    let v := simplexVec t
    let nv := ‖v‖
    let scale : ℝ := if nv = 0 then 0 else (2 * u * Real.sqrt (1 - u ^ 2)) / nv
    let x : EuclideanSpace ℝ (Fin (n + 1)) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (Fin.lastCases (1 - 2 * u ^ 2) (fun j : Fin n => scale * v j))
    ⟨x, by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hu0 : 0 ≤ u := simplexRad_nonneg t
      have hu1 : u ≤ 1 := simplexRad_le_one t
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      have hsum : ∑ i : Fin (n + 1), ‖x i‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : x (Fin.last n) = 1 - 2 * u ^ 2 := by
          change Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * u ^ 2) (fun j : Fin n => scale * v j) (Fin.last n) = _
          exact Fin.lastCases_last
        have hcast : ∀ j : Fin n, x j.castSucc = scale * v j := by
          intro j
          change Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * u ^ 2) (fun k : Fin n => scale * v k) j.castSucc = _
          exact Fin.lastCases_castSucc j
        simp_rw [hcast, hlast]
        by_cases hnv : nv = 0
        · have hv0 : v = 0 := norm_eq_zero.mp hnv
          have hu_eq : u = 0 := (simplexRad_eq_zero_iff_vec_eq_zero t).mpr hv0
          simp [scale, hnv, hu_eq]
        · have hscale : scale = (2 * u * Real.sqrt (1 - u ^ 2)) / nv := if_neg hnv
          have hnorm_sq : ∑ j : Fin n, ‖v j‖ ^ 2 = nv ^ 2 := by
            have h := EuclideanSpace.norm_eq v
            have hnonneg : 0 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 :=
              Finset.sum_nonneg fun j _ => sq_nonneg _
            calc ∑ j : Fin n, ‖v j‖ ^ 2
                = (Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
              _ = nv ^ 2 := by rw [← h]
          have hpart : ∑ j : Fin n, ‖scale * v j‖ ^ 2 = 4 * u ^ 2 * (1 - u ^ 2) := by
            have h1 : ∀ j : Fin n, ‖scale * v j‖ ^ 2 = scale ^ 2 * ‖v j‖ ^ 2 := fun j => by
              rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
            simp_rw [h1, ← Finset.mul_sum, hnorm_sq, hscale]
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnv)]
            rw [mul_pow, mul_pow, Real.sq_sqrt h1u]
            ring
          rw [hpart, Real.norm_eq_abs, sq_abs]
          ring
      rw [hsum, Real.sqrt_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have heq : (fun t : StdSimplex n =>
          Fin.lastCases (1 - 2 * simplexRad t ^ 2)
            (fun j : Fin n =>
              (if ‖simplexVec t‖ = 0 then 0 else
                2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
                simplexVec t j)
            (Fin.last n)) =
          (fun t : StdSimplex n => 1 - 2 * simplexRad t ^ 2) := by
        ext t; exact Fin.lastCases_last
      rw [heq]
      exact continuous_const.sub (continuous_const.mul ((continuous_simplexRad n).pow 2))
    · intro j
      have heq : (fun t : StdSimplex n =>
          Fin.lastCases (1 - 2 * simplexRad t ^ 2)
            (fun k : Fin n =>
              (if ‖simplexVec t‖ = 0 then 0 else
                2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
                simplexVec t k)
            j.castSucc) =
          (fun t : StdSimplex n =>
            (if ‖simplexVec t‖ = 0 then 0 else
              2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
              simplexVec t j) := by
        ext t; exact Fin.lastCases_castSucc j
      rw [heq]
      rw [continuous_iff_continuousAt]
      intro t₀
      by_cases hnv : ‖simplexVec t₀‖ = 0
      · have hv0 : simplexVec t₀ = 0 := norm_eq_zero.mp hnv
        have hu0 : simplexRad t₀ = 0 := (simplexRad_eq_zero_iff_vec_eq_zero t₀).mpr hv0
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hrad_cont : ContinuousAt (fun t : StdSimplex n => 2 * simplexRad t) t₀ :=
          (continuous_const.mul (continuous_simplexRad n)).continuousAt
        rw [Metric.continuousAt_iff] at hrad_cont
        obtain ⟨δ, hδ, hball⟩ := hrad_cont ε hε
        refine ⟨δ, hδ, fun t ht => ?_⟩
        have h0val : (if ‖simplexVec t₀‖ = 0 then (0 : ℝ) else
            2 * simplexRad t₀ * Real.sqrt (1 - simplexRad t₀ ^ 2) / ‖simplexVec t₀‖) *
            simplexVec t₀ j = 0 := by simp [hnv]
        rw [h0val, Real.dist_eq, sub_zero]
        have hbound : |(if ‖simplexVec t‖ = 0 then (0 : ℝ) else
            2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
            simplexVec t j| ≤ 2 * simplexRad t := by
          by_cases ht0 : ‖simplexVec t‖ = 0
          · simp [ht0, simplexRad_nonneg t]
          · rw [if_neg ht0, abs_mul, abs_div, abs_of_nonneg (norm_nonneg _)]
            have hu_nn : 0 ≤ simplexRad t := simplexRad_nonneg t
            have hu_le : simplexRad t ≤ 1 := simplexRad_le_one t
            have hsqrt_le : Real.sqrt (1 - simplexRad t ^ 2) ≤ 1 := by
              rw [Real.sqrt_le_one]; nlinarith
            have hj_le : |simplexVec t j| ≤ ‖simplexVec t‖ := by
              rw [EuclideanSpace.norm_eq]
              have hsq : |simplexVec t j| ^ 2 ≤ ∑ k : Fin n, ‖simplexVec t k‖ ^ 2 := by
                have h1 := Finset.single_le_sum (fun k _ => sq_nonneg ‖simplexVec t k‖) (Finset.mem_univ j)
                simpa [Real.norm_eq_abs] using h1
              calc |simplexVec t j| = Real.sqrt (|simplexVec t j| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
                _ ≤ Real.sqrt (∑ k : Fin n, ‖simplexVec t k‖ ^ 2) := Real.sqrt_le_sqrt hsq
            have hnum_nn : 0 ≤ 2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) := by
              positivity
            rw [abs_of_nonneg hnum_nn, div_mul_eq_mul_div]
            rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0))]
            calc 2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) * |simplexVec t j|
                ≤ 2 * simplexRad t * 1 * ‖simplexVec t‖ := by gcongr
              _ = 2 * simplexRad t * ‖simplexVec t‖ := by ring
        have hdist := hball ht
        rw [hu0, mul_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg (by linarith [simplexRad_nonneg t])] at hdist
        linarith
      · have hopen : { t : StdSimplex n | ‖simplexVec t‖ ≠ 0 } ∈ nhds t₀ :=
          (isOpen_ne.preimage (continuous_simplexVec n).norm).mem_nhds hnv
        have hfg : (fun t : StdSimplex n =>
            (if ‖simplexVec t‖ = 0 then 0 else
              2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
              simplexVec t j) =ᶠ[nhds t₀]
            (fun t : StdSimplex n =>
              (2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2) / ‖simplexVec t‖) *
                simplexVec t j) := by
          filter_upwards [hopen] with t ht
          rw [if_neg ht]
        refine ContinuousAt.congr ?_ hfg.symm
        have h1 : ContinuousAt (fun t : StdSimplex n =>
            2 * simplexRad t * Real.sqrt (1 - simplexRad t ^ 2)) t₀ :=
          ((continuous_const.mul (continuous_simplexRad n)).mul
            (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_simplexRad n).pow 2)))).continuousAt
        have h2 : ContinuousAt (fun t : StdSimplex n => ‖simplexVec t‖) t₀ :=
          (continuous_simplexVec n).norm.continuousAt
        have h3 : ContinuousAt (fun t : StdSimplex n => simplexVec t j) t₀ :=
          ((EuclideanSpace.proj j).continuous.comp (continuous_simplexVec n)).continuousAt
        exact (h1.div h2 hnv).mul h3

theorem stdSimplexToSphere_boundary (n : ℕ) (t : StdSimplex n) (ht : t ∈ stdSimplexBoundary n) :
    stdSimplexToSphere n t = sphereSouth n := by
  have hu : simplexRad t = 1 := (simplexRad_eq_one_iff t).mpr ht
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change Fin.lastCases (1 - 2 * simplexRad t ^ 2) _ (Fin.last n) =
      if Fin.last n = Fin.last n then (-1 : ℝ) else 0
    rw [Fin.lastCases_last, hu, if_pos rfl]
    norm_num
  · intro j
    change Fin.lastCases (1 - 2 * simplexRad t ^ 2) _ j.castSucc =
      if j.castSucc = Fin.last n then (-1 : ℝ) else 0
    rw [Fin.lastCases_castSucc, if_neg (Fin.castSucc_lt_last j).ne]
    simp [hu]

theorem stdSimplexToSphere_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (stdSimplexToSphere n) := by
  intro y
  let z : ℝ := y.1 (Fin.last n)
  let w : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j : Fin n => y.1 j.castSucc)
  have hnorm_y : ‖w‖ ^ 2 + z ^ 2 = 1 := by
    have hy := y.2
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hy
    have hsq : ∑ i : Fin (n + 1), ‖y.1 i‖ ^ 2 = 1 := by
      have hnonneg : 0 ≤ ∑ i : Fin (n + 1), ‖y.1 i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      calc ∑ i : Fin (n + 1), ‖y.1 i‖ ^ 2
          = (Real.sqrt (∑ i : Fin (n + 1), ‖y.1 i‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ = 1 ^ 2 := by rw [hy]
        _ = 1 := one_pow 2
    rw [Fin.sum_univ_castSucc] at hsq
    have hwsq : ‖w‖ ^ 2 = ∑ j : Fin n, ‖y.1 j.castSucc‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq]
      have hnonneg : 0 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [Real.sq_sqrt hnonneg]
      rfl
    rw [hwsq]
    simpa [z, Real.norm_eq_abs, sq_abs] using hsq
  by_cases hz_neg : z = -1
  · have hw0 : w = 0 := by
      have : ‖w‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine ⟨stdSimplexVertex0 n, ?_⟩
    have hmem : stdSimplexVertex0 n ∈ stdSimplexBoundary n := by
      refine ⟨Fin.last n, ?_⟩
      simp [stdSimplexVertex0, Fin.ext_iff, show n ≠ 0 by omega]
    rw [stdSimplexToSphere_boundary n _ hmem]
    apply Subtype.ext; ext i
    refine Fin.lastCases ?_ ?_ i
    · change (if Fin.last n = Fin.last n then (-1 : ℝ) else 0) = z
      rw [if_pos rfl, hz_neg]
    · intro j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hw0
      change (if j.castSucc = Fin.last n then (-1 : ℝ) else 0) = y.1 j.castSucc
      rw [if_neg (Fin.castSucc_lt_last j).ne]
      exact hj.symm
  · by_cases hz_pos : z = 1
    · have hw0 : w = 0 := by
        have : ‖w‖ ^ 2 = 0 := by nlinarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      let b : StdSimplex n :=
        ⟨fun _ => Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ)), by
          change ∑ _i : Fin (n + 1), Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ)) = 1
          ext
          simp only [NNReal.coe_sum, NNReal.coe_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
            Nat.cast_add, Nat.cast_one]
          rw [Real.coe_toNNReal _ (by positivity)]
          have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]⟩
      have hbvec : simplexVec b = 0 := by
        ext j
        change (Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ)) : ℝ) - (1 : ℝ) / (n + 1 : ℝ) = 0
        rw [Real.coe_toNNReal _ (by positivity), sub_self]
      have hbrad : simplexRad b = 0 := (simplexRad_eq_zero_iff_vec_eq_zero b).mpr hbvec
      refine ⟨b, ?_⟩
      apply Subtype.ext; ext i
      refine Fin.lastCases ?_ ?_ i
      · change Fin.lastCases (1 - 2 * simplexRad b ^ 2) _ (Fin.last n) = z
        rw [Fin.lastCases_last, hbrad, hz_pos]; norm_num
      · intro j
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hw0
        change Fin.lastCases (1 - 2 * simplexRad b ^ 2) _ j.castSucc = y.1 j.castSucc
        rw [Fin.lastCases_castSucc]
        simp only [hbvec, norm_zero, ↓reduceIte, zero_mul]
        exact hj.symm
    · have hzm1 : -1 < z := lt_of_le_of_ne (by nlinarith) (Ne.symm hz_neg)
      have hzp1 : z < 1 := lt_of_le_of_ne (by nlinarith) hz_pos
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, norm_zero, zero_pow two_ne_zero, zero_add] at hnorm_y
        have : (z - 1) * (z + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
      let u : ℝ := Real.sqrt ((1 - z) / 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hu_lt : u < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hu_sq : u ^ 2 = (1 - z) / 2 := Real.sq_sqrt (by linarith)
      let a : Fin (n + 1) → ℝ := Fin.lastCases (-∑ j : Fin n, w j) (fun j : Fin n => w j)
      have ha_sum : ∑ i : Fin (n + 1), a i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [a, Fin.lastCases_castSucc, Fin.lastCases_last]
      let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty a
      have hamin_neg : amin < 0 := by
        by_contra hge
        push_neg at hge
        have hall0 : ∀ i : Fin (n + 1), a i = 0 := by
          intro i
          by_contra hne
          have hpos_i : 0 < a i := lt_of_le_of_ne
            (le_trans hge (Finset.inf'_le a (Finset.mem_univ i))) (Ne.symm hne)
          have hsum_pos : 0 < ∑ k : Fin (n + 1), a k :=
            Finset.sum_pos' (fun k _ => le_trans hge (Finset.inf'_le a (Finset.mem_univ k)))
              ⟨i, Finset.mem_univ i, hpos_i⟩
          linarith
        apply hw_ne
        ext j
        have := hall0 j.castSucc
        simpa [a, Fin.lastCases_castSucc] using this
      let M : ℝ := -amin
      have hM_eq : M = -amin := rfl
      have hM_pos : 0 < M := by linarith
      let c : ℝ := u / ((n + 1 : ℝ) * M)
      have hc_pos : 0 < c := by positivity
      have hcM : (1 : ℝ) / (n + 1 : ℝ) + c * (-M) = (1 - u) / (n + 1 : ℝ) := by
        dsimp [c]
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos, hM_pos.ne']
        ring
      have ht_nonneg : ∀ i : Fin (n + 1), 0 ≤ (1 : ℝ) / (n + 1 : ℝ) + c * a i := by
        intro i
        have hai : -M ≤ a i := by
          have : amin ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
          linarith
        have hle : c * (-M) ≤ c * a i := mul_le_mul_of_nonneg_left hai hc_pos.le
        have h2 : (0 : ℝ) ≤ (1 - u) / (n + 1 : ℝ) := by
          have : 0 ≤ 1 - u := by linarith
          positivity
        calc (0 : ℝ) ≤ (1 - u) / (n + 1 : ℝ) := h2
          _ = (1 : ℝ) / (n + 1 : ℝ) + c * (-M) := hcM.symm
          _ ≤ (1 : ℝ) / (n + 1 : ℝ) + c * a i := add_le_add_left hle _
      let t : StdSimplex n :=
        ⟨fun i => Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ) + c * a i), by
          change ∑ i : Fin (n + 1), Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ) + c * a i) = 1
          ext
          simp only [NNReal.coe_sum, NNReal.coe_one]
          have hcoe : ∀ i : Fin (n + 1),
              (Real.toNNReal ((1 : ℝ) / (n + 1 : ℝ) + c * a i) : ℝ) =
                (1 : ℝ) / (n + 1 : ℝ) + c * a i :=
            fun i => Real.coe_toNNReal _ (ht_nonneg i)
          simp_rw [hcoe, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]⟩
      have ht_coe : ∀ i : Fin (n + 1), (t.1 i : ℝ) = (1 : ℝ) / (n + 1 : ℝ) + c * a i :=
        fun i => Real.coe_toNNReal _ (ht_nonneg i)
      have ht_min : simplexMin t = (1 - u) / (n + 1 : ℝ) := by
        apply le_antisymm
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
          have hai₀ : a i₀ = -M := by
            have : amin = a i₀ := hi₀
            linarith
          calc simplexMin t ≤ (t.1 i₀ : ℝ) := simplexMin_le_coord t i₀
            _ = (1 : ℝ) / (n + 1 : ℝ) + c * a i₀ := ht_coe i₀
            _ = (1 : ℝ) / (n + 1 : ℝ) + c * (-M) := by rw [hai₀]
            _ = (1 - u) / (n + 1 : ℝ) := hcM
        · rw [simplexMin, Finset.le_inf'_iff]
          intro i _
          rw [ht_coe i]
          have hai : -M ≤ a i := by
            have : amin ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
            linarith
          have hle : c * (-M) ≤ c * a i := mul_le_mul_of_nonneg_left hai hc_pos.le
          calc (1 - u) / (n + 1 : ℝ) = (1 : ℝ) / (n + 1 : ℝ) + c * (-M) := hcM.symm
            _ ≤ (1 : ℝ) / (n + 1 : ℝ) + c * a i := add_le_add_left hle _
      have ht_rad : simplexRad t = u := by
        unfold simplexRad
        rw [ht_min]
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      have ht_vec : simplexVec t = c • w := by
        ext j
        change (t.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ) = c * w j
        rw [ht_coe j.castSucc]
        simp [a, Fin.lastCases_castSucc]
      have hnv : ‖simplexVec t‖ = c * ‖w‖ := by
        rw [ht_vec, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hnv_ne : ‖simplexVec t‖ ≠ 0 := by
        rw [hnv]; exact mul_ne_zero hc_pos.ne' (norm_ne_zero_iff.mpr hw_ne)
      have h2u : 2 * u * Real.sqrt (1 - u ^ 2) = ‖w‖ := by
        have h1u : 1 - u ^ 2 = (1 + z) / 2 := by linarith
        have hw_pos : 0 ≤ ‖w‖ := norm_nonneg w
        have hnn : 0 ≤ 2 * u * Real.sqrt (1 - u ^ 2) := by positivity
        have hsq : (2 * u * Real.sqrt (1 - u ^ 2)) ^ 2 = ‖w‖ ^ 2 := by
          have h1u_nn : 0 ≤ 1 - u ^ 2 := by linarith
          calc (2 * u * Real.sqrt (1 - u ^ 2)) ^ 2
              = 4 * u ^ 2 * (Real.sqrt (1 - u ^ 2)) ^ 2 := by ring
            _ = 4 * u ^ 2 * (1 - u ^ 2) := by rw [Real.sq_sqrt h1u_nn]
            _ = 4 * ((1 - z) / 2) * ((1 + z) / 2) := by rw [hu_sq]; ring
            _ = 1 - z ^ 2 := by ring
            _ = ‖w‖ ^ 2 := by linarith [hnorm_y]
        nlinarith
      refine ⟨t, ?_⟩
      apply Subtype.ext; ext i
      refine Fin.lastCases ?_ ?_ i
      · change Fin.lastCases (1 - 2 * simplexRad t ^ 2) _ (Fin.last n) = z
        rw [Fin.lastCases_last, ht_rad, hu_sq]; ring
      · intro j
        change Fin.lastCases (1 - 2 * simplexRad t ^ 2) _ j.castSucc = y.1 j.castSucc
        rw [Fin.lastCases_castSucc, if_neg hnv_ne, ht_rad, h2u, hnv, ht_vec]
        change (‖w‖ / (c * ‖w‖)) * (c * w j) = w j
        have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
        field_simp [hc_pos.ne', hw_norm_ne]; ring

theorem stdSimplexToSphere_inj_off_boundary (n : ℕ) {t₁ t₂ : StdSimplex n}
    (ht₁ : t₁ ∉ stdSimplexBoundary n) (heq : stdSimplexToSphere n t₁ = stdSimplexToSphere n t₂) :
    t₁ = t₂ := by
  have hz := congrArg (fun p : Sphere n => p.1 (Fin.last n)) heq
  change Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * simplexRad t₁ ^ 2) _ (Fin.last n) =
    Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * simplexRad t₂ ^ 2) _ (Fin.last n) at hz
  rw [Fin.lastCases_last, Fin.lastCases_last] at hz
  have hu_sq : simplexRad t₁ ^ 2 = simplexRad t₂ ^ 2 := by linarith
  have hu_eq : simplexRad t₁ = simplexRad t₂ := by
    nlinarith [simplexRad_nonneg t₁, simplexRad_nonneg t₂]
  have hmin_eq : simplexMin t₁ = simplexMin t₂ := by
    unfold simplexRad at hu_eq
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    have : (n + 1 : ℝ) * (simplexMin t₁ - simplexMin t₂) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hpos
    linarith
  have hu_lt1 : simplexRad t₁ < 1 :=
    lt_of_le_of_ne (simplexRad_le_one t₁) (fun h => ht₁ ((simplexRad_eq_one_iff t₁).mp h))
  by_cases hu0 : simplexRad t₁ = 0
  · have hv1 : simplexVec t₁ = 0 := (simplexRad_eq_zero_iff_vec_eq_zero t₁).mp hu0
    have hv2 : simplexVec t₂ = 0 := (simplexRad_eq_zero_iff_vec_eq_zero t₂).mp (hu_eq ▸ hu0)
    have hcast : ∀ j : Fin n, (t₁.1 j.castSucc : ℝ) = (t₂.1 j.castSucc : ℝ) := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hv1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hv2
      change (t₁.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ) = 0 at h1
      change (t₂.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ) = 0 at h2
      linarith
    apply Subtype.ext; funext i
    refine Fin.lastCases ?_ (fun j => by exact_mod_cast hcast j) i
    have hs1 : ∑ k : Fin (n + 1), (t₁.1 k : ℝ) = 1 := by exact_mod_cast t₁.2
    have hs2 : ∑ k : Fin (n + 1), (t₂.1 k : ℝ) = 1 := by exact_mod_cast t₂.2
    rw [Fin.sum_univ_castSucc] at hs1 hs2
    have hsum_eq : ∑ j : Fin n, (t₁.1 j.castSucc : ℝ) = ∑ j : Fin n, (t₂.1 j.castSucc : ℝ) :=
      Finset.sum_congr rfl fun j _ => hcast j
    have hlast : (t₁.1 (Fin.last n) : ℝ) = (t₂.1 (Fin.last n) : ℝ) := by linarith
    exact_mod_cast hlast
  · have hu_pos : 0 < simplexRad t₁ := lt_of_le_of_ne (simplexRad_nonneg t₁) (Ne.symm hu0)
    have hv1_ne : simplexVec t₁ ≠ 0 :=
      fun h => hu0 ((simplexRad_eq_zero_iff_vec_eq_zero t₁).mpr h)
    have hv2_ne : simplexVec t₂ ≠ 0 :=
      fun h => hu0 (hu_eq.trans ((simplexRad_eq_zero_iff_vec_eq_zero t₂).mpr h))
    have hnv1 : ‖simplexVec t₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv1_ne
    have hnv2 : ‖simplexVec t₂‖ ≠ 0 := norm_ne_zero_iff.mpr hv2_ne
    have hcoeff_ne : 2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2) ≠ 0 := by
      have hsq_pos : 0 < 1 - simplexRad t₁ ^ 2 := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (1 - simplexRad t₁ ^ 2) := Real.sqrt_pos.mpr hsq_pos
      positivity
    let lam : ℝ := ‖simplexVec t₁‖ / ‖simplexVec t₂‖
    have hlam_pos : 0 < lam := div_pos (norm_pos_iff.mpr hv1_ne) (norm_pos_iff.mpr hv2_ne)
    have hvec_scale : ∀ j : Fin n,
        (t₁.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ) =
          lam * ((t₂.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) := by
      intro j
      have hj := congrArg (fun p : Sphere n => p.1 j.castSucc) heq
      change Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * simplexRad t₁ ^ 2) _ j.castSucc =
        Fin.lastCases (motive := fun _ => ℝ) (1 - 2 * simplexRad t₂ ^ 2) _ j.castSucc at hj
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, if_neg hnv1, if_neg hnv2, ← hu_eq] at hj
      have hj' : simplexVec t₁ j / ‖simplexVec t₁‖ = simplexVec t₂ j / ‖simplexVec t₂‖ := by
        have h1 : (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2)) *
            (simplexVec t₁ j / ‖simplexVec t₁‖) =
          (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2)) *
            (simplexVec t₂ j / ‖simplexVec t₂‖) := by
          linarith [show (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2) / ‖simplexVec t₁‖) *
              simplexVec t₁ j =
              (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2)) *
              (simplexVec t₁ j / ‖simplexVec t₁‖) by ring,
            show (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2) / ‖simplexVec t₂‖) *
              simplexVec t₂ j =
              (2 * simplexRad t₁ * Real.sqrt (1 - simplexRad t₁ ^ 2)) *
              (simplexVec t₂ j / ‖simplexVec t₂‖) by ring]
        exact mul_left_cancel₀ hcoeff_ne h1
      have : simplexVec t₁ j = lam * simplexVec t₂ j := by
        dsimp [lam]
        rw [div_mul_eq_mul_div, eq_div_iff hnv2]
        have := (div_eq_div_iff hnv1 hnv2).mp hj'
        linarith
      exact this
    have hall_scale : ∀ i : Fin (n + 1),
        (t₁.1 i : ℝ) - (1 : ℝ) / (n + 1 : ℝ) =
          lam * ((t₂.1 i : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) := by
      intro i
      refine Fin.lastCases ?_ hvec_scale i
      have hs1 : ∑ k : Fin (n + 1), ((t₁.1 k : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) = 0 := by
        have h1 : ∑ k : Fin (n + 1), (t₁.1 k : ℝ) = 1 := by exact_mod_cast t₁.2
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div_cancel hpos, sub_self]
      have hs2 : ∑ k : Fin (n + 1), ((t₂.1 k : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) = 0 := by
        have h2 : ∑ k : Fin (n + 1), (t₂.1 k : ℝ) = 1 := by exact_mod_cast t₂.2
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div_cancel hpos, sub_self]
      rw [Fin.sum_univ_castSucc] at hs1 hs2
      have hcast_sum :
          ∑ j : Fin n, ((t₁.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) =
            lam * ∑ j : Fin n, ((t₂.1 j.castSucc : ℝ) - (1 : ℝ) / (n + 1 : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hvec_scale j
      have hmul2 := congrArg (lam * ·) hs2
      simp only [mul_add, mul_zero] at hmul2
      linarith
    have hmin_scale :
        simplexMin t₁ - (1 : ℝ) / (n + 1 : ℝ) =
          lam * (simplexMin t₂ - (1 : ℝ) / (n + 1 : ℝ)) := by
      apply le_antisymm
      · obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin (n + 1) => (t₂.1 i : ℝ))
        have hi₂' : simplexMin t₂ = (t₂.1 i₂ : ℝ) := hi₂
        have hle := simplexMin_le_coord t₁ i₂
        have hsc := hall_scale i₂
        rw [← hi₂'] at hsc
        linarith
      · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin (n + 1) => (t₁.1 i : ℝ))
        have hi₁' : simplexMin t₁ = (t₁.1 i₁ : ℝ) := hi₁
        have hle := simplexMin_le_coord t₂ i₁
        have hsc := hall_scale i₁
        rw [← hi₁'] at hsc
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hle ((1 : ℝ) / (n + 1 : ℝ)))
          hlam_pos.le
        linarith
    have hmin_ne : simplexMin t₁ - (1 : ℝ) / (n + 1 : ℝ) ≠ 0 := by
      intro h0
      apply hu0
      unfold simplexRad
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      have hmin_eq1 : simplexMin t₁ = (1 : ℝ) / (n + 1 : ℝ) := by linarith
      rw [hmin_eq1, mul_one_div_cancel hpos, sub_self]
    have hlam1 : lam = 1 := by
      rw [← hmin_eq] at hmin_scale
      have : (1 - lam) * (simplexMin t₁ - (1 : ℝ) / (n + 1 : ℝ)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hmin_ne
      linarith
    apply Subtype.ext; funext i
    have hi := hall_scale i
    rw [hlam1, one_mul] at hi
    have : (t₁.1 i : ℝ) = (t₂.1 i : ℝ) := by linarith
    exact_mod_cast this

lemma compactSpace_stdSimplex (n : ℕ) : CompactSpace (StdSimplex n) := by
  have hclosed : IsClosed { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hsub : { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } ⊆
      Set.pi Set.univ (fun _ => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    have : f i ≤ ∑ j : Fin (n + 1), f j :=
      Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)
    rwa [hf] at this
  have hcomp : IsCompact { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

/-! ### The fundamental sphere map `emFundSphereMap : S^n → emSpace n` -/

theorem geomRealUnit_oneEMSimplex_boundary (n : ℕ) (hn : 1 ≤ n) (t : StdSimplex n)
    (ht : t ∈ stdSimplexBoundary n) :
    emSimplexMap (oneEMSimplex n) t = emBasepoint n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  rcases ht with ⟨i₀, hi₀⟩
  let s : StdSimplex k :=
    ⟨fun j : Fin (k + 1) => t.1 (i₀.succAbove j), by
      change ∑ j : Fin (k + 1), t.1 (i₀.succAbove j) = 1
      have hsum : ∑ i : Fin (k + 2), t.1 i = 1 := t.2
      rw [Fin.sum_univ_succAbove (fun i : Fin (k + 2) => t.1 i) i₀] at hsum
      rw [hi₀, zero_add] at hsum
      exact hsum⟩
  have hface : faceMap i₀ s = t := by
    apply Subtype.ext
    funext i
    change (SimplexCategory.toTopMap (SimplexCategory.δ i₀) s).1 i = t.1 i
    simp only [SimplexCategory.toTopMap, Finset.sum_filter]
    by_cases hi : i = i₀
    · rw [hi, hi₀]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      exact Fin.succAbove_ne i₀ j
    · rcases Fin.exists_succAbove_eq hi with ⟨j₀, hj₀⟩
      let j₀' : (forget SimplexCategory).obj (SimplexCategory.mk k) := j₀
      rw [Finset.sum_eq_single j₀']
      · split_ifs with hEq
        · dsimp [s, j₀']; rw [hj₀]
        · exact absurd hj₀ hEq
      · intro j _ hne
        rw [if_neg]
        intro hEq
        exact hne (Fin.succAbove_right_injective (hEq.trans hj₀.symm))
      · intro hnot
        exact absurd (Finset.mem_univ j₀') hnot
  rw [← hface]
  have hnat : emSimplexMap ((emSimpSet (k + 1)).map (SimplexCategory.δ i₀) (oneEMSimplex (k + 1))) s =
      emSimplexMap (oneEMSimplex (k + 1)) (faceMap i₀ s) :=
    congrArg (fun σ : SingSimplex (emSpace (k + 1)) k => σ s)
      ((geomRealUnit (emSimpSet (k + 1))).naturality (SimplexCategory.δ i₀) (oneEMSimplex (k + 1)))
  rw [← hnat, oneEMSimplex_face_eq_zero k i₀]
  exact geomRealUnit_zeroEMCocycle (k + 1) k s

/-- The canonical fundamental sphere map `u_n : S^n → |emSimpSet n|` obtained by descending
the characteristic map `Δ^n → |emSimpSet n|` of `oneEMSimplex n` along `stdSimplexToSphere n`. -/
noncomputable def emFundSphereMap (n : ℕ) (hn : 1 ≤ n) : C(Sphere n, emSpace n) := by
  haveI : CompactSpace (StdSimplex n) := compactSpace_stdSimplex n
  have hsurj : Function.Surjective (stdSimplexToSphere n) :=
    stdSimplexToSphere_surjective n hn
  have hclosed : IsClosedMap (stdSimplexToSphere n) :=
    (stdSimplexToSphere n).continuous.isClosedMap
  have hquot : Topology.IsQuotientMap (stdSimplexToSphere n) :=
    hclosed.isQuotientMap (stdSimplexToSphere n).continuous hsurj
  let g : C(StdSimplex n, emSpace n) := emSimplexMap (oneEMSimplex n)
  let fFun : Sphere n → emSpace n := fun y => g (Classical.choose (hsurj y))
  have hf_comp : ∀ t : StdSimplex n, fFun (stdSimplexToSphere n t) = g t := by
    intro t
    dsimp [fFun]
    set t' := Classical.choose (hsurj (stdSimplexToSphere n t))
    have ht' : stdSimplexToSphere n t' = stdSimplexToSphere n t :=
      Classical.choose_spec (hsurj (stdSimplexToSphere n t))
    by_cases hbd : t ∈ stdSimplexBoundary n
    · have hbd' : t' ∈ stdSimplexBoundary n := by
        by_contra hnot
        have heq := stdSimplexToSphere_inj_off_boundary n hnot ht'
        exact hnot (heq ▸ hbd)
      rw [geomRealUnit_oneEMSimplex_boundary n hn t' hbd',
          geomRealUnit_oneEMSimplex_boundary n hn t hbd]
    · have heq := stdSimplexToSphere_inj_off_boundary n hbd ht'.symm
      rw [heq]
  have hf_cont : Continuous fFun := by
    rw [hquot.continuous_iff]
    have heq : fFun ∘ stdSimplexToSphere n = g := funext hf_comp
    rw [heq]
    exact g.continuous
  exact ⟨fFun, hf_cont⟩

theorem emFundSphereMap_comp_stdSimplexToSphere (n : ℕ) (hn : 1 ≤ n) :
    (emFundSphereMap n hn).comp (stdSimplexToSphere n) =
      emSimplexMap (oneEMSimplex n) := by
  have hsurj : Function.Surjective (stdSimplexToSphere n) :=
    stdSimplexToSphere_surjective n hn
  apply ContinuousMap.ext
  intro t
  change emSimplexMap (oneEMSimplex n) (Classical.choose (hsurj (stdSimplexToSphere n t))) =
    emSimplexMap (oneEMSimplex n) t
  set t' := Classical.choose (hsurj (stdSimplexToSphere n t))
  have ht' : stdSimplexToSphere n t' = stdSimplexToSphere n t :=
    Classical.choose_spec (hsurj (stdSimplexToSphere n t))
  by_cases hbd : t ∈ stdSimplexBoundary n
  · have hbd' : t' ∈ stdSimplexBoundary n := by
      by_contra hnot
      have heq := stdSimplexToSphere_inj_off_boundary n hnot ht'
      exact hnot (heq ▸ hbd)
    rw [geomRealUnit_oneEMSimplex_boundary n hn t' hbd',
        geomRealUnit_oneEMSimplex_boundary n hn t hbd]
  · have heq := stdSimplexToSphere_inj_off_boundary n hbd ht'.symm
    rw [heq]

/-! ### Split Contracts for `M10M_SQFAM_EM_HOM_PIN` -/

/-- Child 1 (`M10M_SQFAM_EM_HOM_PIN_CELL`):
Every continuous map `f : S^n → |emSimpSet n|` (`n ≥ 1`) factors up to homotopy through the
fundamental sphere map `emFundSphereMap n hn : S^n → |emSimpSet n|` via some self-map
`φ : S^n → S^n`. -/
def EMSpacePiNCellApproxStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (f : C(Sphere n, emSpace n)),
    ∃ φ : C(Sphere n, Sphere n),
      ContinuousMap.Homotopic f ((emFundSphereMap n hn).comp φ)

/-- Child 2 (`M10M_SQFAM_EM_HOM_PIN_DEG`):
Every composition `emFundSphereMap n hn ∘ φ` (`φ : S^n → S^n`, `n ≥ 1`) is homotopic to either
the constant map at `emBasepoint n` or `emFundSphereMap n hn`. -/
def EMSpacePiNDegModTwoStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (φ : C(Sphere n, Sphere n)),
    ContinuousMap.Homotopic ((emFundSphereMap n hn).comp φ)
      (ContinuousMap.const (Sphere n) (emBasepoint n)) ∨
    ContinuousMap.Homotopic ((emFundSphereMap n hn).comp φ)
      (emFundSphereMap n hn)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit

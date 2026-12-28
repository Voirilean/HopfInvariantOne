import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.SimplexFactor.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.StepStab.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize

/-! ### Finite-stage inclusions `RPFin a ↪ RPFin b` -/

private noncomputable def euclidIncl (a b : ℕ) (_h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.equiv 2 (Fin (b + 1) → ℝ) |>.symm
    (fun i : Fin (b + 1) => if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0)

private lemma euclidIncl_apply (a b : ℕ) (h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) (i : Fin (b + 1)) :
    euclidIncl a b h x i = if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0 := rfl

private lemma euclidToFun_euclidIncl (a b : ℕ) (h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) :
    euclidToFun b (euclidIncl a b h x) = euclidToFun a x := by
  funext i
  by_cases hi1 : i < a + 1
  · have hi2 : i < b + 1 := by omega
    simp [euclidToFun, hi1, hi2, euclidIncl_apply]
  · by_cases hi2 : i < b + 1
    · simp [euclidToFun, hi1, hi2, euclidIncl_apply]
    · simp [euclidToFun, hi1, hi2]

private lemma norm_euclidIncl (a b : ℕ) (h : a ≤ b)
    (x : EuclideanSpace ℝ (Fin (a + 1))) :
    ‖euclidIncl a b h x‖ = ‖x‖ := by
  have h1 : (∑ i : Fin (b + 1), ‖euclidIncl a b h x i‖ ^ 2) =
      ∑ i : Fin (a + 1), ‖x i‖ ^ 2 := by
    have hts := euclidToFun_sq_tsum b (euclidIncl a b h x)
    rw [euclidToFun_euclidIncl a b h x, euclidToFun_sq_tsum a x] at hts
    simpa [Real.norm_eq_abs, sq_abs] using hts.symm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, h1]

private lemma continuous_euclidIncl (a b : ℕ) (h : a ≤ b) :
    Continuous (euclidIncl a b h) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (a + 1)) =>
      (fun i : Fin (b + 1) => if hi : i.1 < a + 1 then x ⟨i.1, hi⟩ else 0)) := by
    refine continuous_pi (fun i => ?_)
    by_cases hi : i.1 < a + 1
    · simp only [dif_pos hi]
      exact (EuclideanSpace.proj (⟨i.1, hi⟩ : Fin (a + 1))).continuous
    · simp only [dif_neg hi]
      exact continuous_const
  exact (EuclideanSpace.equiv (Fin (b + 1)) ℝ).symm.continuous.comp hcont

private noncomputable def sphIncl (a b : ℕ) (h : a ≤ b) (x : EucSphere a) : EucSphere b :=
  ⟨euclidIncl a b h x.1, by
    have hx : ‖x.1‖ = 1 := by
      have h2 := x.2
      rw [Metric.mem_sphere, dist_zero_right] at h2
      exact h2
    simp [Metric.mem_sphere, dist_zero_right, norm_euclidIncl, hx]⟩

private lemma continuous_sphIncl (a b : ℕ) (h : a ≤ b) : Continuous (sphIncl a b h) :=
  Continuous.subtype_mk ((continuous_euclidIncl a b h).comp continuous_subtype_val) _

private lemma embedSph_sphIncl (a b : ℕ) (h : a ≤ b) (x : EucSphere a) :
    embedSph b (sphIncl a b h x) = embedSph a x := by
  apply Subtype.ext
  exact euclidToFun_euclidIncl a b h x.1

private noncomputable def rpFinInclFun (a b : ℕ) (h : a ≤ b) : RPFin a → RPFin b :=
  Quotient.lift (fun x : EucSphere a => Quotient.mk (rpFinSetoid b) (sphIncl a b h x)) (by
    intro x y hxy
    apply Quotient.sound
    change (sphIncl a b h y).1 = (sphIncl a b h x).1 ∨
      (sphIncl a b h y).1 = -(sphIncl a b h x).1
    rcases hxy with hxy | hxy
    · left
      have hx' : y.1 = x.1 := hxy
      simp [sphIncl, hx']
    · right
      have hx' : y.1 = -x.1 := hxy
      ext i
      by_cases hi : i.1 < a + 1
      · simp [sphIncl, euclidIncl_apply, hi, hx']
      · simp [sphIncl, euclidIncl_apply, hi])

private noncomputable def rpFinIncl (a b : ℕ) (h : a ≤ b) : C(RPFin a, RPFin b) where
  toFun := rpFinInclFun a b h
  continuous_toFun :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp (continuous_sphIncl a b h)) _

private lemma rpFinIncl_toInf (a b : ℕ) (h : a ≤ b) :
    (rpFinToInf b).comp (rpFinIncl a b h) = rpFinToInf a := by
  ext p
  induction p using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk rpInfSetoid (embedSph b (sphIncl a b h x)) =
      Quotient.mk rpInfSetoid (embedSph a x)
    rw [embedSph_sphIncl]

private lemma rpFinIncl_comp (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (rpFinIncl b c hbc).comp (rpFinIncl a b hab) = rpFinIncl a c (hab.trans hbc) := by
  ext p
  induction p using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk (rpFinSetoid c) (sphIncl b c hbc (sphIncl a b hab x)) =
      Quotient.mk (rpFinSetoid c) (sphIncl a c (hab.trans hbc) x)
    congr 1
    apply Subtype.ext
    ext i
    by_cases hi1 : i.1 < a + 1
    · have hi2 : i.1 < b + 1 := by omega
      simp [sphIncl, euclidIncl_apply, hi1, hi2]
    · by_cases hi2 : i.1 < b + 1
      · simp [sphIncl, euclidIncl_apply, hi1, hi2]
      · simp [sphIncl, euclidIncl_apply, hi1, hi2]

private lemma rpFinIncl_self (a : ℕ) :
    rpFinIncl a a le_rfl = ContinuousMap.id (RPFin a) := by
  ext p
  induction p using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk (rpFinSetoid a) (sphIncl a a le_rfl x) = Quotient.mk (rpFinSetoid a) x
    congr 1
    apply Subtype.ext
    ext i
    simp [sphIncl, euclidIncl_apply, i.isLt]

private noncomputable def rpFinStep (m : ℕ) : C(RPFin m, RPFin (m + 1)) :=
  rpFinIncl m (m + 1) (Nat.le_succ m)

private lemma rpFinStep_toInf (m : ℕ) :
    (rpFinToInf (m + 1)).comp (rpFinStep m) = rpFinToInf m :=
  rpFinIncl_toInf m (m + 1) (Nat.le_succ m)

/-! ### Injectivity of `rpFinToInf m` and `rpFinStep m` -/

private lemma rpFinToInf_injective (m : ℕ) : Function.Injective (rpFinToInf m) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      have hrel : rpInfSetoid.r (embedSph m x) (embedSph m y) := Quotient.exact hpq
      apply Quotient.sound
      rcases hrel with h | h
      · left
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.isLt] using hi
      · right
        ext i
        have hi := congrFun h i.1
        simpa [embedSph, euclidToFun, i.isLt] using hi

private lemma rpFinStep_injective (m : ℕ) : Function.Injective (rpFinStep m) := by
  intro p q hpq
  apply rpFinToInf_injective m
  have h1 := congrArg (fun f : C(RPFin m, RPInfSpace) => f p) (rpFinStep_toInf m).symm
  have h2 := congrArg (fun f : C(RPFin m, RPInfSpace) => f q) (rpFinStep_toInf m).symm
  dsimp at h1 h2
  rw [h1, h2, hpq]

private lemma cochainPullback_surjective_of_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : Function.Injective f) (d : ℕ) :
    Function.Surjective (cochainPullback f d) := by
  classical
  intro β
  refine ⟨fun σ => if h : ∃ τ : SingSimplex X d, f.comp τ = σ then β h.choose else 0, ?_⟩
  ext τ
  change (if h : ∃ τ' : SingSimplex X d, f.comp τ' = f.comp τ then β h.choose else 0) = β τ
  have hex : ∃ τ' : SingSimplex X d, f.comp τ' = f.comp τ := ⟨τ, rfl⟩
  rw [dif_pos hex]
  congr 1
  ext t
  exact hf (congrArg (fun g : SingSimplex Y d => g t) hex.choose_spec)

/-! ### Gluing compatible towers of cochains -/

private lemma simplex_factor_ge (n d : ℕ) (σ : SingSimplex RPInfSpace d) :
    ∃ (s : ℕ) (τ : SingSimplex (RPFin (n + s)) d), σ = (rpFinToInf (n + s)).comp τ := by
  rcases SimplexFactor.simplex_factorization d σ with ⟨m, τ₀, hσ⟩
  refine ⟨m, (rpFinIncl m (n + m) (Nat.le_add_left m n)).comp τ₀, ?_⟩
  rw [← ContinuousMap.comp_assoc, rpFinIncl_toInf, hσ]

private lemma cochainPullback_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (d : ℕ) (φ : SingCochain Z d) :
    cochainPullback (g.comp f) d φ = cochainPullback f d (cochainPullback g d φ) := by
  ext σ
  simp [cochainPullback, ContinuousMap.comp_assoc]

private lemma cochainPullback_id {X : Type*} [TopologicalSpace X] (d : ℕ) (φ : SingCochain X d) :
    cochainPullback (ContinuousMap.id X) d φ = φ := by
  ext σ
  rfl

private lemma compatible_tower_le (n d : ℕ)
    (φ : (s : ℕ) → SingCochain (RPFin (n + s)) d)
    (hcompat : ∀ s : ℕ, cochainPullback (rpFinStep (n + s)) d (φ (s + 1)) = φ s) :
    ∀ (s M : ℕ) (h : s ≤ M),
      cochainPullback (rpFinIncl (n + s) (n + M) (Nat.add_le_add_left h n)) d (φ M) = φ s := by
  intro s M
  induction M with
  | zero =>
    intro h
    have hs : s = 0 := Nat.eq_zero_of_le_zero h
    subst hs
    rw [rpFinIncl_self, cochainPullback_id]
  | succ M ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [rpFinIncl_self, cochainPullback_id]
    · have hsM : s ≤ M := Nat.lt_succ_iff.mp hlt
      have hcomp :
          rpFinIncl (n + s) (n + (M + 1)) (Nat.add_le_add_left h n) =
            (rpFinStep (n + M)).comp
              (rpFinIncl (n + s) (n + M) (Nat.add_le_add_left hsM n)) := by
        exact (rpFinIncl_comp (n + s) (n + M) (n + (M + 1))
          (Nat.add_le_add_left hsM n) (Nat.le_succ (n + M))).symm
      rw [hcomp, cochainPullback_comp]
      erw [hcompat M]
      exact ih hsM

private lemma glue_compatible_cochains (n d : ℕ)
    (φ : (s : ℕ) → SingCochain (RPFin (n + s)) d)
    (hcompat : ∀ s : ℕ, cochainPullback (rpFinStep (n + s)) d (φ (s + 1)) = φ s) :
    ∃ Φ : SingCochain RPInfSpace d,
      ∀ s : ℕ, cochainPullback (rpFinToInf (n + s)) d Φ = φ s := by
  refine ⟨fun σ =>
    let h := simplex_factor_ge n d σ
    φ h.choose h.choose_spec.choose, ?_⟩
  intro s
  ext τ
  change (let h := simplex_factor_ge n d ((rpFinToInf (n + s)).comp τ)
    φ h.choose h.choose_spec.choose) = φ s τ
  set h := simplex_factor_ge n d ((rpFinToInf (n + s)).comp τ)
  set s' := h.choose
  set τ' := h.choose_spec.choose
  have hσ : (rpFinToInf (n + s)).comp τ = (rpFinToInf (n + s')).comp τ' :=
    h.choose_spec.choose_spec
  set M := max s s'
  have hsM : s ≤ M := le_max_left s s'
  have hs'M : s' ≤ M := le_max_right s s'
  have hτ_eq :
      (rpFinIncl (n + s) (n + M) (Nat.add_le_add_left hsM n)).comp τ =
        (rpFinIncl (n + s') (n + M) (Nat.add_le_add_left hs'M n)).comp τ' := by
    ext t
    apply rpFinToInf_injective (n + M)
    have h1 := congrArg (fun f : C(RPFin (n + s), RPInfSpace) => f (τ t))
      (rpFinIncl_toInf (n + s) (n + M) (Nat.add_le_add_left hsM n))
    have h2 := congrArg (fun f : C(RPFin (n + s'), RPInfSpace) => f (τ' t))
      (rpFinIncl_toInf (n + s') (n + M) (Nat.add_le_add_left hs'M n))
    have h3 := congrArg (fun g : SingSimplex RPInfSpace d => g t) hσ
    dsimp at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hp1 := congrFun (compatible_tower_le n d φ hcompat s M hsM) τ
  have hp2 := congrFun (compatible_tower_le n d φ hcompat s' M hs'M) τ'
  change φ M ((rpFinIncl (n + s) (n + M) (Nat.add_le_add_left hsM n)).comp τ) = φ s τ at hp1
  change φ M ((rpFinIncl (n + s') (n + M) (Nat.add_le_add_left hs'M n)).comp τ') = φ s' τ' at hp2
  rw [← hp2, ← hτ_eq, hp1]

private lemma cochain_eq_of_stages (n d : ℕ) (Φ Ψ : SingCochain RPInfSpace d)
    (h : ∀ s : ℕ, cochainPullback (rpFinToInf (n + s)) d Φ =
      cochainPullback (rpFinToInf (n + s)) d Ψ) : Φ = Ψ := by
  ext σ
  rcases simplex_factor_ge n d σ with ⟨s, τ, rfl⟩
  exact congrFun (h s) τ

/-! ### Cocycle lifting along `rpFinStep m` -/

private lemma step_stabilization_bijective (m j : ℕ) (hjm : j < m) :
    Function.Bijective (cohomologyMap (rpFinStep m) j) :=
  StepStab.step_stabilization m j hjm (rpFinStep m) (rpFinStep_toInf m)

private lemma cohomologyMap_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) (x : SingCohomology Z k) :
    cohomologyMap (g.comp f) k x = cohomologyMap f k (cohomologyMap g k x) := by
  cases k with
  | zero =>
    apply Subtype.ext
    exact cochainPullback_comp g f 0 x.1
  | succ k' =>
    induction x using Submodule.Quotient.induction_on with
    | _ α => rfl

private lemma cohomologyMap_toCohomologyClass {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (α : LinearMap.ker (coboundary Y k)) :
    cohomologyMap f k (toCohomologyClass k α) =
      toCohomologyClass k ⟨cochainPullback f k α.1, by
        change coboundary X k (cochainPullback f k α.1) = 0
        rw [coboundary_pullback, α.2, map_zero]⟩ := by
  cases k <;> rfl

private lemma cocycle_lift_step (m j : ℕ) (hjm : j < m)
    (z : LinearMap.ker (coboundary (RPFin m) j)) :
    ∃ w : LinearMap.ker (coboundary (RPFin (m + 1)) j),
      cochainPullback (rpFinStep m) j w.1 = z.1 := by
  have hsurj := (step_stabilization_bijective m j hjm).2
  cases j with
  | zero =>
    rcases hsurj z with ⟨w, hw⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  | succ j' =>
    rcases hsurj (toCohomologyClass (j' + 1) z) with ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with
    | _ w₀ =>
      have hdiff : Submodule.Quotient.mk
          (⟨cochainPullback (rpFinStep m) (j' + 1) w₀.1, by
            change coboundary (RPFin m) (j' + 1) (cochainPullback (rpFinStep m) (j' + 1) w₀.1) = 0
            rw [coboundary_pullback, w₀.2, map_zero]⟩ :
            LinearMap.ker (coboundary (RPFin m) (j' + 1))) =
          Submodule.Quotient.mk z := hy
      rw [Submodule.Quotient.eq] at hdiff
      rcases hdiff with ⟨β, hβ⟩
      rcases cochainPullback_surjective_of_injective (rpFinStep m) (rpFinStep_injective m) j' β with
        ⟨β_tilde, hβ_tilde⟩
      refine ⟨w₀ + coboundaryToKer (RPFin (m + 1)) j' β_tilde, ?_⟩
      have hβ_val : coboundary (RPFin m) j' β =
          cochainPullback (rpFinStep m) (j' + 1) w₀.1 - z.1 :=
        congrArg Subtype.val hβ
      change cochainPullback (rpFinStep m) (j' + 1)
          (w₀.1 + coboundary (RPFin (m + 1)) j' β_tilde) = z.1
      rw [map_add, ← coboundary_pullback, hβ_tilde, hβ_val]
      ext σ
      simp only [Pi.add_apply, Pi.sub_apply]
      have hchar : ∀ a b : ZMod 2, a + (a - b) = b := by
        intro a b
        have ha : a + a = 0 := CharTwo.add_self_eq_zero a
        have hnb : -b = b := CharTwo.neg_eq b
        calc a + (a - b) = (a + a) + -b := by abel
          _ = 0 + b := by rw [ha, hnb]
          _ = b := zero_add b
      exact hchar _ _

/-! ### Main stabilization theorem -/

theorem stabilize_theorem :
    ∀ (n k : ℕ), k < n →
      Function.Bijective (cohomologyMap (rpFinToInf n) k) := by
  intro n k hkn
  constructor
  · -- Injectivity
    intro x₁ x₂ hxeq
    suffices hker : ∀ x : SingCohomology RPInfSpace k,
        cohomologyMap (rpFinToInf n) k x = 0 → x = 0 by
      have hsub : cohomologyMap (rpFinToInf n) k (x₁ - x₂) = 0 := by
        rw [map_sub, hxeq, sub_self]
      exact sub_eq_zero.mp (hker (x₁ - x₂) hsub)
    intro x hx0
    have hstage : ∀ s : ℕ, cohomologyMap (rpFinToInf (n + s)) k x = 0 := by
      intro s
      induction s with
      | zero => exact hx0
      | succ s ih =>
        have hinj := (step_stabilization_bijective (n + s) k (by omega)).1
        apply hinj
        rw [map_zero]
        change cohomologyMap (rpFinStep (n + s)) k
            (cohomologyMap (rpFinToInf (n + s + 1)) k x) = 0
        rw [← cohomologyMap_comp, rpFinStep_toInf]
        exact ih
    cases k with
    | zero =>
      apply Subtype.ext
      apply cochain_eq_of_stages n 0 x.1 0
      intro s
      rw [map_zero]
      exact congrArg Subtype.val (hstage s)
    | succ k' =>
      induction x using Submodule.Quotient.induction_on with
      | _ α =>
        have hex_prim : ∀ s : ℕ, ∃ η : SingCochain (RPFin (n + s)) k',
            coboundary (RPFin (n + s)) k' η =
              cochainPullback (rpFinToInf (n + s)) (k' + 1) α.1 := by
          intro s
          have hs := hstage s
          change Submodule.Quotient.mk _ = (0 : SingCohomology (RPFin (n + s)) (k' + 1)) at hs
          rw [Submodule.Quotient.mk_eq_zero] at hs
          rcases hs with ⟨η, hη⟩
          exact ⟨η, congrArg Subtype.val hη⟩
        let StepType : ℕ → Type := fun s =>
          { η : SingCochain (RPFin (n + s)) k' //
            coboundary (RPFin (n + s)) k' η =
              cochainPullback (rpFinToInf (n + s)) (k' + 1) α.1 }
        have hstep : ∀ (s : ℕ) (cur : StepType s),
            ∃ nxt : StepType (s + 1),
              cochainPullback (rpFinStep (n + s)) k' nxt.1 = cur.1 := by
          intro s cur
          rcases hex_prim (s + 1) with ⟨θ, hθ⟩
          let θ' : SingCochain (RPFin (n + s + 1)) k' := θ
          have hθ' : coboundary (RPFin (n + s + 1)) k' θ' =
              cochainPullback (rpFinToInf (n + s + 1)) (k' + 1) α.1 := hθ
          let γ : LinearMap.ker (coboundary (RPFin (n + s)) k') :=
            ⟨cochainPullback (rpFinStep (n + s)) k' θ' + cur.1, by
              change coboundary (RPFin (n + s)) k'
                (cochainPullback (rpFinStep (n + s)) k' θ' + cur.1) = 0
              rw [map_add, coboundary_pullback, hθ', cur.2, ← cochainPullback_comp, rpFinStep_toInf]
              ext τ
              exact CharTwo.add_self_eq_zero _⟩
          rcases cocycle_lift_step (n + s) k' (by omega) γ with ⟨ζ, hζ⟩
          refine ⟨⟨θ' + ζ.1, ?_⟩, ?_⟩
          · change coboundary (RPFin (n + s + 1)) k' (θ' + ζ.1) =
              cochainPullback (rpFinToInf (n + s + 1)) (k' + 1) α.1
            rw [map_add, hθ', ζ.2, add_zero]
          · change cochainPullback (rpFinStep (n + s)) k' (θ' + ζ.1) = cur.1
            rw [map_add, hζ]
            ext τ
            simp only [γ, Pi.add_apply]
            have hchar : ∀ a b : ZMod 2, a + (a + b) = b := by
              intro a b
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            exact hchar _ _
        let η₀ : StepType 0 := ⟨(hex_prim 0).choose, (hex_prim 0).choose_spec⟩
        let tower : (s : ℕ) → StepType s :=
          Nat.rec η₀ (fun s cur => (hstep s cur).choose)
        have htower_compat : ∀ s : ℕ,
            cochainPullback (rpFinStep (n + s)) k' (tower (s + 1)).1 = (tower s).1 :=
          fun s => (hstep s (tower s)).choose_spec
        rcases glue_compatible_cochains n k' (fun s => (tower s).1) htower_compat with
          ⟨Ψ, hΨ⟩
        have hcob : coboundary RPInfSpace k' Ψ = α.1 := by
          apply cochain_eq_of_stages n (k' + 1)
          intro s
          rw [← coboundary_pullback, hΨ s, (tower s).2]
        change Submodule.Quotient.mk α = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨Ψ, Subtype.ext hcob⟩
  · -- Surjectivity
    intro y
    have hex_rep : ∃ z₀ : LinearMap.ker (coboundary (RPFin n) k),
        toCohomologyClass k z₀ = y := by
      cases k with
      | zero => exact ⟨y, rfl⟩
      | succ k' =>
        induction y using Submodule.Quotient.induction_on with
        | _ z₀ => exact ⟨z₀, rfl⟩
    rcases hex_rep with ⟨z₀, hz₀⟩
    let tower : (s : ℕ) → LinearMap.ker (coboundary (RPFin (n + s)) k) :=
      Nat.rec z₀ (fun s cur => (cocycle_lift_step (n + s) k (by omega) cur).choose)
    have htower_compat : ∀ s : ℕ,
        cochainPullback (rpFinStep (n + s)) k (tower (s + 1)).1 = (tower s).1 :=
      fun s => (cocycle_lift_step (n + s) k (by omega) (tower s)).choose_spec
    rcases glue_compatible_cochains n k (fun s => (tower s).1) htower_compat with ⟨Φ, hΦ⟩
    have hΦ_ker : coboundary RPInfSpace k Φ = 0 := by
      apply cochain_eq_of_stages n (k + 1)
      intro s
      rw [← coboundary_pullback, hΦ s, (tower s).2, map_zero]
    refine ⟨toCohomologyClass k ⟨Φ, hΦ_ker⟩, ?_⟩
    rw [cohomologyMap_toCohomologyClass, ← hz₀]
    congr 1
    apply Subtype.ext
    exact hΦ 0

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize

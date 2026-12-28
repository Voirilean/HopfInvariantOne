import HopfInvariantOne.Specs.SingularCohomology

/-!
# Sequential Colimit Cohomology Stabilization

Proves `seqColimitCohomologyBijective`: for any sequential tower of topological spaces
`X : ℕ → Type` with transition maps `i n : C(X n, X (n + 1))` and a colimit space `Xinf`
with injective maps `ι n : C(X n, Xinf)` satisfying `ι (n + 1) ∘ i n = ι n` and simplex
factorization (every singular simplex in `Xinf` factors through some `ι m`), if `(i m)*`
is bijective in degrees `k` and `k - 1` for all `m ≥ n`, then `(ι n)* : H^k(Xinf; ℤ₂) → H^k(X n; ℤ₂)`
is bijective.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Colimit

open HopfInvariantOne.Specs.SingularCohomology

section Tower

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
variable (i : ∀ n, C(X n, X (n + 1)))
variable {Xinf : Type} [TopologicalSpace Xinf]
variable (ι : ∀ n, C(X n, Xinf))

/-- Iterated transition map `X m → X n` for `m ≤ n`. -/
def inclLe : ∀ {m n : ℕ}, m ≤ n → C(X m, X n)
  | m, 0, h => by
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; exact ContinuousMap.id (X 0)
  | m, n + 1, h =>
      if hlt : m ≤ n then (i n).comp (inclLe hlt)
      else by
        have hm : m = n + 1 := by omega
        subst hm; exact ContinuousMap.id (X (n + 1))

private lemma inclLe_refl (m : ℕ) : inclLe i (le_refl m) = ContinuousMap.id (X m) := by
  cases m with
  | zero => rfl
  | succ m => simp [inclLe]

private lemma inclLe_succ {m n : ℕ} (h : m ≤ n) :
    inclLe i (Nat.le_succ_of_le h) = (i n).comp (inclLe i h) := by
  simp [inclLe, h]

private lemma ι_comp_inclLe (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n) :
    ∀ {m n : ℕ} (h : m ≤ n), (ι n).comp (inclLe i h) = ι m
  | m, 0, h => by
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rw [inclLe_refl]; ext x; rfl
  | m, n + 1, h => by
      by_cases hlt : m ≤ n
      · rw [inclLe_succ i hlt, ← ContinuousMap.comp_assoc, hcomm n, ι_comp_inclLe hcomm hlt]
      · have hm : m = n + 1 := by omega
        subst hm; rw [inclLe_refl]; ext x; rfl

private lemma i_injective (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (n : ℕ) :
    Function.Injective (i n) := by
  intro x y hxy
  apply hinj n
  have hx := congrArg (fun f : C(X n, Xinf) => f x) (hcomm n)
  have hy := congrArg (fun f : C(X n, Xinf) => f y) (hcomm n)
  dsimp only [ContinuousMap.comp_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- Extend a cochain on `X n` by zero off the image of `i n : X n → X (n + 1)`. -/
noncomputable def extendCochain (n r : ℕ) (β : SingCochain (X n) r) : SingCochain (X (n + 1)) r :=
  letI := Classical.propDecidable
  fun σ =>
    if h : ∃ τ : SingSimplex (X n) r, (i n).comp τ = σ then β (Classical.choose h) else 0

private lemma cochainPullback_extendCochain
    (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (n r : ℕ) (β : SingCochain (X n) r) :
    cochainPullback (i n) r (extendCochain i n r β) = β := by
  classical
  ext τ
  change extendCochain i n r β ((i n).comp τ) = β τ
  unfold extendCochain
  have hex : ∃ τ' : SingSimplex (X n) r, (i n).comp τ' = (i n).comp τ := ⟨τ, rfl⟩
  rw [dif_pos hex]
  congr 1
  ext t
  exact i_injective i ι hcomm hinj n
    (congrArg (fun f : SingSimplex (X (n + 1)) r => f t) (Classical.choose_spec hex))

private lemma pullback_compatible_le {n r : ℕ}
    (f : ∀ d : ℕ, SingCochain (X (n + d)) r)
    (hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) r (f (d + 1)) = f d) :
    ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      cochainPullback (inclLe i (Nat.add_le_add_left h n)) r (f d₂) = f d₁
  | d₁, 0, h => by
      have hd : d₁ = 0 := Nat.eq_zero_of_le_zero h
      subst hd; rw [inclLe_refl]; ext τ; rfl
  | d₁, d₂ + 1, h => by
      by_cases hlt : d₁ ≤ d₂
      · have hstep : inclLe i (Nat.add_le_add_left h n) =
            (i (n + d₂)).comp (inclLe i (Nat.add_le_add_left hlt n)) :=
          inclLe_succ i (Nat.add_le_add_left hlt n)
        ext τ
        change f (d₂ + 1) ((inclLe i (Nat.add_le_add_left h n)).comp τ) = f d₁ τ
        rw [hstep, ContinuousMap.comp_assoc]
        have h1 := congrFun (hcompat d₂) ((inclLe i (Nat.add_le_add_left hlt n)).comp τ)
        change f (d₂ + 1) ((i (n + d₂)).comp ((inclLe i (Nat.add_le_add_left hlt n)).comp τ)) =
          f d₂ ((inclLe i (Nat.add_le_add_left hlt n)).comp τ) at h1
        rw [h1]
        exact congrFun (pullback_compatible_le f hcompat hlt) τ
      · have hd : d₁ = d₂ + 1 := by omega
        subst hd; rw [inclLe_refl]; ext τ; rfl

/-- Glue a compatible sequence of cochains on `X (n + d)` into a cochain on `Xinf`. -/
noncomputable def glueCochain
    (hfact : ∀ (r : ℕ) (σ : SingSimplex Xinf r),
      ∃ (m : ℕ) (τ : SingSimplex (X m) r), (ι m).comp τ = σ)
    {n r : ℕ} (f : ∀ d : ℕ, SingCochain (X (n + d)) r) : SingCochain Xinf r :=
  fun σ =>
    let m := Classical.choose (hfact r σ)
    let τ := Classical.choose (Classical.choose_spec (hfact r σ))
    let d := max n m - n
    let hle : m ≤ n + d := by omega
    f d ((inclLe i hle).comp τ)

private lemma glueCochain_apply
    (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hfact : ∀ (r : ℕ) (σ : SingSimplex Xinf r),
      ∃ (m : ℕ) (τ : SingSimplex (X m) r), (ι m).comp τ = σ)
    {n r : ℕ} (f : ∀ d : ℕ, SingCochain (X (n + d)) r)
    (hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) r (f (d + 1)) = f d)
    (d : ℕ) (τ : SingSimplex (X (n + d)) r) :
    glueCochain i ι hfact f ((ι (n + d)).comp τ) = f d τ := by
  unfold glueCochain
  set σ := (ι (n + d)).comp τ
  set m := Classical.choose (hfact r σ)
  set τ₀ := Classical.choose (Classical.choose_spec (hfact r σ))
  have hτ₀ : (ι m).comp τ₀ = σ := Classical.choose_spec (Classical.choose_spec (hfact r σ))
  set d₀ := max n m - n
  have hle₀ : m ≤ n + d₀ := by omega
  set D := max d₀ d
  have h1 : d₀ ≤ D := le_max_left d₀ d
  have h2 : d ≤ D := le_max_right d₀ d
  have heq : (inclLe i (Nat.add_le_add_left h1 n)).comp ((inclLe i hle₀).comp τ₀) =
      (inclLe i (Nat.add_le_add_left h2 n)).comp τ := by
    ext t
    apply hinj (n + D)
    have hL : ι (n + D) ((inclLe i (Nat.add_le_add_left h1 n)) ((inclLe i hle₀) (τ₀ t))) =
        σ t := by
      have ha := congrArg (fun g : C(X (n + d₀), Xinf) => g ((inclLe i hle₀) (τ₀ t)))
        (ι_comp_inclLe i ι hcomm (Nat.add_le_add_left h1 n))
      have hb := congrArg (fun g : C(X m, Xinf) => g (τ₀ t)) (ι_comp_inclLe i ι hcomm hle₀)
      have hc := congrArg (fun g : SingSimplex Xinf r => g t) hτ₀
      exact ha.trans (hb.trans hc)
    have hR : ι (n + D) ((inclLe i (Nat.add_le_add_left h2 n)) (τ t)) = σ t := by
      exact congrArg (fun g : C(X (n + d), Xinf) => g (τ t))
        (ι_comp_inclLe i ι hcomm (Nat.add_le_add_left h2 n))
    exact hL.trans hR.symm
  have hpull1 := congrFun (pullback_compatible_le i f hcompat h1) ((inclLe i hle₀).comp τ₀)
  have hpull2 := congrFun (pullback_compatible_le i f hcompat h2) τ
  change f D ((inclLe i (Nat.add_le_add_left h1 n)).comp ((inclLe i hle₀).comp τ₀)) =
    f d₀ ((inclLe i hle₀).comp τ₀) at hpull1
  change f D ((inclLe i (Nat.add_le_add_left h2 n)).comp τ) = f d τ at hpull2
  rw [← hpull1, heq, hpull2]

private lemma coboundary_glueCochain
    (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hfact : ∀ (r : ℕ) (σ : SingSimplex Xinf r),
      ∃ (m : ℕ) (τ : SingSimplex (X m) r), (ι m).comp τ = σ)
    {n r : ℕ} (f : ∀ d : ℕ, SingCochain (X (n + d)) r)
    (hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) r (f (d + 1)) = f d) :
    coboundary Xinf r (glueCochain i ι hfact f) =
      glueCochain i ι hfact (fun d => coboundary (X (n + d)) r (f d)) := by
  have hcompat' : ∀ d : ℕ,
      cochainPullback (i (n + d)) (r + 1) (coboundary (X (n + (d + 1))) r (f (d + 1))) =
        coboundary (X (n + d)) r (f d) := by
    intro d
    exact (coboundary_pullback (i (n + d)) r (f (d + 1))).symm.trans (by rw [hcompat d])
  ext σ
  obtain ⟨m, τ₀, hτ₀⟩ := hfact (r + 1) σ
  set d := max n m - n
  have hle : m ≤ n + d := by omega
  let τ : SingSimplex (X (n + d)) (r + 1) := (inclLe i hle).comp τ₀
  have hστ : (ι (n + d)).comp τ = σ := by
    change (ι (n + d)).comp ((inclLe i hle).comp τ₀) = σ
    rw [← ContinuousMap.comp_assoc, ι_comp_inclLe i ι hcomm hle, hτ₀]
  rw [← hστ, glueCochain_apply i ι hcomm hinj hfact _ hcompat' d τ]
  change ∑ j : Fin (r + 2),
      glueCochain i ι hfact f (((ι (n + d)).comp τ).comp (faceMap j)) =
    ∑ j : Fin (r + 2), f d (τ.comp (faceMap j))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousMap.comp_assoc]
  exact glueCochain_apply i ι hcomm hinj hfact f hcompat d (τ.comp (faceMap j))

/-- Abstract sequential colimit cohomology stabilization theorem (`M6B`). -/
theorem seqColimitCohomologyBijective
    (hcomm : ∀ n, (ι (n + 1)).comp (i n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hfact : ∀ (r : ℕ) (σ : SingSimplex Xinf r),
      ∃ (m : ℕ) (τ : SingSimplex (X m) r), (ι m).comp τ = σ)
    (k n : ℕ)
    (hbij_k : ∀ m, n ≤ m → Function.Bijective (cohomologyMap (i m) k))
    (hbij_prev : ∀ m j, n ≤ m → j + 1 = k → Function.Bijective (cohomologyMap (i m) j)) :
    Function.Bijective (cohomologyMap (ι n) k) := by
  cases k with
  | zero =>
      constructor
      · -- Injectivity in degree 0
        intro x y hxy
        have hdiff : cohomologyMap (ι n) 0 (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        suffices h0 : x - y = 0 from sub_eq_zero.mp h0
        have hstage : ∀ d : ℕ, cohomologyMap (ι (n + d)) 0 (x - y) = 0 := by
          intro d
          induction d with
          | zero => exact hdiff
          | succ d ih =>
              apply (hbij_k (n + d) (by omega)).1
              rw [map_zero]
              apply Subtype.ext; ext σ
              change (x - y).1 ((ι (n + d + 1)).comp ((i (n + d)).comp σ)) = 0
              rw [← ContinuousMap.comp_assoc, hcomm (n + d)]
              exact congrFun (congrArg Subtype.val ih) σ
        apply Subtype.ext; ext σ
        obtain ⟨m, τ₀, hτ₀⟩ := hfact 0 σ
        set d := max n m - n
        have hle : m ≤ n + d := by omega
        let τ : SingSimplex (X (n + d)) 0 := (inclLe i hle).comp τ₀
        have hστ : (ι (n + d)).comp τ = σ := by
          change (ι (n + d)).comp ((inclLe i hle).comp τ₀) = σ
          rw [← ContinuousMap.comp_assoc, ι_comp_inclLe i ι hcomm hle, hτ₀]
        rw [← hστ]
        exact congrFun (congrArg Subtype.val (hstage d)) τ
      · -- Surjectivity in degree 0
        intro x
        let step : ∀ d : ℕ, SingCohomology (X (n + d)) 0 → SingCohomology (X (n + (d + 1))) 0 :=
          fun d z => Classical.choose ((hbij_k (n + d) (by omega)).2 z)
        let f : ∀ d : ℕ, SingCohomology (X (n + d)) 0 :=
          Nat.rec x step
        have hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) 0 (f (d + 1)).1 = (f d).1 := by
          intro d
          exact congrArg Subtype.val (Classical.choose_spec ((hbij_k (n + d) (by omega)).2 (f d)))
        let φ : SingCochain Xinf 0 := glueCochain i ι hfact (fun d => (f d).1)
        have hφ_coc : coboundary Xinf 0 φ = 0 := by
          rw [coboundary_glueCochain i ι hcomm hinj hfact (fun d => (f d).1) hcompat]
          ext σ
          unfold glueCochain
          dsimp only
          set m := Classical.choose (hfact 1 σ)
          set d := max n m - n
          have h0 : coboundary (X (n + d)) 0 (f d).1 = 0 := (f d).2
          rw [h0]; rfl
        refine ⟨⟨φ, hφ_coc⟩, ?_⟩
        apply Subtype.ext; ext τ
        exact glueCochain_apply i ι hcomm hinj hfact (fun d => (f d).1) hcompat 0 τ
  | succ j =>
      constructor
      · -- Injectivity in degree `j + 1`
        intro x y hxy
        have hdiff : cohomologyMap (ι n) (j + 1) (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        suffices h0 : ∀ z : SingCohomology Xinf (j + 1),
            cohomologyMap (ι n) (j + 1) z = 0 → z = 0 from
          sub_eq_zero.mp (h0 (x - y) hdiff)
        intro z hdiff
        induction z using Submodule.Quotient.induction_on with
        | _ φ =>
            change Submodule.Quotient.mk _ = 0 at hdiff
            rw [Submodule.Quotient.mk_eq_zero] at hdiff
            rcases hdiff with ⟨β₀, hβ₀⟩
            have hβ₀' : coboundary (X n) j β₀ = cochainPullback (ι n) (j + 1) φ.1 :=
              congrArg Subtype.val hβ₀
            let B (d : ℕ) :=
              { β : SingCochain (X (n + d)) j //
                  coboundary (X (n + d)) j β = cochainPullback (ι (n + d)) (j + 1) φ.1 }
            have hstep : ∀ (d : ℕ) (b : B d),
                ∃ b' : B (d + 1), cochainPullback (i (n + d)) j b'.1 = b.1 := by
              intro d b
              set m := n + d
              -- First find ANY `γ : C^j(X (m + 1))` with `δ γ = φ|_{m+1}`
              have hφ_m1_coc :
                  coboundary (X (m + 1)) (j + 1) (cochainPullback (ι (m + 1)) (j + 1) φ.1) = 0 := by
                rw [coboundary_pullback, φ.2, map_zero]
              have hφ_m1_zero :
                  toCohomologyClass (j + 1)
                    ⟨cochainPullback (ι (m + 1)) (j + 1) φ.1, hφ_m1_coc⟩ = 0 := by
                apply (hbij_k m (by omega)).1
                rw [map_zero]
                change Submodule.Quotient.mk _ = 0
                rw [Submodule.Quotient.mk_eq_zero]
                refine ⟨b.1, ?_⟩
                apply Subtype.ext
                change coboundary (X m) j b.1 =
                  cochainPullback (i m) (j + 1) (cochainPullback (ι (m + 1)) (j + 1) φ.1)
                rw [b.2]
                ext τ
                change φ.1 ((ι m).comp τ) = φ.1 ((ι (m + 1)).comp ((i m).comp τ))
                rw [← ContinuousMap.comp_assoc, hcomm m]
              change Submodule.Quotient.mk _ = 0 at hφ_m1_zero
              rw [Submodule.Quotient.mk_eq_zero] at hφ_m1_zero
              rcases hφ_m1_zero with ⟨γ, hγ⟩
              have hγ' : coboundary (X (m + 1)) j γ = cochainPullback (ι (m + 1)) (j + 1) φ.1 :=
                congrArg Subtype.val hγ
              -- `diff = γ|_m - b.1` is a `j`-cocycle on `X m`
              let diff : SingCochain (X m) j := cochainPullback (i m) j γ - b.1
              have hdiff_coc : coboundary (X m) j diff = 0 := by
                change coboundary (X m) j (cochainPullback (i m) j γ - b.1) = 0
                rw [map_sub, coboundary_pullback, hγ', b.2]
                ext τ
                change φ.1 ((ι (m + 1)).comp ((i m).comp τ)) - φ.1 ((ι m).comp τ) = 0
                rw [← ContinuousMap.comp_assoc, hcomm m, sub_self]
              have hsurj_j := (hbij_prev m j (by omega) rfl).2
              cases j with
              | zero =>
                  obtain ⟨ζ, hζ⟩ := hsurj_j ⟨diff, hdiff_coc⟩
                  have hζ' : cochainPullback (i m) 0 ζ.1 = diff := congrArg Subtype.val hζ
                  refine ⟨⟨γ - ζ.1, ?_⟩, ?_⟩
                  · change coboundary (X (m + 1)) 0 (γ - ζ.1) = cochainPullback (ι (m + 1)) (0 + 1) φ.1
                    rw [map_sub, hγ', ζ.2, sub_zero]
                  · change cochainPullback (i m) 0 (γ - ζ.1) = b.1
                    rw [map_sub, hζ']
                    ext τ; simp only [Pi.sub_apply, diff]; abel
              | succ r =>
                  obtain ⟨z, hz⟩ := hsurj_j (Submodule.Quotient.mk ⟨diff, hdiff_coc⟩)
                  obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
                  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hz
                  rw [Submodule.Quotient.eq] at hz
                  rcases hz with ⟨η, hη⟩
                  have hη' : coboundary (X m) r η = cochainPullback (i m) (r + 1) ζ.1 - diff :=
                    congrArg Subtype.val hη
                  let β' : SingCochain (X (m + 1)) (r + 1) :=
                    γ - ζ.1 + coboundary (X (m + 1)) r (extendCochain i m r η)
                  refine ⟨⟨β', ?_⟩, ?_⟩
                  · change coboundary (X (m + 1)) (r + 1)
                        (γ - ζ.1 + coboundary (X (m + 1)) r (extendCochain i m r η)) =
                      cochainPullback (ι (m + 1)) (r + 1 + 1) φ.1
                    rw [map_add, map_sub, hγ', ζ.2, sub_zero]
                    have hdd : coboundary (X (m + 1)) (r + 1)
                        (coboundary (X (m + 1)) r (extendCochain i m r η)) = 0 := by
                      change ((coboundary (X (m + 1)) (r + 1)).comp (coboundary (X (m + 1)) r)) _ = 0
                      rw [coboundary_comp_coboundary]; rfl
                    rw [hdd, add_zero]
                  · change cochainPullback (i m) (r + 1)
                        (γ - ζ.1 + coboundary (X (m + 1)) r (extendCochain i m r η)) = b.1
                    rw [map_add, map_sub, ← coboundary_pullback,
                      cochainPullback_extendCochain i ι hcomm hinj m r η, hη']
                    ext τ
                    simp only [Pi.add_apply, Pi.sub_apply, diff]
                    abel
            let b : ∀ d : ℕ, B d :=
              Nat.rec ⟨β₀, hβ₀'⟩ (fun d bd => Classical.choose (hstep d bd))
            have hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) j (b (d + 1)).1 = (b d).1 :=
              fun d => Classical.choose_spec (hstep d (b d))
            let β_inf : SingCochain Xinf j := glueCochain i ι hfact (fun d => (b d).1)
            change Submodule.Quotient.mk φ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨β_inf, ?_⟩
            apply Subtype.ext
            change coboundary Xinf j (glueCochain i ι hfact (fun d => (b d).1)) = φ.1
            rw [coboundary_glueCochain i ι hcomm hinj hfact (fun d => (b d).1) hcompat]
            ext σ
            obtain ⟨m, τ₀, hτ₀⟩ := hfact (j + 1) σ
            set d := max n m - n
            have hle : m ≤ n + d := by omega
            let τ : SingSimplex (X (n + d)) (j + 1) := (inclLe i hle).comp τ₀
            have hστ : (ι (n + d)).comp τ = σ := by
              change (ι (n + d)).comp ((inclLe i hle).comp τ₀) = σ
              rw [← ContinuousMap.comp_assoc, ι_comp_inclLe i ι hcomm hle, hτ₀]
            have hcompat' : ∀ d : ℕ,
                cochainPullback (i (n + d)) (j + 1) (coboundary (X (n + (d + 1))) j (b (d + 1)).1) =
                  coboundary (X (n + d)) j (b d).1 := by
              intro d'
              exact (coboundary_pullback (i (n + d')) j (b (d' + 1)).1).symm.trans (by rw [hcompat d'])
            rw [← hστ, glueCochain_apply i ι hcomm hinj hfact _ hcompat' d τ]
            exact congrFun (b d).2 τ
      · -- Surjectivity in degree `j + 1`
        intro x
        obtain ⟨φ₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hstep : ∀ (d : ℕ) (φ : LinearMap.ker (coboundary (X (n + d)) (j + 1))),
            ∃ φ' : LinearMap.ker (coboundary (X (n + (d + 1))) (j + 1)),
              cochainPullback (i (n + d)) (j + 1) φ'.1 = φ.1 := by
          intro d φ
          let m := n + d
          obtain ⟨z, hz⟩ := (hbij_k m (by omega)).2 (Submodule.Quotient.mk φ)
          obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ at hz
          rw [Submodule.Quotient.eq] at hz
          rcases hz with ⟨β, hβ⟩
          have hβ' : coboundary (X m) j β = cochainPullback (i m) (j + 1) ψ.1 - φ.1 :=
            congrArg Subtype.val hβ
          let φ' : LinearMap.ker (coboundary (X (m + 1)) (j + 1)) :=
            ψ - coboundaryToKer (X (m + 1)) j (extendCochain i m j β)
          refine ⟨φ', ?_⟩
          have hsub : cochainPullback (i m) (j + 1)
              (ψ.1 - coboundary (X (m + 1)) j (extendCochain i m j β)) = φ.1 := by
            rw [map_sub, ← coboundary_pullback,
              cochainPullback_extendCochain i ι hcomm hinj m j β, hβ']
            ext τ
            simp only [Pi.sub_apply]
            abel
          exact hsub
        let f : ∀ d : ℕ, LinearMap.ker (coboundary (X (n + d)) (j + 1)) :=
          Nat.rec φ₀ (fun d φ => Classical.choose (hstep d φ))
        have hcompat : ∀ d : ℕ, cochainPullback (i (n + d)) (j + 1) (f (d + 1)).1 = (f d).1 :=
          fun d => Classical.choose_spec (hstep d (f d))
        let φ_inf : SingCochain Xinf (j + 1) := glueCochain i ι hfact (fun d => (f d).1)
        have hφ_coc : coboundary Xinf (j + 1) φ_inf = 0 := by
          rw [coboundary_glueCochain i ι hcomm hinj hfact (fun d => (f d).1) hcompat]
          ext σ
          unfold glueCochain
          dsimp only
          set m := Classical.choose (hfact (j + 2) σ)
          set d := max n m - n
          have h0 : coboundary (X (n + d)) (j + 1) (f d).1 = 0 := (f d).2
          rw [h0]; rfl
        refine ⟨Submodule.Quotient.mk ⟨φ_inf, hφ_coc⟩, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ₀
        congr 1; apply Subtype.ext; ext τ
        exact glueCochain_apply i ι hcomm hinj hfact (fun d => (f d).1) hcompat 0 τ

end Tower

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Colimit

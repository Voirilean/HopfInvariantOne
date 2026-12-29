import HopfInvariantOne.Impl.SecondaryOps.ActionV2.GradOp

/-!
# The graded algebra of cohomology operations

The graded operations form a `ℤ₂`-algebra `GradAlg = (d : ℕ) → GradOp d` whose
multiplication is the *convolution* `(f * g) d = ∑_{i + (d-i) = d} f i ∘ g (d - i)` and
whose unit is the identity operation in degree `0`.  This is the algebra in which the
mod 2 Steenrod algebra acts (Adams 1960, §3.2–3.5).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.ActionV2

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2

/-! ### Casts -/

theorem castGradOp_self' {d : ℕ} (h : d = d) (u : GradOp d) : castGradOp h u = u :=
  (@castGradOp_self d d h rfl u).trans (castGradOp_rfl u)

theorem GradOp_app_congr {g : (k : ℕ) → GradOp k} {k₁ k₂ : ℕ} (h : k₁ = k₂) {X : Type}
    [TopologicalSpace X] (n : ℕ) (y : SingCohomology X n) :
    cohomologyCast (congrArg (fun m => n + m) h) ((g k₁).app n y) = (g k₂).app n y := by
  cases h; rfl

theorem family_cast {g : (k : ℕ) → GradOp k} {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    castGradOp h (g k₁) = g k₂ := by
  cases h
  exact castGradOp_rfl _

/-! ### Additivity of composition and transport -/

theorem compOp_add_left {d e : ℕ} (f₁ f₂ : GradOp d) (g : GradOp e) :
    compOp (f₁ + f₂) g = compOp f₁ g + compOp f₂ g := by
  apply GradOp.ext; intro X inst n x
  simp only [compOp_apply, GradOp.add_app, map_add]

theorem compOp_add_right {d e : ℕ} (f : GradOp d) (g₁ g₂ : GradOp e) :
    compOp f (g₁ + g₂) = compOp f g₁ + compOp f g₂ := by
  apply GradOp.ext; intro X inst n x
  simp only [compOp_apply, GradOp.add_app, map_add]

theorem compOp_smul_left {d e : ℕ} (r : ZMod 2) (f : GradOp d) (g : GradOp e) :
    compOp (r • f) g = r • compOp f g := by
  apply GradOp.ext; intro X inst n x
  simp only [compOp_apply, GradOp.smul_app, map_smul]

theorem compOp_smul_right {d e : ℕ} (r : ZMod 2) (f : GradOp d) (g : GradOp e) :
    compOp f (r • g) = r • compOp f g := by
  apply GradOp.ext; intro X inst n x
  simp only [compOp_apply, GradOp.smul_app, map_smul]

theorem compOp_zero_left' {d e : ℕ} (g : GradOp e) : compOp (0 : GradOp d) g = 0 := by
  apply GradOp.ext; intro X inst n x; simp [compOp_apply]

theorem compOp_zero_right' {d e : ℕ} (f : GradOp d) : compOp f (0 : GradOp e) = 0 := by
  apply GradOp.ext; intro X inst n x; simp [compOp_apply]

theorem compOp_idOp {d : ℕ} (f : GradOp d) : compOp f idOp = f := by
  apply GradOp.ext; intro X inst n x
  rw [compOp_apply]
  exact cohomologyCast_self _ rfl _

theorem compOp_idOp_left {e : ℕ} (v : GradOp e) :
    castGradOp (Nat.zero_add e) (compOp idOp v) = v := by
  apply GradOp.ext; intro X inst n x
  rw [castGradOp_apply, compOp_apply, idOp_apply, cohomologyCast_trans]
  exact cohomologyCast_self _ rfl _

theorem castGradOp_add {d₁ d₂ : ℕ} (h : d₁ = d₂) (u v : GradOp d₁) :
    castGradOp h (u + v) = castGradOp h u + castGradOp h v := by
  apply GradOp.ext; intro X inst n x
  simp only [castGradOp_apply, GradOp.add_app, map_add]

theorem castGradOp_smul {d₁ d₂ : ℕ} (h : d₁ = d₂) (r : ZMod 2) (u : GradOp d₁) :
    castGradOp h (r • u) = r • castGradOp h u := by
  apply GradOp.ext; intro X inst n x
  simp only [castGradOp_apply, GradOp.smul_app, map_smul]

theorem castGradOp_compOp_right {d e₁ e₂ : ℕ} (f : GradOp d) (g : GradOp e₁) (h : e₁ = e₂) :
    castGradOp (congrArg (fun k => d + k) h) (compOp f g) = compOp f (castGradOp h g) := by
  apply GradOp.ext; intro X inst n x
  have H : n + e₁ = n + e₂ := congrArg (fun k => n + k) h
  simp only [castGradOp_apply, compOp_apply]
  rw [← GradOp_reindex f (n + e₁) (n + e₂) H (g.app n x)]
  simp only [cohomologyCast_trans]

theorem castGradOp_compOp_left {d₁ d₂ e : ℕ} (f : GradOp d₁) (g : GradOp e) (h : d₁ = d₂) :
    castGradOp (congrArg (fun k => k + e) h) (compOp f g) = compOp (castGradOp h f) g := by
  apply GradOp.ext; intro X inst n x
  simp only [castGradOp_apply, compOp_apply, cohomologyCast_trans]

theorem compOp_assoc_cast {a b c : ℕ} (u : GradOp a) (v : GradOp b) (w : GradOp c) :
    castGradOp (Nat.add_assoc a b c) (compOp (compOp u v) w) = compOp u (compOp v w) := by
  apply GradOp.ext; intro X inst n x
  have H5 : n + c + b = n + (b + c) := by omega
  simp only [castGradOp_apply, compOp_apply]
  rw [← GradOp_reindex u (n + c + b) (n + (b + c)) H5 (v.app (n + c) (w.app n x))]
  simp only [cohomologyCast_trans]

/-- Changing the degree of the second factor of a composition. -/
theorem castGradOp_compOp_right_congr {d e₁ e₂ D : ℕ} (f : GradOp d)
    (g : (k : ℕ) → GradOp k) (h : e₁ = e₂) (H : d + e₁ = D) (H' : d + e₂ = D) :
    castGradOp H (compOp f (g e₁)) = castGradOp H' (compOp f (g e₂)) := by
  apply GradOp.ext; intro X inst m y
  have hC : m + e₁ = m + e₂ := by omega
  have hg2 : cohomologyCast hC ((g e₁).app m y) = (g e₂).app m y := GradOp_app_congr h m y
  have hre := GradOp_reindex f (m + e₁) (m + e₂) hC ((g e₁).app m y)
  rw [castGradOp_apply, castGradOp_apply, compOp_apply, compOp_apply, ← hg2, ← hre]
  simp only [cohomologyCast_trans]

theorem compOp_sum_left {d e : ℕ} {ι : Type} (s : Finset ι) (U : ι → GradOp d) (V : GradOp e) :
    compOp (∑ i ∈ s, U i) V = ∑ i ∈ s, compOp (U i) V := by
  let F : GradOp d →+ GradOp (d + e) :=
    { toFun := fun W => compOp W V
      map_zero' := compOp_zero_left' V
      map_add' := fun W₁ W₂ => compOp_add_left W₁ W₂ V }
  exact map_sum F U s

theorem compOp_sum_right {d e : ℕ} {ι : Type} (s : Finset ι) (U : ι → GradOp e) (V : GradOp d) :
    compOp V (∑ i ∈ s, U i) = ∑ i ∈ s, compOp V (U i) := by
  let F : GradOp e →+ GradOp (d + e) :=
    { toFun := fun W => compOp V W
      map_zero' := compOp_zero_right' V
      map_add' := fun W₁ W₂ => compOp_add_right V W₁ W₂ }
  exact map_sum F U s

theorem castGradOp_sum {d₁ d₂ : ℕ} (h : d₁ = d₂) {ι : Type} (s : Finset ι) (U : ι → GradOp d₁) :
    castGradOp h (∑ i ∈ s, U i) = ∑ i ∈ s, castGradOp h (U i) := by
  let F : GradOp d₁ →+ GradOp d₂ :=
    { toFun := castGradOp h
      map_zero' := castGradOp_zero h
      map_add' := fun W₁ W₂ => castGradOp_add h W₁ W₂ }
  exact map_sum F U s

/-! ### Naturality -/

theorem cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (y : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h y) = cohomologyCast h (cohomologyMap f m y) := by
  cases h; rfl

/-- Naturality of a graded operation of degree `d` with respect to continuous maps. -/
def GradOp.Natural {d : ℕ} (u : GradOp d) : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (x : SingCohomology Y n),
    u.app n (cohomologyMap f n x) = cohomologyMap f (n + d) (u.app n x)

theorem GradOp.sum_app {d : ℕ} {ι : Type} (s : Finset ι) (u : ι → GradOp d) {X : Type}
    [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    (∑ i ∈ s, u i).app n x = ∑ i ∈ s, (u i).app n x := by
  let ev : GradOp d →ₗ[ZMod 2] SingCohomology X (n + d) :=
    { toFun := fun v => v.app n x
      map_add' := fun v w => rfl
      map_smul' := fun r v => rfl }
  exact map_sum ev u s

theorem GradOp.natural_zero {d : ℕ} : (0 : GradOp d).Natural := by
  intro X Y instX instY f n x; simp

theorem GradOp.natural_add {d : ℕ} {u v : GradOp d} (hu : u.Natural) (hv : v.Natural) :
    (u + v).Natural := by
  intro X Y instX instY f n x
  rw [GradOp.add_app, GradOp.add_app, hu f n x, hv f n x, map_add]

theorem GradOp.natural_smul {d : ℕ} (r : ZMod 2) {u : GradOp d} (hu : u.Natural) :
    (r • u).Natural := by
  intro X Y instX instY f n x
  rw [GradOp.smul_app, GradOp.smul_app, hu f n x, map_smul]

theorem GradOp.natural_sum {d : ℕ} {ι : Type} (s : Finset ι) (u : ι → GradOp d)
    (h : ∀ i ∈ s, (u i).Natural) : (∑ i ∈ s, u i).Natural := by
  intro X Y instX instY f n x
  rw [GradOp.sum_app, GradOp.sum_app, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi f n x

theorem GradOp.natural_castGradOp {d₁ d₂ : ℕ} (h : d₁ = d₂) {u : GradOp d₁} (hu : u.Natural) :
    (castGradOp h u).Natural := by
  intro X Y instX instY f n x
  rw [castGradOp_apply h u n x, castGradOp_apply h u n (cohomologyMap f n x), hu f n x,
    cohomologyMap_cast f (congrArg (fun k => n + k) h) (u.app n x)]

theorem GradOp.natural_compOp {d e : ℕ} {u : GradOp d} {v : GradOp e} (hu : u.Natural)
    (hv : v.Natural) : (compOp u v).Natural := by
  intro X Y instX instY f n x
  rw [compOp_apply, compOp_apply, hv f n x, hu f (n + e) (v.app n x),
    cohomologyMap_cast f (by omega : (n + e) + d = n + (d + e)) (u.app (n + e) (v.app n x))]

/-! ### The convolution product -/

/-- The graded algebra of cohomology operations. -/
abbrev GradAlg := (d : ℕ) → GradOp d

/-- The convolution product `(f * g) d = ∑_{i + (d-i) = d} f i ∘ g (d - i)`. -/
noncomputable def conv (f g : GradAlg) (d : ℕ) : GradOp d :=
  ∑ i : Fin (d + 1),
    castGradOp (by have hi := i.isLt; omega : (i : ℕ) + (d - (i : ℕ)) = d)
      (compOp (f (i : ℕ)) (g (d - (i : ℕ))))

/-- The unit: the identity operation in degree `0` and `0` elsewhere. -/
noncomputable def oneAlg : GradAlg
  | 0 => idOp
  | _d + 1 => 0

theorem oneAlg_zero : oneAlg 0 = idOp := rfl

theorem oneAlg_succ (d : ℕ) : oneAlg (d + 1) = 0 := rfl

theorem conv_apply (f g : GradAlg) (d : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    (conv f g d).app n x =
      ∑ i : Fin (d + 1),
        cohomologyCast (by omega : (n + (d - (i : ℕ))) + (i : ℕ) = n + d)
          ((f (i : ℕ)).app (n + (d - (i : ℕ))) ((g (d - (i : ℕ))).app n x)) := by
  rw [conv, GradOp.sum_app]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [castGradOp_apply, compOp_apply, cohomologyCast_trans]

/-! ### Linearity of the convolution -/

theorem conv_add_left (f₁ f₂ g : GradAlg) (d : ℕ) :
    conv (f₁ + f₂) g d = conv f₁ g d + conv f₂ g d := by
  rw [conv, conv, conv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, compOp_add_left, castGradOp_add]

theorem conv_add_right (f g₁ g₂ : GradAlg) (d : ℕ) :
    conv f (g₁ + g₂) d = conv f g₁ d + conv f g₂ d := by
  rw [conv, conv, conv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, compOp_add_right, castGradOp_add]

theorem conv_smul_left (r : ZMod 2) (f g : GradAlg) (d : ℕ) :
    conv (r • f) g d = r • conv f g d := by
  rw [conv, conv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, compOp_smul_left, castGradOp_smul]

theorem conv_smul_right (r : ZMod 2) (f g : GradAlg) (d : ℕ) :
    conv f (r • g) d = r • conv f g d := by
  rw [conv, conv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, compOp_smul_right, castGradOp_smul]

/-! ### Concentrated families -/

/-- `f` is concentrated in degree `d₀`: all other components vanish. -/
def Pt (f : GradAlg) (d₀ : ℕ) : Prop := ∀ k, k ≠ d₀ → f k = 0

/-- If the left factor is concentrated in degree `d₀ ≤ dd`, only the `d₀`-th term
of the convolution in degree `dd` survives. -/
theorem conv_of_pt_left {f g : GradAlg} {d₀ : ℕ} (hf : Pt f d₀) (dd : ℕ) (hle : d₀ ≤ dd) :
    conv f g dd = castGradOp (by omega : d₀ + (dd - d₀) = dd) (compOp (f d₀) (g (dd - d₀))) := by
  rw [conv]
  refine (Finset.sum_eq_single (⟨d₀, by omega⟩ : Fin (dd + 1)) ?_ ?_).trans ?_
  · intro i _ hi
    have hne : (i : ℕ) ≠ d₀ := by
      intro hh; exact hi (Fin.ext hh)
    rw [hf _ hne, compOp_zero_left']
    exact castGradOp_zero _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact castGradOp_self _

/-- If the right factor is concentrated in degree `e₀ ≤ dd`, only the `e₀`-th term
of the convolution in degree `dd` survives. -/
theorem conv_of_pt_right {f g : GradAlg} {e₀ : ℕ} (hg : Pt g e₀) (dd : ℕ) (hle : e₀ ≤ dd) :
    conv f g dd = castGradOp (by omega : (dd - e₀) + e₀ = dd) (compOp (f (dd - e₀)) (g e₀)) := by
  rw [conv]
  refine (Finset.sum_eq_single (⟨dd - e₀, by omega⟩ : Fin (dd + 1)) ?_ ?_).trans ?_
  · intro i _ hi
    have hne : dd - (i : ℕ) ≠ e₀ := by
      intro hh
      apply hi
      apply Fin.ext
      have hlt := i.isLt
      show (i : ℕ) = dd - e₀
      omega
    rw [hg _ hne, compOp_zero_right']
    exact castGradOp_zero _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact castGradOp_compOp_right_congr (f (dd - e₀)) g (by omega : dd - (dd - e₀) = e₀)
      (by omega) (by omega)

theorem pt_zero (d₀ : ℕ) : Pt (0 : GradAlg) d₀ := by intro k _; rfl

theorem conv_zero_left (g : GradAlg) (d : ℕ) : conv (0 : GradAlg) g d = 0 := by
  rw [conv_of_pt_left (pt_zero 0) d (Nat.zero_le d), Pi.zero_apply, compOp_zero_left']
  exact castGradOp_zero _

theorem conv_zero_right (f : GradAlg) (d : ℕ) : conv f (0 : GradAlg) d = 0 := by
  rw [conv_of_pt_right (pt_zero 0) d (Nat.zero_le d), Pi.zero_apply, compOp_zero_right']
  exact castGradOp_zero _

theorem pt_oneAlg : Pt oneAlg 0 := by
  intro k hk
  rcases k with _ | k
  · exact absurd rfl hk
  · exact oneAlg_succ k

theorem conv_one_left (f : GradAlg) (d : ℕ) : conv oneAlg f d = f d := by
  rw [conv_of_pt_left pt_oneAlg d (Nat.zero_le d), oneAlg_zero]
  have h1 : castGradOp (by omega : (0 : ℕ) + (d - 0) = d) (compOp idOp (f (d - 0))) =
      castGradOp (Nat.zero_add (d - 0)) (compOp idOp (f (d - 0))) := castGradOp_self _
  rw [h1]
  exact compOp_idOp_left _

theorem conv_one_right (f : GradAlg) (d : ℕ) : conv f oneAlg d = f d := by
  rw [conv_of_pt_right pt_oneAlg d (Nat.zero_le d), oneAlg_zero, compOp_idOp]
  exact castGradOp_self' _ _

/-- The convolution of two concentrated families is concentrated in the sum of the
degrees, with value the composite of the two operations. -/
theorem conv_pt {f g : GradAlg} {d₀ e₀ : ℕ} (hf : Pt f d₀) (hg : Pt g e₀) (dd : ℕ) :
    conv f g dd =
      if h : d₀ + e₀ = dd then castGradOp h (compOp (f d₀) (g e₀)) else 0 := by
  by_cases h : d₀ + e₀ = dd
  · rw [dif_pos h, conv_of_pt_left hf dd (by omega)]
    exact castGradOp_compOp_right_congr (f d₀) g (by omega : dd - d₀ = e₀) (by omega) h
  · rw [dif_neg h]
    by_cases hle : d₀ ≤ dd
    · rw [conv_of_pt_left hf dd hle]
      have hne : dd - d₀ ≠ e₀ := by omega
      rw [hg _ hne, compOp_zero_right']
      exact castGradOp_zero _
    · rw [conv, Finset.sum_eq_zero]
      intro i _
      have hne : (i : ℕ) ≠ d₀ := by have hlt := i.isLt; omega
      rw [hf _ hne, compOp_zero_left']
      exact castGradOp_zero _

/-! ### Associativity of the convolution -/

/-- Rearranging a doubly-composed operation. -/
theorem cast_compOp_assoc_eq {a b c d : ℕ} (u : GradOp a) (v : GradOp b) (w : GradOp c)
    (h₁ : a + b + c = d) (h₂ : a + (b + c) = d) :
    castGradOp h₁ (compOp (compOp u v) w) = castGradOp h₂ (compOp u (compOp v w)) := by
  have e2 : castGradOp (Nat.add_assoc a b c).symm (compOp u (compOp v w)) =
      compOp (compOp u v) w := by
    rw [← compOp_assoc_cast u v w, castGradOp_trans]
    exact castGradOp_rfl _
  rw [← e2, castGradOp_trans]

/-- Rearranging a doubly-composed operation, allowing a shift of the innermost degree. -/
theorem cast_compOp_assoc_eq' {a b c c' D : ℕ} (u : GradOp a) (v : GradOp b)
    (h : (k : ℕ) → GradOp k) (hc : c = c')
    (h₁ : a + b + c = D) (h₂ : a + (b + c') = D) :
    castGradOp h₁ (compOp (compOp u v) (h c)) =
      castGradOp h₂ (compOp u (compOp v (h c'))) := by
  have hfc : castGradOp hc (h c) = h c' := family_cast hc
  rw [← hfc, ← castGradOp_compOp_right, ← castGradOp_compOp_right, castGradOp_trans]
  exact cast_compOp_assoc_eq u v (h c) h₁ _

/-- The reindexing `(i, j) ↦ (j, i - j)` on decomposition indices. -/
private def assocMap (d : ℕ) (p : Sigma fun i : Fin (d + 1) => Fin ((i : ℕ) + 1)) :
    Sigma fun i : Fin (d + 1) => Fin (d - (i : ℕ) + 1) :=
  Sigma.mk ⟨(p.2 : ℕ), by have h1 := p.2.isLt; have h2 := p.1.isLt; omega⟩
    (Fin.mk ((p.1 : ℕ) - (p.2 : ℕ)) (by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      show (p.1 : ℕ) - (p.2 : ℕ) < d - (p.2 : ℕ) + 1
      omega))

/-- The inverse reindexing `(a, b) ↦ (a + b, a)`. -/
private def assocMapInv (d : ℕ) (q : Sigma fun i : Fin (d + 1) => Fin (d - (i : ℕ) + 1)) :
    Sigma fun i : Fin (d + 1) => Fin ((i : ℕ) + 1) :=
  Sigma.mk ⟨(q.1 : ℕ) + (q.2 : ℕ), by have h1 := q.2.isLt; omega⟩
    (Fin.mk (q.1 : ℕ) (by
      have h1 := q.2.isLt
      show (q.1 : ℕ) < (q.1 : ℕ) + (q.2 : ℕ) + 1
      omega))

theorem assocMap_comp (d : ℕ) (q : Sigma fun i : Fin (d + 1) => Fin (d - (i : ℕ) + 1)) :
    assocMap d (assocMapInv d q) = q := by
  obtain ⟨⟨av, hap⟩, bv, hbp⟩ := q
  have hlt : (bv : ℕ) < d - av + 1 := hbp
  show assocMap d (assocMapInv d ⟨⟨av, hap⟩, bv, hbp⟩) = ⟨⟨av, hap⟩, bv, hbp⟩
  simp only [assocMap, assocMapInv, Nat.add_sub_cancel_left]

theorem assocMap_inj (d : ℕ) (p₁ p₂ : Sigma fun i : Fin (d + 1) => Fin ((i : ℕ) + 1))
    (heq : assocMap d p₁ = assocMap d p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨i₁, j₁⟩
  rcases p₂ with ⟨i₂, j₂⟩
  have hv2 : (j₁ : ℕ) = (j₂ : ℕ) :=
    congrArg (fun q : Sigma fun i : Fin (d + 1) => Fin (d - (i : ℕ) + 1) =>
      ((q.1 : Fin (d + 1)) : ℕ)) heq
  have hv1 : (i₁ : ℕ) - (j₁ : ℕ) = (i₂ : ℕ) - (j₂ : ℕ) :=
    congrArg (fun q : Sigma fun i : Fin (d + 1) => Fin (d - (i : ℕ) + 1) => (q.2 : ℕ)) heq
  have h1 : (i₁ : ℕ) = (i₂ : ℕ) := by
    have lt1 := j₁.isLt; have lt2 := j₂.isLt; omega
  have e1 : i₁ = i₂ := Fin.val_inj.mp h1
  subst e1
  rw [Fin.val_inj.mp hv2]

theorem conv_assoc (f g h : GradAlg) (d : ℕ) : conv (conv f g) h d = conv f (conv g h) d := by
  classical
  have hL : conv (conv f g) h d =
      ∑ p ∈ Finset.univ.sigma (fun i : Fin (d + 1) => (Finset.univ : Finset (Fin ((i : ℕ) + 1)))),
        castGradOp
            (by have hi := p.1.isLt; have hj := p.2.isLt; omega :
              ((p.2 : ℕ) + ((p.1 : ℕ) - (p.2 : ℕ)) + (d - (p.1 : ℕ)) = d))
          (compOp (compOp (f (p.2 : ℕ)) (g ((p.1 : ℕ) - (p.2 : ℕ)))) (h (d - (p.1 : ℕ)))) := by
    simp only [Finset.sum_sigma]
    rw [conv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conv, compOp_sum_left, castGradOp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← castGradOp_compOp_left, castGradOp_trans]
  have hR : conv f (conv g h) d =
      ∑ p ∈ Finset.univ.sigma (fun i : Fin (d + 1) =>
          (Finset.univ : Finset (Fin (d - (i : ℕ) + 1)))),
        castGradOp
            (by have hi := p.1.isLt; have hj := p.2.isLt; omega :
              ((p.1 : ℕ) + ((p.2 : ℕ) + (d - (p.1 : ℕ) - (p.2 : ℕ))) = d))
          (compOp (f (p.1 : ℕ)) (compOp (g (p.2 : ℕ)) (h (d - (p.1 : ℕ) - (p.2 : ℕ))))) := by
    simp only [Finset.sum_sigma]
    rw [conv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conv, compOp_sum_right, castGradOp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← castGradOp_compOp_right, castGradOp_trans]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => assocMap d p) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro p₁ _ p₂ _ heq
    exact assocMap_inj d p₁ p₂ heq
  · intro q _
    exact ⟨assocMapInv d q, Finset.mem_univ _, assocMap_comp d q⟩
  · intro p _
    have h1 := p.2.isLt
    have h2 := p.1.isLt
    show castGradOp _
        (compOp (compOp (f (p.2 : ℕ)) (g ((p.1 : ℕ) - (p.2 : ℕ)))) (h (d - (p.1 : ℕ)))) =
      castGradOp _
        (compOp (f (p.2 : ℕ)) (compOp (g ((p.1 : ℕ) - (p.2 : ℕ)))
          (h (d - (p.2 : ℕ) - ((p.1 : ℕ) - (p.2 : ℕ))))))
    exact cast_compOp_assoc_eq' (f (p.2 : ℕ)) (g ((p.1 : ℕ) - (p.2 : ℕ))) h
      (by omega) (by omega) (by omega)

/-! ### The algebra structure on `GradAlg` -/

noncomputable instance : Mul GradAlg := ⟨conv⟩

noncomputable instance : One GradAlg := ⟨oneAlg⟩

/-- Powers in `GradAlg`, defined by iterated convolution. -/
noncomputable def gradAlgNpow : ℕ → GradAlg → GradAlg
  | 0, _ => 1
  | n + 1, f => gradAlgNpow n f * f

noncomputable instance : NatCast GradAlg where
  natCast n := (n : ZMod 2) • (1 : GradAlg)

theorem natCast_smul_one (n : ℕ) : (n : GradAlg) = (n : ZMod 2) • (1 : GradAlg) := rfl

theorem GradOp.nat_smul_eq {d : ℕ} (n : ℕ) (u : GradOp d) : n • u = (n : ZMod 2) • u := rfl

theorem nat_smul_eq (n : ℕ) (a : GradAlg) : n • a = (n : ZMod 2) • a := by
  funext d
  exact GradOp.nat_smul_eq n (a d)

theorem conv_one_left' (f : GradAlg) (d : ℕ) : conv (1 : GradAlg) f d = f d :=
  conv_one_left f d

theorem conv_one_right' (f : GradAlg) (d : ℕ) : conv f (1 : GradAlg) d = f d :=
  conv_one_right f d

theorem gradAlg_mul_assoc (f g h : GradAlg) : f * g * h = f * (g * h) := by
  funext d
  exact conv_assoc f g h d

theorem gradAlg_one_mul (f : GradAlg) : 1 * f = f := by funext d; exact conv_one_left f d

theorem gradAlg_mul_one (f : GradAlg) : f * 1 = f := by funext d; exact conv_one_right f d

theorem gradAlg_zero_mul (f : GradAlg) : 0 * f = 0 := by funext d; exact conv_zero_left f d

theorem gradAlg_mul_zero (f : GradAlg) : f * 0 = 0 := by funext d; exact conv_zero_right f d

theorem gradAlg_left_distrib (f g h : GradAlg) : f * (g + h) = f * g + f * h := by
  funext d
  exact conv_add_right f g h d

theorem gradAlg_right_distrib (f g h : GradAlg) : (f + g) * h = f * h + g * h := by
  funext d
  exact conv_add_left f g h d

theorem gradAlg_natCast_zero : ((0 : ℕ) : GradAlg) = 0 := by
  show ((0 : ℕ) : ZMod 2) • (1 : GradAlg) = 0
  rw [Nat.cast_zero, zero_smul]

theorem gradAlg_natCast_succ (n : ℕ) : ((n + 1 : ℕ) : GradAlg) = (n : GradAlg) + 1 := by
  show (((n + 1 : ℕ)) : ZMod 2) • (1 : GradAlg) =
    ((n : ℕ) : ZMod 2) • (1 : GradAlg) + (1 : GradAlg)
  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

theorem gradAlgNpow_smul_one (n : ℕ) (r : ZMod 2) :
    gradAlgNpow n (r • (1 : GradAlg)) = (r ^ n) • (1 : GradAlg) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [gradAlgNpow, ih]
    have h1 : ((r ^ k) • (1 : GradAlg)) * (r • (1 : GradAlg)) =
        (r ^ k * r) • (1 : GradAlg) := by
      funext d
      show conv ((r ^ k) • (1 : GradAlg)) (r • (1 : GradAlg)) d = ((r ^ k * r) • (1 : GradAlg)) d
      rw [conv_smul_left, conv_one_left']
      exact congrFun (mul_smul (r ^ k) r 1).symm d
    rw [h1, pow_succ]

noncomputable instance : Semiring GradAlg where
  npow := gradAlgNpow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc := gradAlg_mul_assoc
  one_mul := gradAlg_one_mul
  mul_one := gradAlg_mul_one
  zero_mul := gradAlg_zero_mul
  mul_zero := gradAlg_mul_zero
  left_distrib := gradAlg_left_distrib
  right_distrib := gradAlg_right_distrib
  natCast_zero := gradAlg_natCast_zero
  natCast_succ := gradAlg_natCast_succ

theorem gradAlg_map_one : (1 : ZMod 2) • (1 : GradAlg) = 1 := by simp

theorem gradAlg_map_zero : (0 : ZMod 2) • (1 : GradAlg) = 0 := by simp

theorem gradAlg_map_mul (r s : ZMod 2) :
    (r * s) • (1 : GradAlg) = (r • (1 : GradAlg)) * (s • (1 : GradAlg)) := by
  funext d
  show ((r * s) • (1 : GradAlg)) d = conv (r • (1 : GradAlg)) (s • (1 : GradAlg)) d
  rw [conv_smul_left, conv_one_left']
  exact congrFun (mul_smul r s 1) d

theorem gradAlg_map_add (r s : ZMod 2) :
    (r + s) • (1 : GradAlg) = (r • (1 : GradAlg)) + (s • (1 : GradAlg)) := by
  rw [add_smul]

/-- The `ℤ₂`-algebra structure on `GradAlg`, by scalar multiplication. -/
noncomputable instance : Algebra (ZMod 2) GradAlg where
  algebraMap :=
    { toFun := fun r => r • (1 : GradAlg)
      map_one' := gradAlg_map_one
      map_mul' := gradAlg_map_mul
      map_zero' := gradAlg_map_zero
      map_add' := gradAlg_map_add }
  commutes' := by
    intro r x
    funext d
    show conv (r • (1 : GradAlg)) x d = conv x (r • (1 : GradAlg)) d
    rw [conv_smul_left, conv_one_left', conv_smul_right, conv_one_right']
  smul_def' := by
    intro r x
    funext d
    show (r • x) d = conv (r • (1 : GradAlg)) x d
    rw [conv_smul_left, conv_one_left']
    rfl

end HopfInvariantOne.Impl.SecondaryOps.ActionV2

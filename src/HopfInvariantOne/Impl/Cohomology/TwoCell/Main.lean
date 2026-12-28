import HopfInvariantOne.Impl.Cohomology.TwoCell.PairCohomology

/-!
# Mod 2 cohomology of the 2-cell complex `S^m ∪_f E^{m+n}`

Card `M3G`: assuming the Eilenberg–Steenrod property bundles
(`hHI`, `hLES`, `hEXC`, `hSPH`), we prove that for `m ≥ 1`, `n ≥ 2`,
the mapping cone `MappingCone f` of `f : S^{m+n-1} → S^m` has mod 2
cohomology `ℤ₂` in degrees `0, m, m+n` and vanishes in all other degrees.
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

variable {p : ℕ} {Y : Type} [TopologicalSpace Y]

/-- Linear equivalence between `H^k(Y)` and `H^k(Aimg)` for the inclusion/retraction pair. -/
noncomputable def cohomEquiv_Y_A (hHI : HomotopyInvarianceBundle)
    (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (k : ℕ) :
    SingCohomology Y k ≃ₗ[ZMod 2]
      SingCohomology {z : MappingCone f // z ∈ Aimg f a} k := by
  let e := homeomorph_Y_Yset f
  let L1 : SingCohomology (Yset f : Type) k ≃ₗ[ZMod 2] SingCohomology Y k :=
    LinearEquiv.ofBijective (cohomologyMap e.toContinuousMap k)
      (bijective_cohomologyMap_of_homeomorph hHI e k)
  let rhoCM : C({z : MappingCone f // z ∈ Aimg f a},
      {z : MappingCone f // z ∈ Yset f}) :=
    ⟨rho f ha0 ha1, rho_continuous f ha0 ha1⟩
  let L2 : SingCohomology (Yset f : Type) k ≃ₗ[ZMod 2]
      SingCohomology {z : MappingCone f // z ∈ Aimg f a} k :=
    LinearEquiv.ofBijective (cohomologyMap rhoCM k)
      (bijective_cohomologyMap_of_homotopyEquiv hHI
        (homotopyEquiv_A_Yset f ha0 ha1) k)
  exact L1.symm.trans L2

lemma finrank_singCohom_congr {X : Type} [TopologicalSpace X] {n m : ℕ} (h : n = m)
    {c : ℕ} (hf : Module.finrank (ZMod 2) (SingCohomology X n) = c) :
    Module.finrank (ZMod 2) (SingCohomology X m) = c := by
  subst h; exact hf

lemma finrank_rel_congr {X : Type} [TopologicalSpace X] {A : Set X} {n m : ℕ} (h : n = m)
    {c : ℕ} (hf : Module.finrank (ZMod 2) (RelSingCohomology X A n) = c) :
    Module.finrank (ZMod 2) (RelSingCohomology X A m) = c := by
  subst h; exact hf

lemma bijective_relToAbs_congr {X : Type} [TopologicalSpace X] {A : Set X} {n m : ℕ}
    (h : n = m) (hf : Function.Bijective (relToAbsMap X A n)) :
    Function.Bijective (relToAbsMap X A m) := by
  subst h; exact hf

local instance compactSpaceSphere (m : ℕ) : CompactSpace (Sphere m) :=
  compactSpace_sphere m

/-! ### Cohomology of `Aimg` in the sphere case -/

lemma finrank_A_of_mem (hHI : HomotopyInvarianceBundle)
    (hSPH : SphereCohomologyBundle) {m : ℕ} (hm : 1 ≤ m)
    (f : C(Sphere p, Sphere m)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {k : ℕ} (hk : k = 0 ∨ k = m) :
    Module.finrank (ZMod 2)
      (SingCohomology {z : MappingCone f // z ∈ Aimg f a} k) = 1 := by
  have hSphere : Module.finrank (ZMod 2) (SingCohomology (Sphere m) k) = 1 :=
    (hSPH.sphere m hm k).1 hk
  let e := cohomEquiv_Y_A (Y := Sphere m) hHI f ha0 ha1 k
  rw [← LinearEquiv.finrank_eq e]
  exact hSphere

lemma subsingleton_A_of_not_mem (hHI : HomotopyInvarianceBundle)
    (hSPH : SphereCohomologyBundle) {m : ℕ} (hm : 1 ≤ m)
    (f : C(Sphere p, Sphere m)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (SingCohomology {z : MappingCone f // z ∈ Aimg f a} k) := by
  have hSphere : Subsingleton (SingCohomology (Sphere m) k) :=
    (hSPH.sphere m hm k).2 hk0 hkm
  let e := cohomEquiv_Y_A (Y := Sphere m) hHI f ha0 ha1 k
  exact subsingleton_of_linearEquiv (R := ZMod 2)
    (V := SingCohomology {z : MappingCone f // z ∈ Aimg f a} k)
    (W := SingCohomology (Sphere m) k) e.symm hSphere

/-! ### Cohomology of the excised relative pair -/

lemma rel_X_zero_subsingleton (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle) (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Subsingleton (RelSingCohomology (MappingCone f) (Aimg f a) 0) := by
  let E := relEquiv_excision hHI hEXC f ha0 hab hb1 0
  exact subsingleton_of_linearEquiv (R := ZMod 2)
    (V := RelSingCohomology (MappingCone f) (Aimg f a) 0)
    (W := RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0)
    E (rel_pair_zero_subsingleton hHI hLES hSPH p ha0 hab hb1 hp)

lemma rel_X_one_subsingleton (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle) (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Subsingleton (RelSingCohomology (MappingCone f) (Aimg f a) 1) := by
  let E := relEquiv_excision hHI hEXC f ha0 hab hb1 1
  exact subsingleton_of_linearEquiv (R := ZMod 2)
    (V := RelSingCohomology (MappingCone f) (Aimg f a) 1)
    (W := RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 1)
    E (rel_pair_one_subsingleton hHI hLES hSPH p ha0 hab hb1 hp)

noncomputable def relCohomEquiv_sphere (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (f : C(Sphere p, Y)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (k : ℕ) (hk : 2 ≤ k) :
    RelSingCohomology (MappingCone f) (Aimg f a) k ≃ₗ[ZMod 2]
      SingCohomology (Sphere p) (k - 1) := by
  let E1 : RelSingCohomology (MappingCone f) (Aimg f a) k ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} k :=
    relEquiv_excision hHI hEXC f ha0 hab hb1 k
  let E2 : SingCohomology {x : DbSet p b | a ≤ ‖x.1.1‖} (k - 1) ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} k :=
    pair_delta_equiv hHI hLES p ha0 hab hb1 k hk
  let E3 : SingCohomology (Sphere p) (k - 1) ≃ₗ[ZMod 2]
      SingCohomology {x : DbSet p b | a ≤ ‖x.1.1‖} (k - 1) :=
    cohomEquiv_sphere_ann hHI p ha0 hab hb1 (k - 1)
  exact E1.trans (E2.symm.trans E3.symm)

lemma rel_X_finrank_succ (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle) (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (MappingCone f) (Aimg f a) (p + 1)) = 1 := by
  have hk : 2 ≤ p + 1 := by omega
  let E := relCohomEquiv_sphere hHI hLES hEXC f ha0 hab hb1 (p + 1) hk
  have hSphere : Module.finrank (ZMod 2) (SingCohomology (Sphere p) (p + 1 - 1)) = 1 :=
    (hSPH.sphere p hp (p + 1 - 1)).1 (Or.inr (by omega))
  exact (LinearEquiv.finrank_eq E).trans hSphere

lemma rel_X_subsingleton_ne_succ (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle) (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp : 1 ≤ p)
    (k : ℕ) (hkne : k ≠ p + 1) :
    Subsingleton (RelSingCohomology (MappingCone f) (Aimg f a) k) := by
  rcases k with _ | _ | k
  · exact rel_X_zero_subsingleton hHI hLES hEXC hSPH f ha0 hab hb1 hp
  · exact rel_X_one_subsingleton hHI hLES hEXC hSPH f ha0 hab hb1 hp
  · have hk2 : 2 ≤ k + 2 := by omega
    let E := relCohomEquiv_sphere hHI hLES hEXC f ha0 hab hb1 (k + 2) hk2
    have hm0 : k + 2 - 1 ≠ 0 := by omega
    have hmp : k + 2 - 1 ≠ p := by omega
    have hSphere : Subsingleton (SingCohomology (Sphere p) (k + 2 - 1)) :=
      (hSPH.sphere p hp (k + 2 - 1)).2 hm0 hmp
    exact subsingleton_of_linearEquiv (R := ZMod 2)
      (V := RelSingCohomology (MappingCone f) (Aimg f a) (k + 2))
      (W := SingCohomology (Sphere p) (k + 2 - 1)) E hSphere

/-! ### The final long-exact-sequence diagram chase -/

lemma incl_bijective_of_rel_subsingleton (hLES : PairExactnessBundle)
    {X : Type} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (hsub_k : Subsingleton (RelSingCohomology X A k))
    (hsub_succ : Subsingleton (RelSingCohomology X A (k + 1))) :
    Function.Bijective (cohomologyMap (subtypeIncl A) k) := by
  have hrel0 : relToAbsMap X A k = 0 := by
    apply LinearMap.ext; intro z
    have hz : z = 0 := @Subsingleton.elim _ hsub_k z 0
    rw [hz, map_zero]
    simp
  have hδ0 : lesDelta hLES X A k = 0 := by
    apply LinearMap.ext; intro z
    exact @Subsingleton.elim _ hsub_succ (lesDelta hLES X A k z) 0
  constructor
  · rw [← LinearMap.ker_eq_bot, ← les_range_relToAbs hLES X A k, hrel0]
    exact LinearMap.range_zero
  · rw [← LinearMap.range_eq_top, les_range_incl hLES X A k, hδ0]
    exact LinearMap.ker_zero

lemma relToAbs_bijective_of_adjacent_subsingleton (hLES : PairExactnessBundle)
    {X : Type} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (hsub_k : Subsingleton (SingCohomology A (k + 1)))
    (hsub_prev : Subsingleton (SingCohomology A k)) :
    Function.Bijective (relToAbsMap X A (k + 1)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← les_range_delta hLES X A k]
    have hδ0 : lesDelta hLES X A k = 0 := by
      apply LinearMap.ext; intro z
      have hz : z = 0 := @Subsingleton.elim _ hsub_prev z 0
      rw [hz, map_zero]
      simp
    rw [hδ0]
    exact LinearMap.range_zero
  · rw [← LinearMap.range_eq_top, les_range_relToAbs hLES X A (k + 1)]
    have hi0 : cohomologyMap (subtypeIncl A) (k + 1) = 0 := by
      apply LinearMap.ext; intro z
      exact @Subsingleton.elim _ hsub_k _ _
    rw [hi0]
    exact LinearMap.ker_zero

/-- Card `M3G`: the two-cell cohomology bundle. -/
theorem bundle (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle) : TwoCellCohomologyBundle where
  two_cell := by
    intro m n hm hn f k
    have hp : 1 ≤ m + n - 1 := by omega
    have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hab : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    have hb1 : (1 / 2 : ℝ) < 1 := by norm_num
    have ha1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    have hfin_A0 : Module.finrank (ZMod 2)
        (SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} 0) = 1 :=
      finrank_A_of_mem hHI hSPH hm f ha0 ha1 (Or.inl rfl)
    have hfin_Am : Module.finrank (ZMod 2)
        (SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} m) = 1 :=
      finrank_A_of_mem hHI hSPH hm f ha0 ha1 (Or.inr rfl)
    have hsub_A_of_not : ∀ {j : ℕ}, j ≠ 0 → j ≠ m →
        Subsingleton (SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} j) :=
      fun {j} hj0 hjm => subsingleton_A_of_not_mem hHI hSPH hm f ha0 ha1 hj0 hjm
    -- relative cohomology facts
    have hrel0 : Subsingleton
        (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) 0) :=
      rel_X_zero_subsingleton hHI hLES hEXC hSPH f ha0 hab hb1 hp
    have hrel1 : Subsingleton
        (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) 1) :=
      rel_X_one_subsingleton hHI hLES hEXC hSPH f ha0 hab hb1 hp
    have hrelNe : ∀ {j : ℕ}, j ≠ m + n →
        Subsingleton (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) j) := by
      intro j hj
      have hjne : j ≠ (m + n - 1) + 1 := by omega
      exact rel_X_subsingleton_ne_succ hHI hLES hEXC hSPH f ha0 hab hb1 hp j hjne
    have hrelFin_succ : Module.finrank (ZMod 2)
        (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) (m + n - 1 + 1)) = 1 :=
      rel_X_finrank_succ hHI hLES hEXC hSPH f
        (p := m + n - 1) (Y := Sphere m) ha0 hab hb1 hp
    -- bijectivity statements from the LES
    have hi0 : Function.Bijective
        (cohomologyMap (subtypeIncl (Aimg f (1 / 4))) 0) :=
      incl_bijective_of_rel_subsingleton hLES hrel0
        (by simpa using hrel1)
    have him : Function.Bijective
        (cohomologyMap (subtypeIncl (Aimg f (1 / 4))) m) := by
      apply incl_bijective_of_rel_subsingleton hLES (k := m)
      · exact hrelNe (by omega)
      · exact hrelNe (by omega)
    have hjq_succ : Function.Bijective
        (relToAbsMap (MappingCone f) (Aimg f (1 / 4)) (m + n - 1 + 1)) := by
      apply relToAbs_bijective_of_adjacent_subsingleton hLES (k := m + n - 1)
      · exact hsub_A_of_not (by omega) (by omega)
      · exact hsub_A_of_not (by omega) (by omega)
    have hdeg : (m + n - 1) + 1 = m + n := by omega
    have hrelFin : Module.finrank (ZMod 2)
        (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) (m + n)) = 1 :=
      finrank_rel_congr (A := Aimg f (1 / 4)) hdeg hrelFin_succ
    have hjq : Function.Bijective
        (relToAbsMap (MappingCone f) (Aimg f (1 / 4)) (m + n)) :=
      bijective_relToAbs_congr (A := Aimg f (1 / 4)) hdeg hjq_succ
    -- conclude
    constructor
    · intro hkdeg
      rcases hkdeg with hk0 | hkm | hkq
      · subst k
        have e : SingCohomology (MappingCone f) 0 ≃ₗ[ZMod 2]
            SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} 0 :=
          LinearEquiv.ofBijective
            (cohomologyMap (subtypeIncl (Aimg f (1 / 4))) 0) hi0
        exact (LinearEquiv.finrank_eq e).trans hfin_A0
      · subst k
        have e : SingCohomology (MappingCone f) m ≃ₗ[ZMod 2]
            SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} m :=
          LinearEquiv.ofBijective
            (cohomologyMap (subtypeIncl (Aimg f (1 / 4))) m) him
        exact (LinearEquiv.finrank_eq e).trans hfin_Am
      · subst k
        have e : RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) (m + n) ≃ₗ[ZMod 2]
            SingCohomology (MappingCone f) (m + n) :=
          LinearEquiv.ofBijective
            (relToAbsMap (MappingCone f) (Aimg f (1 / 4)) (m + n)) hjq
        exact (LinearEquiv.finrank_eq e).symm.trans hrelFin
    · intro hk0 hkm hkq
      have hrelk : Subsingleton
          (RelSingCohomology (MappingCone f) (Aimg f (1 / 4)) k) := hrelNe hkq
      have hAk : Subsingleton
          (SingCohomology {z : MappingCone f // z ∈ Aimg f (1 / 4)} k) :=
        hsub_A_of_not hk0 hkm
      have hi0k : cohomologyMap (subtypeIncl (Aimg f (1 / 4))) k = 0 := by
        apply LinearMap.ext; intro z
        exact @Subsingleton.elim _ hAk (cohomologyMap (subtypeIncl (Aimg f (1 / 4))) k z) 0
      have hj0k : relToAbsMap (MappingCone f) (Aimg f (1 / 4)) k = 0 := by
        apply LinearMap.ext; intro z
        have hz : z = 0 := @Subsingleton.elim _ hrelk z 0
        rw [hz, map_zero]
        simp
      have htop : (⊤ : Submodule (ZMod 2) (SingCohomology (MappingCone f) k)) = ⊥ := by
        have h := les_range_relToAbs hLES (MappingCone f) (Aimg f (1 / 4)) k
        rw [hj0k, hi0k] at h
        have h' : (⊥ : Submodule (ZMod 2) (SingCohomology (MappingCone f) k)) = ⊤ := by
          simpa using h
        exact h'.symm
      constructor
      intro x y
      have hx : x ∈ (⊥ : Submodule (ZMod 2) (SingCohomology (MappingCone f) k)) := by
        rw [← htop]; trivial
      have hy : y ∈ (⊥ : Submodule (ZMod 2) (SingCohomology (MappingCone f) k)) := by
        rw [← htop]; trivial
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]

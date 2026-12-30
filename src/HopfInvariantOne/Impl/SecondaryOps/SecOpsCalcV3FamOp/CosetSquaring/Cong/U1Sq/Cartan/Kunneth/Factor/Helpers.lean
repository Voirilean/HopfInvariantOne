import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz

/-!
# Künneth Fiber-Kernel Factorization Helpers

Proves dual-cycle existence for finite linearly independent mod-2 cohomology families and the
general Künneth fiber-kernel factorization theorem `mem_kerCrossProdSpan_of_finite`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Helpers

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz

lemma cohomologyCast_eq_cohomCast {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X a) :
    cohomologyCast h x = cohomCast h x := by
  subst h; rfl

lemma crossProd_add_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a₁ a₂ : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q (a₁ + a₂) b = crossProd p q a₁ b + crossProd p q a₂ b := by
  simp [crossProd]

lemma crossProd_add_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology X p) (b₁ b₂ : SingCohomology Y q) :
    crossProd p q a (b₁ + b₂) = crossProd p q a b₁ + crossProd p q a b₂ := by
  simp [crossProd]

lemma crossProd_smul_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (r : ZMod 2) (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q (r • a) b = r • crossProd p q a b := by
  simp [crossProd]

lemma crossProd_smul_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (r : ZMod 2) (a : SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q a (r • b) = r • crossProd p q a b := by
  simp [crossProd]

lemma crossProd_zero_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (b : SingCohomology Y q) :
    crossProd p q (0 : SingCohomology X p) b = 0 := by
  simp [crossProd]

lemma crossProd_zero_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology X p) :
    crossProd p q a (0 : SingCohomology Y q) = 0 := by
  simp [crossProd]

lemma crossProd_sum_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (s : Finset ι) (p q : ℕ) (a : ι → SingCohomology X p) (b : SingCohomology Y q) :
    crossProd p q (∑ i ∈ s, a i) b = ∑ i ∈ s, crossProd p q (a i) b := by
  simp [crossProd]

lemma crossProd_cast_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q q' n : ℕ} (hq : q = q') (hpq : p + q = n) (hpq' : p + q' = n)
    (a : SingCohomology X p) (b : SingCohomology Y q) :
    cohomologyCast hpq (crossProd p q a b) =
      cohomologyCast hpq' (crossProd p q' a (cohomologyCast hq b)) := by
  subst hq; rfl

private noncomputable def singCycles (X : Type) [TopologicalSpace X] :
    (p : ℕ) → Submodule (ZMod 2) (SingChain X p)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (singBoundary X k)

private lemma isSingCycle_of_mem_singCycles {X : Type} [TopologicalSpace X] {p : ℕ}
    {c : SingChain X p} (hc : c ∈ singCycles X p) : IsSingCycle p c := by
  cases p with
  | zero => trivial
  | succ k => exact hc

private lemma mem_singCycles_of_isSingCycle {X : Type} [TopologicalSpace X] {p : ℕ}
    {c : SingChain X p} (hc : IsSingCycle p c) : c ∈ singCycles X p := by
  cases p with
  | zero => trivial
  | succ k => exact hc

/-- For any finite linearly independent family `u : ι → H^p(F; ℤ₂)`, every coordinate `j₀`
admits a dual singular `p`-cycle `c` with `⟨u j, c⟩ = δ_{j, j₀}`. -/
lemma exists_dual_cycle {F : Type} [TopologicalSpace F] {p : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → SingCohomology F p) (hu : LinearIndependent (ZMod 2) u) (j₀ : ι) :
    ∃ (c : SingChain F p) (hc : IsSingCycle p c),
      ∀ j : ι, evalCohom p c hc (u j) = if j = j₀ then 1 else 0 := by
  let ev : singCycles F p →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun c j => evalCohom p c.1 (isSingCycle_of_mem_singCycles c.2) (u j)
      map_add' := fun c₁ c₂ => by
        ext j
        cases p with
        | zero =>
          change evalCochain 0 (u j).1 (c₁.1 + c₂.1) =
            evalCochain 0 (u j).1 c₁.1 + evalCochain 0 (u j).1 c₂.1
          simp
        | succ k =>
          dsimp only
          obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (u j)
          change evalCohom (k + 1) (c₁.1 + c₂.1) _ (u j) =
            evalCohom (k + 1) c₁.1 _ (u j) + evalCohom (k + 1) c₂.1 _ (u j)
          rw [← hφ]
          change evalCohom (k + 1) (c₁.1 + c₂.1) _ (toCohomologyClass (k + 1) φ) =
            evalCohom (k + 1) c₁.1 _ (toCohomologyClass (k + 1) φ) +
            evalCohom (k + 1) c₂.1 _ (toCohomologyClass (k + 1) φ)
          simp only [evalCohom_toCohomologyClass, map_add]
      map_smul' := fun r c => by
        ext j
        cases p with
        | zero =>
          change evalCochain 0 (u j).1 (r • c.1) = r • evalCochain 0 (u j).1 c.1
          simp
        | succ k =>
          dsimp only
          obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (u j)
          change evalCohom (k + 1) (r • c.1) _ (u j) = r • evalCohom (k + 1) c.1 _ (u j)
          rw [← hφ]
          change evalCohom (k + 1) (r • c.1) _ (toCohomologyClass (k + 1) φ) =
            r • evalCohom (k + 1) c.1 _ (toCohomologyClass (k + 1) φ)
          simp only [evalCohom_toCohomologyClass, map_smul] }
  have hsurj : LinearMap.range ev = ⊤ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range ev)
    have hCne : C ≠ ⊥ := by
      intro hbot; apply hne
      have htop := hC.sup_eq_top; rw [hbot, sup_bot_eq] at htop; exact htop
    obtain ⟨c₀, hc₀C, hc₀ne⟩ : ∃ x ∈ C, x ≠ 0 := by
      by_contra h; push_neg at h; exact hCne ((Submodule.eq_bot_iff C).mpr h)
    have hexk : ∃ k : ι, c₀ k ≠ 0 := by
      by_contra h; push_neg at h; exact hc₀ne (funext h)
    obtain ⟨k, hk⟩ := hexk
    let proj : (ι → ZMod 2) →ₗ[ZMod 2] C := Submodule.linearProjOfIsCompl C (LinearMap.range ev) hC.symm
    let lam : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj k).comp (C.subtype.comp proj)
    have hlam_zero : ∀ c : singCycles F p, lam (ev c) = 0 := by
      intro c
      have h0 : proj (ev c) = 0 :=
        Submodule.linearProjOfIsCompl_apply_right hC.symm ⟨ev c, ⟨c, rfl⟩⟩
      simp [lam, h0]
    have hlam_c₀ : lam c₀ ≠ 0 := by
      have h1 : proj c₀ = ⟨c₀, hc₀C⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hC.symm ⟨c₀, hc₀C⟩
      simpa [lam, h1] using hk
    let a : ι → ZMod 2 := fun j => lam (Pi.single j 1)
    have hlam_eq : ∀ x : ι → ZMod 2, lam x = ∑ j : ι, a j * x j := by
      intro x
      have hx : x = ∑ j : ι, x j • Pi.single j (1 : ZMod 2) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have ha_ne : ∃ j : ι, a j ≠ 0 := by
      by_contra h; push_neg at h; apply hlam_c₀; rw [hlam_eq]
      exact Finset.sum_eq_zero fun j _ => by simp [h j]
    have hsum_ne : ∑ j : ι, a j • u j ≠ 0 := by
      intro h0; obtain ⟨j, hj⟩ := ha_ne
      exact hj ((Fintype.linearIndependent_iff.mp hu a h0) j)
    obtain ⟨c, hc, heval1⟩ := exists_cycle_eval_eq_one p _ hsum_ne
    have h0 : evalCohom p c hc (∑ j : ι, a j • u j) = 0 := by
      rw [map_sum]
      have hrew : ∑ j : ι, evalCohom p c hc (a j • u j) =
          ∑ j : ι, a j * ev ⟨c, mem_singCycles_of_isSingCycle hc⟩ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      rw [hrew, ← hlam_eq, hlam_zero]
    rw [heval1] at h0; exact one_ne_zero h0
  have hmem : (Pi.single j₀ (1 : ZMod 2) : ι → ZMod 2) ∈ LinearMap.range ev := by
    rw [hsurj]; trivial
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c.1, isSingCycle_of_mem_singCycles c.2, fun j => ?_⟩
  simpa [ev, Pi.single_apply] using congrFun hc j

/-- General Künneth fiber-kernel factorization: if `H^p(X; ℤ₂)` is finite for all `p ≤ n`,
then `ker((f × id)*)` on `H^n(X × Y; ℤ₂)` is spanned by cross products `a × b` with `f*(a) = 0`. -/
theorem mem_kerCrossProdSpan_of_finite {F X Y : Type}
    [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(F, X)) (n : ℕ) (hfin : ∀ p ≤ n, Finite (SingCohomology X p))
    (z : SingCohomology (X × Y) n)
    (hz : cohomologyMap (ContinuousMap.prodMap f (ContinuousMap.id Y)) n z = 0) :
    z ∈ Submodule.span (ZMod 2)
      { w | ∃ (p q : ℕ) (hpq : p + q = n) (a : SingCohomology X p) (b : SingCohomology Y q),
          cohomologyMap f p a = 0 ∧ w = cohomologyCast hpq (crossProd p q a b) } := by
  classical
  let K : Submodule (ZMod 2) (SingCohomology (X × Y) n) :=
    Submodule.span (ZMod 2)
      { w | ∃ (p q : ℕ) (hpq : p + q = n) (a : SingCohomology X p) (b : SingCohomology Y q),
          cohomologyMap f p a = 0 ∧ w = cohomologyCast hpq (crossProd p q a b) }
  have hW_ex : ∀ p : Fin (n + 1),
      ∃ W : Submodule (ZMod 2) (SingCohomology X p.1),
        IsCompl (LinearMap.ker (cohomologyMap f p.1)) W :=
    fun p => Submodule.exists_isCompl _
  let W : ∀ p : Fin (n + 1), Submodule (ZMod 2) (SingCohomology X p.1) :=
    fun p => (hW_ex p).choose
  have hW : ∀ p : Fin (n + 1), IsCompl (LinearMap.ker (cohomologyMap f p.1)) (W p) :=
    fun p => (hW_ex p).choose_spec
  let dW : Fin (n + 1) → ℕ := fun p => Module.finrank (ZMod 2) (W p)
  let e : ∀ p : Fin (n + 1), Basis (Fin (dW p)) (ZMod 2) (W p) := fun p =>
    letI : Finite (SingCohomology X p.1) := hfin p.1 (Nat.lt_succ_iff.mp p.2)
    letI : Module.Finite (ZMod 2) (W p) := Module.Finite.of_finite
    Module.finBasis (ZMod 2) (W p)
  let v : ∀ p : Fin (n + 1), Fin (dW p) → SingCohomology X p.1 := fun p j => (e p j).1
  have hv_indep : ∀ p : Fin (n + 1),
      LinearIndependent (ZMod 2) (fun j : Fin (dW p) => cohomologyMap f p.1 (v p j)) := by
    intro p; rw [Fintype.linearIndependent_iff]; intro c hc
    have hker : ∑ j : Fin (dW p), c j • v p j ∈ LinearMap.ker (cohomologyMap f p.1) := by
      change cohomologyMap f p.1 (∑ j, c j • v p j) = 0
      simpa [map_sum, map_smul] using hc
    have hWmem : ∑ j : Fin (dW p), c j • v p j ∈ W p :=
      Submodule.sum_mem (W p) fun j _ => Submodule.smul_mem (W p) _ (e p j).2
    have hzero : ∑ j : Fin (dW p), c j • v p j = 0 := by
      have hinf : ∑ j : Fin (dW p), c j • v p j ∈
          LinearMap.ker (cohomologyMap f p.1) ⊓ W p := ⟨hker, hWmem⟩
      rw [(hW p).inf_eq_bot] at hinf; exact hinf
    exact Fintype.linearIndependent_iff.mp (e p).linearIndependent c
      (Subtype.ext (by simpa [v] using hzero))
  have hdecomp : ∀ w ∈ crossProdSpan X Y n,
      ∃ (kw : SingCohomology (X × Y) n), kw ∈ K ∧
        ∃ b : ∀ p : Fin (n + 1), Fin (dW p) → SingCohomology Y (n - p.1),
          w = kw + ∑ p : Fin (n + 1), ∑ j : Fin (dW p),
            cohomologyCast (by omega : p.1 + (n - p.1) = n)
              (crossProd p.1 (n - p.1) (v p j) (b p j)) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, q, hpq, a, b₀, rfl⟩
      let pF : Fin (n + 1) := ⟨p, by omega⟩
      have hsup : a ∈ LinearMap.ker (cohomologyMap f p) ⊔ W pF := by
        rw [(hW pF).sup_eq_top]; trivial
      obtain ⟨ak, hak, aw, haw, hsum_a⟩ := Submodule.mem_sup.mp hsup
      have haw_eq : aw = ∑ j : Fin (dW pF), ((e pF).repr ⟨aw, haw⟩ j) • v pF j := by
        simpa [v] using congrArg Subtype.val ((e pF).sum_repr ⟨aw, haw⟩).symm
      let kw := cohomologyCast hpq (crossProd p q ak b₀)
      have hkw : kw ∈ K := Submodule.subset_span ⟨p, q, hpq, ak, b₀, hak, rfl⟩
      let b : ∀ p' : Fin (n + 1), Fin (dW p') → SingCohomology Y (n - p'.1) := fun p' j =>
        if h : p' = pF then
          ((e pF).repr ⟨aw, haw⟩ (h ▸ j)) •
            cohomologyCast (by have : p'.1 = p := congrArg Fin.val h; omega : q = n - p'.1) b₀
        else 0
      refine ⟨kw, hkw, b, ?_⟩
      rw [← hsum_a, crossProd_add_left, map_add]; congr 1
      rw [haw_eq, crossProd_sum_left, map_sum, Finset.sum_eq_single pF]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [b, ↓reduceDIte, crossProd_smul_left, crossProd_smul_right, map_smul]
        congr 1; exact crossProd_cast_right (by change q = n - p; omega) hpq _ (v pF j) b₀
      · intro p' _ hne
        exact Finset.sum_eq_zero fun j _ => by simp [b, hne, crossProd_zero_right]
      · intro h; exact absurd (Finset.mem_univ pF) h
    · exact ⟨0, K.zero_mem, fun _ _ => 0, by simp [crossProd_zero_right]⟩
    · rintro x y _ _ ⟨kx, hkx, bx, hx⟩ ⟨ky, hky, by_, hy⟩
      refine ⟨kx + ky, K.add_mem hkx hky, fun p j => bx p j + by_ p j, ?_⟩
      rw [hx, hy]; simp only [crossProd_add_right, map_add, Finset.sum_add_distrib]; abel
    · rintro r x _ ⟨kx, hkx, bx, hx⟩
      refine ⟨r • kx, K.smul_mem r hkx, fun p j => r • bx p j, ?_⟩
      rw [hx, smul_add]; congr 1; simp only [Finset.smul_sum, crossProd_smul_right, map_smul]
  obtain ⟨kz, hkz, b, hz_eq⟩ := hdecomp z (by rw [kunnethSpanOfFiniteCohom n hfin]; trivial)
  have hK_vanish : ∀ w ∈ K,
      cohomologyMap (ContinuousMap.prodMap f (ContinuousMap.id Y)) n w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [map_smul, h1, smul_zero]) hw
    rintro _ ⟨p, q, hpq, a, b₀, ha, rfl⟩
    rw [cohomologyMap_cast, crossProd_natural, ha, crossProd_zero_left, map_zero]
  have hsum_zero :
      ∑ p : Fin (n + 1), ∑ j : Fin (dW p),
        cohomologyCast (by omega : p.1 + (n - p.1) = n)
          (crossProd p.1 (n - p.1) (cohomologyMap f p.1 (v p j)) (b p j)) = 0 := by
    have h1 := hz
    rw [hz_eq, map_add, hK_vanish kz hkz, zero_add, map_sum] at h1
    simpa only [map_sum, cohomologyMap_cast, crossProd_natural, cohomologyMap_id] using h1
  have hb_zero : ∀ (p₀ : Fin (n + 1)) (j₀ : Fin (dW p₀)), b p₀ j₀ = 0 := by
    intro p₀ j₀; by_contra hne
    obtain ⟨c₂, hc₂, hev₂⟩ := exists_cycle_eval_eq_one (n - p₀.1) (b p₀ j₀) hne
    obtain ⟨c₁, hc₁, hev₁⟩ := exists_dual_cycle _ (hv_indep p₀) j₀
    have hcast :
        ∑ p : Fin (n + 1), ∑ j : Fin (dW p),
          cohomCast (by omega : p.1 + (n - p.1) = p₀.1 + (n - p₀.1))
            (crossProd p.1 (n - p.1) (cohomologyMap f p.1 (v p j)) (b p j)) = 0 := by
      have h2 := congrArg (cohomologyCast (by omega : n = p₀.1 + (n - p₀.1))) hsum_zero
      rw [map_zero, map_sum] at h2
      simp only [map_sum, cohomologyCast_trans] at h2
      simpa only [cohomologyCast_eq_cohomCast] using h2
    have hev0 := congrArg (evalCohom (p₀.1 + (n - p₀.1)) (ezShuffle p₀.1 (n - p₀.1) c₁ c₂)
      (isSingCycle_ezShuffle c₁ c₂ hc₁ hc₂)) hcast
    rw [map_zero, map_sum] at hev0
    have hev1 :
        ∑ p : Fin (n + 1),
          evalCohom (p₀.1 + (n - p₀.1)) (ezShuffle p₀.1 (n - p₀.1) c₁ c₂)
            (isSingCycle_ezShuffle c₁ c₂ hc₁ hc₂)
            (∑ j : Fin (dW p),
              cohomCast (by omega : p.1 + (n - p.1) = p₀.1 + (n - p₀.1))
                (crossProd p.1 (n - p.1) (cohomologyMap f p.1 (v p j)) (b p j))) = 1 := by
      rw [Finset.sum_eq_single p₀]
      · rw [map_sum, Finset.sum_eq_single j₀]
        · rw [evalCohom_crossProd_ezShuffle _ _ _ c₁ c₂ hc₁ hc₂]
          simp only [↓reduceDIte, cohomCast, LinearMap.id_apply, hev₁ j₀, ↓reduceIte, hev₂, mul_one]
        · intro j _ hne_j
          rw [evalCohom_crossProd_ezShuffle _ _ _ c₁ c₂ hc₁ hc₂]
          simp only [↓reduceDIte, cohomCast, LinearMap.id_apply, hev₁ j, if_neg hne_j, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro p _ hne_p
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [evalCohom_crossProd_ezShuffle _ _ _ c₁ c₂ hc₁ hc₂]
        have hne_val : p.1 ≠ p₀.1 := fun h => hne_p (Fin.ext h)
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    rw [hev1] at hev0; exact one_ne_zero hev0
  have hsum_b :
      ∑ p : Fin (n + 1), ∑ j : Fin (dW p),
        cohomologyCast (by omega : p.1 + (n - p.1) = n)
          (crossProd p.1 (n - p.1) (v p j) (b p j)) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by
      rw [hb_zero p j, crossProd_zero_right, map_zero]
  rw [hz_eq, hsum_b, add_zero]
  exact hkz

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Helpers

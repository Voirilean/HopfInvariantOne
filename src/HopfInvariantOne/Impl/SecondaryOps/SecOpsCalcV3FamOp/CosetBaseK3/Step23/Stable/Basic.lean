import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Stable.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyCast_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyCast_sum {X : Type} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {a b : ℕ} (h : a = b) (f : ι → SingCohomology X a) :
    cohomologyCast h (∑ i ∈ s, f i) = ∑ i ∈ s, cohomologyCast h (f i) := by
  subst h; rfl

private lemma act_deg_congr (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m) :
    cohomologyCast (by omega : m + d₁ = m + d₂) (α.act d₁ ⟨a, ha₁⟩ m x) =
      α.act d₂ ⟨a, ha₂⟩ m x := by
  subst hd; rfl

private lemma act_zero_left (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) (d : ℕ)
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m) :
    α.act d 0 m x = 0 := by
  have h := hα.act_add d 0 0 m x
  rw [zero_add] at h
  exact add_left_eq_self.mp h.symm

private lemma act_sum_left (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d : ℕ) (f : ι → ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m) :
    α.act d (∑ j ∈ s, f j) m x = ∑ j ∈ s, α.act d (f j) m x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact act_zero_left S α hα d m x
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]

private lemma act_mul_cast (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) {d d' : ℕ}
    (a : ↥(steenrodDegreePiece d)) (b : ↥(steenrodDegreePiece d'))
    (hab : a.1 * b.1 ∈ steenrodDegreePiece (d + d'))
    {X : Type} [TopologicalSpace X] {m n p : ℕ}
    (h1 : m + d' = n) (h2 : n + d = p) (h3 : m + (d + d') = p)
    (y : SingCohomology X m) :
    cohomologyCast h2 (α.act d a n (cohomologyCast h1 (α.act d' b m y))) =
      cohomologyCast h3 (α.act (d + d') ⟨a.1 * b.1, hab⟩ m y) := by
  subst h1
  change cohomologyCast h2 (α.act d a (m + d') (α.act d' b m y)) = _
  rw [← hα.act_mul d d' a b m y hab, cohomologyCast_trans]

private lemma act_mul_sixCoefAct (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α)
    (N : ℕ) (hN1 : 1 ≤ N) (hN17 : N ≤ 17)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (17 - N))
    (w : Fin 6 → SteenrodAlgebra)
    (hw : ∀ i : Fin 6, (N < deg6 i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - deg6 i))
    {X : Type} [TopologicalSpace X] (i : Fin 6)
    (y : SingCohomology X (24 + deg6 i - 1))
    (haw : a * w i ∈ steenrodDegreePiece (17 - deg6 i)) :
    cohomologyCast (by omega : (24 + (N - 1)) + (17 - N) = 40)
      (α.act (17 - N) ⟨a, ha⟩ (24 + (N - 1))
        (sixCoefAct S α 24 N hN1 w hw i y)) =
    cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
        (24 + deg6 i - 1) + (17 - deg6 i) = 40)
      (α.act (17 - deg6 i) ⟨a * w i, haw⟩ (24 + deg6 i - 1) y) := by
  unfold sixCoefAct
  by_cases hle : deg6 i ≤ N
  · rw [dif_pos hle]
    have hsum : (17 - N) + (N - deg6 i) = 17 - deg6 i := by omega
    have hmul_mem : a * w i ∈ steenrodDegreePiece ((17 - N) + (N - deg6 i)) :=
      steenrodDegreePiece_mul_mem ha (hw i).2
    have h1 := act_mul_cast S α hα ⟨a, ha⟩ ⟨w i, (hw i).2⟩ hmul_mem
      (by have := deg6_pos i; omega : (24 + deg6 i - 1) + (N - deg6 i) = 24 + (N - 1))
      (by omega : (24 + (N - 1)) + (17 - N) = 40)
      (by have := deg6_pos i; omega : (24 + deg6 i - 1) + ((17 - N) + (N - deg6 i)) = 40) y
    rw [h1]
    have hcongr := act_deg_congr S α hsum (a * w i) hmul_mem haw (24 + deg6 i - 1) y
    rw [← hcongr, cohomologyCast_trans]
  · rw [dif_neg hle]
    have hw0 : w i = 0 := (hw i).1 (by omega)
    have hmul0 : (⟨a * w i, haw⟩ : ↥(steenrodDegreePiece (17 - deg6 i))) = 0 := by
      apply Subtype.ext
      simp [hw0]
    rw [hmul0, map_zero, map_zero, act_zero_left S α hα, map_zero]

private lemma act_mul_rho2_term (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) (d₂ : StdCycle S α 2)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece 4)
    {X : Type} [TopologicalSpace X] (i : Fin 6)
    (y : SingCohomology X (24 + deg6 i - 1))
    (haw : a * rho2 d₂.z i ∈ steenrodDegreePiece (17 - deg6 i)) :
    cohomologyCast (by omega : 36 + 4 = 40)
      (α.act 4 ⟨a, ha⟩ 36
        (cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (13 - deg6 i) = 36)
          (α.act (13 - deg6 i) ⟨rho2 d₂.z i, rho2_deg d₂ i⟩ (24 + deg6 i - 1) y))) =
    cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
        (24 + deg6 i - 1) + (17 - deg6 i) = 40)
      (α.act (17 - deg6 i) ⟨a * rho2 d₂.z i, haw⟩ (24 + deg6 i - 1) y) := by
  have hle : deg6 i ≤ 12 := deg6_le i
  have hsum : 4 + (13 - deg6 i) = 17 - deg6 i := by omega
  have hmul_mem : a * rho2 d₂.z i ∈ steenrodDegreePiece (4 + (13 - deg6 i)) :=
    steenrodDegreePiece_mul_mem ha (rho2_deg d₂ i)
  have h1 := act_mul_cast S α hα ⟨a, ha⟩ ⟨rho2 d₂.z i, rho2_deg d₂ i⟩ hmul_mem
    (by have := deg6_pos i; omega : (24 + deg6 i - 1) + (13 - deg6 i) = 36)
    (by omega : 36 + 4 = 40)
    (by have := deg6_pos i; omega : (24 + deg6 i - 1) + (4 + (13 - deg6 i)) = 40) y
  rw [h1]
  have hcongr := act_deg_congr S α hsum (a * rho2 d₂.z i) hmul_mem haw (24 + deg6 i - 1) y
  rw [← hcongr, cohomologyCast_trans]

private lemma act_mul_iota2_mem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (d₂ : StdCycle S α 2) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece 12) (i : Fin 6) :
    a * iota2 d₂.z i ∈ steenrodDegreePiece (17 - deg6 i) := by
  by_cases hle : deg6 i ≤ 5
  · have h := steenrodDegreePiece_mul_mem ha (iota2_deg d₂ i).2
    have hsum : 12 + (5 - deg6 i) = 17 - deg6 i := by omega
    rwa [hsum] at h
  · have h0 : iota2 d₂.z i = 0 := (iota2_deg d₂ i).1 (by omega)
    rw [h0, mul_zero]
    exact Submodule.zero_mem _

private lemma act_mul_rho2_mem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (d₂ : StdCycle S α 2) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece 4) (i : Fin 6) :
    a * rho2 d₂.z i ∈ steenrodDegreePiece (17 - deg6 i) := by
  have hle : deg6 i ≤ 12 := deg6_le i
  have h := steenrodDegreePiece_mul_mem ha (rho2_deg d₂ i)
  have hsum : 4 + (13 - deg6 i) = 17 - deg6 i := by omega
  rwa [hsum] at h

private lemma act_mul_w_mem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3) (alg : Step23AlgData S α d₂ d₃)
    (j : Fin alg.M) (i : Fin 6) :
    alg.b j * alg.w j i ∈ steenrodDegreePiece (17 - deg6 i) := by
  have hN : 2 ≤ alg.N j ∧ alg.N j ≤ 16 := by
    rcases alg.hN_range j with ⟨_, h1, h2⟩ | h9 <;> omega
  by_cases hle : deg6 i ≤ alg.N j
  · have h := steenrodDegreePiece_mul_mem (alg.hb j) (alg.hw_deg j i).2
    have hsum : (17 - alg.N j) + (alg.N j - deg6 i) = 17 - deg6 i := by omega
    rwa [hsum] at h
  · have h0 : alg.w j i = 0 := (alg.hw_deg j i).1 (by omega)
    rw [h0, mul_zero]
    exact Submodule.zero_mem _

set_option maxHeartbeats 800000 in
theorem step23StableRelation : Step23StableRelation := by
  intro S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP alg
  have hMaps :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Basic.step23StableMaps
      S α σ hS hα hσ ι
  rcases hMaps.1 with ⟨k''⟩
  rcases hMaps.2 k'' d₂ d₃ u₂ u₃ with ⟨maps⟩
  have hSerre :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Basic.step23StableSerre
      S α σ hS hα hσ ι k''
  have hPullback :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Basic.step23StablePullback
      S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP k'' maps alg
  have hψ_exists : ∀ j : Fin alg.M,
      ∃ ψ : SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)))
          (24 + (alg.N j - 1)),
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (24 + (alg.N j - 1)) ψ =
          ∑ i : Fin 6,
            sixCoefAct S α 24 (alg.N j)
              (by rcases alg.hN_range j with ⟨_, h1, _⟩ | h9 <;> omega)
              (alg.w j) (alg.hw_deg j) i
              (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i) := by
    intro j
    have hN : 2 ≤ alg.N j ∧ alg.N j ≤ 16 := by
      rcases alg.hN_range j with ⟨_, h1, h2⟩ | h9 <;> omega
    exact hSerre.1 (alg.N j) hN.1 hN.2 (alg.w j) (alg.hw_deg j) (alg.hw_cyc j)
  choose ψ_univ hψ_univ using hψ_exists
  let E'' := HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))
  let incl := homotopyFiberIncl k''.kMap (emBasepoint 24)
  let y := sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24))
  let t3 : SingCohomology E'' 40 :=
    cohomologyCast (by have h3 : d₃.N = 9 := (by rw [d₃.hNk]; norm_num); omega)
      (cohomologyMap maps.f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ)
  let t1 : SingCohomology E'' 40 :=
    cohomologyCast (by omega : 28 + 12 = 40)
      (α.act 12 ⟨alg.a02, alg.ha02⟩ 28
        (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
          (cohomologyMap maps.f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ)))
  let t2 : SingCohomology E'' 40 :=
    cohomologyCast (by omega : 36 + 4 = 40)
      (α.act 4 ⟨alg.a02', alg.ha02'⟩ 36
        (cohomologyCast (by have h2 : d₂.N = 5 := (by rw [d₂.hNk]; norm_num); omega)
          (cohomologyMap maps.f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ)))
  let tψ : SingCohomology E'' 40 :=
    ∑ j : Fin alg.M,
      cohomologyCast
        (by have := alg.hN_range j; omega : (24 + (alg.N j - 1)) + (17 - alg.N j) = 40)
        (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (24 + (alg.N j - 1)) (ψ_univ j))
  let D : SingCohomology E'' 40 := t3 - (t1 + t2 + tψ)
  have ht3_incl : cohomologyMap incl 40 t3 =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (17 - deg6 i) = 40)
          (α.act (17 - deg6 i) ⟨rho3 d₃.z i, rho3_deg d₃ i⟩ (24 + deg6 i - 1) (y i)) := by
    change cohomologyMap incl 40
      (cohomologyCast _ (cohomologyMap maps.f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ)) = _
    rw [cohomologyCast_map]
    exact maps.hf₃_fiber
  have ht1_incl : cohomologyMap incl 40 t1 =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (17 - deg6 i) = 40)
          (α.act (17 - deg6 i) ⟨alg.a02 * iota2 d₂.z i, act_mul_iota2_mem S α d₂ alg.a02 alg.ha02 i⟩
            (24 + deg6 i - 1) (y i)) := by
    change cohomologyMap incl 40
      (cohomologyCast _ (α.act 12 ⟨alg.a02, alg.ha02⟩ 28
        (cohomologyCast _ (cohomologyMap maps.f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ)))) = _
    rw [cohomologyCast_map, ← hα.act_natural, cohomologyCast_map, maps.hf₁_fiber,
      map_sum, cohomologyCast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact act_mul_sixCoefAct S α hα 5 (by omega) (by omega) alg.a02 alg.ha02
      (iota2 d₂.z) (iota2_deg d₂) i (y i) (act_mul_iota2_mem S α d₂ alg.a02 alg.ha02 i)
  have ht2_incl : cohomologyMap incl 40 t2 =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (17 - deg6 i) = 40)
          (α.act (17 - deg6 i) ⟨alg.a02' * rho2 d₂.z i, act_mul_rho2_mem S α d₂ alg.a02' alg.ha02' i⟩
            (24 + deg6 i - 1) (y i)) := by
    change cohomologyMap incl 40
      (cohomologyCast _ (α.act 4 ⟨alg.a02', alg.ha02'⟩ 36
        (cohomologyCast _ (cohomologyMap maps.f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ)))) = _
    rw [cohomologyCast_map, ← hα.act_natural, cohomologyCast_map, maps.hf₂_fiber,
      map_sum, cohomologyCast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact act_mul_rho2_term S α hα d₂ alg.a02' alg.ha02' i (y i)
      (act_mul_rho2_mem S α d₂ alg.a02' alg.ha02' i)
  have htψ_incl : cohomologyMap incl 40 tψ =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (17 - deg6 i) = 40)
          (α.act (17 - deg6 i)
            ⟨∑ j : Fin alg.M, alg.b j * alg.w j i,
              Submodule.sum_mem _ (fun j _ => act_mul_w_mem S α d₂ d₃ alg j i)⟩
            (24 + deg6 i - 1) (y i)) := by
    change cohomologyMap incl 40 (∑ j : Fin alg.M, _) = _
    rw [map_sum]
    have hswap :
        (∑ j : Fin alg.M,
          cohomologyMap incl 40
            (cohomologyCast
              (by have := alg.hN_range j; omega : (24 + (alg.N j - 1)) + (17 - alg.N j) = 40)
              (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (24 + (alg.N j - 1)) (ψ_univ j)))) =
        ∑ j : Fin alg.M, ∑ i : Fin 6,
          cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
              (24 + deg6 i - 1) + (17 - deg6 i) = 40)
            (α.act (17 - deg6 i)
              ⟨alg.b j * alg.w j i, act_mul_w_mem S α d₂ d₃ alg j i⟩
              (24 + deg6 i - 1) (y i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hN : 1 ≤ alg.N j ∧ alg.N j ≤ 17 := by
        rcases alg.hN_range j with ⟨_, h1, h2⟩ | h9 <;> omega
      rw [cohomologyCast_map, ← hα.act_natural, hψ_univ j, map_sum, cohomologyCast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact act_mul_sixCoefAct S α hα (alg.N j) hN.1 hN.2 (alg.b j) (alg.hb j)
        (alg.w j) (alg.hw_deg j) i (y i) (act_mul_w_mem S α d₂ d₃ alg j i)
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let g : Fin alg.M → ↥(steenrodDegreePiece (17 - deg6 i)) :=
      fun j => ⟨alg.b j * alg.w j i, act_mul_w_mem S α d₂ d₃ alg j i⟩
    have hsum_val :
        (∑ j : Fin alg.M, g j) =
          ⟨∑ j : Fin alg.M, alg.b j * alg.w j i,
            Submodule.sum_mem _ (fun j _ => act_mul_w_mem S α d₂ d₃ alg j i)⟩ := by
      apply Subtype.ext
      simp [g]
    rw [← cohomologyCast_sum, ← act_sum_left S α hα Finset.univ (17 - deg6 i) g, hsum_val]
  have hD_incl : cohomologyMap incl 40 D = 0 := by
    change cohomologyMap incl 40 (t3 - (t1 + t2 + tψ)) = 0
    rw [map_sub, map_add, map_add, ht3_incl, ht1_incl, ht2_incl, htψ_incl, sub_eq_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← map_add, ← hα.act_add, ← hα.act_add]
    congr 1
    have hcoeff :
        (⟨rho3 d₃.z i, rho3_deg d₃ i⟩ : ↥(steenrodDegreePiece (17 - deg6 i))) =
        ⟨alg.a02 * iota2 d₂.z i, act_mul_iota2_mem S α d₂ alg.a02 alg.ha02 i⟩ +
        ⟨alg.a02' * rho2 d₂.z i, act_mul_rho2_mem S α d₂ alg.a02' alg.ha02' i⟩ +
        ⟨∑ j : Fin alg.M, alg.b j * alg.w j i,
          Submodule.sum_mem _ (fun j _ => act_mul_w_mem S α d₂ d₃ alg j i)⟩ := by
      apply Subtype.ext
      exact alg.hdecomp i
    rw [hcoeff]
  rcases hSerre.2 D hD_incl with ⟨c, hc, hD_eq⟩
  have ht3_eq : t3 = t1 + t2 + tψ +
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 40
        (cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 ⟨c, hc⟩ 24 (ι.ι 24))) := by
    have h := sub_eq_iff_eq_add.mp hD_eq
    rw [add_comm] at h
    exact h
  rcases hPullback c hc ψ_univ ht3_eq with ⟨ψ, hrel⟩
  exact ⟨c, hc, ψ, hrel⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Stable.Basic

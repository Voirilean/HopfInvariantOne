import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy

/-!
# Connectivity of Eilenberg–MacLane Spaces, Loop Spaces, and Homotopy Fibers

Establishes `IsNConnected (m - 1)` for `F_m = LoopSpace (∏ emSpace (m + 2^r))` and
`E_m = HomotopyFiber kMap`, as well as closure of `IsNConnected` under products,
homeomorphisms, and monotonicity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

lemma isNConnected_mono {m n : ℕ} (hmn : m ≤ n) {X : Type} [TopologicalSpace X]
    (hX : IsNConnected n X) : IsNConnected m X :=
  ⟨hX.1, fun r hr1 hrm => hX.2 r hr1 (le_trans hrm hmn)⟩

lemma isNConnected_emSpace (k : ℕ) (hk : 1 ≤ k) : IsNConnected (k - 1) (emSpace k) := by
  refine ⟨SqUniqueEMExist.Homotopy.PathConn.Basic.emSpacePathConn k hk, ?_⟩
  intro r hr1 hrk f g
  exact SqUniqueEMExist.Homotopy.PiVanish.Basic.emSpacePiVanish k hk r (by omega) f g

lemma isNConnected_pi {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {n : ℕ}
    (h : ∀ i, IsNConnected n (X i)) : IsNConnected n (∀ i, X i) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨fun i => (h i).1.nonempty.some⟩, fun x y => ?_⟩
    have hj : ∀ i, Joined (x i) (y i) := fun i => (h i).1.joined (x i) (y i)
    refine ⟨{
      toFun := fun t i => (hj i).somePath t
      continuous_toFun := continuous_pi (fun i => (hj i).somePath.continuous)
      source' := funext (fun i => (hj i).somePath.source)
      target' := funext (fun i => (hj i).somePath.target) }⟩
  · intro r hr1 hrn f g
    have hH : ∀ i, ContinuousMap.Homotopic
        (⟨fun s => f s i, (continuous_apply i).comp f.continuous⟩ : C(Sphere r, X i))
        (⟨fun s => g s i, (continuous_apply i).comp g.continuous⟩ : C(Sphere r, X i)) :=
      fun i => (h i).2 r hr1 hrn _ _
    let H := fun i => Classical.choice (hH i)
    exact ⟨{
      toContinuousMap := ⟨fun p i => H i p, continuous_pi (fun i => (H i).continuous)⟩
      map_zero_left := fun s => funext (fun i => (H i).map_zero_left s)
      map_one_left := fun s => funext (fun i => (H i).map_one_left s) }⟩

lemma isNConnected_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (hX : IsNConnected n X) (hY : IsNConnected n Y) : IsNConnected n (X × Y) := by
  refine ⟨⟨⟨(hX.1.nonempty.some, hY.1.nonempty.some)⟩, fun p q => ?_⟩, ?_⟩
  · have hpx : Joined p.1 q.1 := hX.1.joined p.1 q.1
    have hpy : Joined p.2 q.2 := hY.1.joined p.2 q.2
    exact ⟨{
      toFun := fun t => (hpx.somePath t, hpy.somePath t)
      continuous_toFun := hpx.somePath.continuous.prod_mk hpy.somePath.continuous
      source' := Prod.ext hpx.somePath.source hpy.somePath.source
      target' := Prod.ext hpx.somePath.target hpy.somePath.target }⟩
  · intro r hr1 hrn f g
    obtain ⟨H₁⟩ := hX.2 r hr1 hrn (ContinuousMap.fst.comp f) (ContinuousMap.fst.comp g)
    obtain ⟨H₂⟩ := hY.2 r hr1 hrn (ContinuousMap.snd.comp f) (ContinuousMap.snd.comp g)
    exact ⟨{
      toContinuousMap := ⟨fun p => (H₁ p, H₂ p), H₁.continuous.prod_mk H₂.continuous⟩
      map_zero_left := fun s => Prod.ext (H₁.map_zero_left s) (H₂.map_zero_left s)
      map_one_left := fun s => Prod.ext (H₁.map_one_left s) (H₂.map_one_left s) }⟩

lemma isNConnected_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (e : X ≃ₜ Y) (hX : IsNConnected n X) : IsNConnected n Y := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨e hX.1.nonempty.some⟩, fun y₁ y₂ => ?_⟩
    have hj : Joined (e.symm y₁) (e.symm y₂) := hX.1.joined _ _
    refine ⟨{
      toFun := fun t => e (hj.somePath t)
      continuous_toFun := e.continuous.comp hj.somePath.continuous
      source' := by simp [hj.somePath.source]
      target' := by simp [hj.somePath.target] }⟩
  · intro r hr1 hrn f g
    obtain ⟨H⟩ := hX.2 r hr1 hrn ((e.symm : C(Y, X)).comp f) ((e.symm : C(Y, X)).comp g)
    exact ⟨{
      toContinuousMap := ⟨fun p => e (H p), e.continuous.comp H.continuous⟩
      map_zero_left := fun s => by
        change e (H (0, s)) = f s
        rw [show H (0, s) = e.symm (f s) from H.map_zero_left s]
        exact e.apply_symm_apply (f s)
      map_one_left := fun s => by
        change e (H (1, s)) = g s
        rw [show H (1, s) = e.symm (g s) from H.map_one_left s]
        exact e.apply_symm_apply (g s) }⟩

/-- Homeomorphism between `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀` and `PathFiber K b₀ b₀`. -/
def loopSpaceHomeoPathFiber {K : Type} [TopologicalSpace K] (b₀ : K) :
    HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀ ≃ₜ PathFiber K b₀ b₀ where
  toFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  invFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

lemma isNConnected_loopSpace {K : Type} [TopologicalSpace K] {n : ℕ} (hn : 1 ≤ n)
    (hK : IsNConnected n K) (b₀ : K) :
    IsNConnected (n - 1) (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
  isNConnected_of_homeomorph (loopSpaceHomeoPathFiber b₀).symm
    (SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected n hn hK b₀ b₀)

lemma isNConnected_homotopyFiber {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    {n : ℕ} (hn : 1 ≤ n) (hB : IsNConnected (n - 1) B) (hK : IsNConnected n K)
    (k : C(B, K)) (x₀ : B) :
    IsNConnected (n - 1) (HomotopyFiber k (k x₀)) := by
  let b₀ : K := k x₀
  let e₀ : HomotopyFiber k b₀ := hofibBasepoint k x₀
  have hLoop : IsNConnected (n - 1) (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
    isNConnected_loopSpace hn hK b₀
  refine ⟨?_, ?_⟩
  · -- Path-connectedness of `HomotopyFiber k b₀`
    have hjoin_base : ∀ p : HomotopyFiber k b₀, Joined p e₀ := by
      intro p
      have hα : Joined x₀ p.1.1 := hB.1.joined x₀ p.1.1
      let α : Path x₀ p.1.1 := hα.somePath
      let αK : C(unitInterval, K) := ⟨fun u => k (α u), k.continuous.comp α.continuous⟩
      have hαK0 : αK 0 = b₀ := by change k (α 0) = k x₀; rw [α.source]
      have hαK1 : αK 1 = k p.1.1 := by change k (α 1) = k p.1.1; rw [α.target]
      -- Step 1: Join `p = (p.1.1, p.1.2)` to `(p.1.1, αK)` in the fiber `PathFiber K b₀ (k p.1.1)`.
      have hPF : PathConnectedSpace (PathFiber K b₀ (k p.1.1)) :=
        (SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected n hn hK b₀ (k p.1.1)).1
      let pf1 : PathFiber K b₀ (k p.1.1) := ⟨⟨p.1.2, p.2.1⟩, p.2.2⟩
      let pf2 : PathFiber K b₀ (k p.1.1) := ⟨⟨αK, hαK0⟩, hαK1⟩
      have hjPF : Joined pf1 pf2 := hPF.joined pf1 pf2
      let mid : HomotopyFiber k b₀ := ⟨(p.1.1, αK), hαK0, hαK1⟩
      have h1 : Joined p mid := by
        refine ⟨{
          toFun := fun t => ⟨(p.1.1, (hjPF.somePath t).1.1), (hjPF.somePath t).1.2, (hjPF.somePath t).2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            exact continuous_const.prod_mk
              (continuous_subtype_val.comp (continuous_subtype_val.comp hjPF.somePath.continuous))
          source' := by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · exact congrArg (fun q : PathFiber K b₀ (k p.1.1) => q.1.1) hjPF.somePath.source
          target' := by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · exact congrArg (fun q : PathFiber K b₀ (k p.1.1) => q.1.1) hjPF.somePath.target }⟩
      -- Step 2: Join `mid = (p.1.1, αK)` to `e₀ = (x₀, const b₀)` by shrinking `α` and `αK`.
      have h2 : Joined mid e₀ := by
        refine ⟨{
          toFun := fun t =>
            ⟨(α (unitInterval.symm t), pathTrunc (unitInterval.symm t) αK),
              by rw [pathTrunc_zero_val]; exact hαK0,
              by rw [pathTrunc_one_val]; rfl⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            exact (α.continuous.comp unitInterval.continuous_symm).prod_mk
              (continuous_pathTrunc _ _ unitInterval.continuous_symm continuous_const)
          source' := by
            apply Subtype.ext; apply Prod.ext
            · change α (unitInterval.symm 0) = p.1.1
              rw [unitInterval.symm_zero, α.target]
            · change pathTrunc (unitInterval.symm 0) αK = αK
              rw [unitInterval.symm_zero, pathTrunc_at_one]
          target' := by
            apply Subtype.ext; apply Prod.ext
            · change α (unitInterval.symm 1) = x₀
              rw [unitInterval.symm_one, α.source]
            · change pathTrunc (unitInterval.symm 1) αK = ContinuousMap.const _ (k x₀)
              rw [unitInterval.symm_one, pathTrunc_at_zero, hαK0] }⟩
      exact h1.trans h2
    refine ⟨⟨e₀⟩, fun p q => (hjoin_base p).trans (hjoin_base q).symm⟩
  · -- Homotopy triviality of maps `S^r → HomotopyFiber k b₀` for `1 ≤ r ≤ n - 1`
    have hnull : ∀ (r : ℕ), 1 ≤ r → r ≤ n - 1 → ∀ (f : C(Sphere r, HomotopyFiber k b₀)),
        ContinuousMap.Homotopic f (ContinuousMap.const (Sphere r) e₀) := by
      intro r hr1 hrn f
      let f₁ : C(Sphere r, B) := (homotopyFiberProj k b₀).comp f
      obtain ⟨H⟩ := hB.2 r hr1 hrn f₁ (ContinuousMap.const (Sphere r) x₀)
      -- Parameterized path `α s : u ↦ k (H (u, s))` from `k (f₁ s)` to `k x₀ = b₀`.
      let α : Sphere r → C(unitInterval, K) := fun s =>
        ⟨fun u => k (H (u, s)), k.continuous.comp (H.continuous.comp (continuous_id.prod_mk continuous_const))⟩
      have hα_cont : Continuous α := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact k.continuous.comp (H.continuous.comp (continuous_snd.prod_mk continuous_fst))
      have hγ_cont : Continuous (fun s : Sphere r => (f s).1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp f.continuous)
      -- Step A: `f ≃ f_rep` via `pathReparam`.
      let f_rep : C(Sphere r, HomotopyFiber k b₀) :=
        ⟨fun s =>
          ⟨(f₁ s, pathConcatFun (f s).1.2 (ContinuousMap.const unitInterval (k (f₁ s))) (f s).2.2),
            by rw [pathConcatFun_zero]; exact (f s).2.1,
            by rw [pathConcatFun_one]; rfl⟩,
          by
            refine Continuous.subtype_mk ?_ _
            have hconst_cont : Continuous (fun s : Sphere r =>
                ContinuousMap.const unitInterval (k (f₁ s))) := by
              refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
              exact k.continuous.comp (f₁.continuous.comp continuous_fst)
            exact f₁.continuous.prod_mk (continuous_pathConcatFun _ _ hγ_cont hconst_cont (fun s => (f s).2.2))⟩
      have hA : ContinuousMap.Homotopic f f_rep := ⟨{
        toContinuousMap :=
          ⟨fun ts =>
            ⟨(f₁ ts.2, pathReparam ts.1 (f ts.2).1.2),
              by rw [pathReparam_zero_val]; exact (f ts.2).2.1,
              by rw [pathReparam_one_val]; exact (f ts.2).2.2⟩,
            by
              refine Continuous.subtype_mk ?_ _
              exact (f₁.continuous.comp continuous_snd).prod_mk
                (continuous_pathReparam _ _ continuous_fst (hγ_cont.comp continuous_snd))⟩
        map_zero_left := fun s => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact pathReparam_at_zero (f s).1.2
        map_one_left := fun s => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · change pathReparam 1 (f s).1.2 =
              pathConcatFun (f s).1.2 (ContinuousMap.const unitInterval (k (f₁ s))) (f s).2.2
            rw [pathReparam_at_one]
            ext u
            simp only [pathConcatFun, ContinuousMap.coe_mk, ContinuousMap.const_apply]
            split_ifs
            · rfl
            · exact (f s).2.2 }⟩
      -- Step B: Lift `H` from `f_rep` into the fiber `LoopSpace K b₀`.
      have hjoin_trunc : ∀ ts : unitInterval × Sphere r,
          (f ts.2).1.2 1 = pathTrunc ts.1 (α ts.2) 0 := fun ts => by
        rw [pathTrunc_zero_val]
        change (f ts.2).1.2 1 = k (H (0, ts.2))
        rw [show H (0, ts.2) = f₁ ts.2 from H.map_zero_left ts.2]
        exact (f ts.2).2.2
      let g_loop : C(Sphere r, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
        ⟨fun s =>
          ⟨pathConcatFun (f s).1.2 (α s) (by
            change (f s).1.2 1 = k (H (0, s))
            rw [show H (0, s) = f₁ s from H.map_zero_left s]
            exact (f s).2.2),
            by rw [pathConcatFun_zero]; exact (f s).2.1,
            by
              rw [pathConcatFun_one]
              change k (H (1, s)) = k x₀
              rw [show H (1, s) = x₀ from H.map_one_left s]⟩,
          by
            refine Continuous.subtype_mk ?_ _
            exact continuous_pathConcatFun _ _ hγ_cont hα_cont (fun s => by
              change (f s).1.2 1 = k (H (0, s))
              rw [show H (0, s) = f₁ s from H.map_zero_left s]
              exact (f s).2.2)⟩
      have hB_htpy : ContinuousMap.Homotopic f_rep ((homotopyFiberIncl k x₀).comp g_loop) := ⟨{
        toContinuousMap :=
          ⟨fun ts =>
            ⟨(H ts, pathConcatFun (f ts.2).1.2 (pathTrunc ts.1 (α ts.2)) (hjoin_trunc ts)),
              by rw [pathConcatFun_zero]; exact (f ts.2).2.1,
              by rw [pathConcatFun_one, pathTrunc_one_val]; rfl⟩,
            by
              refine Continuous.subtype_mk ?_ _
              exact H.continuous.prod_mk
                (continuous_pathConcatFun _ _ (hγ_cont.comp continuous_snd)
                  (continuous_pathTrunc _ _ continuous_fst (hα_cont.comp continuous_snd))
                  hjoin_trunc)⟩
        map_zero_left := fun s => by
          apply Subtype.ext; apply Prod.ext
          · exact H.map_zero_left s
          · ext u
            change (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u)
                else pathTrunc 0 (α s) (rightHalfCoord u)) =
              (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u) else k (f₁ s))
            split_ifs
            · rfl
            · rw [pathTrunc_at_zero]
              change k (H (0, s)) = k (f₁ s)
              rw [show H (0, s) = f₁ s from H.map_zero_left s]
        map_one_left := fun s => by
          apply Subtype.ext; apply Prod.ext
          · exact H.map_one_left s
          · ext u
            change (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u)
                else pathTrunc 1 (α s) (rightHalfCoord u)) =
              (if (u : ℝ) ≤ 1 / 2 then (f s).1.2 (leftHalfCoord u) else α s (rightHalfCoord u))
            split_ifs
            · rfl
            · rw [pathTrunc_at_one] }⟩
      -- Step C: Contract `g_loop` in `LoopSpace K b₀`.
      obtain ⟨Hloop⟩ := hLoop.2 r hr1 hrn g_loop (ContinuousMap.const (Sphere r) (loopBasepoint b₀))
      have hC : ContinuousMap.Homotopic ((homotopyFiberIncl k x₀).comp g_loop)
          (ContinuousMap.const (Sphere r) e₀) := ⟨{
        toContinuousMap := (homotopyFiberIncl k x₀).comp Hloop.toContinuousMap
        map_zero_left := fun s => by
          change homotopyFiberIncl k x₀ (Hloop (0, s)) = homotopyFiberIncl k x₀ (g_loop s)
          rw [show Hloop (0, s) = g_loop s from Hloop.map_zero_left s]
        map_one_left := fun s => by
          change homotopyFiberIncl k x₀ (Hloop (1, s)) = e₀
          rw [show Hloop (1, s) = loopBasepoint b₀ from Hloop.map_one_left s]
          rfl }⟩
      exact (hA.trans hB_htpy).trans hC
    intro r hr1 hrn f g
    exact (hnull r hr1 hrn f).trans (hnull r hr1 hrn g).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

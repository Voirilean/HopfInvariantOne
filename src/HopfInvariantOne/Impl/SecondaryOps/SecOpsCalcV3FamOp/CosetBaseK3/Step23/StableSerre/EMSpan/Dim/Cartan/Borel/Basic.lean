import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

private def stdSimplexVertex0 (k : ℕ) : StdSimplex k :=
  ⟨fun (i : Fin (k + 1)) => if i = 0 then 1 else 0, by
    change (∑ x : Fin (k + 1), if x = 0 then (1 : NNReal) else 0) = 1
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 1))]
    simp⟩

private lemma stdSimplex0_eq (t : StdSimplex 0) : t = stdSimplexVertex0 0 := by
  apply Subtype.ext
  funext (i : Fin 1)
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
  simp [stdSimplexVertex0] at hsum ⊢
  exact hsum

private def stdSimplexPathTo0 (k : ℕ) (t : StdSimplex k) : C(StdSimplex 1, StdSimplex k) where
  toFun s :=
    ⟨fun (i : Fin (k + 1)) =>
      s.1 (0 : Fin 2) * t.1 i + s.1 (1 : Fin 2) * (stdSimplexVertex0 k).1 i, by
      change (∑ i : Fin (k + 1),
        (s.1 (0 : Fin 2) * t.1 i + s.1 (1 : Fin 2) * (stdSimplexVertex0 k).1 i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have ht : ∑ i : Fin (k + 1), t.1 i = 1 := t.2
      have hv : ∑ i : Fin (k + 1), (stdSimplexVertex0 k).1 i = 1 := (stdSimplexVertex0 k).2
      have hs : ∑ i : Fin 2, s.1 i = 1 := s.2
      rw [ht, hv, mul_one, mul_one]
      rw [Fin.sum_univ_two] at hs
      exact hs⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro (i : Fin (k + 1))
    have h0 : Continuous (fun s : StdSimplex 1 => s.1 (0 : Fin 2)) :=
      (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
    have h1 : Continuous (fun s : StdSimplex 1 => s.1 (1 : Fin 2)) :=
      (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
    exact (h0.mul continuous_const).add (h1.mul continuous_const)

private lemma toTop_map_vertex0 {k : ℕ} (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk k)
    (i : Fin (k + 1)) :
    (SimplexCategory.toTop.map α (stdSimplexVertex0 0)).1 i =
      if α.toOrderHom (0 : Fin 1) = i then 1 else 0 := by
  change (SimplexCategory.toTopMap α (stdSimplexVertex0 0)).1 i = _
  dsimp [SimplexCategory.toTopMap]
  rw [Finset.sum_filter]
  have h1 : (∑ a : Fin 1, @ite NNReal (α.toOrderHom a = i) (Classical.propDecidable _)
      ((stdSimplexVertex0 0).1 a) 0) =
      @ite NNReal (α.toOrderHom (0 : Fin 1) = i) (Classical.propDecidable _)
      ((stdSimplexVertex0 0).1 (0 : Fin 1)) 0 := by
    simp
  convert h1 using 1
  by_cases h : α.toOrderHom (0 : Fin 1) = i <;> simp [h, stdSimplexVertex0]

private lemma emCocycle_zero_subsingleton (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (EMCocycle (n + 1) 0) := by
  refine ⟨fun a b => Subtype.ext (funext fun α => ?_)⟩
  have hni : ¬ Function.Injective α.toOrderHom := by
    intro hinj
    have h01 : α.toOrderHom (⟨0, by dsimp [SimplexCategory.len]; omega⟩ : Fin ((SimplexCategory.mk (n + 1)).len + 1)) =
               α.toOrderHom (⟨1, by dsimp [SimplexCategory.len]; omega⟩ : Fin ((SimplexCategory.mk (n + 1)).len + 1)) :=
      Fin.ext (by
        have h1 : (α.toOrderHom ⟨0, by dsimp [SimplexCategory.len]; omega⟩).val < 1 :=
          (α.toOrderHom ⟨0, by dsimp [SimplexCategory.len]; omega⟩).isLt
        have h2 : (α.toOrderHom ⟨1, by dsimp [SimplexCategory.len]; omega⟩).val < 1 :=
          (α.toOrderHom ⟨1, by dsimp [SimplexCategory.len]; omega⟩).isLt
        omega)
    have := hinj h01
    simp at this
  rw [a.2.1 α hni, b.2.1 α hni]

private def emCocycleZeroPt (n : ℕ) : EMCocycle (n + 1) 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

private theorem hasTrivialH0_emSpace_succ (n : ℕ) (hn : 1 ≤ n) :
    HasTrivialH0 (emSpace (n + 1)) := by
  haveI : Subsingleton (EMCocycle (n + 1) 0) := emCocycle_zero_subsingleton n hn
  let x0 : emSpace (n + 1) :=
    Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨0, emCocycleZeroPt n⟩, stdSimplexVertex0 0⟩
  constructor
  · intro h0
    have hev := congrFun (congrArg Subtype.val h0) (ContinuousMap.const (StdSimplex 0) x0)
    simp [cohomologyOne] at hev
  · intro φ
    let a : ZMod 2 := φ.1 (ContinuousMap.const (StdSimplex 0) x0)
    have hconst : ∀ σ : SingSimplex (emSpace (n + 1)) 0, φ.1 σ = a := by
      intro σ
      have hσ_eq : σ = ContinuousMap.const (StdSimplex 0) (σ (stdSimplexVertex0 0)) := by
        ext t; rw [stdSimplex0_eq t]; rfl
      rw [hσ_eq]
      refine Quot.induction_on (σ (stdSimplexVertex0 0)) ?_
      rintro ⟨⟨k, c⟩, t⟩
      let γ : SingSimplex (emSpace (n + 1)) 1 :=
        { toFun := fun s => Quot.mk (GeomRealRel (emSimpSet (n + 1)))
            ⟨⟨k, c⟩, stdSimplexPathTo0 k t s⟩
          continuous_toFun :=
            (continuous_quot_mk.comp (continuous_sigmaMk
              (σ := fun q : (Σ m : ℕ, (emSimpSet (n + 1)).obj m) => StdSimplex q.1)
              (i := ⟨k, c⟩))).comp (stdSimplexPathTo0 k t).continuous }
      have hcoc := congrFun φ.2 γ
      change ∑ i : Fin 2, φ.1 (γ.comp (faceMap i)) = 0 at hcoc
      rw [Fin.sum_univ_two] at hcoc
      have heq_vals : φ.1 (γ.comp (faceMap 1)) = φ.1 (γ.comp (faceMap 0)) := by
        have hadd := congrArg (· + φ.1 (γ.comp (faceMap 1))) hcoc
        simp only [zero_add] at hadd
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
        exact hadd.symm
      have h1 : γ.comp (faceMap 1) =
          ContinuousMap.const (StdSimplex 0)
            (Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨k, c⟩, t⟩) := by
        ext u
        rw [stdSimplex0_eq u]
        change Quot.mk (GeomRealRel (emSimpSet (n + 1)))
          ⟨⟨k, c⟩, stdSimplexPathTo0 k t (faceMap 1 (stdSimplexVertex0 0))⟩ = _
        have hpt1 : stdSimplexPathTo0 k t (faceMap (n := 0) 1 (stdSimplexVertex0 0)) = t := by
          apply Subtype.ext; funext (i : Fin (k + 1))
          change (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) (stdSimplexVertex0 0)).1 (0 : Fin 2) * t.1 i +
                 (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) (stdSimplexVertex0 0)).1 (1 : Fin 2) * (stdSimplexVertex0 k).1 i = t.1 i
          rw [toTop_map_vertex0, toTop_map_vertex0]
          have hd0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = (0 : Fin 2) := rfl
          rw [hd0]
          simp
        rw [hpt1]
        rfl
      have h0 : γ.comp (faceMap 0) = ContinuousMap.const (StdSimplex 0) x0 := by
        ext u
        rw [stdSimplex0_eq u]
        change Quot.mk (GeomRealRel (emSimpSet (n + 1)))
          ⟨⟨k, c⟩, stdSimplexPathTo0 k t (faceMap 0 (stdSimplexVertex0 0))⟩ = x0
        have hpt0 : stdSimplexPathTo0 k t (faceMap (n := 0) 0 (stdSimplexVertex0 0)) = stdSimplexVertex0 k := by
          apply Subtype.ext; funext (i : Fin (k + 1))
          change (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) (stdSimplexVertex0 0)).1 (0 : Fin 2) * t.1 i +
                 (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) (stdSimplexVertex0 0)).1 (1 : Fin 2) * (stdSimplexVertex0 k).1 i = (stdSimplexVertex0 k).1 i
          rw [toTop_map_vertex0, toTop_map_vertex0]
          have hd0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := rfl
          rw [hd0]
          simp
        rw [hpt0]
        let α0 : SimplexCategory.mk 0 ⟶ SimplexCategory.mk k :=
          SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
        have hglue := Quot.sound (GeomRealRel.glue (S := emSimpSet (n + 1)) α0 c (stdSimplexVertex0 0))
        have hmap : SimplexCategory.toTop.map α0 (stdSimplexVertex0 0) = stdSimplexVertex0 k := by
          apply Subtype.ext; funext (i : Fin (k + 1))
          rw [toTop_map_vertex0]
          have ha0 : α0.toOrderHom (0 : Fin 1) = (0 : Fin (k + 1)) := rfl
          rw [ha0]
          simp [stdSimplexVertex0, eq_comm]
        rw [hmap] at hglue
        rw [← hglue]
        have hpt : (emSimpSet (n + 1)).map α0 c = emCocycleZeroPt n :=
          @Subsingleton.elim (EMCocycle (n + 1) 0) _ _ _
        rw [hpt]
      rw [← h1, heq_vals, h0]
    have ha : a = 0 ∨ a = 1 := by generalize a = z; fin_cases z <;> simp
    rcases ha with ha0 | ha1
    · left; apply Subtype.ext; ext σ; rw [hconst σ, ha0]; rfl
    · right; apply Subtype.ext; ext σ; rw [hconst σ, ha1]; rfl

private lemma cartanGenCount_succ_lt_two (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (hd : d < 2) :
    cartanGenCount (n + 1) d = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change cartanStep (cartanGenCount (m + 1)) d = 0
  simp [cartanStep, hd]

private lemma cartanGenCount_succ_shift (n : ℕ) (hn : 1 ≤ n) :
    (fun d => if d < 2 then 0 else cartanGenCount (n + 1) (d - 1 + 1)) =
      cartanGenCount (n + 1) := by
  funext d
  by_cases hd : d < 2
  · rw [if_pos hd, cartanGenCount_succ_lt_two n hn d hd]
  · rw [if_neg hd]
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub]

theorem borelTransgressionPolyStep : BorelTransgressionPolyStep := by
  intro n hn _ hF
  obtain ⟨ss, g, hsimple, htransg⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Basic.emPathLoopSimpleTransgressive
      n hn hF
  have h0 : HasTrivialH0 (emSpace (n + 1)) := hasTrivialH0_emSpace_succ n hn
  have hc0 : cartanGenCount (n + 1) (0 + 1) = 0 :=
    cartanGenCount_succ_lt_two n hn 1 (by omega)
  have hpoly :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic.borelTransgressionSimpleSys
      ss (fun d => cartanGenCount (n + 1) (d + 1)) h0 hc0 ⟨g, hsimple, htransg⟩
  rw [cartanGenCount_succ_shift n hn] at hpoly
  exact hpoly

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Basic

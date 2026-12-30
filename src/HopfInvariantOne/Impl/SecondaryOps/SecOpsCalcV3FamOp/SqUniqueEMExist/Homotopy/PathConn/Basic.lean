import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit

/-!
# Path-connectedness of `emSpace n = |emSimpSet n|` for `n ≥ 1`

For `n ≥ 1`, there is no injective monotone map `[n] → [0]`, so every normalized
mod 2 `n`-cocycle on `Δ⁰` vanishes identically. Thus `emSimpSet n` has a unique
`0`-simplex. Every point of the geometric realization `|emSimpSet n|` lies in the
image of some standard topological simplex `Δᵐ` (which is convex and hence
path-connected), and therefore joins to the image of vertex `0` of `Δᵐ`, which is
identified with the unique `0`-cell in `|emSimpSet n|`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit

/-- The zero `n`-cocycle on `Δ⁰`. -/
private def zeroEM0 (n : ℕ) : EMCocycle n 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- For `n ≥ 1`, every `0`-simplex of `emSimpSet n` equals `zeroEM0 n`. -/
private theorem em0_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : EMCocycle n 0) :
    c = zeroEM0 n := by
  apply Subtype.ext
  funext α
  apply c.2.1 α
  intro hinj
  have hle : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Fin 1) :=
    Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- The unique point of `StdSimplex 0`. -/
private def ptStd0 : StdSimplex 0 :=
  ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩

/-- The inclusion `[0] → [m]` selecting vertex `0`. -/
private def vertex0Hom (m : ℕ) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Every `StdSimplex m` is path-connected via straight-line interpolation in `NNReal`. -/
private theorem joined_stdSimplex {m : ℕ} (t₁ t₂ : StdSimplex m) : Joined t₁ t₂ := by
  let a : unitInterval → NNReal := fun s => ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩
  let b : unitInterval → NNReal := fun s => ⟨(s : ℝ), s.2.1⟩
  have ha : Continuous a := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hb : Continuous b := continuous_subtype_val.subtype_mk _
  have ht1 : ∑ i : Fin (m + 1), t₁.1 i = 1 := t₁.2
  have ht2 : ∑ i : Fin (m + 1), t₂.1 i = 1 := t₂.2
  have hsum : ∀ s : unitInterval,
      ∑ i : Fin (m + 1), (a s * t₁.1 i + b s * t₂.1 i) = 1 := fun s => by
    calc
      ∑ i : Fin (m + 1), (a s * t₁.1 i + b s * t₂.1 i)
          = a s * (∑ i : Fin (m + 1), t₁.1 i) + b s * (∑ i : Fin (m + 1), t₂.1 i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a s * 1 + b s * 1 := by rw [ht1, ht2]
      _ = a s + b s := by simp
      _ = 1 := by
            apply Subtype.ext
            show (1 - (s : ℝ)) + (s : ℝ) = 1
            ring
  refine ⟨⟨⟨fun s => ⟨fun i => a s * t₁.1 i + b s * t₂.1 i, hsum s⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (ha.mul continuous_const).add (hb.mul continuous_const)
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    show (1 - (0 : ℝ)) * (t₁.1 i : ℝ) + (0 : ℝ) * (t₂.1 i : ℝ) = (t₁.1 i : ℝ)
    ring
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    show (1 - (1 : ℝ)) * (t₁.1 i : ℝ) + (1 : ℝ) * (t₂.1 i : ℝ) = (t₂.1 i : ℝ)
    ring

/-- `emSpace n = |emSimpSet n|` is path-connected for every `n ≥ 1`. -/
theorem emSpacePathConn : EMSpacePathConnStatement := by
  intro n hn
  let base : emSpace n := Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, zeroEM0 n⟩, ptStd0⟩
  have hjoin : ∀ y : emSpace n, Joined base y := by
    intro y
    refine Quot.inductionOn y fun p => ?_
    rcases p with ⟨⟨m, x⟩, t⟩
    let α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk m := vertex0Hom m
    let t0 : StdSimplex m := SimplexCategory.toTop.map α ptStd0
    let f : C(StdSimplex m, emSpace n) := (geomRealUnit (emSimpSet n)).toFun m x
    have hcell : Joined t0 t := joined_stdSimplex t0 t
    have hmap : Joined (f t0) (f t) := hcell.map (fun γ => γ.map f.continuous)
    have hglue : base = f t0 := by
      have h0 : (emSimpSet n).map α x = zeroEM0 n := em0_eq_zero hn ((emSimpSet n).map α x)
      calc
        base = Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, (emSimpSet n).map α x⟩, ptStd0⟩ := by
          rw [h0]
        _ = Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨m, x⟩, t0⟩ :=
          Quot.sound (GeomRealRel.glue α x ptStd0)
        _ = f t0 := rfl
    simpa [hglue] using hmap
  exact ⟨⟨base⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic

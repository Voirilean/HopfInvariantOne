import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.StdQuot

/-!
# Linear Contracting Homotopy on Reduced Cochains of `Δ^p / ∂Δ^p`

Constructs `RedSplitData p'`: a linear contracting homotopy `(s, π)` on
`RedSimpCochain (p' + 1)` with single surviving class `deltaIdQuotRed (p' + 1)` in degree `p' + 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical

/-- Linear contracting homotopy data `(s, π)` on `RedSimpCochain (p' + 1)`. -/
structure RedSplitData (p' : ℕ) where
  s : (k : ℕ) → RedSimpCochain (p' + 1) (k + 1) →ₗ[ZMod 2] RedSimpCochain (p' + 1) k
  π : RedSimpCochain (p' + 1) (p' + 1) →ₗ[ZMod 2] ZMod 2
  π_delta : π (deltaIdQuotRed (p' + 1)) = 1
  π_diff : ∀ b : RedSimpCochain (p' + 1) p', π (redDiff (p' + 1) p' b) = 0
  homotopy_ne : ∀ (k : ℕ), k ≠ p' → ∀ x : RedSimpCochain (p' + 1) (k + 1),
    redDiff (p' + 1) k (s k x) + s (k + 1) (redDiff (p' + 1) (k + 1) x) = x
  homotopy_eq : ∀ x : RedSimpCochain (p' + 1) (p' + 1),
    redDiff (p' + 1) p' (s p' x) + s (p' + 1) (redDiff (p' + 1) (p' + 1) x) =
      x + π x • deltaIdQuotRed (p' + 1)

private noncomputable def redZ (p' k : ℕ) : Submodule (ZMod 2) (RedSimpCochain (p' + 1) k) :=
  LinearMap.ker (redDiff (p' + 1) k)

private noncomputable def redB (p' k : ℕ) : Submodule (ZMod 2) (RedSimpCochain (p' + 1) (k + 1)) :=
  LinearMap.range (redDiff (p' + 1) k)

private noncomputable def redC (p' k : ℕ) : Submodule (ZMod 2) (RedSimpCochain (p' + 1) k) :=
  (Submodule.exists_isCompl (redZ p' k)).choose

private lemma redZC (p' k : ℕ) : IsCompl (redZ p' k) (redC p' k) :=
  (Submodule.exists_isCompl (redZ p' k)).choose_spec

private noncomputable def redDiffIso (p' k : ℕ) : redC p' k ≃ₗ[ZMod 2] redB p' k := by
  let f : redC p' k →ₗ[ZMod 2] redB p' k :=
    { toFun := fun c => ⟨redDiff (p' + 1) k c.1, ⟨c.1, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add (redDiff (p' + 1) k) a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul (redDiff (p' + 1) k) r a.1) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hval : redDiff (p' + 1) k a.1 = redDiff (p' + 1) k b.1 := congrArg Subtype.val hab
    have hker : a.1 - b.1 ∈ redZ p' k := by
      change redDiff (p' + 1) k (a.1 - b.1) = 0; rw [map_sub, hval, sub_self]
    have h0 : a.1 - b.1 = 0 :=
      (Submodule.disjoint_def.mp (redZC p' k).disjoint) _ hker ((redC p' k).sub_mem a.2 b.2)
    exact Subtype.ext (sub_eq_zero.mp h0)
  · rintro ⟨y, x, hx⟩
    obtain ⟨z, hz, c, hc, rfl⟩ := Submodule.exists_add_eq_of_codisjoint (redZC p' k).codisjoint x
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change redDiff (p' + 1) k c = y
    rw [← hx, map_add, LinearMap.mem_ker.mp hz, zero_add]

private noncomputable def redInv (p' k : ℕ) :
    redB p' k →ₗ[ZMod 2] RedSimpCochain (p' + 1) k :=
  (redC p' k).subtype.comp (redDiffIso p' k).symm.toLinearMap

private lemma redDiff_redInv (p' k : ℕ) (y : redB p' k) :
    redDiff (p' + 1) k (redInv p' k y) = y.1 :=
  congrArg Subtype.val ((redDiffIso p' k).apply_symm_apply y)

private lemma redInv_redDiff_C (p' k : ℕ) (c : redC p' k) :
    redInv p' k ⟨redDiff (p' + 1) k c.1, ⟨c.1, rfl⟩⟩ = c.1 :=
  congrArg Subtype.val ((redDiffIso p' k).symm_apply_apply c)

private lemma redB_eq_redZ_ne (p' k : ℕ) (hne : k ≠ p') :
    redB p' k = redZ p' (k + 1) :=
  le_antisymm (by rintro _ ⟨b, rfl⟩; exact redDiff_comp (p' + 1) k b)
    (fun z hz => red_cocycle_exact_ne (Nat.succ_pos p') (by omega) z hz)

private noncomputable def redL (p' : ℕ) : Submodule (ZMod 2) (RedSimpCochain (p' + 1) (p' + 1)) :=
  Submodule.span (ZMod 2) {deltaIdQuotRed (p' + 1)}

private lemma redBL_disjoint (p' : ℕ) : Disjoint (redB p' p') (redL p') := by
  rw [Submodule.disjoint_def]; intro x hxB hxL
  rw [redL, Submodule.mem_span_singleton] at hxL; rcases hxL with ⟨r, rfl⟩
  by_cases hr : r = 0
  · simp [hr]
  · have hr1 : r = 1 := by fin_cases r <;> tauto
    subst hr1; simp only [one_smul] at hxB
    exact absurd hxB (deltaIdQuotRed_not_mem_range p')

private lemma redBL_sup_eq_Z (p' : ℕ) : redB p' p' ⊔ redL p' = redZ p' (p' + 1) := by
  refine le_antisymm (sup_le (by rintro _ ⟨b, rfl⟩; exact redDiff_comp (p' + 1) p' b) ?_) ?_
  · rw [redL, Submodule.span_singleton_le_iff_mem]
    exact Subtype.ext deltaIdQuot_cocycle
  · intro z hz
    obtain ⟨a, b, rfl⟩ := red_cocycle_decomp_p z hz
    rw [add_comm (a • deltaIdQuotRed (p' + 1))]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ (Submodule.smul_mem _ a (Submodule.subset_span rfl))

private lemma redB_isCompl (p' : ℕ) : IsCompl (redB p' p') (redL p' ⊔ redC p' (p' + 1)) := by
  constructor
  · rw [Submodule.disjoint_def]; intro x hxB hxLC
    rcases Submodule.mem_sup.mp hxLC with ⟨l, hl, c, hc, rfl⟩
    have hcZ : c ∈ redZ p' (p' + 1) := by
      have h1 : l + c ∈ redZ p' (p' + 1) := redBL_sup_eq_Z p' ▸ Submodule.mem_sup_left hxB
      have h2 : l ∈ redZ p' (p' + 1) := redBL_sup_eq_Z p' ▸ Submodule.mem_sup_right hl
      simpa using (redZ p' (p' + 1)).sub_mem h1 h2
    have hc0 : c = 0 := (Submodule.disjoint_def.mp (redZC p' (p' + 1)).disjoint) c hcZ hc
    subst hc0; rw [add_zero] at hxB ⊢
    exact (Submodule.disjoint_def.mp (redBL_disjoint p')) l hxB hl
  · rw [codisjoint_iff, ← sup_assoc, redBL_sup_eq_Z p', (redZC p' (p' + 1)).codisjoint.eq_top]

private lemma redL_isCompl (p' : ℕ) : IsCompl (redL p') (redB p' p' ⊔ redC p' (p' + 1)) := by
  constructor
  · rw [Submodule.disjoint_def]; intro x hxL hxBC
    rcases Submodule.mem_sup.mp hxBC with ⟨b, hb, c, hc, rfl⟩
    have hcZ : c ∈ redZ p' (p' + 1) := by
      have h1 : b + c ∈ redZ p' (p' + 1) := redBL_sup_eq_Z p' ▸ Submodule.mem_sup_right hxL
      have h2 : b ∈ redZ p' (p' + 1) := redBL_sup_eq_Z p' ▸ Submodule.mem_sup_left hb
      simpa using (redZ p' (p' + 1)).sub_mem h1 h2
    have hc0 : c = 0 := (Submodule.disjoint_def.mp (redZC p' (p' + 1)).disjoint) c hcZ hc
    subst hc0; rw [add_zero] at hxL ⊢
    exact (Submodule.disjoint_def.mp (redBL_disjoint p')) b hb hxL
  · rw [codisjoint_iff, ← sup_assoc, sup_comm (redL p'), redBL_sup_eq_Z p',
      (redZC p' (p' + 1)).codisjoint.eq_top]

private noncomputable def redS (p' k : ℕ) :
    RedSimpCochain (p' + 1) (k + 1) →ₗ[ZMod 2] RedSimpCochain (p' + 1) k :=
  if h : k = p' then
    h ▸ ((redInv p' p').comp (Submodule.linearProjOfIsCompl _ _ (redB_isCompl p')))
  else
    (redInv p' k).comp (Submodule.linearProjOfIsCompl _ _ (redB_eq_redZ_ne p' k h ▸ redZC p' (k + 1)))

private noncomputable def redPi (p' : ℕ) : RedSimpCochain (p' + 1) (p' + 1) →ₗ[ZMod 2] ZMod 2 where
  toFun x := (Submodule.linearProjOfIsCompl (redL p') (redB p' p' ⊔ redC p' (p' + 1)) (redL_isCompl p') x).1.1 (idQuot (p' + 1))
  map_add' x y := by simp
  map_smul' r x := by simp

private lemma redPi_delta (p' : ℕ) : redPi p' (deltaIdQuotRed (p' + 1)) = 1 := by
  change (Submodule.linearProjOfIsCompl (redL p') _ (redL_isCompl p') (deltaIdQuotRed (p' + 1))).1.1 _ = 1
  rw [Submodule.linearProjOfIsCompl_apply_left (redL_isCompl p') ⟨_, Submodule.subset_span rfl⟩]
  simp [deltaIdQuotRed, deltaIdQuot]

private lemma redPi_BC (p' : ℕ) {x : RedSimpCochain (p' + 1) (p' + 1)}
    (hx : x ∈ redB p' p' ⊔ redC p' (p' + 1)) : redPi p' x = 0 := by
  change (Submodule.linearProjOfIsCompl (redL p') _ (redL_isCompl p') x).1.1 _ = 0
  rw [Submodule.linearProjOfIsCompl_apply_right (redL_isCompl p') ⟨x, hx⟩]; rfl

private lemma redS_eq (p' : ℕ) :
    redS p' p' = (redInv p' p').comp (Submodule.linearProjOfIsCompl _ _ (redB_isCompl p')) := by
  simp [redS]

private lemma redS_ne (p' k : ℕ) (h : k ≠ p') :
    redS p' k = (redInv p' k).comp (Submodule.linearProjOfIsCompl _ _ (redB_eq_redZ_ne p' k h ▸ redZC p' (k + 1))) := by
  simp [redS, h]

private lemma redS_B (p' k : ℕ) (b : redB p' k) : redS p' k b.1 = redInv p' k b := by
  by_cases h : k = p'
  · subst k; rw [redS_eq, LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_left (redB_isCompl p') b]
  · rw [redS_ne p' k h, LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_left _ b]

private lemma redS_homotopy_ne (p' k : ℕ) (hne : k ≠ p') (x : RedSimpCochain (p' + 1) (k + 1)) :
    redDiff (p' + 1) k (redS p' k x) + redS p' (k + 1) (redDiff (p' + 1) (k + 1) x) = x := by
  have hcomp : IsCompl (redB p' k) (redC p' (k + 1)) := redB_eq_redZ_ne p' k hne ▸ redZC p' (k + 1)
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.exists_add_eq_of_codisjoint hcomp.codisjoint x
  have hsc : redS p' k c = 0 := by
    rw [redS_ne p' k hne, LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_right _ ⟨c, hc⟩, map_zero]
  have hdb : redDiff (p' + 1) (k + 1) b = 0 := by
    have hbZ : b ∈ redZ p' (k + 1) := redB_eq_redZ_ne p' k hne ▸ hb
    exact LinearMap.mem_ker.mp hbZ
  have h1 : redDiff (p' + 1) k (redS p' k (b + c)) = b := by
    rw [map_add, redS_B p' k ⟨b, hb⟩, hsc, add_zero, redDiff_redInv]
  have h2 : redS p' (k + 1) (redDiff (p' + 1) (k + 1) (b + c)) = c := by
    rw [map_add, hdb, zero_add, redS_B p' (k + 1) ⟨redDiff (p' + 1) (k + 1) c, ⟨c, rfl⟩⟩,
      redInv_redDiff_C p' (k + 1) ⟨c, hc⟩]
  rw [h1, h2]

private lemma redS_homotopy_eq (p' : ℕ) (x : RedSimpCochain (p' + 1) (p' + 1)) :
    redDiff (p' + 1) p' (redS p' p' x) + redS p' (p' + 1) (redDiff (p' + 1) (p' + 1) x) =
      x + redPi p' x • deltaIdQuotRed (p' + 1) := by
  obtain ⟨b, hb, lc, hlc, rfl⟩ := Submodule.exists_add_eq_of_codisjoint (redB_isCompl p').codisjoint x
  rcases Submodule.mem_sup.mp hlc with ⟨l, hl, c, hc, rfl⟩
  rw [redL, Submodule.mem_span_singleton] at hl; rcases hl with ⟨r, rfl⟩
  have hslc : redS p' p' (r • deltaIdQuotRed (p' + 1) + c) = 0 := by
    rw [redS_eq, LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_right (redB_isCompl p')
      ⟨_, Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hc⟩, map_zero]
  have hdb : redDiff (p' + 1) (p' + 1) b = 0 := by
    have hbZ : b ∈ redZ p' (p' + 1) := redBL_sup_eq_Z p' ▸ Submodule.mem_sup_left hb
    exact LinearMap.mem_ker.mp hbZ
  have hdl : redDiff (p' + 1) (p' + 1) (r • deltaIdQuotRed (p' + 1)) = 0 := by
    rw [map_smul]; exact smul_eq_zero_of_right r (Subtype.ext deltaIdQuot_cocycle)
  have hπx : redPi p' (b + (r • deltaIdQuotRed (p' + 1) + c)) = r := by
    rw [map_add, map_add, map_smul, redPi_BC p' (Submodule.mem_sup_left hb), redPi_delta,
      redPi_BC p' (Submodule.mem_sup_right hc), zero_add, add_zero, smul_eq_mul, mul_one]
  have h1 : redDiff (p' + 1) p' (redS p' p' (b + (r • deltaIdQuotRed (p' + 1) + c))) = b := by
    rw [map_add, redS_B p' p' ⟨b, hb⟩, hslc, add_zero, redDiff_redInv]
  have h2 : redS p' (p' + 1) (redDiff (p' + 1) (p' + 1) (b + (r • deltaIdQuotRed (p' + 1) + c))) = c := by
    rw [map_add, hdb, zero_add, map_add, hdl, zero_add,
      redS_B p' (p' + 1) ⟨redDiff (p' + 1) (p' + 1) c, ⟨c, rfl⟩⟩,
      redInv_redDiff_C p' (p' + 1) ⟨c, hc⟩]
  rw [h1, h2, hπx]
  have h2r : r • deltaIdQuotRed (p' + 1) + r • deltaIdQuotRed (p' + 1) = 0 := by
    apply Subtype.ext; funext y; exact CharTwo.add_self_eq_zero ((r • deltaIdQuotRed (p' + 1)).1 y)
  rw [add_comm (r • deltaIdQuotRed (p' + 1)) c, ← add_assoc b c, add_assoc (b + c), h2r, add_zero]

/-- Existence of a linear contracting homotopy `(s, π)` on `RedSimpCochain (p' + 1)`. -/
noncomputable def redSplitData (p' : ℕ) : RedSplitData p' :=
  ⟨redS p', redPi p', redPi_delta p', fun b => redPi_BC p' (Submodule.mem_sup_left ⟨b, rfl⟩),
    redS_homotopy_ne p', redS_homotopy_eq p'⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

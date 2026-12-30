import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Split Contracts for `M10M_SQFAM_SQ_UNIQUE_EM_SIMP_COHO`

Defines the four mutually independent proof obligations used to assemble
`GeomRealCohomIsoStatement`:
1. `NormSimpCohomIsoStatement`: normalized simplicial cohomology equals simplicial cohomology.
2. `SkelCompactSupportStatement`: every singular simplex in `|S|` lands in some finite skeleton.
3. `SkelRelProdIsoStatement`: relative cohomology of `(skel S (k+1), skelSub S k)` splits as a
   product over non-degenerate `k`-simplices of `H^m(Δ^k, ∂Δ^k; ℤ₂)`.
4. `StdSimplexRelCohomStatement`: `H^m(Δ^k, ∂Δ^k; ℤ₂)` vanishes for `m ≠ k` and evaluates
   bijectively onto `ℤ₂` for `m = k`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- A simplex `x ∈ S_n` is degenerate if it lies in the image of some lower-dimensional simplex. -/
def IsDegenerate (S : SimpSet) {n : ℕ} (x : S.obj n) : Prop :=
  ∃ (m : ℕ) (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) (y : S.obj m),
    m < n ∧ S.map α y = x

/-- The subtype of non-degenerate `k`-simplices of `S`. -/
def NonDeg (S : SimpSet) (k : ℕ) : Type :=
  { x : S.obj k // ¬ IsDegenerate S x }

/-- Normalized mod 2 simplicial `n`-cochains (vanishing on all degenerate `n`-simplices). -/
def NormSimpCochain (S : SimpSet) (n : ℕ) : Submodule (ZMod 2) (SimpCochain S n) where
  carrier := { c | ∀ x : S.obj n, IsDegenerate S x → c x = 0 }
  add_mem' hc hd x hx := by simp [hc x hx, hd x hx]
  zero_mem' _ _ := rfl
  smul_mem' r c hc x hx := by simp [hc x hx]

private lemma exists_adj_eq_of_lt {n m : ℕ}
    (α : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (hm : m < n + 1) :
    ∃ j : Fin (n + 1), α.toOrderHom j.castSucc = α.toOrderHom j.succ := by
  by_contra h
  push_neg at h
  have hge : ∀ (k : ℕ) (hk : k < n + 2), k ≤ (α.toOrderHom ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := by omega
      have h1 := ih (by omega)
      have hlt : α.toOrderHom (⟨k, hk'⟩ : Fin (n + 1)).castSucc <
          α.toOrderHom (⟨k, hk'⟩ : Fin (n + 1)).succ :=
        lt_of_le_of_ne (α.toOrderHom.monotone (Fin.castSucc_le_succ _)) (h ⟨k, hk'⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
  have htop := hge (n + 1) (Nat.lt_succ_self (n + 1))
  have hlt : (α.toOrderHom ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1 < m + 1 :=
    (α.toOrderHom ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2
  omega

private lemma factor_through_sigma {k m : ℕ}
    (f : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk m) (p : Fin (k + 1))
    (hp : f.toOrderHom p.castSucc = f.toOrderHom p.succ) :
    SimplexCategory.σ p ≫ (SimplexCategory.δ p.castSucc ≫ f) = f := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  change f.toOrderHom (Fin.succAbove p.castSucc (Fin.predAbove p j)) = f.toOrderHom j
  by_cases hj : j.1 < p.1
  · congr 1
    have hle : j ≤ p.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.predAbove_of_le_castSucc p j hle,
      Fin.succAbove_of_castSucc_lt p.castSucc _ (Fin.lt_def.mpr (by simp; omega))]
    apply Fin.ext; simp
  · by_cases hj2 : j.1 = p.1
    · have hjeq : j = p.castSucc := Fin.ext (by simp [hj2])
      subst hjeq
      have h1 : Fin.succAbove p.castSucc (Fin.predAbove p p.castSucc) = p.succ := by
        rw [Fin.predAbove_of_le_castSucc p p.castSucc (le_refl _),
          Fin.succAbove_of_le_castSucc p.castSucc _ (Fin.le_def.mpr (by simp))]
        apply Fin.ext; simp
      rw [h1, hp]
    · congr 1
      have hlt : p.castSucc < j := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.predAbove_of_castSucc_lt p j hlt,
        Fin.succAbove_of_le_castSucc p.castSucc _ (Fin.le_def.mpr (by simp; omega))]
      apply Fin.ext; simp

/-- The simplicial coboundary preserves normalized cochains. -/
theorem simpCoboundary_mem_normSimpCochain (S : SimpSet) (n : ℕ) (c : NormSimpCochain S n) :
    simpCoboundary S n c.1 ∈ NormSimpCochain S (n + 1) := by
  rintro _ ⟨m, α, y, hm, rfl⟩
  rcases exists_adj_eq_of_lt α hm with ⟨j, hj⟩
  have hpair : SimplexCategory.δ j.castSucc ≫ α = SimplexCategory.δ j.succ ≫ α := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    change α.toOrderHom (Fin.succAbove j.castSucc k) = α.toOrderHom (Fin.succAbove j.succ k)
    by_cases hk : k.1 < j.1
    · rw [Fin.succAbove_of_castSucc_lt j.castSucc k (Fin.lt_def.mpr (by simp; omega)),
        Fin.succAbove_of_castSucc_lt j.succ k (Fin.lt_def.mpr (by simp; omega))]
    · by_cases hk2 : k.1 = j.1
      · rw [Fin.succAbove_of_le_castSucc j.castSucc k (Fin.le_def.mpr (by simp; omega)),
          Fin.succAbove_of_castSucc_lt j.succ k (Fin.lt_def.mpr (by simp; omega))]
        have h1 : k.succ = j.succ := Fin.ext (by simp [hk2])
        have h2 : k.castSucc = j.castSucc := Fin.ext (by simp [hk2])
        rw [h1, h2, hj]
      · rw [Fin.succAbove_of_le_castSucc j.castSucc k (Fin.le_def.mpr (by simp; omega)),
          Fin.succAbove_of_le_castSucc j.succ k (Fin.le_def.mpr (by simp; omega))]
  have hzero : ∀ i : Fin (n + 2), i ≠ j.castSucc → i ≠ j.succ →
      c.1 (S.map (SimplexCategory.δ i) (S.map α y)) = 0 := by
    intro i hi1 hi2
    rw [← S.map_comp]
    apply c.2
    by_cases hmn : m < n
    · exact ⟨m, SimplexCategory.δ i ≫ α, y, hmn, rfl⟩
    · have hi1' : i.1 ≠ j.1 := fun h => hi1 (Fin.ext h)
      have hi2' : i.1 ≠ j.1 + 1 := fun h => hi2 (Fin.ext h)
      cases n with
      | zero =>
        exfalso
        have := i.2; have := j.2; omega
      | succ k =>
        have hexp : ∃ p : Fin (k + 1),
            (SimplexCategory.δ i).toOrderHom p.castSucc = j.castSucc ∧
            (SimplexCategory.δ i).toOrderHom p.succ = j.succ := by
          by_cases hi : i.1 < j.1
          · refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
            · change i.succAbove (⟨j.1 - 1, by omega⟩ : Fin (k + 1)).castSucc = j.castSucc
              rw [Fin.succAbove_of_le_castSucc i _ (Fin.le_def.mpr (by simp; omega))]
              apply Fin.ext; simp; omega
            · change i.succAbove (⟨j.1 - 1, by omega⟩ : Fin (k + 1)).succ = j.succ
              rw [Fin.succAbove_of_le_castSucc i _ (Fin.le_def.mpr (by simp; omega))]
              apply Fin.ext; simp; omega
          · have hlt : j.1 + 1 < i.1 := by omega
            refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
            · change i.succAbove (⟨j.1, by omega⟩ : Fin (k + 1)).castSucc = j.castSucc
              rw [Fin.succAbove_of_castSucc_lt i _ (Fin.lt_def.mpr (by simp; omega))]
              apply Fin.ext; simp
            · change i.succAbove (⟨j.1, by omega⟩ : Fin (k + 1)).succ = j.succ
              rw [Fin.succAbove_of_castSucc_lt i _ (Fin.lt_def.mpr (by simp; omega))]
              apply Fin.ext; simp
        rcases hexp with ⟨p, hp1, hp2⟩
        have hp : (SimplexCategory.δ i ≫ α).toOrderHom p.castSucc =
            (SimplexCategory.δ i ≫ α).toOrderHom p.succ := by
          change α.toOrderHom ((SimplexCategory.δ i).toOrderHom p.castSucc) =
            α.toOrderHom ((SimplexCategory.δ i).toOrderHom p.succ)
          rw [hp1, hp2, hj]
        refine ⟨k, SimplexCategory.σ p, S.map (SimplexCategory.δ p.castSucc ≫ (SimplexCategory.δ i ≫ α)) y,
          Nat.lt_succ_self k, ?_⟩
        rw [← S.map_comp, factor_through_sigma (SimplexCategory.δ i ≫ α) p hp]
  change ∑ i : Fin (n + 2), c.1 (S.map (SimplexCategory.δ i) (S.map α y)) = 0
  have hsub : ∑ i : Fin (n + 2), c.1 (S.map (SimplexCategory.δ i) (S.map α y)) =
      ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (n + 2))),
        c.1 (S.map (SimplexCategory.δ i) (S.map α y)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hzero i hi.1 hi.2
  rw [hsub, Finset.sum_pair (Fin.castSucc_lt_succ j).ne, ← S.map_comp, ← S.map_comp, hpair]
  exact CharTwo.add_self_eq_zero _

/-- Coboundary operator restricted to normalized mod 2 simplicial cochains. -/
def normSimpCoboundary (S : SimpSet) (n : ℕ) :
    NormSimpCochain S n →ₗ[ZMod 2] NormSimpCochain S (n + 1) where
  toFun c := ⟨simpCoboundary S n c.1, simpCoboundary_mem_normSimpCochain S n c⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Normalized coboundary factoring into the kernel of the next normalized coboundary. -/
def normSimpCoboundaryToKer (S : SimpSet) (n : ℕ) :
    NormSimpCochain S n →ₗ[ZMod 2] LinearMap.ker (normSimpCoboundary S (n + 1)) where
  toFun c := ⟨normSimpCoboundary S n c, by
    apply Subtype.ext
    exact LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S n) c.1⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Normalized mod 2 simplicial cohomology `H^n_norm(S; ℤ₂)`. -/
def NormSimpCohomology (S : SimpSet) : ℕ → Type
  | 0 => LinearMap.ker (normSimpCoboundary S 0)
  | n + 1 => LinearMap.ker (normSimpCoboundary S (n + 1)) ⧸
      LinearMap.range (normSimpCoboundaryToKer S n)

instance instAddCommGroupNormSimpCohomology (S : SimpSet) :
    ∀ n : ℕ, AddCommGroup (NormSimpCohomology S n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (normSimpCoboundary S 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (normSimpCoboundary S (n + 1)) ⧸
        LinearMap.range (normSimpCoboundaryToKer S n)))

instance instModuleNormSimpCohomology (S : SimpSet) :
    ∀ n : ℕ, Module (ZMod 2) (NormSimpCohomology S n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (normSimpCoboundary S 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (normSimpCoboundary S (n + 1)) ⧸
        LinearMap.range (normSimpCoboundaryToKer S n)))

/-- Canonical map `H^n_norm(S; ℤ₂) → H^n_simp(S; ℤ₂)` induced by inclusion of normalized cochains. -/
def normToSimpCohom (S : SimpSet) :
    ∀ n : ℕ, NormSimpCohomology S n →ₗ[ZMod 2] SimpCohomology S n
  | 0 =>
      { toFun := fun c => ⟨c.1.1, congrArg Subtype.val c.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (normSimpCoboundaryToKer S n))
        ((simpToCohomologyClass S (n + 1)).comp
          ({ toFun := fun c => ⟨c.1.1, congrArg Subtype.val c.2⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (normSimpCoboundary S (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (simpCoboundary S (n + 1))))
        (by
          rintro x ⟨b, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨b.1, by apply Subtype.ext; rfl⟩)

/-- Sub-obligation 1: normalized simplicial cohomology equals full simplicial cohomology. -/
def NormSimpCohomIsoStatement : Prop :=
  ∀ (S : SimpSet) (q : ℕ), Function.Bijective (normToSimpCohom S q)

/-- The `k`-th filtration stage `skel S k ⊆ |S|` (image of all simplices of dimension `< k`). -/
def skel (S : SimpSet) (k : ℕ) : Set (GeomReal S) :=
  { p | ∃ (m : ℕ) (_ : m < k) (x : S.obj m) (t : StdSimplex m),
    p = Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, t⟩ }

/-- Monotonicity of the skeletal filtration. -/
theorem skel_mono (S : SimpSet) {j k : ℕ} (h : j ≤ k) : skel S j ⊆ skel S k := by
  rintro p ⟨m, hm, x, t, rfl⟩
  exact ⟨m, lt_of_lt_of_le hm h, x, t, rfl⟩

/-- The `(k-1)`-skeleton viewed as a subset of `skel S (k + 1)`. -/
def skelSub (S : SimpSet) (k : ℕ) : Set (skel S (k + 1)) :=
  { p | (p : GeomReal S) ∈ skel S k }

/-- Sub-obligation 2: every singular simplex in `|S|` lands in some finite skeleton. -/
def SkelCompactSupportStatement : Prop :=
  ∀ (S : SimpSet) (m : ℕ) (σ : SingSimplex (GeomReal S) m),
    ∃ k : ℕ, Set.range σ ⊆ skel S k

/-- The boundary `∂Δ^k` of the standard `k`-simplex. -/
def stdSimplexBdry (k : ℕ) : Set (StdSimplex k) :=
  { t | ∃ i : Fin (k + 1), t.1 i = 0 }

private lemma toTop_map_apply_val {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (t : StdSimplex n) (j : Fin (m + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => f.toOrderHom k = j), t.1 k := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap]
  convert rfl

/-- Every face map `Δ^k → Δ^{k+1}` lands in `∂Δ^{k+1}`. -/
theorem faceMap_mem_stdSimplexBdry {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex k) :
    faceMap i t ∈ stdSimplexBdry (k + 1) := by
  refine ⟨i, ?_⟩
  change (SimplexCategory.toTop.map (SimplexCategory.δ i) t).1 i = 0
  rw [toTop_map_apply_val]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact absurd hj (Fin.succAbove_ne i j)

/-- Characteristic map `Δ^k → skel S (k + 1)` of a `k`-simplex `x ∈ S_k`. -/
noncomputable def charMapInSkel (S : SimpSet) (k : ℕ) (x : S.obj k) :
    C(StdSimplex k, skel S (k + 1)) where
  toFun t := ⟨Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩, ⟨k, Nat.lt_succ_self k, x, t, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun q : (Σ n : ℕ, S.obj n) => StdSimplex q.1) (i := ⟨k, x⟩))) _

/-- Every characteristic map sends `∂Δ^k` into `skelSub S k`. -/
theorem charMapInSkel_mapsTo_bdry (S : SimpSet) (k : ℕ) (x : S.obj k) :
    Set.MapsTo (charMapInSkel S k x) (stdSimplexBdry k) (skelSub S k) := by
  rintro t ⟨i, hi⟩
  cases k with
  | zero =>
    exfalso
    have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
    rw [Fin.sum_univ_one] at hsum
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [hi] at hsum
    exact zero_ne_one hsum
  | succ m =>
    let s : StdSimplex m := ⟨fun j => t.1 (i.succAbove j), by
      have hsum : ∑ l : Fin (m + 2), t.1 l = 1 := t.2
      rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at hsum
      exact hsum⟩
    have hmap : SimplexCategory.toTop.map (SimplexCategory.δ i) s = t := by
      apply Subtype.ext; funext l
      rw [toTop_map_apply_val]
      by_cases hl : l = i
      · rcases hl with rfl
        rw [hi]
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd hj (Fin.succAbove_ne l j)
      · rcases Fin.exists_succAbove_eq hl with ⟨j, rfl⟩
        have hfilt : Finset.univ.filter (fun r : Fin (m + 1) =>
            (SimplexCategory.δ i).toOrderHom r = i.succAbove j) = {j} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.succAbove_right_injective h, fun h => h ▸ rfl⟩
        rw [hfilt, Finset.sum_singleton]
    refine ⟨m, Nat.lt_succ_self m, S.map (SimplexCategory.δ i) x, s, ?_⟩
    change Quot.mk (GeomRealRel S) ⟨⟨m + 1, x⟩, t⟩ =
      Quot.mk (GeomRealRel S) ⟨⟨m, S.map (SimplexCategory.δ i) x⟩, s⟩
    rw [← hmap]
    exact (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x s)).symm

/-- Product of pullbacks along characteristic maps of non-degenerate `k`-simplices. -/
noncomputable def skelRelPullback (S : SimpSet) (k m : ℕ) :
    RelSingCohomology (skel S (k + 1)) (skelSub S k) m →ₗ[ZMod 2]
      (NonDeg S k → RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m) where
  toFun u x := relCohomologyMap (charMapInSkel S k x.1) (charMapInSkel_mapsTo_bdry S k x.1) m u
  map_add' _ _ := by ext x; simp [map_add]
  map_smul' _ _ := by ext x; simp [map_smul]

/-- Sub-obligation 3: excision product isomorphism for `(skel S (k + 1), skelSub S k)`. -/
def SkelRelProdIsoStatement : Prop :=
  ∀ (S : SimpSet) (k m : ℕ), Function.Bijective (skelRelPullback S k m)

/-- Evaluation of a relative `k`-cohomology class on `(Δ^k, ∂Δ^k)` at the identity `k`-simplex. -/
noncomputable def stdSimplexEval (k : ℕ) :
    RelSingCohomology (StdSimplex k) (stdSimplexBdry k) k →ₗ[ZMod 2] ZMod 2 :=
  match k with
  | 0 =>
      { toFun := fun c => c.1.1 (ContinuousMap.id (StdSimplex 0))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  | k + 1 =>
      Submodule.liftQ
        (LinearMap.range (relCoboundaryToKer (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k))
        { toFun := fun c => c.1.1 (ContinuousMap.id (StdSimplex (k + 1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by
          rintro x ⟨b, rfl⟩
          change ∑ i : Fin (k + 2), b.1 ((ContinuousMap.id (StdSimplex (k + 1))).comp (faceMap i)) = 0
          apply Finset.sum_eq_zero; intro i _
          apply b.2
          rintro _ ⟨t, rfl⟩
          exact faceMap_mem_stdSimplexBdry i t)

/-- Sub-obligation 4: `H^m(Δ^k, ∂Δ^k; ℤ₂)` vanishes for `m ≠ k` and `stdSimplexEval k` is bijective. -/
def StdSimplexRelCohomStatement : Prop :=
  (∀ (k m : ℕ), m ≠ k → Subsingleton (RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m)) ∧
  (∀ k : ℕ, Function.Bijective (stdSimplexEval k))

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

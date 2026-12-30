import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

/-!
# Path Space `pathEM n`, Projection `pathProj n`, Contractibility, and Base Case `n = 0`

Defines the normalized mod 2 `n`-cochain simplicial set `pathEM n`, the coboundary projection
`pathProj n : pathEM n → emSimpSet (n + 1)` with fiber `emSimpSet n`, the cone section
`coneSec n k`, the simplicial contraction `pathEM_contractible`, and the `n = 0` base case
`emSpace_zero_nullhomotopic`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle

open CategoryTheory
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

/-- A normalized mod 2 `n`-cochain on the standard `m`-simplex `Δ^m`. -/
def EMCochain (n m : ℕ) : Type :=
  { b : (SimplexCategory.mk n ⟶ SimplexCategory.mk m) → ZMod 2 //
    ∀ α : SimplexCategory.mk n ⟶ SimplexCategory.mk m,
      ¬ Function.Injective α.toOrderHom → b α = 0 }

/-- Zero `n`-cochain on `Δ^m`. -/
def zeroEMCochain (n m : ℕ) : EMCochain n m :=
  ⟨fun _ => 0, fun _ _ => rfl⟩

/-- Pointwise sum of two normalized `n`-cochains on `Δ^m` (mod 2). -/
def addEMCochain {n m : ℕ} (b₁ b₂ : EMCochain n m) : EMCochain n m :=
  ⟨fun α => b₁.1 α + b₂.1 α, fun α hα => by dsimp only; rw [b₁.2 α hα, b₂.2 α hα, add_zero]⟩

/-- The unique point of `StdSimplex 0`. -/
def stdSimplex0Pt : StdSimplex 0 := ⟨fun _ => 1, Fin.sum_univ_one _⟩

/-- The simplicial path space `E(ℤ₂, n)_•` of normalized `n`-cochains. -/
def pathEM (n : ℕ) : SimpSet where
  obj m := EMCochain n m
  map f b :=
    ⟨fun α => b.1 (α ≫ f),
     fun α hα => b.2 (α ≫ f) (fun hinj => hα (Function.Injective.of_comp hinj))⟩
  map_id b := Subtype.ext (funext fun α => by simp)
  map_comp f g b := Subtype.ext (funext fun α => by simp [Category.assoc])

/-- Inclusion of `n`-cocycles into `n`-cochains: `emSimpSet n ↪ pathEM n`. -/
def fiberIncl (n : ℕ) : SimpMap (emSimpSet n) (pathEM n) where
  toFun _ c := ⟨c.1, c.2.1⟩
  naturality _ _ := rfl

private lemma exists_adj_eq_of_not_injective {k m : ℕ}
    (γ : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk m)
    (hγ : ¬ Function.Injective γ.toOrderHom) :
    ∃ j : Fin (k + 1), γ.toOrderHom j.castSucc = γ.toOrderHom j.succ := by
  by_contra hno; push_neg at hno; apply hγ
  exact (Fin.strictMono_iff_lt_succ.mpr fun j =>
    lt_of_le_of_ne (γ.toOrderHom.monotone (Fin.castSucc_le_succ j)) (hno j)).injective

private lemma coboundary_norm {n m : ℕ} (b : EMCochain n m)
    (γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m)
    (hγ : ¬ Function.Injective γ.toOrderHom) :
    ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ γ) = 0 := by
  obtain ⟨j, hj⟩ := exists_adj_eq_of_not_injective γ hγ
  have hpair : SimplexCategory.δ j.castSucc ≫ γ = SimplexCategory.δ j.succ ≫ γ := by
    apply SimplexCategory.Hom.ext; ext a
    change (γ.toOrderHom (j.castSucc.succAbove a)).1 = (γ.toOrderHom (j.succ.succAbove a)).1
    by_cases ha : a.1 < j.1
    · have h1 : a.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr ha
      have h2 : a.castSucc < j.succ := lt_trans h1 (Fin.castSucc_lt_succ j)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    · by_cases ha2 : a.1 = j.1
      · have heq : a = j := Fin.ext ha2; subst heq
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ a)]
        exact congrArg Fin.val hj.symm
      · have hgt : j.1 < a.1 := by omega
        have h1 : j.castSucc ≤ a.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
        have h2 : j.succ ≤ a.castSucc := by show j.1 + 1 ≤ a.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
  have hother : ∀ i : Fin (n + 2), i ≠ j.castSucc → i ≠ j.succ →
      b.1 (SimplexCategory.δ i ≫ γ) = 0 := by
    intro i hi1 hi2; apply b.2; intro hinj
    have hmem1 : ∃ a : Fin (n + 1), i.succAbove a = j.castSucc := by
      have : j.castSucc ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi1.symm
      exact this
    have hmem2 : ∃ a : Fin (n + 1), i.succAbove a = j.succ := by
      have : j.succ ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi2.symm
      exact this
    rcases hmem1 with ⟨a₁, ha₁⟩; rcases hmem2 with ⟨a₂, ha₂⟩
    have haeq : a₁ = a₂ := hinj (by
      change γ.toOrderHom (i.succAbove a₁) = γ.toOrderHom (i.succAbove a₂)
      rw [ha₁, ha₂, hj])
    subst haeq; exact Fin.ne_of_lt (Fin.castSucc_lt_succ j) (ha₁.symm.trans ha₂)
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
  have hmem_succ : j.succ ∈ (Finset.univ : Finset (Fin (n + 2))).erase j.castSucc :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem_succ]
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (n + 2))).erase j.castSucc).erase j.succ,
      b.1 (SimplexCategory.δ i ≫ γ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    exact hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero, hpair]; exact CharTwo.add_self_eq_zero _

private lemma coboundary_cocycle {n m : ℕ} (b : EMCochain n m)
    (γ : SimplexCategory.mk (n + 2) ⟶ SimplexCategory.mk m) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
      b.1 (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ γ) = 0 := by
  have hsplit :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
        b.1 (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ γ)) =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        b.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ γ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [Category.assoc]
  rw [hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)]
  have heq :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1),
        b.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ γ)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.2.1 < p.1.1),
        b.1 ((SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) ≫ γ)) := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        intro h0; have hlt := (Finset.mem_filter.mp hp).2; rw [h0] at hlt; simp at hlt)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.coe_castSucc, Fin.coe_pred]; omega
    · intro p₁ hp₁ p₂ hp₂ heq_pair
      have h1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
      rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
      ext
      · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
    · intro q hq
      have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_succ]; omega⟩,
        by ext <;> simp⟩
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
      let j : Fin (n + 2) := p.1.pred hpne
      have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
      have hδ := SimplexCategory.δ_comp_δ (show p.2 ≤ j by show p.2.1 ≤ p.1.1 - 1; omega)
      rw [hj] at hδ; rw [hδ]
  rw [heq]; exact CharTwo.add_self_eq_zero _

/-- Coboundary projection `δ : pathEM n → emSimpSet (n + 1)`. -/
def pathProj (n : ℕ) : SimpMap (pathEM n) (emSimpSet (n + 1)) where
  toFun _ b :=
    ⟨fun γ => ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ γ),
     coboundary_norm b,
     fun γ => by simpa only [Category.assoc] using coboundary_cocycle b γ⟩
  naturality α b := by
    apply Subtype.ext; funext γ
    change (∑ i : Fin (n + 2), b.1 ((SimplexCategory.δ i ≫ γ) ≫ α)) =
      ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ (γ ≫ α))
    simp only [Category.assoc]

/-- The simplicial contraction `pathEM n × Δ¹ → pathEM n` from `id` to `0`. -/
def pathContractSimp (n : ℕ) : SimpMap (simpProd (pathEM n) stdSimpSet1) (pathEM n) where
  toFun _ p :=
    ⟨fun α => if ∀ i : Fin (n + 1), p.2.toOrderHom (α.toOrderHom i) = 0 then p.1.1 α else 0,
     fun α hα => by dsimp only; rw [p.1.2 α hα]; split_ifs <;> rfl⟩
  naturality _ _ := Subtype.ext (funext fun _ => rfl)

/-- Canonical basepoint of `|pathEM n|` (the zero 0-cochain). -/
noncomputable def pathBasePt (n : ℕ) : GeomReal (pathEM n) :=
  Quot.mk (GeomRealRel (pathEM n)) ⟨⟨0, zeroEMCochain n 0⟩, stdSimplex0Pt⟩

/-- `|pathEM n|` is contractible to `pathBasePt n`. -/
lemma pathEM_contractible (n : ℕ) :
    ContinuousMap.Homotopic (ContinuousMap.id (GeomReal (pathEM n)))
      (ContinuousMap.const (GeomReal (pathEM n)) (pathBasePt n)) := by
  have h0 : geomRealMap (simpMapComp (pathContractSimp n) (cylIncl0 (pathEM n))) =
      ContinuousMap.id (GeomReal (pathEM n)) := by
    ext y; refine Quot.inductionOn y fun p => ?_
    have hsimp : (pathContractSimp n).toFun p.1.1 (p.1.2, const0Hom p.1.1) = p.1.2 := by
      apply Subtype.ext; funext α
      change (if ∀ i : Fin (n + 1), (0 : Fin 2) = 0 then p.1.2.1 α else 0) = p.1.2.1 α
      simp
    change Quot.mk (GeomRealRel (pathEM n))
      ⟨⟨p.1.1, (pathContractSimp n).toFun p.1.1 (p.1.2, const0Hom p.1.1)⟩, p.2⟩ =
      Quot.mk (GeomRealRel (pathEM n)) p
    rw [hsimp]
  have h1 : geomRealMap (simpMapComp (pathContractSimp n) (cylIncl1 (pathEM n))) =
      ContinuousMap.const (GeomReal (pathEM n)) (pathBasePt n) := by
    ext y; refine Quot.inductionOn y fun p => ?_
    simp only [geomRealMap, ContinuousMap.coe_mk, ContinuousMap.const_apply, simpMapComp, cylIncl1,
      pathContractSimp]
    let c0 : SimplexCategory.mk p.1.1 ⟶ SimplexCategory.mk 0 :=
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
    have hzero : (pathContractSimp n).toFun p.1.1 (p.1.2, const1Hom p.1.1) =
        (pathEM n).map c0 (zeroEMCochain n 0) := by
      apply Subtype.ext; funext α
      have hfalse : ¬ ∀ i : Fin (n + 1), (const1Hom p.1.1).toOrderHom (α.toOrderHom i) = 0 := by
        intro h; have := h 0; change (1 : Fin 2) = 0 at this; exact one_ne_zero this
      change (if ∀ i : Fin (n + 1), (const1Hom p.1.1).toOrderHom (α.toOrderHom i) = 0
        then p.1.2.1 α else 0) = 0
      rw [if_neg hfalse]
    have ht0 : SimplexCategory.toTop.map c0 p.2 = stdSimplex0Pt := by
      apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
      have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map c0 p.2).1 j) = 1 :=
        (SimplexCategory.toTop.map c0 p.2).2
      rw [Fin.sum_univ_one] at hsum; exact hsum
    change Quot.mk (GeomRealRel (pathEM n))
      ⟨⟨p.1.1, (pathContractSimp n).toFun p.1.1 (p.1.2, const1Hom p.1.1)⟩, p.2⟩ = pathBasePt n
    rw [hzero]
    exact (Quot.sound (GeomRealRel.glue (S := pathEM n) c0 (zeroEMCochain n 0) p.2)).trans (by rw [ht0]; rfl)
  rw [← h0, ← h1]
  exact ⟨geomRealHomotopyOfSimp (pathContractSimp n)⟩

/-- Insert vertex `0` at the beginning of a simplex morphism `α : Δ^n → Δ^k`. -/
def insert0 {n k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k :=
  SimplexCategory.mkHom
    ⟨fun i => Fin.cases (0 : Fin (k + 1)) (fun j => α.toOrderHom j) i, fun a b =>
      Fin.cases (fun _ => Fin.zero_le _)
        (fun a' => Fin.cases
          (fun hab => False.elim (Nat.not_lt.mpr hab (Fin.succ_pos a')))
          (fun _ hab => α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)) b) a⟩

/-- Cone section `s_k : emSimpSet (n + 1) k → pathEM n k` splitting `pathProj n`. -/
def coneSec (n k : ℕ) (σ : (emSimpSet (n + 1)).obj k) : (pathEM n).obj k :=
  ⟨fun α => σ.1 (insert0 α), fun α hα => by
    apply σ.2.1; intro hinj; apply hα; intro a b hab
    exact Fin.succ_injective _ (hinj (by change α.toOrderHom a = α.toOrderHom b; exact hab))⟩

lemma pathProj_coneSec (n k : ℕ) (σ : (emSimpSet (n + 1)).obj k) :
    (pathProj n).toFun k (coneSec n k σ) = σ := by
  apply Subtype.ext; funext γ
  have hcoc := σ.2.2 (insert0 γ)
  rw [Fin.sum_univ_succ] at hcoc
  have h0 : SimplexCategory.δ 0 ≫ insert0 γ = γ := by
    apply SimplexCategory.Hom.ext; ext i; rfl
  have hsucc : ∀ i : Fin (n + 2),
      SimplexCategory.δ i.succ ≫ insert0 γ = insert0 (SimplexCategory.δ i ≫ γ) := by
    intro i; apply SimplexCategory.Hom.ext; ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · change ((insert0 γ).toOrderHom (i.succ.succAbove 0)).1 = 0
      rw [Fin.succAbove_of_castSucc_lt _ 0 (Fin.succ_pos i)]; rfl
    · change ((insert0 γ).toOrderHom (i.succ.succAbove j'.succ)).1 =
        (γ.toOrderHom (i.succAbove j')).1
      rw [Fin.succ_succAbove_succ]; rfl
  rw [h0] at hcoc
  change (∑ i : Fin (n + 2), σ.1 (insert0 (SimplexCategory.δ i ≫ γ))) = σ.1 γ
  have hsum : (∑ i : Fin (n + 2), σ.1 (insert0 (SimplexCategory.δ i ≫ γ))) =
      ∑ i : Fin (n + 2), σ.1 (SimplexCategory.δ i.succ ≫ insert0 γ) :=
    Finset.sum_congr rfl fun i _ => by rw [hsucc i]
  rw [hsum]
  have h2 := congrArg (fun z : ZMod 2 => σ.1 γ + z) hcoc
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h2

private lemma emCocycle0_const {d : ℕ} (c : EMCocycle 0 d)
    (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk d) :
    c.1 α = c.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
  let edge : SimplexCategory.mk 1 ⟶ SimplexCategory.mk d :=
    SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else α.toOrderHom 0, by
      intro i j hij; dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi]; exact Fin.zero_le _
      · have hj : j ≠ 0 := fun h0 => hi (Fin.le_zero_iff.mp (h0 ▸ hij))
        rw [if_neg hi, if_neg hj]⟩
  have hcoc := c.2.2 edge
  rw [Fin.sum_univ_two] at hcoc
  have hd0 : SimplexCategory.δ 0 ≫ edge = α := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  have hd1 : SimplexCategory.δ 1 ≫ edge =
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩ := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  rw [hd0, hd1] at hcoc
  have h2 := congrArg (fun z : ZMod 2 => c.1 α + z) hcoc
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h2.symm

/-- Continuous evaluation `emSpace 0 → Bool` (discrete topology). -/
noncomputable def emSpaceZeroEval : C(emSpace 0, Bool) where
  toFun := Quot.lift (fun p => decide (p.1.2.1 (SimplexCategory.mkHom
      ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = 1))
    (by
      intro a b hab
      cases hab with
      | glue α x t =>
        dsimp only
        have := emCocycle0_const x ((SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) ≫ α)
        exact congrArg (fun z : ZMod 2 => decide (z = 1)) this)
  continuous_toFun := continuous_quot_lift _
    (continuous_sigma fun p =>
      show Continuous (fun _ : StdSimplex p.1 =>
        decide (p.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = 1)) from
      continuous_const)

private lemma sphereArc_ne_zero {m : ℕ} {x y : Sphere m} (hxy : x.1 + y.1 ≠ 0) (t : unitInterval) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ≠ 0 := by
  intro h0
  have hx : ‖x.1‖ = 1 := by simp [x.2]
  have hy : ‖y.1‖ = 1 := by simp [y.2]
  have h1 : (1 - (t : ℝ)) • x.1 = -((t : ℝ) • y.1) := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, hx, hy, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h0
  apply hxy
  have h2 : (1 / 2 : ℝ) • (x.1 + y.1) = 0 := by rw [smul_add]; convert h0 using 2; norm_num
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private noncomputable def sphereArc {m : ℕ} {x y : Sphere m} (hxy : x.1 + y.1 ≠ 0) : Path x y where
  toFun t :=
    let v := (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1
    ⟨‖v‖⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sphereArc_ne_zero hxy t))]⟩
  continuous_toFun := by
    let g : unitInterval → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun t => (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1
    have hg : Continuous g :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact ((hg.norm.inv₀ fun t => norm_ne_zero_iff.mpr (sphereArc_ne_zero hxy t)).smul hg).subtype_mk _
  source' := by apply Subtype.ext; simp [show ‖x.1‖ = 1 by simp [x.2]]
  target' := by apply Subtype.ext; simp [show ‖y.1‖ = 1 by simp [y.2]]

/-- Base case `n = 0`: every continuous map `S^m → emSpace 0` (`m ≥ 1`) is nullhomotopic. -/
lemma emSpace_zero_nullhomotopic {m : ℕ} (hm : 1 ≤ m) (f : C(Sphere m, emSpace 0)) :
    ∃ c : emSpace 0, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) c) := by
  let e0 : Sphere m := ⟨EuclideanSpace.single (0 : Fin (m + 1)) 1, by simp⟩
  let e1 : Sphere m := ⟨EuclideanSpace.single (⟨1, by omega⟩ : Fin (m + 1)) 1, by simp⟩
  have hjoin : ∀ x y : Sphere m, Joined x y := by
    intro x y
    by_cases hxy : x.1 + y.1 ≠ 0
    · exact ⟨sphereArc hxy⟩
    · push_neg at hxy
      have hy : y.1 = -x.1 := eq_neg_of_add_eq_zero_right hxy
      have hne : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun heq => by
        have := congrArg Fin.val heq; simp at this
      by_cases hx1 : x.1 ⟨1, by omega⟩ = 0
      · have h1 : x.1 + e1.1 ≠ 0 := fun h => by
          have := congrFun h ⟨1, by omega⟩; simp [e1, hx1] at this
        have h2 : e1.1 + y.1 ≠ 0 := fun h => by
          have := congrFun h ⟨1, by omega⟩; simp [e1, hy, hx1] at this
        exact Joined.trans ⟨sphereArc h1⟩ ⟨sphereArc h2⟩
      · have h1 : x.1 + e0.1 ≠ 0 := fun h => by
          have := congrFun h ⟨1, by omega⟩; simp [e0, hne, hx1] at this
        have h2 : e0.1 + y.1 ≠ 0 := fun h => by
          have := congrFun h ⟨1, by omega⟩; simp [e0, hne, hy, hx1] at this
        exact Joined.trans ⟨sphereArc h1⟩ ⟨sphereArc h2⟩
  haveI : PathConnectedSpace (Sphere m) := ⟨⟨e0⟩, hjoin⟩
  refine ⟨f e0, ?_⟩
  have hconst : ∀ x : Sphere m, emSpaceZeroEval (f x) = emSpaceZeroEval (f e0) := by
    let b0 := emSpaceZeroEval (f e0)
    have hclopen : IsClopen ((emSpaceZeroEval.comp f) ⁻¹' {b0}) :=
      ⟨(isClosed_discrete {b0}).preimage (emSpaceZeroEval.comp f).continuous,
       (isOpen_discrete {b0}).preimage (emSpaceZeroEval.comp f).continuous⟩
    have huniv : (emSpaceZeroEval.comp f) ⁻¹' {b0} = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨e0, rfl⟩)
    intro x
    have hx : x ∈ (emSpaceZeroEval.comp f) ⁻¹' {b0} := by rw [huniv]; trivial
    exact hx
  have hinj : Function.Injective emSpaceZeroEval := by
    intro y₁ y₂
    refine Quot.inductionOn y₁ fun p₁ => Quot.inductionOn y₂ fun p₂ h => ?_
    let const0 : ∀ d, SimplexCategory.mk d ⟶ SimplexCategory.mk 0 := fun d =>
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
    let mk0 : ZMod 2 → EMCocycle 0 0 := fun z =>
      ⟨fun _ => z,
       fun _ hni => False.elim (hni (fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm)),
       fun _ => by rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero z⟩
    have hred : ∀ p : (Σ k : (Σ n : ℕ, (emSimpSet 0).obj n), StdSimplex k.1),
        Quot.mk (GeomRealRel (emSimpSet 0)) p =
        Quot.mk (GeomRealRel (emSimpSet 0)) ⟨⟨0, mk0 (p.1.2.1 (SimplexCategory.mkHom
          ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))⟩, stdSimplex0Pt⟩ := by
      intro p
      have hc : p.1.2 = (emSimpSet 0).map (const0 p.1.1) (mk0 (p.1.2.1 (SimplexCategory.mkHom
          ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))) :=
        Subtype.ext (funext fun α => emCocycle0_const p.1.2 α)
      have ht : SimplexCategory.toTop.map (const0 p.1.1) p.2 = stdSimplex0Pt := by
        apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
        have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map (const0 p.1.1) p.2).1 j) = 1 :=
          (SimplexCategory.toTop.map (const0 p.1.1) p.2).2
        rw [Fin.sum_univ_one] at hsum; exact hsum
      conv_lhs => rw [show p = ⟨⟨p.1.1, p.1.2⟩, p.2⟩ from rfl, hc]
      exact (Quot.sound (GeomRealRel.glue (const0 p.1.1) _ p.2)).trans (by rw [ht])
    rw [hred p₁, hred p₂]
    have hz : p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) =
        p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
      change decide (_ = (1 : ZMod 2)) = decide (_ = (1 : ZMod 2)) at h
      generalize p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₁ at h ⊢
      generalize p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₂ at h ⊢
      fin_cases z₁ <;> fin_cases z₂ <;> simp_all
    rw [hz]
  have hf : f = ContinuousMap.const (Sphere m) (f e0) := by ext x; exact hinj (hconst x)
  rw [hf]
  exact ContinuousMap.Homotopic.refl _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle

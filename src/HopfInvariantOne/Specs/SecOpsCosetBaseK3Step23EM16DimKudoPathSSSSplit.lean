import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Split Contracts for `M10M_STEP23_EM16_KUDO_PATH_SSS`

Decomposes `EMPathLoopSerreSSTransgressionChar` into three orthogonal `PROOF` obligations:
1. `FDGASerreSSStatement` (`M10M_STEP23_EM16_KUDO_PATH_SSS_FDGA`):
   Pure homological algebra constructing a `ContractibleSerreSS B F` from any
   `BoundedFilteredMod2DGA` equipped with an `E2TensorWitness`, together with the
   filtrational characterization of `IsTransgressive`.
2. `EMPathE2PageStatement` (`M10M_STEP23_EM16_KUDO_PATH_SSS_E2_PAGE`):
   Simplicial Serre `E_2` identification and abutment vanishing for the skeletal filtration
   on `emPathProj n : emPathSimpSet n → emSimpSet (n + 1)` (`n ≥ 1`), showing compatibility
   with `IsFiltTransgressive`.
3. `EMPathRelTransgStatement` (`M10M_STEP23_EM16_KUDO_PATH_SSS_REL_TRANSG`):
   Topological relative-cohomology bridge constructing the fiber homeomorphism
   `iF : emSpace n ≃ₜ geomRealMap (emPathProj n) ⁻¹' {emPathBasePt n}` and proving
   `IsFiltTransgressive n q (geomRealUnitCohom _ q x) ↔ ∃ y, p*(y) = δ(iF⁻¹*(x))`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

open scoped Classical TensorProduct
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit

/-! ## Section 1: Simplicial Path-Loop Model and Skeletal Filtration -/

/-- A normalized mod 2 `n`-cochain on the standard `m`-simplex `Δ^m`. -/
def EMPathCochain (n m : ℕ) : Type :=
  { b : (SimplexCategory.mk n ⟶ SimplexCategory.mk m) → ZMod 2 //
    ∀ α : SimplexCategory.mk n ⟶ SimplexCategory.mk m,
      ¬ Function.Injective α.toOrderHom → b α = 0 }

/-- The simplicial path space `E(ℤ₂, n)_•` of normalized `n`-cochains. -/
def emPathSimpSet (n : ℕ) : SimpSet where
  obj m := EMPathCochain n m
  map f b :=
    ⟨fun α => b.1 (α ≫ f),
     fun α hα => b.2 (α ≫ f) (fun hinj => hα (Function.Injective.of_comp hinj))⟩
  map_id b := Subtype.ext (funext fun α => by simp)
  map_comp f g b := Subtype.ext (funext fun α => by simp [Category.assoc])

/-- Inclusion of `n`-cocycles into `n`-cochains: `emSimpSet n ↪ emPathSimpSet n`. -/
def emPathFiberIncl (n : ℕ) : SimpMap (emSimpSet n) (emPathSimpSet n) where
  toFun _ c := ⟨c.1, c.2.1⟩
  naturality _ _ := rfl

private lemma exists_adj_eq_of_not_inj {k m : ℕ}
    (γ : SimplexCategory.mk (k + 1) ⟶ SimplexCategory.mk m)
    (hγ : ¬ Function.Injective γ.toOrderHom) :
    ∃ j : Fin (k + 1), γ.toOrderHom j.castSucc = γ.toOrderHom j.succ := by
  by_contra hno; push_neg at hno; apply hγ
  exact (Fin.strictMono_iff_lt_succ.mpr fun j =>
    lt_of_le_of_ne (γ.toOrderHom.monotone (Fin.castSucc_le_succ j)) (hno j)).injective

private lemma pathCoboundary_norm {n m : ℕ} (b : EMPathCochain n m)
    (γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m)
    (hγ : ¬ Function.Injective γ.toOrderHom) :
    ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ γ) = 0 := by
  obtain ⟨j, hj⟩ := exists_adj_eq_of_not_inj γ hγ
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

private lemma pathCoboundary_cocycle {n m : ℕ} (b : EMPathCochain n m)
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

/-- Coboundary projection `δ : emPathSimpSet n → emSimpSet (n + 1)`. -/
def emPathProj (n : ℕ) : SimpMap (emPathSimpSet n) (emSimpSet (n + 1)) where
  toFun _ b :=
    ⟨fun γ => ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ γ),
     pathCoboundary_norm b,
     fun γ => by simpa only [Category.assoc] using pathCoboundary_cocycle b γ⟩
  naturality α b := by
    apply Subtype.ext; funext γ
    change (∑ i : Fin (n + 2), b.1 ((SimplexCategory.δ i ≫ γ) ≫ α)) =
      ∑ i : Fin (n + 2), b.1 (SimplexCategory.δ i ≫ (γ ≫ α))
    simp only [Category.assoc]

/-- Canonical basepoint of `emSpace (n + 1)` (the zero `0`-cocycle at the unique point of `Δ⁰`). -/
def emPathBasePt (n : ℕ) : emSpace (n + 1) :=
  Quot.mk (GeomRealRel (emSimpSet (n + 1)))
    ⟨⟨0, ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩⟩,
     ⟨fun _ => 1, Fin.sum_univ_one _⟩⟩

/-- A simplex `τ ∈ B_m` lies in the `p`-skeleton if it is pulled back from a simplex of dim `≤ p`. -/
def InSkel (B : SimpSet) (p : ℕ) {m : ℕ} (τ : B.obj m) : Prop :=
  ∃ (k : ℕ) (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k) (τ' : B.obj k),
    k ≤ p ∧ B.map α τ' = τ

/-- Skeletal filtration `F^f C^m_simp(E; ℤ₂)` induced by a simplicial map `p : E → B`. -/
def skelFilt {E B : SimpSet} (p : SimpMap E B) : ∀ (f m : ℕ), Submodule (ZMod 2) (SimpCochain E m)
  | 0, _ => ⊤
  | f + 1, m =>
    { carrier := { φ | ∀ σ : E.obj m, InSkel B f (p.toFun m σ) → φ σ = 0 }
      add_mem' := fun h₁ h₂ σ hσ => by simp [h₁ σ hσ, h₂ σ hσ]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r _ h σ hσ => by simp [h σ hσ] }

/-- Filtrational transgression predicate in the skeletal filtration of `emPathProj n`. -/
def IsFiltTransgressive (n q : ℕ) (x : SimpCohomology (emSimpSet n) q) : Prop :=
  ∃ (φ : SimpCochain (emPathSimpSet n) q)
    (hres : simpCoboundary (emSimpSet n) q (simpCochainPullback (emPathFiberIncl n) q φ) = 0),
    simpToCohomologyClass (emSimpSet n) q
      ⟨simpCochainPullback (emPathFiberIncl n) q φ, hres⟩ = x ∧
    simpCoboundary (emPathSimpSet n) q φ ∈ skelFilt (emPathProj n) (max 2 (q + 1)) (q + 1)

/-! ## Section 2: Bounded Filtered Mod-2 DGA and Its `E_2` Page -/

/-- A first-quadrant bounded multiplicative filtered cochain algebra over `ℤ₂`. -/
structure BoundedFilteredMod2DGA : Type 1 where
  cochain : ℕ → Type
  addCommGroup : ∀ m, AddCommGroup (cochain m)
  module : ∀ m, Module (ZMod 2) (cochain m)
  d : ∀ m, letI := addCommGroup m; letI := module m
    letI := addCommGroup (m + 1); letI := module (m + 1)
    cochain m →ₗ[ZMod 2] cochain (m + 1)
  d_sq : ∀ m (x : cochain m),
    letI := addCommGroup m; letI := module m
    letI := addCommGroup (m + 1); letI := module (m + 1)
    letI := addCommGroup (m + 2); letI := module (m + 2)
    d (m + 1) (d m x) = 0
  one : cochain 0
  d_one :
    letI := addCommGroup 0; letI := module 0
    letI := addCommGroup 1; letI := module 1
    d 0 one = 0
  mul : ∀ m k,
    letI := addCommGroup m; letI := module m
    letI := addCommGroup k; letI := module k
    letI := addCommGroup (m + k); letI := module (m + k)
    cochain m →ₗ[ZMod 2] cochain k →ₗ[ZMod 2] cochain (m + k)
  one_mul : ∀ k (x : cochain k),
    letI := addCommGroup 0; letI := module 0
    letI := addCommGroup k; letI := module k
    letI := addCommGroup (0 + k); letI := module (0 + k)
    mul 0 k one x = (Nat.zero_add k).symm ▸ x
  mul_one : ∀ m (x : cochain m),
    letI := addCommGroup m; letI := module m
    letI := addCommGroup 0; letI := module 0
    mul m 0 x one = x
  mul_assoc : ∀ m k l (x : cochain m) (y : cochain k) (z : cochain l),
    letI := addCommGroup m; letI := module m
    letI := addCommGroup k; letI := module k
    letI := addCommGroup l; letI := module l
    letI := addCommGroup (m + k); letI := module (m + k)
    letI := addCommGroup (k + l); letI := module (k + l)
    letI := addCommGroup ((m + k) + l); letI := module ((m + k) + l)
    letI := addCommGroup (m + (k + l)); letI := module (m + (k + l))
    mul (m + k) l (mul m k x y) z =
      (Nat.add_assoc m k l).symm ▸ mul m (k + l) x (mul k l y z)
  d_mul : ∀ m k (x : cochain m) (y : cochain k),
    letI := addCommGroup m; letI := module m
    letI := addCommGroup k; letI := module k
    letI := addCommGroup (m + 1); letI := module (m + 1)
    letI := addCommGroup (k + 1); letI := module (k + 1)
    letI := addCommGroup (m + k); letI := module (m + k)
    letI := addCommGroup ((m + k) + 1); letI := module ((m + k) + 1)
    letI := addCommGroup ((m + 1) + k); letI := module ((m + 1) + k)
    d (m + k) (mul m k x y) =
      ((by omega : (m + 1) + k = (m + k) + 1) ▸ mul (m + 1) k (d m x) y) +
      ((by omega : m + (k + 1) = (m + k) + 1) ▸ mul m (k + 1) x (d k y))
  filt : ∀ (p m : ℕ), letI := addCommGroup m; letI := module m
    Submodule (ZMod 2) (cochain m)
  filt_zero : ∀ m, letI := addCommGroup m; letI := module m
    filt 0 m = ⊤
  filt_antitone : ∀ p m, letI := addCommGroup m; letI := module m
    filt (p + 1) m ≤ filt p m
  filt_bounded : ∀ p m, m < p → letI := addCommGroup m; letI := module m
    filt p m = ⊥
  d_filt : ∀ p m (x : cochain m),
    letI := addCommGroup m; letI := module m
    letI := addCommGroup (m + 1); letI := module (m + 1)
    x ∈ filt p m → d m x ∈ filt p (m + 1)
  mul_filt : ∀ p₁ p₂ m₁ m₂ (x : cochain m₁) (y : cochain m₂),
    letI := addCommGroup m₁; letI := module m₁
    letI := addCommGroup m₂; letI := module m₂
    letI := addCommGroup (m₁ + m₂); letI := module (m₁ + m₂)
    x ∈ filt p₁ m₁ → y ∈ filt p₂ m₂ → mul m₁ m₂ x y ∈ filt (p₁ + p₂) (m₁ + m₂)

instance instAddCommGroupBoundedFiltCochain (A : BoundedFilteredMod2DGA) (m : ℕ) :
    AddCommGroup (A.cochain m) := A.addCommGroup m

instance instModuleBoundedFiltCochain (A : BoundedFilteredMod2DGA) (m : ℕ) :
    Module (ZMod 2) (A.cochain m) := A.module m

lemma filt_mono (A : BoundedFilteredMod2DGA) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) (m : ℕ) :
    A.filt p₂ m ≤ A.filt p₁ m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (A.filt_antitone _ m).trans ih

/-- Degree cast on cochains of a `BoundedFilteredMod2DGA`. -/
def cochainCastDGA (A : BoundedFilteredMod2DGA) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    A.cochain m₁ →ₗ[ZMod 2] A.cochain m₂ where
  toFun x := h ▸ x
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

lemma cochainCastDGA_mem_filt (A : BoundedFilteredMod2DGA) {p m₁ m₂ : ℕ} (h : m₁ = m₂)
    {x : A.cochain m₁} (hx : x ∈ A.filt p m₁) :
    cochainCastDGA A h x ∈ A.filt p m₂ := by
  subst h; exact hx

lemma d_cochainCastDGA (A : BoundedFilteredMod2DGA) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (x : A.cochain m₁) :
    A.d m₂ (cochainCastDGA A h x) = cochainCastDGA A (congrArg (· + 1) h) (A.d m₁ x) := by
  subst h; rfl

private lemma cochainCastDGA_eqRec (A : BoundedFilteredMod2DGA) {m₁ m₂ m₃ : ℕ}
    (h1 : m₁ = m₂) (h2 : m₂ = m₃) (x : A.cochain m₁) :
    cochainCastDGA A h2 (h1 ▸ x) = cochainCastDGA A (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma mul_cochainCastDGA_left (A : BoundedFilteredMod2DGA) {m₁ m₂ k l : ℕ}
    (h1 : m₁ = m₂) (h2 : m₂ + k = l) (h3 : m₁ + k = l) (x : A.cochain m₁) (y : A.cochain k) :
    cochainCastDGA A h2 (A.mul m₂ k (cochainCastDGA A h1 x) y) =
      cochainCastDGA A h3 (A.mul m₁ k x y) := by
  subst h1; rfl

private lemma mul_cochainCastDGA_right (A : BoundedFilteredMod2DGA) {m k₁ k₂ l : ℕ}
    (h1 : k₁ = k₂) (h2 : m + k₂ = l) (h3 : m + k₁ = l) (x : A.cochain m) (y : A.cochain k₁) :
    cochainCastDGA A h2 (A.mul m k₂ x (cochainCastDGA A h1 y)) =
      cochainCastDGA A h3 (A.mul m k₁ x y) := by
  subst h1; rfl

/-- `r`-cycles `Z_r^{p,q} = { x ∈ F^p A^{p+q} | d x ∈ F^{p+r} A^{p+q+1} }`. -/
def filtZ (A : BoundedFilteredMod2DGA) (r p q : ℕ) : Submodule (ZMod 2) (A.cochain (p + q)) where
  carrier := { x | x ∈ A.filt p (p + q) ∧ A.d (p + q) x ∈ A.filt (p + r) (p + q + 1) }
  add_mem' hx hy := ⟨(A.filt p _).add_mem hx.1 hy.1, by
    rw [map_add]; exact (A.filt (p + r) _).add_mem hx.2 hy.2⟩
  zero_mem' := ⟨(A.filt p _).zero_mem, by rw [map_zero]; exact (A.filt (p + r) _).zero_mem⟩
  smul_mem' c _ hx := ⟨(A.filt p _).smul_mem c hx.1, by
    rw [map_smul]; exact (A.filt (p + r) _).smul_mem c hx.2⟩

/-- `(r - 1)`-boundaries `B_{r-1}^{p,q} = d(F^{p-(r-1)} A^{p+q-1}) ∩ F^p A^{p+q}`. -/
def filtB (A : BoundedFilteredMod2DGA) (r p q : ℕ) : Submodule (ZMod 2) (A.cochain (p + q)) where
  carrier := { x | x ∈ A.filt p (p + q) ∧ (p + q = 0 → x = 0) ∧
    ∀ (m : ℕ) (hm : m + 1 = p + q), ∃ z ∈ A.filt (p - (r - 1)) m, cochainCastDGA A hm (A.d m z) = x }
  add_mem' := fun {x y} hx hy =>
    ⟨(A.filt p _).add_mem hx.1 hy.1,
     fun h0 => by rw [hx.2.1 h0, hy.2.1 h0, add_zero],
     fun m hm => by
       obtain ⟨z₁, hz₁, h1⟩ := hx.2.2 m hm
       obtain ⟨z₂, hz₂, h2⟩ := hy.2.2 m hm
       exact ⟨z₁ + z₂, (A.filt _ m).add_mem hz₁ hz₂, by rw [map_add, map_add, h1, h2]⟩⟩
  zero_mem' :=
    ⟨(A.filt p _).zero_mem, fun _ => rfl,
     fun m hm => ⟨0, (A.filt _ m).zero_mem, by rw [map_zero, map_zero]⟩⟩
  smul_mem' := fun c {x} hx =>
    ⟨(A.filt p _).smul_mem c hx.1,
     fun h0 => by rw [hx.2.1 h0, smul_zero],
     fun m hm => by
       obtain ⟨z, hz, h1⟩ := hx.2.2 m hm
       exact ⟨c • z, (A.filt _ m).smul_mem c hz, by rw [map_smul, map_smul, h1]⟩⟩

/-- Denominator submodule `(F^{p+1} ⊔ B_{r-1}) ∩ Z_r` inside `Z_r^{p,q}`. -/
def filtDenom (A : BoundedFilteredMod2DGA) (r p q : ℕ) : Submodule (ZMod 2) (filtZ A r p q) :=
  (A.filt (p + 1) (p + q) ⊔ filtB A r p q).comap (filtZ A r p q).subtype

/-- Spectral sequence page `E_r^{p,q} = Z_r^{p,q} / filtDenom A r p q`. -/
def filtPage (A : BoundedFilteredMod2DGA) (r p q : ℕ) : Type :=
  filtZ A r p q ⧸ filtDenom A r p q

instance instAddCommGroupFiltPage (A : BoundedFilteredMod2DGA) (r p q : ℕ) :
    AddCommGroup (filtPage A r p q) :=
  inferInstanceAs (AddCommGroup (filtZ A r p q ⧸ filtDenom A r p q))

instance instModuleFiltPage (A : BoundedFilteredMod2DGA) (r p q : ℕ) :
    Module (ZMod 2) (filtPage A r p q) :=
  inferInstanceAs (Module (ZMod 2) (filtZ A r p q ⧸ filtDenom A r p q))

/-- Quotient map `Z_r^{p,q} → E_r^{p,q}`. -/
def mkFiltPage (A : BoundedFilteredMod2DGA) (r p q : ℕ) :
    filtZ A r p q →ₗ[ZMod 2] filtPage A r p q :=
  Submodule.mkQ (filtDenom A r p q)

/-- Degree cast on spectral sequence pages `E_r^{p,q}`. -/
def filtPageCast (A : BoundedFilteredMod2DGA) {r p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) : filtPage A r p₁ q₁ →ₗ[ZMod 2] filtPage A r p₂ q₂ where
  toFun x := hp ▸ hq ▸ x
  map_add' x y := by subst hp; subst hq; rfl
  map_smul' c x := by subst hp; subst hq; rfl

/-- Unit element `1 ∈ E_2^{0,0}`. -/
def e2One (A : BoundedFilteredMod2DGA) : filtPage A 2 0 0 :=
  mkFiltPage A 2 0 0 ⟨A.one, by rw [A.filt_zero]; trivial, by
    rw [A.d_one]; exact (A.filt _ _).zero_mem⟩

private lemma dga_add_self (A : BoundedFilteredMod2DGA) {m : ℕ} (x : A.cochain m) :
    x + x = 0 := by
  have h : ((2 : ZMod 2)) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

private lemma dga_sub_eq_add (A : BoundedFilteredMod2DGA) {m : ℕ} (x y : A.cochain m) :
    x - y = x + y := by
  have h : -y = y := by
    have := dga_add_self A y
    exact eq_neg_of_add_eq_zero_left this |>.symm
  rw [sub_eq_add_neg, h]

/-- Multiplication on `Z_2` cycles. -/
def filtZ2Mul (A : BoundedFilteredMod2DGA) (p₁ q₁ p₂ q₂ : ℕ) :
    filtZ A 2 p₁ q₁ →ₗ[ZMod 2] filtZ A 2 p₂ q₂ →ₗ[ZMod 2] filtZ A 2 (p₁ + p₂) (q₁ + q₂) :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y =>
      ⟨cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
          (A.mul (p₁ + q₁) (p₂ + q₂) x.1 y.1),
       cochainCastDGA_mem_filt A _ (A.mul_filt p₁ p₂ _ _ x.1 y.1 x.2.1 y.2.1),
       by
         rw [d_cochainCastDGA, A.d_mul]
         rw [map_add]
         apply (A.filt _ _).add_mem
         · have h1 : A.mul (p₁ + q₁ + 1) (p₂ + q₂) (A.d (p₁ + q₁) x.1) y.1 ∈
               A.filt ((p₁ + 2) + p₂) ((p₁ + q₁ + 1) + (p₂ + q₂)) :=
             A.mul_filt (p₁ + 2) p₂ _ _ _ _ x.2.2 y.2.1
           have h2 : A.mul (p₁ + q₁ + 1) (p₂ + q₂) (A.d (p₁ + q₁) x.1) y.1 ∈
               A.filt ((p₁ + p₂) + 2) ((p₁ + q₁ + 1) + (p₂ + q₂)) :=
             filt_mono A (by omega) _ h1
           have h3 : ((by omega : (p₁ + q₁ + 1) + (p₂ + q₂) = ((p₁ + q₁) + (p₂ + q₂)) + 1) ▸
               A.mul (p₁ + q₁ + 1) (p₂ + q₂) (A.d (p₁ + q₁) x.1) y.1) ∈
               A.filt ((p₁ + p₂) + 2) (((p₁ + q₁) + (p₂ + q₂)) + 1) :=
             cochainCastDGA_mem_filt A (by omega) h2
           exact cochainCastDGA_mem_filt A _ h3
         · have h1 : A.mul (p₁ + q₁) (p₂ + q₂ + 1) x.1 (A.d (p₂ + q₂) y.1) ∈
               A.filt (p₁ + (p₂ + 2)) ((p₁ + q₁) + (p₂ + q₂ + 1)) :=
             A.mul_filt p₁ (p₂ + 2) _ _ _ _ x.2.1 y.2.2
           have h2 : A.mul (p₁ + q₁) (p₂ + q₂ + 1) x.1 (A.d (p₂ + q₂) y.1) ∈
               A.filt ((p₁ + p₂) + 2) ((p₁ + q₁) + (p₂ + q₂ + 1)) :=
             filt_mono A (by omega) _ h1
           exact cochainCastDGA_mem_filt A _ h2⟩)
    (fun x₁ x₂ y => by apply Subtype.ext; simp [map_add])
    (fun c x y => by apply Subtype.ext; simp [map_smul])
    (fun x y₁ y₂ => by apply Subtype.ext; simp [map_add])
    (fun c x y => by apply Subtype.ext; simp [map_smul])

private lemma filtZ2Mul_mem_denom_left (A : BoundedFilteredMod2DGA) (p₁ q₁ p₂ q₂ : ℕ)
    (x : filtZ A 2 p₁ q₁) (hx : x ∈ filtDenom A 2 p₁ q₁) (y : filtZ A 2 p₂ q₂) :
    filtZ2Mul A p₁ q₁ p₂ q₂ x y ∈ filtDenom A 2 (p₁ + p₂) (q₁ + q₂) := by
  change (filtZ2Mul A p₁ q₁ p₂ q₂ x y).1 ∈
    A.filt (p₁ + p₂ + 1) ((p₁ + p₂) + (q₁ + q₂)) ⊔ filtB A 2 (p₁ + p₂) (q₁ + q₂)
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
  change u + v = x.1 at huv
  have hsplit : (filtZ2Mul A p₁ q₁ p₂ q₂ x y).1 =
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) u y.1) +
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) := by
    change cochainCastDGA A _ (A.mul _ _ x.1 y.1) = _
    rw [← huv, map_add, LinearMap.add_apply, map_add]
  rw [hsplit]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A _
      (filt_mono A (by omega) _ (A.mul_filt (p₁ + 1) p₂ _ _ u y.1 hu y.2.1))
  · rcases eq_or_ne (p₁ + q₁) 0 with h0 | hne
    · have hv0 : v = 0 := hv.2.1 h0
      rw [hv0, map_zero, LinearMap.zero_apply, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hm : m + 1 = p₁ + q₁ := hm'.symm
      obtain ⟨z, hz, hdz⟩ := hv.2.2 m hm
      have hdm := A.d_mul m (p₂ + q₂) z y.1
      have hm_eq : (m + (p₂ + q₂)) + 1 = (p₁ + p₂) + (q₁ + q₂) := by omega
      have hmul_eq : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) =
          cochainCastDGA A hm_eq (A.d (m + (p₂ + q₂)) (A.mul m (p₂ + q₂) z y.1)) +
          cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) := by
        rw [hdm, map_add]
        simp only [cochainCastDGA_eqRec]
        rw [add_assoc (cochainCastDGA A _ _)]
        have hself : cochainCastDGA A hm_eq (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) +
            cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
              (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) = 0 := dga_add_self A _
        rw [hself, add_zero, ← hdz]
        exact mul_cochainCastDGA_left A hm _ _ _ _
      rw [hmul_eq]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_right
        refine ⟨?_, fun h0' => by omega, fun m' hm' => ?_⟩
        · have h1 : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
              (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) ∈ A.filt (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)) :=
            cochainCastDGA_mem_filt A _ (A.mul_filt p₁ p₂ _ _ v y.1 hv.1 y.2.1)
          have h2 : cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
              (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) ∈
              A.filt (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)) :=
            cochainCastDGA_mem_filt A _
              (filt_mono A (by omega) _ (A.mul_filt (p₁ - 1) (p₂ + 2) _ _ z _ hz y.2.2))
          have h3 : cochainCastDGA A hm_eq (A.d (m + (p₂ + q₂)) (A.mul m (p₂ + q₂) z y.1)) =
              cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) +
              cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) := by
            rw [hmul_eq, add_assoc (cochainCastDGA A hm_eq _), dga_add_self, add_zero]
          rw [h3]; exact (A.filt _ _).add_mem h1 h2
        · have heqm : m + (p₂ + q₂) = m' := by omega
          refine ⟨cochainCastDGA A heqm (A.mul m (p₂ + q₂) z y.1),
            cochainCastDGA_mem_filt A heqm
              (filt_mono A (by omega) _ (A.mul_filt (p₁ - 1) p₂ _ _ z y.1 hz y.2.1)), ?_⟩
          rw [d_cochainCastDGA]; subst heqm; rfl
      · apply Submodule.mem_sup_left
        exact cochainCastDGA_mem_filt A _
          (filt_mono A (by omega) _ (A.mul_filt (p₁ - 1) (p₂ + 2) _ _ z _ hz y.2.2))

private lemma filtZ2Mul_mem_denom_right (A : BoundedFilteredMod2DGA) (p₁ q₁ p₂ q₂ : ℕ)
    (x : filtZ A 2 p₁ q₁) (y : filtZ A 2 p₂ q₂) (hy : y ∈ filtDenom A 2 p₂ q₂) :
    filtZ2Mul A p₁ q₁ p₂ q₂ x y ∈ filtDenom A 2 (p₁ + p₂) (q₁ + q₂) := by
  change (filtZ2Mul A p₁ q₁ p₂ q₂ x y).1 ∈
    A.filt (p₁ + p₂ + 1) ((p₁ + p₂) + (q₁ + q₂)) ⊔ filtB A 2 (p₁ + p₂) (q₁ + q₂)
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, huv⟩
  change u + v = y.1 at huv
  have hsplit : (filtZ2Mul A p₁ q₁ p₂ q₂ x y).1 =
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) x.1 u) +
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) := by
    change cochainCastDGA A _ (A.mul _ _ x.1 y.1) = _
    rw [← huv, map_add, map_add]
  rw [hsplit]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A _
      (filt_mono A (by omega) _ (A.mul_filt p₁ (p₂ + 1) _ _ x.1 u x.2.1 hu))
  · rcases eq_or_ne (p₂ + q₂) 0 with h0 | hne
    · have hv0 : v = 0 := hv.2.1 h0
      rw [hv0, map_zero, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hm : m + 1 = p₂ + q₂ := hm'.symm
      obtain ⟨z, hz, hdz⟩ := hv.2.2 m hm
      have hdm := A.d_mul (p₁ + q₁) m x.1 z
      have hm_eq : ((p₁ + q₁) + m) + 1 = (p₁ + p₂) + (q₁ + q₂) := by omega
      have hmul_eq : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) =
          cochainCastDGA A hm_eq (A.d ((p₁ + q₁) + m) (A.mul (p₁ + q₁) m x.1 z)) +
          cochainCastDGA A (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
            (A.mul ((p₁ + q₁) + 1) m (A.d (p₁ + q₁) x.1) z) := by
        rw [hdm, map_add]
        simp only [cochainCastDGA_eqRec]
        rw [add_comm (cochainCastDGA A _ (A.mul ((p₁ + q₁) + 1) m _ _)),
          add_assoc (cochainCastDGA A _ _), dga_add_self, add_zero]
        rw [← hdz]
        exact mul_cochainCastDGA_right A hm _ _ _ _
      rw [hmul_eq]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_right
        refine ⟨?_, fun h0' => by omega, fun m' hm' => ?_⟩
        · have h1 : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
              (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) ∈ A.filt (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)) :=
            cochainCastDGA_mem_filt A _ (A.mul_filt p₁ p₂ _ _ x.1 v x.2.1 hv.1)
          have h2 : cochainCastDGA A (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
              (A.mul ((p₁ + q₁) + 1) m (A.d (p₁ + q₁) x.1) z) ∈
              A.filt (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)) :=
            cochainCastDGA_mem_filt A _
              (filt_mono A (by omega) _ (A.mul_filt (p₁ + 2) (p₂ - 1) _ _ _ z x.2.2 hz))
          have h3 : cochainCastDGA A hm_eq (A.d ((p₁ + q₁) + m) (A.mul (p₁ + q₁) m x.1 z)) =
              cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) +
              cochainCastDGA A (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
                (A.mul ((p₁ + q₁) + 1) m (A.d (p₁ + q₁) x.1) z) := by
            rw [hmul_eq, add_assoc (cochainCastDGA A hm_eq _), dga_add_self, add_zero]
          rw [h3]; exact (A.filt _ _).add_mem h1 h2
        · have heqm : (p₁ + q₁) + m = m' := by omega
          refine ⟨cochainCastDGA A heqm (A.mul (p₁ + q₁) m x.1 z),
            cochainCastDGA_mem_filt A heqm
              (filt_mono A (by omega) _ (A.mul_filt p₁ (p₂ - 1) _ _ x.1 z x.2.1 hz)), ?_⟩
          rw [d_cochainCastDGA]; subst heqm; rfl
      · apply Submodule.mem_sup_left
        exact cochainCastDGA_mem_filt A _
          (filt_mono A (by omega) _ (A.mul_filt (p₁ + 2) (p₂ - 1) _ _ _ z x.2.2 hz))

/-- Bigraded multiplication `E_2^{p₁,q₁} →ₗ E_2^{p₂,q₂} →ₗ E_2^{p₁+p₂, q₁+q₂}`. -/
def e2Mul (A : BoundedFilteredMod2DGA) (p₁ q₁ p₂ q₂ : ℕ) :
    filtPage A 2 p₁ q₁ →ₗ[ZMod 2] filtPage A 2 p₂ q₂ →ₗ[ZMod 2]
      filtPage A 2 (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ (filtDenom A 2 p₁ q₁)
    { toFun := fun x =>
        Submodule.liftQ (filtDenom A 2 p₂ q₂)
          ((mkFiltPage A 2 (p₁ + p₂) (q₁ + q₂)).comp (filtZ2Mul A p₁ q₁ p₂ q₂ x))
          (fun y hy => by
            change Submodule.Quotient.mk (filtZ2Mul A p₁ q₁ p₂ q₂ x y) = 0
            exact (Submodule.Quotient.mk_eq_zero _).mpr
              (filtZ2Mul_mem_denom_right A p₁ q₁ p₂ q₂ x y hy))
      map_add' := fun x₁ x₂ => by
        apply Submodule.linearMap_qext; ext y; simp [map_add]
      map_smul' := fun c x => by
        apply Submodule.linearMap_qext; ext y; simp [map_smul] }
    (fun x hx => by
      apply Submodule.linearMap_qext; ext y
      change Submodule.Quotient.mk (filtZ2Mul A p₁ q₁ p₂ q₂ x y) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (filtZ2Mul_mem_denom_left A p₁ q₁ p₂ q₂ x hx y))

/-- Data witnessing that `E_2(A) ≅ H*(B; ℤ₂) ⊗ H*(F; ℤ₂)` as a commutative bigraded algebra
and that the total cohomology of `A` vanishes in positive degrees. -/
structure E2TensorWitness (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] : Type where
  edgeBase : ∀ p : ℕ, SingCohomology B p →ₗ[ZMod 2] filtPage A 2 p 0
  edgeBase_one : edgeBase 0 (cohomologyOne B) = e2One A
  edgeBase_mul : ∀ p₁ p₂ b₁ b₂,
    edgeBase (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂) =
      e2Mul A p₁ 0 p₂ 0 (edgeBase p₁ b₁) (edgeBase p₂ b₂)
  edgeFiber : ∀ q : ℕ, SingCohomology F q →ₗ[ZMod 2] filtPage A 2 0 q
  edgeFiber_one : edgeFiber 0 (cohomologyOne F) = e2One A
  edgeFiber_mul : ∀ q₁ q₂ f₁ f₂,
    edgeFiber (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂) =
      e2Mul A 0 q₁ 0 q₂ (edgeFiber q₁ f₁) (edgeFiber q₂ f₂)
  e2_tensor_bijective : ∀ p q : ℕ,
    Function.Bijective
      (TensorProduct.lift
        (LinearMap.mk₂ (ZMod 2)
          (fun (b : SingCohomology B p) (f : SingCohomology F q) =>
            filtPageCast A (Nat.add_zero p) (Nat.zero_add q)
              (e2Mul A p 0 0 q (edgeBase p b) (edgeFiber q f)))
          (fun b₁ b₂ f => by simp [map_add])
          (fun c b f => by simp [map_smul])
          (fun b f₁ f₂ => by simp [map_add])
          (fun c b f => by simp [map_smul])))
  e2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
    e2Mul A p₁ q₁ p₂ q₂ u v =
      filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁)
        (e2Mul A p₂ q₂ p₁ q₁ v u)
  total_cohom_vanish : ∀ (m : ℕ) (z : A.cochain (m + 1)),
    A.d (m + 1) z = 0 → ∃ w : A.cochain m, A.d m w = z

/-! ## Section 3: The Three Independent Subcard Contracts -/

/-- Subcard 1 (`M10M_STEP23_EM16_KUDO_PATH_SSS_FDGA`):
Pure homological algebra from a `BoundedFilteredMod2DGA` with `E2TensorWitness`
to a `ContractibleSerreSS B F` with filtrational transgression characterization. -/
def FDGASerreSSStatement : Prop :=
  ∀ (A : BoundedFilteredMod2DGA) (B F : Type) [TopologicalSpace B] [TopologicalSpace F]
    (w : E2TensorWitness A B F),
    ∃ ss : ContractibleSerreSS B F,
      ∀ (q : ℕ) (x : SingCohomology F q),
        IsTransgressive ss q x ↔
          ∃ (φ : A.cochain (0 + q))
            (hfilt : A.d (0 + q) φ ∈ A.filt (max 2 (q + 1)) (0 + q + 1)),
            mkFiltPage A 2 0 q
              ⟨φ, by rw [A.filt_zero]; trivial,
                filt_mono A (Nat.le_max_left 2 (q + 1)) (0 + q + 1) hfilt⟩ = w.edgeFiber q x

/-- Subcard 2 (`M10M_STEP23_EM16_KUDO_PATH_SSS_E2_PAGE`):
For each `n ≥ 1`, there exists a `BoundedFilteredMod2DGA` with an `E2TensorWitness` for
`(emSpace (n + 1), emSpace n)` whose filtrational transgression condition coincides with
`IsFiltTransgressive n q (geomRealUnitCohom (emSimpSet n) q x)`. -/
def EMPathE2PageStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (A : BoundedFilteredMod2DGA)
      (w : E2TensorWitness A (emSpace (n + 1)) (emSpace n)),
      ∀ (q : ℕ) (x : SingCohomology (emSpace n) q),
        (∃ (φ : A.cochain (0 + q))
          (hfilt : A.d (0 + q) φ ∈ A.filt (max 2 (q + 1)) (0 + q + 1)),
          mkFiltPage A 2 0 q
            ⟨φ, by rw [A.filt_zero]; trivial,
              filt_mono A (Nat.le_max_left 2 (q + 1)) (0 + q + 1) hfilt⟩ = w.edgeFiber q x) ↔
          IsFiltTransgressive n q (geomRealUnitCohom (emSimpSet n) q x)

/-- Subcard 3 (`M10M_STEP23_EM16_KUDO_PATH_SSS_REL_TRANSG`):
For each `n ≥ 1`, `emSpace n` is homeomorphic to the fiber of `geomRealMap (emPathProj n)` over
`emPathBasePt n`, and `IsFiltTransgressive` is equivalent to the topological relative
transgression condition `∃ y, p*(y) = δ(iF⁻¹*(x))`. -/
def EMPathRelTransgStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ iF : Homeomorph (emSpace n)
      (geomRealMap (emPathProj n) ⁻¹' ({emPathBasePt n} : Set (emSpace (n + 1)))),
      ∀ (q : ℕ) (x : SingCohomology (emSpace n) q),
        IsFiltTransgressive n q (geomRealUnitCohom (emSimpSet n) q x) ↔
          ∃ y : RelSingCohomology (emSpace (n + 1))
              ({emPathBasePt n} : Set (emSpace (n + 1))) (q + 1),
            relCohomologyMap (geomRealMap (emPathProj n)) (fun _ hx => hx) (q + 1) y =
              pairConnectingMap (GeomReal (emPathSimpSet n))
                (geomRealMap (emPathProj n) ⁻¹'
                  ({emPathBasePt n} : Set (emSpace (n + 1)))) q
                (cohomologyMap (iF.symm : C(geomRealMap (emPathProj n) ⁻¹'
                  ({emPathBasePt n} : Set (emSpace (n + 1))), emSpace n)) q x)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

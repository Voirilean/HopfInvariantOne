import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.Model
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.BigradedDGA

/-!
# Bigraded DGA on the Dress Bisimplicial Cochains

Packages the bigraded cochains `⨁_{p,q} (DressObj n p q → ZMod 2)` with horizontal
coboundary `dh`, vertical coboundary `dv`, and Alexander–Whitney bigraded cup product
into a `BigradedDGA`, reusing `simpCoboundary_comp_simpCoboundary` and
`simpCoboundary_simpCupCochain`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open scoped DirectSum Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

/-- Horizontal simplicial set `DressObj n • q` for fixed `q`. -/
def dressRowSimpSet (n q : ℕ) : SimpSet where
  obj p := DressObj n p q
  map f := dressMapH f
  map_id := dressMapH_id
  map_comp := dressMapH_comp

/-- Vertical simplicial set `DressObj n p •` for fixed `p`. -/
def dressColSimpSet (n p : ℕ) : SimpSet where
  obj q := DressObj n p q
  map g := dressMapV g
  map_id := dressMapV_id
  map_comp := dressMapV_comp

/-- Bidegree `(p, q)` cochains on `DressObj n`. -/
abbrev DressCochain (n p q : ℕ) : Type := DressObj n p q → ZMod 2

/-- Total bigraded cochain space `⨁_{p,q} DressCochain n p q`. -/
abbrev DressTotal (n : ℕ) : Type :=
  DirectSum (ℕ × ℕ) (fun pq => DressCochain n pq.1 pq.2)

/-- Inclusion of bidegree `(p, q)` into `DressTotal n`. -/
noncomputable def dressOf (n p q : ℕ) : DressCochain n p q →ₗ[ZMod 2] DressTotal n :=
  DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq => DressCochain n pq.1 pq.2) (p, q)

lemma dressOf_apply_same (n p q : ℕ) (f : DressCochain n p q) :
    dressOf n p q f (p, q) = f := by
  change DirectSum.of (fun pq : ℕ × ℕ => DressCochain n pq.1 pq.2) (p, q) f (p, q) = f
  exact DirectSum.of_eq_same (β := fun pq : ℕ × ℕ => DressCochain n pq.1 pq.2) (p, q) f

lemma dressOf_apply_ne (n p q : ℕ) (f : DressCochain n p q) (pq : ℕ × ℕ) (h : (p, q) ≠ pq) :
    dressOf n p q f pq = 0 := by
  change DirectSum.of (fun pq : ℕ × ℕ => DressCochain n pq.1 pq.2) (p, q) f pq = 0
  exact DirectSum.of_eq_of_ne (β := fun pq : ℕ × ℕ => DressCochain n pq.1 pq.2) (p, q) pq f h

/-- Homogeneous `(p, q)` submodule of `DressTotal n`. -/
noncomputable def dressPiece (n p q : ℕ) : Submodule (ZMod 2) (DressTotal n) :=
  LinearMap.range (dressOf n p q)

/-- Linear map decomposing `DressTotal n` into `⨁ pq, dressPiece n pq.1 pq.2`. -/
noncomputable def dressDecompMap (n : ℕ) :
    DressTotal n →ₗ[ZMod 2] DirectSum (ℕ × ℕ) (fun pq => dressPiece n pq.1 pq.2) :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (DirectSum (ℕ × ℕ) (fun pq => dressPiece n pq.1 pq.2))
    fun pq =>
      (DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun i => dressPiece n i.1 i.2) pq).comp
        ({ toFun := fun f => ⟨dressOf n pq.1 pq.2 f, ⟨f, rfl⟩⟩
           map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
           map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) } :
          DressCochain n pq.1 pq.2 →ₗ[ZMod 2] dressPiece n pq.1 pq.2)

private lemma dressDecompMap_of (n : ℕ) (pq : ℕ × ℕ) (f : DressCochain n pq.1 pq.2) :
    dressDecompMap n (DirectSum.of (fun i : ℕ × ℕ => DressCochain n i.1 i.2) pq f) =
      DirectSum.of (fun i : ℕ × ℕ => dressPiece n i.1 i.2) pq
        ⟨dressOf n pq.1 pq.2 f, f, rfl⟩ :=
  DirectSum.toModule_lof (R := ZMod 2) (ι := ℕ × ℕ)
    (M := fun i : ℕ × ℕ => DressCochain n i.1 i.2) pq f

set_option synthInstance.maxHeartbeats 80000 in
/-- Direct-sum decomposition of `DressTotal n` into `dressPiece n p q`. -/
noncomputable def dressDecomp (n : ℕ) :
    DirectSum.Decomposition (fun pq : ℕ × ℕ => dressPiece n pq.1 pq.2) where
  decompose' := dressDecompMap n
  left_inv x := by
    induction x using DirectSum.induction_on with
    | H_zero =>
      rw [(dressDecompMap n).map_zero, AddMonoidHom.map_zero]
    | H_basic pq f =>
      rw [dressDecompMap_of n pq f, DirectSum.coeAddMonoidHom_of]
      rfl
    | H_plus x y hx hy =>
      rw [(dressDecompMap n).map_add, AddMonoidHom.map_add, hx, hy]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | H_zero =>
      rw [AddMonoidHom.map_zero, (dressDecompMap n).map_zero]
    | H_basic pq y =>
      rcases y with ⟨_, ⟨f, rfl⟩⟩
      rw [DirectSum.coeAddMonoidHom_of]
      exact dressDecompMap_of n pq f
    | H_plus x y hx hy =>
      rw [AddMonoidHom.map_add, (dressDecompMap n).map_add, hx, hy]

/-- Bigraded Alexander–Whitney cup product on `DressCochain`. -/
def dressCup (n : ℕ) (p₁ q₁ p₂ q₂ : ℕ) :
    DressCochain n p₁ q₁ →ₗ[ZMod 2] DressCochain n p₂ q₂ →ₗ[ZMod 2]
      DressCochain n (p₁ + p₂) (q₁ + q₂) where
  toFun f :=
    { toFun := fun g x =>
        f (dressMapH (frontSimplexHom p₁ p₂) (dressMapV (frontSimplexHom q₁ q₂) x)) *
        g (dressMapH (backSimplexHom p₁ p₂) (dressMapV (backSimplexHom q₁ q₂) x))
      map_add' := fun _ _ => by ext x; simp [mul_add]
      map_smul' := fun _ _ => by ext x; simp [mul_left_comm] }
  map_add' _ _ := by apply LinearMap.ext; intro g; ext x; simp [add_mul]
  map_smul' _ _ := by apply LinearMap.ext; intro g; ext x; simp [mul_assoc]

/-- Bilinear multiplication on `DressTotal n`. -/
noncomputable def dressMul (n : ℕ) :
    DressTotal n →ₗ[ZMod 2] DressTotal n →ₗ[ZMod 2] DressTotal n :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) _ fun pq₁ =>
    { toFun := fun f =>
        DirectSum.toModule (ZMod 2) (ℕ × ℕ) _ fun pq₂ =>
          (dressOf n (pq₁.1 + pq₂.1) (pq₁.2 + pq₂.2)).comp (dressCup n pq₁.1 pq₁.2 pq₂.1 pq₂.2 f)
      map_add' := fun f₁ f₂ => by
        apply DirectSum.linearMap_ext (ZMod 2); intro pq₂; apply LinearMap.ext; intro g
        simp [map_add]
      map_smul' := fun r f => by
        apply DirectSum.linearMap_ext (ZMod 2); intro pq₂; apply LinearMap.ext; intro g
        simp [map_smul] }

lemma dressMul_of (n p₁ q₁ p₂ q₂ : ℕ) (f : DressCochain n p₁ q₁) (g : DressCochain n p₂ q₂) :
    dressMul n (dressOf n p₁ q₁ f) (dressOf n p₂ q₂ g) =
      dressOf n (p₁ + p₂) (q₁ + q₂) (dressCup n p₁ q₁ p₂ q₂ f g) := by
  simp only [dressMul, dressOf, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]

/-- Unit element `1 ∈ DressTotal n` in bidegree `(0, 0)`. -/
noncomputable def dressOne (n : ℕ) : DressTotal n :=
  dressOf n 0 0 (fun _ => 1)

private lemma eqToHom_orderHom_val {m k : ℕ} (e : m = k) (j : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk e)).toOrderHom j : ℕ) = j.1 := by
  subst e; rfl

private lemma front_front_eq (a b c : ℕ) :
    frontSimplexHom a b ≫ frontSimplexHom (a + b) c =
      frontSimplexHom a (b + c) ≫ eqToHom (congrArg SimplexCategory.mk (add_assoc a b c).symm) := by
  ext i
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_orderHom_val (add_assoc a b c).symm]
  rfl

private lemma back_front_eq (a b c : ℕ) :
    backSimplexHom a b ≫ frontSimplexHom (a + b) c =
      frontSimplexHom b c ≫ backSimplexHom a (b + c) ≫
        eqToHom (congrArg SimplexCategory.mk (add_assoc a b c).symm) := by
  ext i
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_orderHom_val (add_assoc a b c).symm]
  rfl

private lemma back_back_eq (a b c : ℕ) :
    backSimplexHom (a + b) c =
      backSimplexHom b c ≫ backSimplexHom a (b + c) ≫
        eqToHom (congrArg SimplexCategory.mk (add_assoc a b c).symm) := by
  ext i
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_orderHom_val (add_assoc a b c).symm]
  change (a + b) + i.1 = a + (b + i.1)
  omega

private lemma dressOf_eq_of_eq {n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (f : DressCochain n p₁ q₁) (g : DressCochain n p₂ q₂)
    (hfg : ∀ x : DressObj n p₂ q₂,
      f (dressMapH (eqToHom (congrArg SimplexCategory.mk hp))
          (dressMapV (eqToHom (congrArg SimplexCategory.mk hq)) x)) = g x) :
    dressOf n p₁ q₁ f = dressOf n p₂ q₂ g := by
  subst hp; subst hq
  congr 1; ext x
  have hx := hfg x
  simpa only [eqToHom_refl, dressMapH_id, dressMapV_id] using hx

lemma dressMul_assoc (n : ℕ) (x y z : DressTotal n) :
    dressMul n (dressMul n x y) z = dressMul n x (dressMul n y z) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | H_basic pq₁ f =>
    induction y using DirectSum.induction_on with
    | H_zero => simp
    | H_plus y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | H_basic pq₂ g =>
      induction z using DirectSum.induction_on with
      | H_zero => simp
      | H_plus z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      | H_basic pq₃ h =>
        change dressMul n (dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressOf n pq₂.1 pq₂.2 g))
            (dressOf n pq₃.1 pq₃.2 h) =
          dressMul n (dressOf n pq₁.1 pq₁.2 f)
            (dressMul n (dressOf n pq₂.1 pq₂.2 g) (dressOf n pq₃.1 pq₃.2 h))
        rw [dressMul_of, dressMul_of, dressMul_of, dressMul_of]
        refine dressOf_eq_of_eq (add_assoc pq₁.1 pq₂.1 pq₃.1) (add_assoc pq₁.2 pq₂.2 pq₃.2) _ _ ?_
        intro x
        dsimp only [dressCup, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_assoc]
        congr 1
        · congr 1
          rw [← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
              ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
              front_front_eq, front_front_eq]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · congr 1
          · congr 1
            rw [← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
                ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
                ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
                back_front_eq, back_front_eq]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          · congr 1
            rw [← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
                ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp,
                back_back_eq, back_back_eq]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma dressMul_one (n : ℕ) (x : DressTotal n) : dressMul n x (dressOne n) = x := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | H_basic pq f =>
    change dressMul n (dressOf n pq.1 pq.2 f) (dressOf n 0 0 (fun _ => 1)) = dressOf n pq.1 pq.2 f
    rw [dressMul_of]
    refine dressOf_eq_of_eq (add_zero pq.1) (add_zero pq.2) _ _ fun x => ?_
    dsimp only [dressCup, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_one, ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp]
    have hH : frontSimplexHom pq.1 0 ≫ eqToHom (congrArg SimplexCategory.mk (add_zero pq.1)) = 𝟙 _ := by
      ext i; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      erw [eqToHom_orderHom_val (add_zero pq.1)]
    have hV : frontSimplexHom pq.2 0 ≫ eqToHom (congrArg SimplexCategory.mk (add_zero pq.2)) = 𝟙 _ := by
      ext i; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      erw [eqToHom_orderHom_val (add_zero pq.2)]
    rw [hH, hV, dressMapH_id, dressMapV_id]

lemma dressOne_mul (n : ℕ) (x : DressTotal n) : dressMul n (dressOne n) x = x := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | H_basic pq f =>
    change dressMul n (dressOf n 0 0 (fun _ => 1)) (dressOf n pq.1 pq.2 f) = dressOf n pq.1 pq.2 f
    rw [dressMul_of]
    refine dressOf_eq_of_eq (zero_add pq.1) (zero_add pq.2) _ _ fun x => ?_
    dsimp only [dressCup, LinearMap.coe_mk, AddHom.coe_mk]
    rw [one_mul, ← dressMapH_dressMapV_comm, ← dressMapH_comp, ← dressMapV_comp]
    have hH : backSimplexHom 0 pq.1 ≫ eqToHom (congrArg SimplexCategory.mk (zero_add pq.1)) = 𝟙 _ := by
      ext i; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      erw [eqToHom_orderHom_val (zero_add pq.1)]; change 0 + i.1 = i.1; omega
    have hV : backSimplexHom 0 pq.2 ≫ eqToHom (congrArg SimplexCategory.mk (zero_add pq.2)) = 𝟙 _ := by
      ext i; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      erw [eqToHom_orderHom_val (zero_add pq.2)]; change 0 + i.1 = i.1; omega
    rw [hH, hV, dressMapH_id, dressMapV_id]

/-- Ring instance on `DressTotal n`. -/
noncomputable def dressRing (n : ℕ) : Ring (DressTotal n) :=
  { (inferInstance : AddCommGroup (DressTotal n)) with
    mul := fun x y => dressMul n x y
    one := dressOne n
    mul_assoc := dressMul_assoc n
    one_mul := dressOne_mul n
    mul_one := dressMul_one n
    left_distrib := fun x y z => map_add (dressMul n x) y z
    right_distrib := fun x y z => by
      change dressMul n (x + y) z = dressMul n x z + dressMul n y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x => by
      change dressMul n 0 x = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero (dressMul n x) }

/-- `ZMod 2`-algebra instance on `DressTotal n`. -/
noncomputable def dressAlgebra (n : ℕ) :
    letI := dressRing n
    Algebra (ZMod 2) (DressTotal n) := by
  letI := dressRing n
  exact Algebra.ofModule
    (fun r x y => by change dressMul n (r • x) y = r • dressMul n x y; rw [map_smul, LinearMap.smul_apply])
    (fun r x y => by change dressMul n x (r • y) = r • dressMul n x y; rw [map_smul])

/-- Horizontal differential `dh : DressTotal n →ₗ[ZMod 2] DressTotal n`. -/
noncomputable def dressDh (n : ℕ) : DressTotal n →ₗ[ZMod 2] DressTotal n :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) _ fun pq =>
    (dressOf n (pq.1 + 1) pq.2).comp (simpCoboundary (dressRowSimpSet n pq.2) pq.1)

/-- Vertical differential `dv : DressTotal n →ₗ[ZMod 2] DressTotal n`. -/
noncomputable def dressDv (n : ℕ) : DressTotal n →ₗ[ZMod 2] DressTotal n :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) _ fun pq =>
    (dressOf n pq.1 (pq.2 + 1)).comp (simpCoboundary (dressColSimpSet n pq.1) pq.2)

lemma dressDh_of (n p q : ℕ) (f : DressCochain n p q) :
    dressDh n (dressOf n p q f) = dressOf n (p + 1) q (simpCoboundary (dressRowSimpSet n q) p f) := by
  simp only [dressDh, dressOf, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl

lemma dressDv_of (n p q : ℕ) (f : DressCochain n p q) :
    dressDv n (dressOf n p q f) = dressOf n p (q + 1) (simpCoboundary (dressColSimpSet n p) q f) := by
  simp only [dressDv, dressOf, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl

/-- The Dress bisimplicial bigraded DGA for `emCoboundaryMap n`. -/
noncomputable def dressDGA (n : ℕ) : BigradedDGA where
  T := DressTotal n
  ring := dressRing n
  alg := dressAlgebra n
  piece := dressPiece n
  decomp := dressDecomp n
  one_mem := ⟨fun _ => 1, rfl⟩
  mul_mem := by
    intro p₁ q₁ p₂ q₂ x y hx hy
    rcases hx with ⟨f, rfl⟩; rcases hy with ⟨g, rfl⟩
    exact ⟨dressCup n p₁ q₁ p₂ q₂ f g, (dressMul_of n p₁ q₁ p₂ q₂ f g).symm⟩
  dh := dressDh n
  dv := dressDv n
  dh_mem := by
    intro p q x hx; rcases hx with ⟨f, rfl⟩
    exact ⟨simpCoboundary (dressRowSimpSet n q) p f, (dressDh_of n p q f).symm⟩
  dv_mem := by
    intro p q x hx; rcases hx with ⟨f, rfl⟩
    exact ⟨simpCoboundary (dressColSimpSet n p) q f, (dressDv_of n p q f).symm⟩
  dh_sq x := by
    induction x using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | H_basic pq f =>
      change dressDh n (dressDh n (dressOf n pq.1 pq.2 f)) = 0
      rw [dressDh_of, dressDh_of]
      have h0 : simpCoboundary (dressRowSimpSet n pq.2) (pq.1 + 1)
          (simpCoboundary (dressRowSimpSet n pq.2) pq.1 f) = 0 := by
        change ((simpCoboundary (dressRowSimpSet n pq.2) (pq.1 + 1)).comp
          (simpCoboundary (dressRowSimpSet n pq.2) pq.1)) f = 0
        rw [simpCoboundary_comp_simpCoboundary]; rfl
      rw [h0, map_zero]
  dv_sq x := by
    induction x using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | H_basic pq f =>
      change dressDv n (dressDv n (dressOf n pq.1 pq.2 f)) = 0
      rw [dressDv_of, dressDv_of]
      have h0 : simpCoboundary (dressColSimpSet n pq.1) (pq.2 + 1)
          (simpCoboundary (dressColSimpSet n pq.1) pq.2 f) = 0 := by
        change ((simpCoboundary (dressColSimpSet n pq.1) (pq.2 + 1)).comp
          (simpCoboundary (dressColSimpSet n pq.1) pq.2)) f = 0
        rw [simpCoboundary_comp_simpCoboundary]; rfl
      rw [h0, map_zero]
  dh_dv x := by
    induction x using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | H_basic pq f =>
      change dressDh n (dressDv n (dressOf n pq.1 pq.2 f)) =
        dressDv n (dressDh n (dressOf n pq.1 pq.2 f))
      rw [dressDv_of, dressDh_of, dressDh_of, dressDv_of]
      congr 1; ext x
      change ∑ i : Fin (pq.1 + 2), ∑ j : Fin (pq.2 + 2),
          f (dressMapV (SimplexCategory.δ j) (dressMapH (SimplexCategory.δ i) x)) =
        ∑ j : Fin (pq.2 + 2), ∑ i : Fin (pq.1 + 2),
          f (dressMapH (SimplexCategory.δ i) (dressMapV (SimplexCategory.δ j) x))
      rw [Finset.sum_comm]
      rfl
  dh_leibniz x y := by
    induction x using DirectSum.induction_on with
    | H_zero =>
      change dressDh n (dressMul n 0 y) = dressMul n (dressDh n 0) y + dressMul n 0 (dressDh n y)
      simp
    | H_plus x₁ x₂ hx₁ hx₂ =>
      change dressDh n (dressMul n (x₁ + x₂) y) =
        dressMul n (dressDh n (x₁ + x₂)) y + dressMul n (x₁ + x₂) (dressDh n y)
      simp only [map_add, LinearMap.add_apply]
      have h1 : dressDh n (dressMul n x₁ y) = dressMul n (dressDh n x₁) y + dressMul n x₁ (dressDh n y) := hx₁
      have h2 : dressDh n (dressMul n x₂ y) = dressMul n (dressDh n x₂) y + dressMul n x₂ (dressDh n y) := hx₂
      rw [h1, h2]; abel
    | H_basic pq₁ f =>
      induction y using DirectSum.induction_on with
      | H_zero =>
        change dressDh n (dressMul n _ 0) = dressMul n _ 0 + dressMul n _ (dressDh n 0)
        simp
      | H_plus y₁ y₂ hy₁ hy₂ =>
        change dressDh n (dressMul n (dressOf n pq₁.1 pq₁.2 f) (y₁ + y₂)) =
          dressMul n (dressDh n (dressOf n pq₁.1 pq₁.2 f)) (y₁ + y₂) +
          dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDh n (y₁ + y₂))
        simp only [map_add]
        have h1 : dressDh n (dressMul n (dressOf n pq₁.1 pq₁.2 f) y₁) =
            dressMul n (dressDh n (dressOf n pq₁.1 pq₁.2 f)) y₁ +
            dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDh n y₁) := hy₁
        have h2 : dressDh n (dressMul n (dressOf n pq₁.1 pq₁.2 f) y₂) =
            dressMul n (dressDh n (dressOf n pq₁.1 pq₁.2 f)) y₂ +
            dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDh n y₂) := hy₂
        rw [h1, h2]; abel
      | H_basic pq₂ g =>
        change dressDh n (dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressOf n pq₂.1 pq₂.2 g)) =
          dressMul n (dressDh n (dressOf n pq₁.1 pq₁.2 f)) (dressOf n pq₂.1 pq₂.2 g) +
          dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDh n (dressOf n pq₂.1 pq₂.2 g))
        rw [dressMul_of, dressDh_of, dressDh_of, dressDh_of, dressMul_of, dressMul_of]
        let f' : SimpCochain (dressRowSimpSet n (pq₁.2 + pq₂.2)) pq₁.1 :=
          fun x => f (dressMapV (frontSimplexHom pq₁.2 pq₂.2) x)
        let g' : SimpCochain (dressRowSimpSet n (pq₁.2 + pq₂.2)) pq₂.1 :=
          fun x => g (dressMapV (backSimplexHom pq₁.2 pq₂.2) x)
        have hcup : dressCup n pq₁.1 pq₁.2 pq₂.1 pq₂.2 f g =
            simpCupCochain (dressRowSimpSet n (pq₁.2 + pq₂.2)) pq₁.1 pq₂.1 f' g' := rfl
        have hleib := simpCoboundary_simpCupCochain
          (dressRowSimpSet n (pq₁.2 + pq₂.2)) pq₁.1 pq₂.1 f' g'
        rw [hcup, hleib, map_add]
        congr 1
        refine (dressOf_eq_of_eq (by omega : (pq₁.1 + 1) + pq₂.1 = pq₁.1 + (pq₂.1 + 1)) rfl _ _ ?_).symm
        intro x
        simp only [eqToHom_refl, dressMapV_id]
        rfl
  dv_leibniz x y := by
    induction x using DirectSum.induction_on with
    | H_zero =>
      change dressDv n (dressMul n 0 y) = dressMul n (dressDv n 0) y + dressMul n 0 (dressDv n y)
      simp
    | H_plus x₁ x₂ hx₁ hx₂ =>
      change dressDv n (dressMul n (x₁ + x₂) y) =
        dressMul n (dressDv n (x₁ + x₂)) y + dressMul n (x₁ + x₂) (dressDv n y)
      simp only [map_add, LinearMap.add_apply]
      have h1 : dressDv n (dressMul n x₁ y) = dressMul n (dressDv n x₁) y + dressMul n x₁ (dressDv n y) := hx₁
      have h2 : dressDv n (dressMul n x₂ y) = dressMul n (dressDv n x₂) y + dressMul n x₂ (dressDv n y) := hx₂
      rw [h1, h2]; abel
    | H_basic pq₁ f =>
      induction y using DirectSum.induction_on with
      | H_zero =>
        change dressDv n (dressMul n _ 0) = dressMul n _ 0 + dressMul n _ (dressDv n 0)
        simp
      | H_plus y₁ y₂ hy₁ hy₂ =>
        change dressDv n (dressMul n (dressOf n pq₁.1 pq₁.2 f) (y₁ + y₂)) =
          dressMul n (dressDv n (dressOf n pq₁.1 pq₁.2 f)) (y₁ + y₂) +
          dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDv n (y₁ + y₂))
        simp only [map_add]
        have h1 : dressDv n (dressMul n (dressOf n pq₁.1 pq₁.2 f) y₁) =
            dressMul n (dressDv n (dressOf n pq₁.1 pq₁.2 f)) y₁ +
            dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDv n y₁) := hy₁
        have h2 : dressDv n (dressMul n (dressOf n pq₁.1 pq₁.2 f) y₂) =
            dressMul n (dressDv n (dressOf n pq₁.1 pq₁.2 f)) y₂ +
            dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDv n y₂) := hy₂
        rw [h1, h2]; abel
      | H_basic pq₂ g =>
        change dressDv n (dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressOf n pq₂.1 pq₂.2 g)) =
          dressMul n (dressDv n (dressOf n pq₁.1 pq₁.2 f)) (dressOf n pq₂.1 pq₂.2 g) +
          dressMul n (dressOf n pq₁.1 pq₁.2 f) (dressDv n (dressOf n pq₂.1 pq₂.2 g))
        rw [dressMul_of, dressDv_of, dressDv_of, dressDv_of, dressMul_of, dressMul_of]
        let f' : SimpCochain (dressColSimpSet n (pq₁.1 + pq₂.1)) pq₁.2 :=
          fun x => f (dressMapH (frontSimplexHom pq₁.1 pq₂.1) x)
        let g' : SimpCochain (dressColSimpSet n (pq₁.1 + pq₂.1)) pq₂.2 :=
          fun x => g (dressMapH (backSimplexHom pq₁.1 pq₂.1) x)
        have hcup : dressCup n pq₁.1 pq₁.2 pq₂.1 pq₂.2 f g =
            simpCupCochain (dressColSimpSet n (pq₁.1 + pq₂.1)) pq₁.2 pq₂.2 f' g' := rfl
        have hleib := simpCoboundary_simpCupCochain
          (dressColSimpSet n (pq₁.1 + pq₂.1)) pq₁.2 pq₂.2 f' g'
        rw [hcup, hleib, map_add]
        congr 1
        refine (dressOf_eq_of_eq rfl (by omega : (pq₁.2 + 1) + pq₂.2 = pq₁.2 + (pq₂.2 + 1)) _ _ ?_).symm
        intro x
        simp only [eqToHom_refl, dressMapH_id]
        rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

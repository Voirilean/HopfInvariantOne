import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.BigradedDGA

/-!
# Spectral Sequence Pages as Bigraded Associative Algebras

Defines `Z r p q`, `B r p q`, `Epq r p q`, `E r`, the direct-sum decomposition
`E_decomp r`, and the associative `ZMod 2`-algebra structure `(ringE r, algebraE r)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

open scoped DirectSum Classical

namespace BigradedDGA

variable (D : BigradedDGA)

/-- `r`-cocycles in bidegree `(p, q)`. -/
def Z (r p q : ℕ) : Submodule (ZMod 2) D.T :=
  (D.F p ⊓ D.totPiece (p + q)) ⊓ (D.F (p + r)).comap D.d

/-- `r`-coboundaries in bidegree `(p, q)`. -/
def B (r p q : ℕ) : Submodule (ZMod 2) D.T :=
  (D.Z r p q ⊓ D.F (p + 1)) ⊔ (D.Z r p q ⊓ (D.F (p + 1 - r)).map D.d)

lemma B_le_Z (r p q : ℕ) : D.B r p q ≤ D.Z r p q :=
  sup_le inf_le_left inf_le_left

/-- The `(p, q)` bidegree piece of the `r`-th page. -/
abbrev Epq (r p q : ℕ) : Type :=
  D.Z r p q ⧸ (D.B r p q).comap (D.Z r p q).subtype

/-- The `r`-th page as a direct sum over `ℕ × ℕ`. -/
abbrev E (r : ℕ) : Type :=
  ⨁ pq : ℕ × ℕ, D.Epq r pq.1 pq.2

/-- Inclusion of `Epq r p q` into `E r`. -/
noncomputable def ofEpq (r p q : ℕ) : D.Epq r p q →ₗ[ZMod 2] D.E r :=
  DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun pq => D.Epq r pq.1 pq.2) (p, q)

/-- Quotient projection `Z r p q →ₗ[ZMod 2] Epq r p q`. -/
def mkEpq (r p q : ℕ) : D.Z r p q →ₗ[ZMod 2] D.Epq r p q :=
  Submodule.mkQ _

/-- Homogeneous `(p, q)` piece of `E r`. -/
noncomputable def E_piece (r p q : ℕ) : Submodule (ZMod 2) (D.E r) :=
  LinearMap.range (D.ofEpq r p q)

private noncomputable def decomposeE (r : ℕ) :
    D.E r →ₗ[ZMod 2] ⨁ pq : ℕ × ℕ, D.E_piece r pq.1 pq.2 :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (⨁ pq : ℕ × ℕ, D.E_piece r pq.1 pq.2) fun pq =>
    (DirectSum.lof (ZMod 2) (ℕ × ℕ) (fun i => D.E_piece r i.1 i.2) pq).comp
      ({ toFun := fun v => ⟨D.ofEpq r pq.1 pq.2 v, v, rfl⟩
         map_add' := fun u v => Subtype.ext (map_add _ u v)
         map_smul' := fun c v => Subtype.ext (map_smul _ c v) } :
        D.Epq r pq.1 pq.2 →ₗ[ZMod 2] D.E_piece r pq.1 pq.2)

private lemma decomposeE_of (r : ℕ) (pq : ℕ × ℕ) (v : D.Epq r pq.1 pq.2) :
    D.decomposeE r (DirectSum.of (fun i : ℕ × ℕ => D.Epq r i.1 i.2) pq v) =
      DirectSum.of (fun i : ℕ × ℕ => D.E_piece r i.1 i.2) pq
        ⟨D.ofEpq r pq.1 pq.2 v, v, rfl⟩ := by
  exact DirectSum.toModule_lof (R := ZMod 2) (ι := ℕ × ℕ)
    (M := fun i : ℕ × ℕ => D.Epq r i.1 i.2) pq v

/-- `DirectSum.Decomposition` of `E r` by `E_piece r`. -/
noncomputable def E_decomp (r : ℕ) :
    DirectSum.Decomposition (fun pq : ℕ × ℕ => D.E_piece r pq.1 pq.2) where
  decompose' := D.decomposeE r
  left_inv x := by
    induction x using DirectSum.induction_on with
    | H_zero => simp only [map_zero]
    | H_basic pq v =>
      rw [D.decomposeE_of r pq v, DirectSum.coeAddMonoidHom_of]
      rfl
    | H_plus x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | H_zero => simp only [map_zero]
    | H_basic pq v =>
      rcases v with ⟨_, ⟨w, rfl⟩⟩
      rw [DirectSum.coeAddMonoidHom_of]
      exact D.decomposeE_of r pq w
    | H_plus x y hx hy => rw [map_add, map_add, hx, hy]

lemma Z_mul_Z {r p₁ q₁ p₂ q₂ : ℕ} {x y : D.T}
    (hx : x ∈ D.Z r p₁ q₁) (hy : y ∈ D.Z r p₂ q₂) :
    x * y ∈ D.Z r (p₁ + p₂) (q₁ + q₂) := by
  refine ⟨⟨D.F_mul_F hx.1.1 hy.1.1, ?_⟩, ?_⟩
  · have h := D.totPiece_mul_totPiece hx.1.2 hy.1.2
    have heq : p₁ + q₁ + (p₂ + q₂) = p₁ + p₂ + (q₁ + q₂) := by omega
    rwa [heq] at h
  · show D.d (x * y) ∈ D.F (p₁ + p₂ + r)
    rw [D.d_leibniz]
    refine Submodule.add_mem _ ?_ ?_
    · exact D.F_antitone (by omega) (D.F_mul_F hx.2 hy.1.1)
    · exact D.F_antitone (by omega) (D.F_mul_F hx.1.1 hy.2)

private lemma mul_coboundary_helper {r p₁ q₁ p₂ q₂ : ℕ} {a b c : D.T}
    (haZ : a ∈ D.Z r (p₁ + p₂) (q₁ + q₂))
    (hrel : a = D.d b + c)
    (hbF : b ∈ D.F (p₁ + p₂ + 1 - r))
    (hcF : c ∈ D.F (p₁ + p₂ + 1)) :
    a ∈ D.B r (p₁ + p₂) (q₁ + q₂) := by
  have hm : a = D.totProj (p₁ + p₂ + (q₁ + q₂)) (D.d b) +
      D.totProj (p₁ + p₂ + (q₁ + q₂)) c := by
    have h1 := D.totProj_of_mem haZ.1.2
    rw [← h1, hrel, map_add]
  have hterm1 : D.totProj (p₁ + p₂ + (q₁ + q₂)) (D.d b) ∈
      D.Z r (p₁ + p₂) (q₁ + q₂) ⊓ (D.F (p₁ + p₂ + 1 - r)).map D.d := by
    generalize hmeq : p₁ + p₂ + (q₁ + q₂) = m
    cases m with
    | zero =>
      rw [D.comp_d_zero_of_zero]; exact Submodule.zero_mem _
    | succ m' =>
      rw [← D.d_totProj m' b]
      have hwF : D.totProj m' b ∈ D.F (p₁ + p₂ + 1 - r) := D.totProj_mem_F hbF
      have hdwF : D.d (D.totProj m' b) ∈ D.F (p₁ + p₂) := by
        have hcF' : D.totProj (m' + 1) c ∈ D.F (p₁ + p₂ + 1) := D.totProj_mem_F hcF
        have h2 : D.d (D.totProj m' b) = a + D.totProj (m' + 1) c := by
          rw [D.d_totProj, ← hmeq, hm,
            add_assoc (D.totProj (p₁ + p₂ + (q₁ + q₂)) (D.d b)),
            D.add_self_eq_zero, add_zero]
        rw [h2]
        exact Submodule.add_mem _ haZ.1.1 (D.F_antitone (by omega) hcF')
      have hdwT : D.d (D.totProj m' b) ∈ D.totPiece (p₁ + p₂ + (q₁ + q₂)) := by
        rw [hmeq]; exact D.d_mem_totPiece (D.totProj_mem m' b)
      refine ⟨⟨⟨hdwF, hdwT⟩, ?_⟩, ⟨D.totProj m' b, hwF, rfl⟩⟩
      show D.d (D.d _) ∈ D.F _; rw [D.d_sq]; exact Submodule.zero_mem _
  have hterm2 : D.totProj (p₁ + p₂ + (q₁ + q₂)) c ∈
      D.Z r (p₁ + p₂) (q₁ + q₂) ⊓ D.F (p₁ + p₂ + 1) := by
    have h1 : D.totProj (p₁ + p₂ + (q₁ + q₂)) c =
        a + D.totProj (p₁ + p₂ + (q₁ + q₂)) (D.d b) := by
      rw [hm, add_comm (D.totProj _ (D.d b)),
        add_assoc (D.totProj (p₁ + p₂ + (q₁ + q₂)) c),
        D.add_self_eq_zero, add_zero]
    refine ⟨?_, D.totProj_mem_F hcF⟩
    rw [h1]; exact Submodule.add_mem _ haZ hterm1.1
  rw [hm]
  exact Submodule.add_mem _ (Submodule.mem_sup_right hterm1) (Submodule.mem_sup_left hterm2)

lemma B_mul_Z {r p₁ q₁ p₂ q₂ : ℕ} {x y : D.T}
    (hx : x ∈ D.B r p₁ q₁) (hy : y ∈ D.Z r p₂ q₂) :
    x * y ∈ D.B r (p₁ + p₂) (q₁ + q₂) := by
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [add_mul]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left
      ⟨D.Z_mul_Z hu.1 hy, D.F_antitone (by omega) (D.F_mul_F hu.2 hy.1.1)⟩
  · rcases hv.2 with ⟨z, hzF, rfl⟩
    refine D.mul_coboundary_helper (D.Z_mul_Z hv.1 hy) ?_
      (D.F_antitone (by omega) (D.F_mul_F hzF hy.1.1))
      (D.F_antitone (by omega) (D.F_mul_F hzF hy.2))
    rw [D.d_leibniz, add_assoc (D.d z * y), D.add_self_eq_zero, add_zero]

lemma Z_mul_B {r p₁ q₁ p₂ q₂ : ℕ} {x y : D.T}
    (hx : x ∈ D.Z r p₁ q₁) (hy : y ∈ D.B r p₂ q₂) :
    x * y ∈ D.B r (p₁ + p₂) (q₁ + q₂) := by
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [mul_add]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left
      ⟨D.Z_mul_Z hx hu.1, D.F_antitone (by omega) (D.F_mul_F hx.1.1 hu.2)⟩
  · rcases hv.2 with ⟨z, hzF, rfl⟩
    refine D.mul_coboundary_helper (D.Z_mul_Z hx hv.1) ?_
      (D.F_antitone (by omega) (D.F_mul_F hx.1.1 hzF))
      (D.F_antitone (by omega) (D.F_mul_F hx.2 hzF))
    rw [D.d_leibniz, add_comm (D.d x * z), add_assoc (x * D.d z), D.add_self_eq_zero, add_zero]

private def mulEpqLeft (r p₁ q₁ p₂ q₂ : ℕ) (x : D.Z r p₁ q₁) :
    D.Epq r p₂ q₂ →ₗ[ZMod 2] D.Epq r (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ ((D.B r p₂ q₂).comap (D.Z r p₂ q₂).subtype)
    { toFun := fun z => D.mkEpq r (p₁ + p₂) (q₁ + q₂) ⟨x.1 * z.1, D.Z_mul_Z x.2 z.2⟩
      map_add' := fun z₁ z₂ => by
        dsimp only
        rw [← map_add]; congr 1; exact Subtype.ext (mul_add x.1 z₁.1 z₂.1)
      map_smul' := fun c z => by
        dsimp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; exact Subtype.ext (mul_smul_comm c x.1 z.1) }
    (fun z hz => by
      change D.mkEpq r (p₁ + p₂) (q₁ + q₂) ⟨x.1 * z.1, _⟩ = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (D.Z_mul_B x.2 hz))

/-- Bilinear multiplication on `Epq`. -/
def mulEpq (r p₁ q₁ p₂ q₂ : ℕ) :
    D.Epq r p₁ q₁ →ₗ[ZMod 2] D.Epq r p₂ q₂ →ₗ[ZMod 2] D.Epq r (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ ((D.B r p₁ q₁).comap (D.Z r p₁ q₁).subtype)
    { toFun := fun x => D.mulEpqLeft r p₁ q₁ p₂ q₂ x
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        induction y using Submodule.Quotient.induction_on with
        | _ z =>
          change D.mkEpq r _ _ ⟨(x₁.1 + x₂.1) * z.1, _⟩ =
            D.mkEpq r _ _ ⟨x₁.1 * z.1, _⟩ + D.mkEpq r _ _ ⟨x₂.1 * z.1, _⟩
          rw [← map_add]; congr 1; exact Subtype.ext (add_mul x₁.1 x₂.1 z.1)
      map_smul' := fun c x => by
        apply LinearMap.ext; intro y
        induction y using Submodule.Quotient.induction_on with
        | _ z =>
          change D.mkEpq r _ _ ⟨(c • x.1) * z.1, _⟩ = c • D.mkEpq r _ _ ⟨x.1 * z.1, _⟩
          rw [← map_smul]; congr 1; exact Subtype.ext (smul_mul_assoc c x.1 z.1) }
    (fun x hx => by
      apply LinearMap.ext; intro y
      induction y using Submodule.Quotient.induction_on with
      | _ z =>
        change D.mkEpq r (p₁ + p₂) (q₁ + q₂) ⟨x.1 * z.1, _⟩ = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (D.B_mul_Z hx z.2))

/-- Bilinear multiplication on `E r`. -/
noncomputable def mulE (r : ℕ) : D.E r →ₗ[ZMod 2] D.E r →ₗ[ZMod 2] D.E r :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (D.E r →ₗ[ZMod 2] D.E r) fun pq₁ =>
    { toFun := fun v₁ =>
        DirectSum.toModule (ZMod 2) (ℕ × ℕ) (D.E r) (fun pq₂ =>
          (D.ofEpq r (pq₁.1 + pq₂.1) (pq₁.2 + pq₂.2)).comp
            (D.mulEpq r pq₁.1 pq₁.2 pq₂.1 pq₂.2 v₁))
      map_add' := fun u v => by
        apply DirectSum.linearMap_ext; intro pq₂; ext w; simp [map_add]
      map_smul' := fun c v => by
        apply DirectSum.linearMap_ext; intro pq₂; ext w; simp [map_smul] }

lemma one_mem_Z (r : ℕ) : (1 : D.T) ∈ D.Z r 0 0 := by
  refine ⟨⟨D.piece_le_F 0 0 D.one_mem, D.piece_le_totPiece 0 0 D.one_mem⟩, ?_⟩
  have hd1 : D.d (1 : D.T) = 0 := by
    have h := D.d_leibniz (1 : D.T) 1
    rw [mul_one (1 : D.T), mul_one (D.d 1), one_mul (D.d 1), D.add_self_eq_zero] at h
    exact h
  show D.d 1 ∈ D.F (0 + r)
  rw [hd1]; exact Submodule.zero_mem _

/-- Multiplicative unit `1 ∈ E r`. -/
noncomputable def oneE (r : ℕ) : D.E r :=
  D.ofEpq r 0 0 (D.mkEpq r 0 0 ⟨1, D.one_mem_Z r⟩)

lemma mulE_of_mk (r p₁ q₁ p₂ q₂ : ℕ) (x : D.Z r p₁ q₁) (y : D.Z r p₂ q₂) :
    D.mulE r (D.ofEpq r p₁ q₁ (D.mkEpq r p₁ q₁ x)) (D.ofEpq r p₂ q₂ (D.mkEpq r p₂ q₂ y)) =
      D.ofEpq r (p₁ + p₂) (q₁ + q₂)
        (D.mkEpq r (p₁ + p₂) (q₁ + q₂) ⟨x.1 * y.1, D.Z_mul_Z x.2 y.2⟩) := by
  simp [mulE, ofEpq, mulEpq, mulEpqLeft, mkEpq]

lemma ofEpq_mkEpq_cast {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : D.Z r p₁ q₁) (y : D.Z r p₂ q₂) (hxy : x.1 = y.1) :
    D.ofEpq r p₁ q₁ (D.mkEpq r p₁ q₁ x) = D.ofEpq r p₂ q₂ (D.mkEpq r p₂ q₂ y) := by
  subst hp; subst hq; congr 2; exact Subtype.ext hxy

lemma oneE_mulE (r : ℕ) (x : D.E r) : D.mulE r (D.oneE r) x = x := by
  induction x using DirectSum.induction_on with
  | H_zero => exact map_zero _
  | H_basic pq v =>
    induction v using Submodule.Quotient.induction_on with
    | _ z =>
      change D.mulE r (D.oneE r) (D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 z)) = _
      unfold oneE
      rw [D.mulE_of_mk]
      exact D.ofEpq_mkEpq_cast (Nat.zero_add pq.1) (Nat.zero_add pq.2) _ _ (one_mul z.1)
  | H_plus x y hx hy => rw [map_add, hx, hy]

lemma mulE_oneE (r : ℕ) (x : D.E r) : D.mulE r x (D.oneE r) = x := by
  induction x using DirectSum.induction_on with
  | H_zero => rw [map_zero, LinearMap.zero_apply]
  | H_basic pq v =>
    induction v using Submodule.Quotient.induction_on with
    | _ z =>
      change D.mulE r (D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 z)) (D.oneE r) = _
      unfold oneE
      rw [D.mulE_of_mk]
      exact D.ofEpq_mkEpq_cast (Nat.add_zero pq.1) (Nat.add_zero pq.2) _ _ (mul_one z.1)
  | H_plus x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]

lemma mulE_assoc (r : ℕ) (x y z : D.E r) :
    D.mulE r (D.mulE r x y) z = D.mulE r x (D.mulE r y z) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | H_basic pq₁ v₁ =>
    induction y using DirectSum.induction_on with
    | H_zero => simp
    | H_plus y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | H_basic pq₂ v₂ =>
      induction z using DirectSum.induction_on with
      | H_zero => simp
      | H_plus z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | H_basic pq₃ v₃ =>
        induction v₁ using Submodule.Quotient.induction_on with
        | _ a =>
          induction v₂ using Submodule.Quotient.induction_on with
          | _ b =>
            induction v₃ using Submodule.Quotient.induction_on with
            | _ c =>
              change D.mulE r (D.mulE r (D.ofEpq r pq₁.1 pq₁.2 (D.mkEpq r pq₁.1 pq₁.2 a))
                (D.ofEpq r pq₂.1 pq₂.2 (D.mkEpq r pq₂.1 pq₂.2 b)))
                (D.ofEpq r pq₃.1 pq₃.2 (D.mkEpq r pq₃.1 pq₃.2 c)) =
                D.mulE r (D.ofEpq r pq₁.1 pq₁.2 (D.mkEpq r pq₁.1 pq₁.2 a))
                (D.mulE r (D.ofEpq r pq₂.1 pq₂.2 (D.mkEpq r pq₂.1 pq₂.2 b))
                (D.ofEpq r pq₃.1 pq₃.2 (D.mkEpq r pq₃.1 pq₃.2 c)))
              rw [D.mulE_of_mk, D.mulE_of_mk, D.mulE_of_mk, D.mulE_of_mk]
              exact D.ofEpq_mkEpq_cast (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
                _ _ (mul_assoc a.1 b.1 c.1)

/-- Associative `Ring` instance on `E r`. -/
noncomputable def ringE (r : ℕ) : Ring (D.E r) :=
  { (inferInstance : AddCommGroup (D.E r)) with
    mul := fun x y => D.mulE r x y
    one := D.oneE r
    mul_assoc := D.mulE_assoc r
    one_mul := D.oneE_mulE r
    mul_one := D.mulE_oneE r
    zero_mul := fun x => by change D.mulE r 0 x = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero (D.mulE r x)
    left_distrib := fun x y z => map_add (D.mulE r x) y z
    right_distrib := fun x y z => by
      change D.mulE r (x + y) z = D.mulE r x z + D.mulE r y z
      rw [map_add, LinearMap.add_apply] }

/-- `ZMod 2`-algebra instance on `E r`. -/
noncomputable def algebraE (r : ℕ) : @Algebra (ZMod 2) (D.E r) _ (D.ringE r).toSemiring :=
  letI : Ring (D.E r) := D.ringE r
  Algebra.ofModule
    (fun c x y => by
      change D.mulE r (c • x) y = c • D.mulE r x y
      rw [map_smul, LinearMap.smul_apply])
    (fun c x y => by
      change D.mulE r x (c • y) = c • D.mulE r x y
      rw [map_smul])

lemma oneE_mem (r : ℕ) : D.oneE r ∈ D.E_piece r 0 0 :=
  ⟨D.mkEpq r 0 0 ⟨1, D.one_mem_Z r⟩, rfl⟩

lemma mulE_mem (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} {x y : D.E r}
    (hx : x ∈ D.E_piece r p₁ q₁) (hy : y ∈ D.E_piece r p₂ q₂) :
    D.mulE r x y ∈ D.E_piece r (p₁ + p₂) (q₁ + q₂) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  refine ⟨D.mulEpq r p₁ q₁ p₂ q₂ u v, ?_⟩
  simp [mulE, ofEpq]

end BigradedDGA

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

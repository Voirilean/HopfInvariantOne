import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.Acyclic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.E2

/-!
# Serre Spectral Sequence for the Contractible Path–Loop Fibration of `K(ℤ₂, n + 1)`

Assembles the Dress bisimplicial DGA spectral sequence into `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)`
for every `n ≥ 1`, proving `EMPathLoopSerreSS`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Basic

open scoped DirectSum Classical TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

/-- Page index mapping: pages `0` and `1` are padded with `E_2` (with zero differential and
identity transition), while pages `r ≥ 2` are the Dress spectral sequence pages `(dressDGA n).E r`. -/
private def pageIdx : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | k + 2 => k + 2

/-- Commutative ring structure on `(dressDGA n).E (pageIdx r)` for `n ≥ 1`. -/
private noncomputable def dressCommRing (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    CommRing ((dressDGA n).E (pageIdx r)) :=
  { (dressDGA n).ringE (pageIdx r) with
    mul_comm := by
      cases r with
      | zero => exact dressDGA_E2_mul_comm n hn
      | succ r' =>
        cases r' with
        | zero => exact dressDGA_E2_mul_comm n hn
        | succ k => exact (dressDGA n).mulE_comm_of_e2_comm (dressDGA_E2_mul_comm n hn) k }

/-- `Algebra (ZMod 2)` structure on `(dressDGA n).E (pageIdx r)` compatible with `dressCommRing`. -/
private noncomputable def dressAlg (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    letI := dressCommRing n hn r
    Algebra (ZMod 2) ((dressDGA n).E (pageIdx r)) := by
  letI := dressCommRing n hn r
  exact (dressDGA n).algebraE (pageIdx r)

/-- Differential on page `r`: zero for `r < 2` and `(dressDGA n).dE r` for `r ≥ 2`. -/
private noncomputable def dressDiff (n : ℕ) (hn : 1 ≤ n) :
    ∀ r : ℕ, letI := dressCommRing n hn r; letI := dressAlg n hn r;
      (dressDGA n).E (pageIdx r) →ₗ[ZMod 2] (dressDGA n).E (pageIdx r)
  | 0 => 0
  | 1 => 0
  | k + 2 => (dressDGA n).dE (k + 2)

/-- Transition map `ker(d_r) → E_{r+1}`: `Subtype.val` for `r < 2`, `(dressDGA n).nextE r` for `r ≥ 2`. -/
private noncomputable def dressNext (n : ℕ) (hn : 1 ≤ n) :
    ∀ r : ℕ, { x : (dressDGA n).E (pageIdx r) // dressDiff n hn r x = 0 } →
      (dressDGA n).E (pageIdx (r + 1))
  | 0 => Subtype.val
  | 1 => Subtype.val
  | k + 2 => (dressDGA n).nextE (k + 2)

private lemma dressDiff_sq (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (x : (dressDGA n).E (pageIdx r)) :
    dressDiff n hn r (dressDiff n hn r x) = 0 := by
  cases r with
  | zero => rfl
  | succ r' =>
    cases r' with
    | zero => rfl
    | succ k => exact (dressDGA n).dE_sq (k + 2) x

private lemma dressDiff_leibniz (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x y : (dressDGA n).E (pageIdx r)) :
    letI := dressCommRing n hn r
    dressDiff n hn r (x * y) = dressDiff n hn r x * y + x * dressDiff n hn r y := by
  letI := dressCommRing n hn r
  cases r with
  | zero => change (0 : (dressDGA n).E (pageIdx 0)) = 0 * y + x * 0; simp
  | succ r' =>
    cases r' with
    | zero => change (0 : (dressDGA n).E (pageIdx 1)) = 0 * y + x * 0; simp
    | succ k => exact (dressDGA n).dE_leibniz (k + 2) x y

private lemma dressDiff_mem (n : ℕ) (hn : 1 ≤ n) (r p q : ℕ)
    (x : (dressDGA n).E (pageIdx r)) (hx : x ∈ (dressDGA n).E_piece (pageIdx r) p q) :
    if r ≤ q + 1 then
      dressDiff n hn r x ∈ (dressDGA n).E_piece (pageIdx r) (p + r) (q + 1 - r)
    else
      dressDiff n hn r x = 0 := by
  cases r with
  | zero =>
    split_ifs
    · exact Submodule.zero_mem _
    · rfl
  | succ r' =>
    cases r' with
    | zero =>
      split_ifs
      · exact Submodule.zero_mem _
      · rfl
    | succ k => exact (dressDGA n).dE_mem (k + 2) p q hx

private lemma dressNext_add (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x y : { z : (dressDGA n).E (pageIdx r) // dressDiff n hn r z = 0 }) :
    dressNext n hn r ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩ =
      dressNext n hn r x + dressNext n hn r y := by
  cases r with
  | zero => rfl
  | succ r' =>
    cases r' with
    | zero => rfl
    | succ k => exact (dressDGA n).nextE_add (k + 2) x y

private lemma dressNext_one (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    letI := dressCommRing n hn r
    letI := dressCommRing n hn (r + 1)
    ∃ h : dressDiff n hn r 1 = 0, dressNext n hn r ⟨1, h⟩ = 1 := by
  cases r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r' =>
    cases r' with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      have hd1 : (dressDGA n).dE (k + 2) ((dressDGA n).oneE (k + 2)) = 0 := by
        letI := (dressDGA n).ringE (k + 2)
        have h := (dressDGA n).dE_leibniz (k + 2) 1 1
        change (dressDGA n).dE (k + 2) (1 * 1) =
          (dressDGA n).dE (k + 2) 1 * 1 + 1 * (dressDGA n).dE (k + 2) 1 at h
        rw [mul_one, mul_one, one_mul] at h
        have h2 : (dressDGA n).dE (k + 2) 1 + (dressDGA n).dE (k + 2) 1 = 0 := by
          have h0 := congrArg (fun a : ZMod 2 => a • (dressDGA n).dE (k + 2) 1)
            (show (1 : ZMod 2) + 1 = 0 by decide)
          simpa only [add_smul, one_smul, zero_smul] using h0
        rwa [h2] at h
      exact ⟨hd1, (dressDGA n).nextE_one (k + 2)⟩

private lemma dressNext_mul (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x y : { z : (dressDGA n).E (pageIdx r) // dressDiff n hn r z = 0 }) :
    letI := dressCommRing n hn r
    letI := dressCommRing n hn (r + 1)
    ∃ h : dressDiff n hn r (x.1 * y.1) = 0,
      dressNext n hn r ⟨x.1 * y.1, h⟩ = dressNext n hn r x * dressNext n hn r y := by
  cases r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r' =>
    cases r' with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      refine ⟨by
        have hx : (dressDGA n).dE (k + 2) x.1 = 0 := x.2
        have hy : (dressDGA n).dE (k + 2) y.1 = 0 := y.2
        change (dressDGA n).dE (k + 2) ((dressDGA n).mulE (k + 2) x.1 y.1) = 0
        rw [(dressDGA n).dE_leibniz, hx, hy, map_zero, LinearMap.zero_apply, map_zero, add_zero],
        (dressDGA n).nextE_mul (k + 2) x y⟩

private lemma dressNext_mem (n : ℕ) (hn : 1 ≤ n) (r p q : ℕ)
    (x : { z : (dressDGA n).E (pageIdx r) // dressDiff n hn r z = 0 })
    (hx : x.1 ∈ (dressDGA n).E_piece (pageIdx r) p q) :
    dressNext n hn r x ∈ (dressDGA n).E_piece (pageIdx (r + 1)) p q := by
  cases r with
  | zero => exact hx
  | succ r' =>
    cases r' with
    | zero => exact hx
    | succ k => exact (dressDGA n).nextE_mem (k + 2) p q x hx

private lemma dressNext_surj (n : ℕ) (hn : 1 ≤ n) (r p q : ℕ)
    (y : (dressDGA n).E (pageIdx (r + 1)))
    (hy : y ∈ (dressDGA n).E_piece (pageIdx (r + 1)) p q) :
    ∃ x : { z : (dressDGA n).E (pageIdx r) // dressDiff n hn r z = 0 },
      x.1 ∈ (dressDGA n).E_piece (pageIdx r) p q ∧ dressNext n hn r x = y := by
  cases r with
  | zero => exact ⟨⟨y, rfl⟩, hy, rfl⟩
  | succ r' =>
    cases r' with
    | zero => exact ⟨⟨y, rfl⟩, hy, rfl⟩
    | succ k => exact nextE_surj_piece (dressDGA n) (k + 2) p q y hy

private lemma dressNext_ker (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x : { z : (dressDGA n).E (pageIdx r) // dressDiff n hn r z = 0 }) :
    dressNext n hn r x = 0 ↔ ∃ y : (dressDGA n).E (pageIdx r), dressDiff n hn r y = x.1 := by
  cases r with
  | zero => exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, hz⟩ => hz.symm⟩
  | succ r' =>
    cases r' with
    | zero => exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, hz⟩ => hz.symm⟩
    | succ k => exact (dressDGA n).nextE_ker (k + 2) x

private lemma dress_e2_tensor_bijective (n : ℕ) (hn : 1 ≤ n) (p q : ℕ) :
    letI : CommRing ((dressDGA n).E 2) := dressCommRing n hn 2
    letI : Algebra (ZMod 2) ((dressDGA n).E 2) := dressAlg n hn 2
    Function.Bijective
      (TensorProduct.lift
        (LinearMap.mk₂ (ZMod 2)
          (fun (b : SingCohomology (emSpace (n + 1)) p) (f : SingCohomology (emSpace n) q) =>
            (⟨((edgeBaseSimp n p).comp (geomRealUnitCohom (emSimpSet (n + 1)) p)) b *
              ((edgeFiberSimp n q hn).comp (geomRealUnitCohom (emSimpSet n) q)) f, by
              simpa only [add_zero, zero_add] using
                (dressDGA n).mulE_mem 2
                  (edgeBaseSimp_mem n p (geomRealUnitCohom (emSimpSet (n + 1)) p b))
                  (edgeFiberSimp_mem n q hn (geomRealUnitCohom (emSimpSet n) q f))⟩ :
              (dressDGA n).E_piece 2 p q))
          (fun b₁ b₂ f => by ext; simp [map_add, add_mul])
          (fun r b f => by ext; simp [map_smul, smul_mul_assoc])
          (fun b f₁ f₂ => by ext; simp [map_add, mul_add])
          (fun r b f => by ext; simp [map_smul, mul_smul_comm]))) := by
  let eB := geomRealUnitCohomEquiv (emSimpSet (n + 1)) p
  let eF := geomRealUnitCohomEquiv (emSimpSet n) q
  suffices h : Function.Bijective ((e2TensorMapSimp n p q hn).comp (TensorProduct.congr eB eF).toLinearMap) by
    convert h using 1
    exact congrArg DFunLike.coe (TensorProduct.ext' fun b f => rfl)
  exact (e2TensorMapSimp_bijective n p q hn).comp (TensorProduct.congr eB eF).bijective

/-- Construct `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` for `n ≥ 1`. -/
noncomputable def mkEMPathLoopSerreSS (n : ℕ) (hn : 1 ≤ n) :
    ContractibleSerreSS (emSpace (n + 1)) (emSpace n) where
  E r := (dressDGA n).E (pageIdx r)
  ring r := dressCommRing n hn r
  alg r := dressAlg n hn r
  piece r p q := (dressDGA n).E_piece (pageIdx r) p q
  decomp r := (dressDGA n).E_decomp (pageIdx r)
  one_mem r := (dressDGA n).oneE_mem (pageIdx r)
  mul_mem r _ _ _ _ _ _ hx hy := (dressDGA n).mulE_mem (pageIdx r) hx hy
  d r := dressDiff n hn r
  d_sq r x := dressDiff_sq n hn r x
  d_leibniz r x y := dressDiff_leibniz n hn r x y
  d_mem r p q x hx := dressDiff_mem n hn r p q x hx
  next r := dressNext n hn r
  next_add r x y := dressNext_add n hn r x y
  next_one r := dressNext_one n hn r
  next_mul r x y := dressNext_mul n hn r x y
  next_mem r p q x hx := dressNext_mem n hn r p q x hx
  next_surj r p q y hy := dressNext_surj n hn r p q y hy
  next_ker r x := dressNext_ker n hn r x
  edgeBase p := (edgeBaseSimp n p).comp (geomRealUnitCohom (emSimpSet (n + 1)) p)
  edgeBase_mem p b := edgeBaseSimp_mem n p (geomRealUnitCohom (emSimpSet (n + 1)) p b)
  edgeBase_one := by
    change edgeBaseSimp n 0 (geomRealUnitCohom (emSimpSet (n + 1)) 0 (cohomologyOne (GeomReal (emSimpSet (n + 1))))) = _
    rw [geomRealUnitCohom_cohomologyOne]
    exact edgeBaseSimp_one n
  edgeBase_mul p₁ p₂ b₁ b₂ := by
    change edgeBaseSimp n (p₁ + p₂) (geomRealUnitCohom (emSimpSet (n + 1)) (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂)) = _
    rw [geomRealUnitCohom_cupProduct]
    exact edgeBaseSimp_mul n p₁ p₂ _ _
  edgeFiber q := (edgeFiberSimp n q hn).comp (geomRealUnitCohom (emSimpSet n) q)
  edgeFiber_mem q f := edgeFiberSimp_mem n q hn (geomRealUnitCohom (emSimpSet n) q f)
  edgeFiber_one := by
    change edgeFiberSimp n 0 hn (geomRealUnitCohom (emSimpSet n) 0 (cohomologyOne (GeomReal (emSimpSet n)))) = _
    rw [geomRealUnitCohom_cohomologyOne]
    exact edgeFiberSimp_one n hn
  edgeFiber_mul q₁ q₂ f₁ f₂ := by
    change edgeFiberSimp n (q₁ + q₂) hn (geomRealUnitCohom (emSimpSet n) (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂)) = _
    rw [geomRealUnitCohom_cupProduct]
    exact edgeFiberSimp_mul n q₁ q₂ hn _ _
  e2_tensor_bijective p q := dress_e2_tensor_bijective n hn p q
  abutment_vanish p q hpq x hx :=
    (dressDGA n).abutment_vanish_of_tot_acyclic
      (fun m hm y hym hdy => dressDGA_tot_acyclic n hm hym hdy) p q hpq x hx

/-- Serre spectral sequence for the contractible path–loop fibration of `K(ℤ₂, n + 1)` (`n ≥ 1`). -/
theorem emPathLoopSerreSS : EMPathLoopSerreSS :=
  fun n hn => ⟨mkEMPathLoopSerreSS n hn⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Basic

import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

/-!
# The 8 fixed cycles in `C_0''` and all basis decomposition identities

Defines the 8 fixed homogeneous cycles `wVec : Fin 8 → Fin 6 → SteenrodAlgebra` at degrees
`NVec = (2, 4, 8, 9, 10, 10, 12, 16)`, proves `hw_deg` and `hw_cyc`, and verifies the
universal master decomposition in `C_0''`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Cycles

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

/-- Internal degrees of the 8 fixed cycles in `C_0''`. -/
def NVec : Fin 8 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 10
  | ⟨5, _⟩ => 10
  | ⟨6, _⟩ => 12
  | ⟨7, _⟩ => 16

/-- The 8 fixed homogeneous cycles in `C_0''`. -/
def wVec : Fin 8 → Fin 6 → SteenrodAlgebra
  | ⟨0, _⟩, ⟨0, _⟩ => Sq 1
  | ⟨1, _⟩, ⟨0, _⟩ => Sq 3
  | ⟨1, _⟩, ⟨1, _⟩ => Sq 2
  | ⟨2, _⟩, ⟨0, _⟩ => Sq 7
  | ⟨2, _⟩, ⟨1, _⟩ => Sq 6
  | ⟨2, _⟩, ⟨2, _⟩ => Sq 4
  | ⟨3, _⟩, ⟨0, _⟩ => Sq 8
  | ⟨3, _⟩, ⟨1, _⟩ => Sq 7
  | ⟨3, _⟩, ⟨2, _⟩ => Sq 4 * Sq 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨3, _⟩ => Sq 1
  | ⟨5, _⟩, ⟨0, _⟩ => Sq 7 * Sq 2 + Sq 9
  | ⟨5, _⟩, ⟨1, _⟩ => Sq 8
  | ⟨5, _⟩, ⟨2, _⟩ => Sq 4 * Sq 2
  | ⟨5, _⟩, ⟨4, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => Sq 11
  | ⟨6, _⟩, ⟨4, _⟩ => Sq 2
  | ⟨7, _⟩, ⟨0, _⟩ => Sq 15
  | ⟨7, _⟩, ⟨1, _⟩ => Sq 13 * Sq 1
  | ⟨7, _⟩, ⟨4, _⟩ => Sq 6
  | ⟨7, _⟩, ⟨5, _⟩ => Sq 4
  | _, _ => 0

lemma hNVec_range (j : Fin 8) :
    (Even (NVec j) ∧ 2 ≤ NVec j ∧ NVec j ≤ 16) ∨ NVec j = 9 := by
  fin_cases j
  · exact Or.inl ⟨⟨1, rfl⟩, by decide⟩
  · exact Or.inl ⟨⟨2, rfl⟩, by decide⟩
  · exact Or.inl ⟨⟨4, rfl⟩, by decide⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨⟨5, rfl⟩, by decide⟩
  · exact Or.inl ⟨⟨5, rfl⟩, by decide⟩
  · exact Or.inl ⟨⟨6, rfl⟩, by decide⟩
  · exact Or.inl ⟨⟨8, rfl⟩, by decide⟩

private lemma deg6_eq (i : Fin 6) :
    deg6 i = match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 4
      | ⟨3, _⟩ => 9
      | ⟨4, _⟩ => 10
      | ⟨5, _⟩ => 12 := by
  fin_cases i <;> rfl

private lemma vec6_apply {α : Type*} (x0 x1 x2 x3 x4 x5 : α) (i : Fin 6) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) i =
      match i with
      | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2
      | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4 | ⟨5, _⟩ => x5 := by
  fin_cases i <;> rfl

private lemma one_mem_degreePiece0 : (1 : SteenrodAlgebra) ∈ steenrodDegreePiece 0 := by
  rw [← sq_zero]; exact sq_mem_degreePiece 0

private lemma sq_mul_mem {a b n : ℕ} (h : a + b = n := by rfl) :
    Sq a * Sq b ∈ steenrodDegreePiece n := by
  subst h; exact mul_mem_degreePiece (sq_mem_degreePiece a) (sq_mem_degreePiece b)

private lemma sq_mul3_mem {a b c n : ℕ} (h : a + (b + c) = n := by rfl) :
    Sq a * (Sq b * Sq c) ∈ steenrodDegreePiece n := by
  subst h; exact mul_mem_degreePiece (sq_mem_degreePiece a) (sq_mul_mem rfl)

private lemma zsmul_steenrod (n : ℤ) (x : SteenrodAlgebra) :
    n • x = (n : ZMod 2) • x := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]

private lemma nsmul_steenrod (n : ℕ) (x : SteenrodAlgebra) :
    n • x = (n : ZMod 2) • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]

private lemma zmod2_two : (2 : ZMod 2) = 0 := rfl
private lemma zmod2_three : (3 : ZMod 2) = 1 := rfl
private lemma zmod2_four : (4 : ZMod 2) = 0 := rfl
private lemma zmod2_five : (5 : ZMod 2) = 1 := rfl
private lemma zmod2_six : (6 : ZMod 2) = 0 := rfl

local macro "zmod2_abel" : tactic =>
  `(tactic| (
    try simp only [add_smul, smul_add, smul_smul, smul_zero, zero_smul, one_smul,
      add_zero, zero_add]
    abel_nf
    try simp only [zsmul_steenrod, nsmul_steenrod, Int.cast_ofNat, Nat.cast_ofNat,
      zmod2_two, zmod2_three, zmod2_four, zmod2_five, zmod2_six,
      zero_smul, one_smul, add_zero, zero_add]
    try rfl
    try abel))

private lemma hwVec_deg_mem (j : Fin 8) (i : Fin 6) :
    wVec j i ∈ steenrodDegreePiece (NVec j - deg6 i) := by
  rw [deg6_eq]
  match j, i with
  | ⟨0, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 1
  | ⟨1, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 3
  | ⟨1, _⟩, ⟨1, _⟩ => exact sq_mem_degreePiece 2
  | ⟨2, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 7
  | ⟨2, _⟩, ⟨1, _⟩ => exact sq_mem_degreePiece 6
  | ⟨2, _⟩, ⟨2, _⟩ => exact sq_mem_degreePiece 4
  | ⟨3, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 8
  | ⟨3, _⟩, ⟨1, _⟩ => exact sq_mem_degreePiece 7
  | ⟨3, _⟩, ⟨2, _⟩ => exact sq_mul_mem (a := 4) (b := 1) (n := 5) rfl
  | ⟨3, _⟩, ⟨3, _⟩ => exact one_mem_degreePiece0
  | ⟨4, _⟩, ⟨3, _⟩ => exact sq_mem_degreePiece 1
  | ⟨5, _⟩, ⟨0, _⟩ => exact Submodule.add_mem _ (sq_mul_mem (a := 7) (b := 2) (n := 9) rfl) (sq_mem_degreePiece 9)
  | ⟨5, _⟩, ⟨1, _⟩ => exact sq_mem_degreePiece 8
  | ⟨5, _⟩, ⟨2, _⟩ => exact sq_mul_mem (a := 4) (b := 2) (n := 6) rfl
  | ⟨5, _⟩, ⟨4, _⟩ => exact one_mem_degreePiece0
  | ⟨6, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 11
  | ⟨6, _⟩, ⟨4, _⟩ => exact sq_mem_degreePiece 2
  | ⟨7, _⟩, ⟨0, _⟩ => exact sq_mem_degreePiece 15
  | ⟨7, _⟩, ⟨1, _⟩ => exact sq_mul_mem (a := 13) (b := 1) (n := 14) rfl
  | ⟨7, _⟩, ⟨4, _⟩ => exact sq_mem_degreePiece 6
  | ⟨7, _⟩, ⟨5, _⟩ => exact sq_mem_degreePiece 4
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩
  | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨5, _⟩
  | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩ | ⟨6, _⟩, ⟨5, _⟩
  | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩ => exact Submodule.zero_mem _

lemma hwVec_deg (j : Fin 8) (i : Fin 6) :
    (NVec j < deg6 i → wVec j i = 0) ∧ wVec j i ∈ steenrodDegreePiece (NVec j - deg6 i) := by
  refine ⟨?_, hwVec_deg_mem j i⟩
  rw [deg6_eq]
  fin_cases j <;> fin_cases i <;> dsimp only [NVec, wVec] <;>
    first | (intro _; rfl) | (intro h; exfalso; revert h; decide)

lemma hwVec_cyc (j : Fin 8) :
    ∑ i : Fin 6, wVec j i * Specs.SteenrodAlgebra.sq (deg6 i) = 0 := by
  change ∑ i : Fin 6, wVec j i * Sq (deg6 i) = 0
  simp only [Fin.sum_univ_six, Fin.isValue, deg6_eq]
  fin_cases j <;>
    dsimp only [wVec] <;>
    (try steenrod_norm) <;>
    (try zmod2_abel)

/-- Coefficient vector `b(c₀, c₁, e₀, e₁, e₂, e₃, e₄) : Fin 8 → SteenrodAlgebra` in `A_{17 - NVec j}`. -/
def bVec (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) : Fin 8 → SteenrodAlgebra
  | ⟨0, _⟩ => Sq 15 + c₀ • (Sq 12 * Sq 3) + (e₃ * c₁) • (Sq 4 * Sq 11) + e₂ • (Sq 13 * Sq 2) + e₄ • Sq 15
  | ⟨1, _⟩ => c₁ • (Sq 12 * Sq 1) + e₄ • Sq 13
  | ⟨2, _⟩ => Sq 6 * (Sq 2 * Sq 1) + Sq 6 * Sq 3 + Sq 8 * Sq 1
  | ⟨3, _⟩ => Sq 6 * Sq 2 + Sq 8
  | ⟨4, _⟩ => (e₃ * c₀) • (Sq 4 * Sq 3) + e₀ • (Sq 5 * Sq 2) + (e₁ + e₃) • Sq 7
  | ⟨5, _⟩ => Sq 4 * (Sq 2 * Sq 1) + Sq 7
  | ⟨6, _⟩ => (e₃ * c₁) • (Sq 4 * Sq 1) + e₂ • Sq 5
  | ⟨7, _⟩ => e₄ • Sq 1

lemma hbVec_deg (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) (j : Fin 8) :
    bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j ∈ steenrodDegreePiece (17 - NVec j) := by
  fin_cases j <;> dsimp only [bVec, NVec] <;> simp only [Nat.reduceSub]
  · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (sq_mem_degreePiece 15) (Submodule.smul_mem _ _ sq_mul_mem))
      (Submodule.smul_mem _ _ sq_mul_mem)) (Submodule.smul_mem _ _ sq_mul_mem))
      (Submodule.smul_mem _ _ (sq_mem_degreePiece 15))
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ sq_mul_mem)
      (Submodule.smul_mem _ _ (sq_mem_degreePiece 13))
  · exact Submodule.add_mem _ (Submodule.add_mem _ sq_mul3_mem sq_mul_mem) sq_mul_mem
  · exact Submodule.add_mem _ sq_mul_mem (sq_mem_degreePiece 8)
  · exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ sq_mul_mem) (Submodule.smul_mem _ _ sq_mul_mem))
      (Submodule.smul_mem _ _ (sq_mem_degreePiece 7))
  · exact Submodule.add_mem _ sq_mul3_mem (sq_mem_degreePiece 7)
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ sq_mul_mem)
      (Submodule.smul_mem _ _ (sq_mem_degreePiece 5))
  · exact Submodule.smul_mem _ _ (sq_mem_degreePiece 1)

private lemma master_decomp_0 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    ((Sq 4 * (Sq 2 * Sq 1) + Sq 7) + e₂ • (Sq 5 * Sq 2) + e₃ • (Sq 4 * (Sq 2 * Sq 1)) + e₄ • Sq 7) * Sq 9 +
      (e₃ • (Sq 4 * Sq 1) + e₄ • Sq 5) * Sq 11 + Sq 1 * Sq 15 =
    Sq 12 * (Sq 4 + c₀ • (Sq 3 * Sq 1)) +
      (e₃ • Sq 4) * ((Sq 2 * Sq 1 + c₁ • Sq 3) * Sq 9 + Sq 1 * Sq 11) +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 0 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

private lemma master_decomp_1 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    (e₃ • (Sq 4 * Sq 1) + e₄ • Sq 5) * Sq 10 + Sq 1 * Sq 14 =
    Sq 12 * (Sq 2 * Sq 1 + c₁ • Sq 3) +
      (e₃ • Sq 4) * (Sq 1 * Sq 10) +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 1 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

private lemma master_decomp_2 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    Sq 1 * Sq 12 =
    Sq 12 * Sq 1 + (e₃ • Sq 4) * 0 +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 2 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

private lemma master_decomp_3 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    (Sq 6 * Sq 2 + Sq 8) + e₀ • (Sq 5 * (Sq 2 * Sq 1)) + e₁ • (Sq 7 * Sq 1) + e₃ • (Sq 6 * Sq 2) =
    Sq 12 * 0 + (e₃ • Sq 4) * (Sq 4 + c₀ • (Sq 3 * Sq 1)) +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 3 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

private lemma master_decomp_4 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    (Sq 4 * (Sq 2 * Sq 1) + Sq 7) + e₂ • (Sq 5 * Sq 2) + e₃ • (Sq 4 * (Sq 2 * Sq 1)) + e₄ • Sq 7 =
    Sq 12 * 0 + (e₃ • Sq 4) * (Sq 2 * Sq 1 + c₁ • Sq 3) +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 4 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

private lemma master_decomp_5 (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) :
    e₃ • (Sq 4 * Sq 1) + e₄ • Sq 5 =
    Sq 12 * 0 + (e₃ • Sq 4) * Sq 1 +
      ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j 5 := by
  simp only [Fin.sum_univ_eight, Fin.isValue]
  dsimp only [bVec, wVec]
  try steenrod_norm
  try simp only [smul_smul, mul_comm c₀ e₃, mul_comm c₁ e₃]
  try zmod2_abel

/-- Master algebraic identity in `C_0''` for any coordinates `(c₀, c₁, e₀, e₁, e₂, e₃, e₄)`. -/
theorem master_decomp (c₀ c₁ e₀ e₁ e₂ e₃ e₄ : ZMod 2) (i : Fin 6) :
    let z20 := Sq 4 + c₀ • (Sq 3 * Sq 1)
    let z21 := Sq 2 * Sq 1 + c₁ • Sq 3
    let z22 := Sq 1
    let z30 := (Sq 6 * Sq 2 + Sq 8) + e₀ • (Sq 5 * (Sq 2 * Sq 1)) + e₁ • (Sq 7 * Sq 1) + e₃ • (Sq 6 * Sq 2)
    let z31 := (Sq 4 * (Sq 2 * Sq 1) + Sq 7) + e₂ • (Sq 5 * Sq 2) + e₃ • (Sq 4 * (Sq 2 * Sq 1)) + e₄ • Sq 7
    let z32 := e₃ • (Sq 4 * Sq 1) + e₄ • Sq 5
    let z33 := Sq 1
    (![z31 * Sq 9 + z32 * Sq 11 + z33 * Sq 15,
       z32 * Sq 10 + z33 * Sq 14,
       z33 * Sq 12,
       z30, z31, z32] : Fin 6 → SteenrodAlgebra) i =
    Sq 12 * (![z20, z21, z22, 0, 0, 0] : Fin 6 → SteenrodAlgebra) i +
    (e₃ • Sq 4) * (![z21 * Sq 9 + z22 * Sq 11, z22 * Sq 10, 0, z20, z21, z22] : Fin 6 → SteenrodAlgebra) i +
    ∑ j : Fin 8, bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄ j * wVec j i := by
  dsimp only
  simp only [vec6_apply]
  fin_cases i
  · exact master_decomp_0 c₀ c₁ e₀ e₁ e₂ e₃ e₄
  · exact master_decomp_1 c₀ c₁ e₀ e₁ e₂ e₃ e₄
  · exact master_decomp_2 c₀ c₁ e₀ e₁ e₂ e₃ e₄
  · exact master_decomp_3 c₀ c₁ e₀ e₁ e₂ e₃ e₄
  · exact master_decomp_4 c₀ c₁ e₀ e₁ e₂ e₃ e₄
  · exact master_decomp_5 c₀ c₁ e₀ e₁ e₂ e₃ e₄

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Cycles

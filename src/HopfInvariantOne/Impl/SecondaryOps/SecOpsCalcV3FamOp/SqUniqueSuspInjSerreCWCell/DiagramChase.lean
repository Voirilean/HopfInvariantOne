import HopfInvariantOne.Specs.SingularCohomology

/-!
# Algebraic Four-Lemma and Degree-0 Diagram Chases

Pure linear-algebraic diagram chases over `ZMod 2` for comparing two exact
sequences via vertical linear maps.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell

section Chases

variable {A₀ B₁ C₁ A₁ B₂ A₀' B₁' C₁' A₁' B₂' : Type*}
variable [AddCommGroup A₀] [Module (ZMod 2) A₀]
variable [AddCommGroup B₁] [Module (ZMod 2) B₁]
variable [AddCommGroup C₁] [Module (ZMod 2) C₁]
variable [AddCommGroup A₁] [Module (ZMod 2) A₁]
variable [AddCommGroup B₂] [Module (ZMod 2) B₂]
variable [AddCommGroup A₀'] [Module (ZMod 2) A₀']
variable [AddCommGroup B₁'] [Module (ZMod 2) B₁']
variable [AddCommGroup C₁'] [Module (ZMod 2) C₁']
variable [AddCommGroup A₁'] [Module (ZMod 2) A₁']
variable [AddCommGroup B₂'] [Module (ZMod 2) B₂']

/-- Degree-0 injectivity chase: if `j' : B₁' → C₁'` is injective, `range j = ker i`,
and `β, α` are injective, then `γ : C₁ → C₁'` is injective. -/
lemma chase_zero_inj
    (j : B₁ →ₗ[ZMod 2] C₁) (i : C₁ →ₗ[ZMod 2] A₁)
    (j' : B₁' →ₗ[ZMod 2] C₁') (i' : C₁' →ₗ[ZMod 2] A₁')
    (β : B₁ →ₗ[ZMod 2] B₁') (γ : C₁ →ₗ[ZMod 2] C₁') (α : A₁ →ₗ[ZMod 2] A₁')
    (hj'_inj : Function.Injective j')
    (hex : LinearMap.range j = LinearMap.ker i)
    (hcomm_j : ∀ b, γ (j b) = j' (β b))
    (hcomm_i : ∀ c, α (i c) = i' (γ c))
    (hβ_inj : Function.Injective β)
    (hα_inj : Function.Injective α) :
    Function.Injective γ := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hi : i c = 0 := by
    apply hα_inj
    rw [hcomm_i, hc, map_zero, map_zero]
  have hmem : c ∈ LinearMap.range j := by
    rw [hex]; exact hi
  rcases hmem with ⟨b, rfl⟩
  have hjb : j' (β b) = 0 := by rw [← hcomm_j, hc]
  have hβb : β b = 0 := hj'_inj (by rw [hjb, map_zero])
  have hb : b = 0 := hβ_inj (by rw [hβb, map_zero])
  rw [hb, map_zero]

/-- Standard four-lemma for injectivity:
`A₀ --δ--> B₁ --j--> C₁ --i--> A₁` over `A₀' --δ'--> B₁' --j'--> C₁' --i'--> A₁'`. -/
lemma chase_four_inj
    (δ : A₀ →ₗ[ZMod 2] B₁) (j : B₁ →ₗ[ZMod 2] C₁) (i : C₁ →ₗ[ZMod 2] A₁)
    (δ' : A₀' →ₗ[ZMod 2] B₁') (j' : B₁' →ₗ[ZMod 2] C₁') (i' : C₁' →ₗ[ZMod 2] A₁')
    (α₀ : A₀ →ₗ[ZMod 2] A₀') (β : B₁ →ₗ[ZMod 2] B₁')
    (γ : C₁ →ₗ[ZMod 2] C₁') (α₁ : A₁ →ₗ[ZMod 2] A₁')
    (hex_top_j : LinearMap.range j = LinearMap.ker i)
    (hex_top_δ : LinearMap.range δ = LinearMap.ker j)
    (hex_bot_δ : LinearMap.range δ' = LinearMap.ker j')
    (hcomm_δ : ∀ a, β (δ a) = δ' (α₀ a))
    (hcomm_j : ∀ b, γ (j b) = j' (β b))
    (hcomm_i : ∀ c, α₁ (i c) = i' (γ c))
    (hα₀_surj : Function.Surjective α₀)
    (hβ_inj : Function.Injective β)
    (hα₁_inj : Function.Injective α₁) :
    Function.Injective γ := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hi : i c = 0 := by
    apply hα₁_inj
    rw [hcomm_i, hc, map_zero, map_zero]
  have hmem : c ∈ LinearMap.range j := by
    rw [hex_top_j]; exact hi
  rcases hmem with ⟨b, rfl⟩
  have hjb : β b ∈ LinearMap.ker j' := by
    rw [LinearMap.mem_ker, ← hcomm_j, hc]
  rw [← hex_bot_δ] at hjb
  rcases hjb with ⟨a', ha'⟩
  rcases hα₀_surj a' with ⟨a, rfl⟩
  have hβeq : β (δ a) = β b := by rw [hcomm_δ, ha']
  have hδa : δ a = b := hβ_inj hβeq
  rw [← hδa]
  have hker : δ a ∈ LinearMap.ker j := by
    rw [← hex_top_δ]; exact ⟨a, rfl⟩
  exact hker

/-- Standard four-lemma for surjectivity (works at degree 0 as well):
`B₁ --j--> C₁ --i--> A₁ --δ--> B₂` over `B₁' --j'--> C₁' --i'--> A₁' --δ'--> B₂'`. -/
lemma chase_four_surj
    (j : B₁ →ₗ[ZMod 2] C₁) (i : C₁ →ₗ[ZMod 2] A₁) (δ : A₁ →ₗ[ZMod 2] B₂)
    (j' : B₁' →ₗ[ZMod 2] C₁') (i' : C₁' →ₗ[ZMod 2] A₁') (δ' : A₁' →ₗ[ZMod 2] B₂')
    (β₁ : B₁ →ₗ[ZMod 2] B₁') (γ : C₁ →ₗ[ZMod 2] C₁')
    (α₁ : A₁ →ₗ[ZMod 2] A₁') (β₂ : B₂ →ₗ[ZMod 2] B₂')
    (hex_top_i : LinearMap.range i = LinearMap.ker δ)
    (hex_bot_j : LinearMap.range j' = LinearMap.ker i')
    (hex_bot_i : LinearMap.range i' = LinearMap.ker δ')
    (hcomm_j : ∀ b, γ (j b) = j' (β₁ b))
    (hcomm_i : ∀ c, α₁ (i c) = i' (γ c))
    (hcomm_δ : ∀ a, β₂ (δ a) = δ' (α₁ a))
    (hβ₁_surj : Function.Surjective β₁)
    (hα₁_surj : Function.Surjective α₁)
    (hβ₂_inj : Function.Injective β₂) :
    Function.Surjective γ := by
  intro c'
  rcases hα₁_surj (i' c') with ⟨a, ha⟩
  have hδa : δ a = 0 := by
    apply hβ₂_inj
    rw [hcomm_δ, ha, map_zero]
    have hmem : i' c' ∈ LinearMap.ker δ' := by
      rw [← hex_bot_i]; exact ⟨c', rfl⟩
    exact hmem
  have ha_range : a ∈ LinearMap.range i := by
    rw [hex_top_i]; exact hδa
  rcases ha_range with ⟨c, hc⟩
  have hdiff : c' - γ c ∈ LinearMap.ker i' := by
    rw [LinearMap.mem_ker, map_sub, ← hcomm_i, hc, ha, sub_self]
  rw [← hex_bot_j] at hdiff
  rcases hdiff with ⟨b', hb'⟩
  rcases hβ₁_surj b' with ⟨b, rfl⟩
  refine ⟨c + j b, ?_⟩
  rw [map_add, hcomm_j, hb', add_sub_cancel]

end Chases

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell

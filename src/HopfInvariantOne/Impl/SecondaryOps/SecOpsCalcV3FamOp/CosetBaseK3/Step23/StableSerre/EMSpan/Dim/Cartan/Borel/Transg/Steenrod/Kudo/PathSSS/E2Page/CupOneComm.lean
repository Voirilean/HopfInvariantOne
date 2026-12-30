import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneDef

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneComm

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneDef

private lemma simpCup_zero_comm (S : SimpSet) (m₂ : ℕ)
    (a : SimpCochain S 0) (b : SimpCochain S m₂) (σ : S.obj (0 + m₂)) :
    simpCupCochain S 0 m₂ a b σ +
      simpCupCochain S m₂ 0 b a (S.map (eqToHom (by congr 1; omega)) σ) =
      cup1Cochain S 0 m₂ (simpCoboundary S 0 a) b σ := by
  have hmap_eq : ∀ {m : ℕ} (f g : SimplexCategory.mk m ⟶ SimplexCategory.mk (0 + m₂)),
      (∀ t, (f.toOrderHom t).1 = (g.toOrderHom t).1) → S.map f σ = S.map g σ := by
    intro m f g h; congr 1; ext t; exact h t
  change a (S.map (frontSimplexHom 0 m₂) σ) * b (S.map (backSimplexHom 0 m₂) σ) +
      b (S.map (frontSimplexHom m₂ 0) (S.map _ σ)) * a (S.map (backSimplexHom m₂ 0) (S.map _ σ)) =
    ∑ i : Fin 1, (∑ j : Fin 2, a (S.map (SimplexCategory.δ j) (S.map (cup1LeftHom 0 m₂ i) σ))) *
      b (S.map (cup1RightHom 0 m₂ i) σ)
  rw [Fin.sum_univ_one, Fin.sum_univ_two, add_mul]
  rw [← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp]
  have hb1 : S.map (backSimplexHom 0 m₂) σ = S.map (cup1RightHom 0 m₂ 0) σ :=
    hmap_eq _ _ fun t => by
      simp only [backSimplexHom_val, cup1RightHom_val, Fin.val_zero, zero_add]
  have hb2 : S.map (frontSimplexHom m₂ 0 ≫ eqToHom (by congr 1; omega)) σ =
      S.map (cup1RightHom 0 m₂ 0) σ :=
    hmap_eq _ _ fun t => by
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        CupOneDef.eqToHom_mk_val, frontSimplexHom_val, cup1RightHom_val, Fin.val_zero, zero_add]
  have ha1 : S.map (frontSimplexHom 0 m₂) σ =
      S.map (SimplexCategory.δ 1 ≫ cup1LeftHom 0 m₂ 0) σ :=
    hmap_eq _ _ fun t => by
      have ht : t.1 < 1 := t.2
      have ht0 : t.1 = 0 := by omega
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        frontSimplexHom_val, delta_val, cup1LeftHom_val, Fin.val_one, Fin.val_zero, ht0]
      split_ifs <;> omega
  have ha2 : S.map (backSimplexHom m₂ 0 ≫ eqToHom (by congr 1; omega)) σ =
      S.map (SimplexCategory.δ 0 ≫ cup1LeftHom 0 m₂ 0) σ :=
    hmap_eq _ _ fun t => by
      have ht : t.1 < 1 := t.2
      have ht0 : t.1 = 0 := by omega
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        CupOneDef.eqToHom_mk_val, backSimplexHom_val, delta_val, cup1LeftHom_val,
        Fin.val_zero, ht0]
      split_ifs <;> omega
  rw [hb1, hb2, ha1, ha2, mul_comm (b _), add_comm]

theorem emPathDGA_e2_comm (n p₁ q₁ p₂ q₂ : ℕ)
    (x : filtPage (emPathDGA n) 2 p₁ q₁) (y : filtPage (emPathDGA n) 2 p₂ q₂) :
    e2Mul (emPathDGA n) p₁ q₁ p₂ q₂ x y =
      filtPageCast (emPathDGA n) (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁)
        (e2Mul (emPathDGA n) p₂ q₂ p₁ q₁ y x) := by
  refine Submodule.Quotient.induction_on _ x fun a => ?_
  refine Submodule.Quotient.induction_on _ y fun b => ?_
  have hcast_mk : ∀ {r p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
      (z : filtZ (emPathDGA n) r p₁ q₁),
      filtPageCast (emPathDGA n) hp hq (mkFiltPage (emPathDGA n) r p₁ q₁ z) =
        mkFiltPage (emPathDGA n) r p₂ q₂
          ⟨cochainCastDGA (emPathDGA n) (by rw [hp, hq]) z.1,
           cochainCastDGA_mem_filt (emPathDGA n) _ (by simpa [hp] using z.2.1),
           by rw [d_cochainCastDGA]; exact cochainCastDGA_mem_filt (emPathDGA n) _ (by simpa [hp] using z.2.2)⟩ := by
    intro r p₁ p₂ q₁ q₂ hp hq z; subst hp; subst hq; rfl
  change mkFiltPage (emPathDGA n) 2 (p₁ + p₂) (q₁ + q₂)
      (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b) =
    filtPageCast (emPathDGA n) (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁)
      (mkFiltPage (emPathDGA n) 2 (p₂ + p₁) (q₂ + q₁)
        (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a))
  rw [hcast_mk]
  change (Submodule.Quotient.mk (p := filtDenom (emPathDGA n) 2 (p₁ + p₂) (q₁ + q₂)) _) =
    (Submodule.Quotient.mk (p := filtDenom (emPathDGA n) 2 (p₁ + p₂) (q₁ + q₂)) _)
  rw [Submodule.Quotient.eq]
  have hcast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : SimpCochain (emPathSimpSet n) m₁)
      (σ : (emPathSimpSet n).obj m₂),
      cochainCastDGA (emPathDGA n) h u σ = u ((emPathSimpSet n).map (eqToHom (congrArg SimplexCategory.mk h)) σ) := by
    intro m₁ m₂ h u σ; subst h; simp [cochainCastDGA, (emPathSimpSet n).map_id]
  have hsub : (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).1 -
      cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).1 =
      (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).1 +
      cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).1 := by
    funext σ; exact CharTwo.sub_eq_add _ _
  by_cases hm₁0 : p₁ + q₁ = 0
  · have hp₁ : p₁ = 0 := by omega
    have hq₁ : q₁ = 0 := by omega
    subst hp₁; subst hq₁
    rw [filtDenom, Submodule.mem_comap]
    apply Submodule.mem_sup_left
    have hmem : cup1Cochain (emPathSimpSet n) 0 (p₂ + q₂)
        (simpCoboundary (emPathSimpSet n) 0 a.1) b.1 ∈
        skelFilt (emPathProj n) (0 + p₂ + 1) (0 + (p₂ + q₂)) := by
      have h1 := cup1Cochain_mem_skelFilt (emPathProj n)
        (simpCoboundary (emPathSimpSet n) 0 a.1) b.1 a.2.2 b.2.1
      have h' : 0 + 2 + p₂ - 1 = 0 + p₂ + 1 := by omega
      rw [h'] at h1; exact h1
    have heq : (filtZ2Mul (emPathDGA n) 0 0 p₂ q₂ a b).1 -
        cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ 0 0 b a).1 =
        cochainCastDGA (emPathDGA n) (by omega)
          (cup1Cochain (emPathSimpSet n) 0 (p₂ + q₂) (simpCoboundary (emPathSimpSet n) 0 a.1) b.1) := by
      rw [hsub]; funext σ
      change cochainCastDGA (emPathDGA n) _ (simpCupCochain (emPathSimpSet n) (0 + 0) (p₂ + q₂) a.1 b.1) σ +
        cochainCastDGA (emPathDGA n) _ (cochainCastDGA (emPathDGA n) _
          (simpCupCochain (emPathSimpSet n) (p₂ + q₂) (0 + 0) b.1 a.1)) σ = _
      rw [hcast_eq, hcast_eq, hcast_eq, hcast_eq, ← (emPathSimpSet n).map_comp, eqToHom_trans]
      have h0 := simpCup_zero_comm (emPathSimpSet n) (p₂ + q₂) a.1 b.1
        ((emPathSimpSet n).map (eqToHom (by congr 1; omega)) σ)
      rw [← (emPathSimpSet n).map_comp, eqToHom_trans] at h0
      exact h0
    change ((filtZ2Mul (emPathDGA n) 0 0 p₂ q₂ a b).1 -
        cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ 0 0 b a).1) ∈
        skelFilt (emPathProj n) (0 + p₂ + 1) (0 + p₂ + (0 + q₂))
    rw [heq]; exact cochainCastDGA_mem_filt (emPathDGA n) _ hmem
  · obtain ⟨m₁', hm₁⟩ : ∃ m₁', p₁ + q₁ = m₁' + 1 := ⟨p₁ + q₁ - 1, by omega⟩
    let a' : SimpCochain (emPathSimpSet n) (m₁' + 1) := cochainCastDGA (emPathDGA n) hm₁ a.1
    let c : SimpCochain (emPathSimpSet n) (m₁' + (p₂ + q₂)) :=
      cup1Cochain (emPathSimpSet n) m₁' (p₂ + q₂) a' b.1
    let u1 : (emPathDGA n).cochain (p₁ + p₂ + (q₁ + q₂)) :=
      cochainCastDGA (emPathDGA n) (by omega)
        (cup1Cochain (emPathSimpSet n) (m₁' + 1) (p₂ + q₂) (simpCoboundary (emPathSimpSet n) (m₁' + 1) a') b.1)
    let u2 : (emPathDGA n).cochain (p₁ + p₂ + (q₁ + q₂)) :=
      cochainCastDGA (emPathDGA n) (by omega)
        (cup1Cochain (emPathSimpSet n) m₁' (p₂ + q₂ + 1) a' (simpCoboundary (emPathSimpSet n) (p₂ + q₂) b.1))
    let v : (emPathDGA n).cochain (p₁ + p₂ + (q₁ + q₂)) :=
      cochainCastDGA (emPathDGA n) (by omega) (simpCoboundary (emPathSimpSet n) (m₁' + (p₂ + q₂)) c)
    have ha'_mem : a' ∈ skelFilt (emPathProj n) p₁ (m₁' + 1) :=
      cochainCastDGA_mem_filt (emPathDGA n) hm₁ a.2.1
    have hda'_mem : simpCoboundary (emPathSimpSet n) (m₁' + 1) a' ∈
        skelFilt (emPathProj n) (p₁ + 2) (m₁' + 2) := by
      change (emPathDGA n).d (m₁' + 1) (cochainCastDGA (emPathDGA n) hm₁ a.1) ∈ _
      rw [d_cochainCastDGA]; exact cochainCastDGA_mem_filt (emPathDGA n) _ a.2.2
    have hu1_mem : u1 ∈ skelFilt (emPathProj n) (p₁ + p₂ + 1) (p₁ + p₂ + (q₁ + q₂)) := by
      have h := cup1Cochain_mem_skelFilt (emPathProj n) _ b.1 hda'_mem b.2.1
      have h' : (p₁ + 2) + p₂ - 1 = p₁ + p₂ + 1 := by omega
      rw [h'] at h; exact cochainCastDGA_mem_filt (emPathDGA n) _ h
    have hu2_mem : u2 ∈ skelFilt (emPathProj n) (p₁ + p₂ + 1) (p₁ + p₂ + (q₁ + q₂)) := by
      have h := cup1Cochain_mem_skelFilt (emPathProj n) a' _ ha'_mem b.2.2
      have h' : p₁ + (p₂ + 2) - 1 = p₁ + p₂ + 1 := by omega
      rw [h'] at h; exact cochainCastDGA_mem_filt (emPathDGA n) _ h
    have hc_mem : c ∈ skelFilt (emPathProj n) (p₁ + p₂ - 1) (m₁' + (p₂ + q₂)) :=
      cup1Cochain_mem_skelFilt (emPathProj n) a' b.1 ha'_mem b.2.1
    have heq : (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).1 -
        cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).1 =
        (u1 + u2) + v := by
      rw [hsub]; funext σ
      have hσ := simpCoboundary_cup1Cochain (emPathSimpSet n) m₁' (p₂ + q₂) a' b.1
        ((emPathSimpSet n).map (eqToHom (by congr 1; omega)) σ)
      have ha'_eval : ∀ τ, a' τ = a.1 ((emPathSimpSet n).map (eqToHom (congrArg SimplexCategory.mk hm₁)) τ) :=
        fun τ => hcast_eq hm₁ a.1 τ
      change cochainCastDGA (emPathDGA n) _ (simpCupCochain (emPathSimpSet n) (p₁ + q₁) (p₂ + q₂) a.1 b.1) σ +
        cochainCastDGA (emPathDGA n) _ (cochainCastDGA (emPathDGA n) _
          (simpCupCochain (emPathSimpSet n) (p₂ + q₂) (p₁ + q₁) b.1 a.1)) σ = u1 σ + u2 σ + v σ
      have h1 : cochainCastDGA (emPathDGA n) (by omega : p₁ + q₁ + (p₂ + q₂) = p₁ + p₂ + (q₁ + q₂))
          (simpCupCochain (emPathSimpSet n) (p₁ + q₁) (p₂ + q₂) a.1 b.1) σ =
          simpCupCochain (emPathSimpSet n) (m₁' + 1) (p₂ + q₂) a' b.1
            ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
              SimplexCategory.mk (m₁' + 1 + (p₂ + q₂)) = SimplexCategory.mk (m₁' + (p₂ + q₂) + 1)))
              ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
                SimplexCategory.mk (m₁' + (p₂ + q₂) + 1) = SimplexCategory.mk (p₁ + p₂ + (q₁ + q₂)))) σ)) := by
        rw [hcast_eq]
        change a.1 _ * b.1 _ = a' _ * b.1 _
        rw [ha'_eval]
        simp only [← (emPathSimpSet n).map_comp]
        refine congrArg₂ (· * ·)
          (congrArg a.1 (congrArg (fun f => (emPathSimpSet n).map f σ) ?_))
          (congrArg b.1 (congrArg (fun f => (emPathSimpSet n).map f σ) ?_))
        · ext t; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, CupOneDef.eqToHom_mk_val, frontSimplexHom_val]
        · ext t; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, CupOneDef.eqToHom_mk_val, backSimplexHom_val]; omega
      have h2 : cochainCastDGA (emPathDGA n) (by omega : p₂ + p₁ + (q₂ + q₁) = p₁ + p₂ + (q₁ + q₂))
          (cochainCastDGA (emPathDGA n) (by omega : p₂ + q₂ + (p₁ + q₁) = p₂ + p₁ + (q₂ + q₁))
            (simpCupCochain (emPathSimpSet n) (p₂ + q₂) (p₁ + q₁) b.1 a.1)) σ =
          simpCupCochain (emPathSimpSet n) (p₂ + q₂) (m₁' + 1) b.1 a'
            ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
              SimplexCategory.mk (p₂ + q₂ + (m₁' + 1)) = SimplexCategory.mk (m₁' + (p₂ + q₂) + 1)))
              ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
                SimplexCategory.mk (m₁' + (p₂ + q₂) + 1) = SimplexCategory.mk (p₁ + p₂ + (q₁ + q₂)))) σ)) := by
        rw [hcast_eq, hcast_eq]
        change b.1 _ * a.1 _ = b.1 _ * a' _
        rw [ha'_eval]
        simp only [← (emPathSimpSet n).map_comp]
        refine congrArg₂ (· * ·)
          (congrArg b.1 (congrArg (fun f => (emPathSimpSet n).map f σ) ?_))
          (congrArg a.1 (congrArg (fun f => (emPathSimpSet n).map f σ) ?_))
        · ext t; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, CupOneDef.eqToHom_mk_val, frontSimplexHom_val]
        · ext t; simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, CupOneDef.eqToHom_mk_val, backSimplexHom_val]
      rw [h1, h2, ← hσ]
      have hu1e : u1 σ = cup1Cochain (emPathSimpSet n) (m₁' + 1) (p₂ + q₂)
          (simpCoboundary (emPathSimpSet n) (m₁' + 1) a') b.1
          ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
            SimplexCategory.mk (m₁' + 1 + (p₂ + q₂)) = SimplexCategory.mk (m₁' + (p₂ + q₂) + 1)))
            ((emPathSimpSet n).map (eqToHom (by congr 1; omega :
              SimplexCategory.mk (m₁' + (p₂ + q₂) + 1) = SimplexCategory.mk (p₁ + p₂ + (q₁ + q₂)))) σ)) := by
        dsimp only [u1]
        rw [hcast_eq, ← (emPathSimpSet n).map_comp, eqToHom_trans]
      have hu2e : u2 σ = cup1Cochain (emPathSimpSet n) m₁' (p₂ + q₂ + 1) a'
          (simpCoboundary (emPathSimpSet n) (p₂ + q₂) b.1)
          ((emPathSimpSet n).map (eqToHom (by congr 1; omega)) σ) := hcast_eq _ _ σ
      have hve : v σ = simpCoboundary (emPathSimpSet n) (m₁' + (p₂ + q₂)) c
          ((emPathSimpSet n).map (eqToHom (by congr 1; omega)) σ) := hcast_eq _ _ σ
      rw [hu1e, hu2e, hve]; ring
    have hu_mem : u1 + u2 ∈ skelFilt (emPathProj n) (p₁ + p₂ + 1) (p₁ + p₂ + (q₁ + q₂)) :=
      Submodule.add_mem _ hu1_mem hu2_mem
    have hv_filt : v ∈ skelFilt (emPathProj n) (p₁ + p₂) (p₁ + p₂ + (q₁ + q₂)) := by
      have hdiff_filt : (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).1 -
          cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).1 ∈
          skelFilt (emPathProj n) (p₁ + p₂) (p₁ + p₂ + (q₁ + q₂)) :=
        Submodule.sub_mem _ (filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).2.1
          (cochainCastDGA_mem_filt (emPathDGA n) _
            (by simpa [Nat.add_comm] using (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).2.1))
      have hv_eq : v = ((filtZ2Mul (emPathDGA n) p₁ q₁ p₂ q₂ a b).1 -
          cochainCastDGA (emPathDGA n) (by omega) (filtZ2Mul (emPathDGA n) p₂ q₂ p₁ q₁ b a).1) - (u1 + u2) := by
        rw [heq]; abel
      rw [hv_eq]
      exact Submodule.sub_mem _ hdiff_filt (filt_mono (emPathDGA n) (Nat.le_succ _) _ hu_mem)
    rw [filtDenom, Submodule.mem_comap, Submodule.mem_sup]
    refine ⟨u1 + u2, hu_mem, v, ⟨hv_filt, fun h0 => by omega, fun m hm => ?_⟩, heq.symm⟩
    have hmeq : m₁' + (p₂ + q₂) = m := by omega
    subst hmeq
    exact ⟨c, hc_mem, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneComm

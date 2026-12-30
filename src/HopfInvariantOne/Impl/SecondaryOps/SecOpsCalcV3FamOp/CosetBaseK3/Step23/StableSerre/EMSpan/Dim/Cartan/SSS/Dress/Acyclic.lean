import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.DGA

/-!
# Horizontal and Total Acyclicity of the Dress Bisimplicial DGA

Proves that every horizontal row `dressRowSimpSet n q` is simplicially homotopy equivalent
to `emCochainSimpSet n`, which is simplicially contractible to a point `ptSimpSet`.
Using `SimpCup.simpCohomologyMap_homotopic` and `BigradedDGA.tot_acyclic_of_horiz_acyclic`,
deduces positive-degree total acyclicity of `dressDGA n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

/-- The one-point simplicial set `*`. -/
def ptSimpSet : SimpSet where
  obj _ := Unit
  map _ _ := ()
  map_id _ := rfl
  map_comp _ _ _ := rfl

private lemma fin_sum_const_zmod2 (k : ℕ) (c : ZMod 2) :
    (∑ _i : Fin k, c) = (k : ZMod 2) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma zmod2_two_mul_add_one (k : ℕ) : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]

/-- Positive-degree simplicial cohomology of a point vanishes. -/
lemma ptSimpCohomology_eq_zero (p : ℕ) (hp : 1 ≤ p) (x : SimpCohomology ptSimpSet p) : x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  refine Submodule.Quotient.induction_on _ x fun c => ?_
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hc0 : c.1 () = 0 := by
      have h := congrFun c.2 ()
      change (∑ _i : Fin (m + 3), c.1 ()) = 0 at h
      rw [fin_sum_const_zmod2] at h
      have hodd : ((m + 3 : ℕ) : ZMod 2) = 1 := by
        have hm : m + 3 = 2 * (k + 1) + 1 := by omega
        rw [hm]; exact zmod2_two_mul_add_one (k + 1)
      rwa [hodd, one_mul] at h
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext u; cases u
    rw [map_zero]; exact hc0.symm
  · refine ⟨fun _ => c.1 (), ?_⟩
    apply Subtype.ext; ext u; cases u
    change (∑ _i : Fin (m + 2), c.1 ()) = c.1 ()
    rw [fin_sum_const_zmod2]
    have hodd : ((m + 2 : ℕ) : ZMod 2) = 1 := by
      have hm : m + 2 = 2 * (k + 1) + 1 := by omega
      rw [hm]; exact zmod2_two_mul_add_one (k + 1)
    rw [hodd, one_mul]

/-- Unique map `emCochainSimpSet n → ptSimpSet`. -/
def emCochainToPt (n : ℕ) : SimpMap (emCochainSimpSet n) ptSimpSet where
  toFun _ _ := ()
  naturality _ _ := rfl

/-- Zero section `ptSimpSet → emCochainSimpSet n`. -/
def ptToEMCochain (n : ℕ) : SimpMap ptSimpSet (emCochainSimpSet n) where
  toFun m _ := (0 : EMCochain n m)
  naturality _ _ := rfl

/-- Constant morphism `[m] → [q]` at vertex `0`. -/
def const0To (m q : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => Fin.zero_le _⟩

/-- Projection `dressRowSimpSet n q → emCochainSimpSet n` evaluating at `(𝟙, 0)`. -/
def dressRowToEMCochain (n q : ℕ) : SimpMap (dressRowSimpSet n q) (emCochainSimpSet n) where
  toFun p x := x.lift.toFun p (𝟙 (SimplexCategory.mk p), const0To p q)
  naturality f x := by
    change x.lift.toFun _ (𝟙 _ ≫ f, const0To _ q) =
      (emCochainSimpSet n).map f (x.lift.toFun _ (𝟙 _, const0To _ q))
    rw [← x.lift.naturality f (𝟙 _, const0To _ q)]
    exact congrArg (x.lift.toFun _) (Prod.ext (by change 𝟙 _ ≫ f = f ≫ 𝟙 _; simp)
      (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl))

/-- Inclusion `emCochainSimpSet n → dressRowSimpSet n q` constant in the vertical factor. -/
def emCochainToDressRow (n q : ℕ) : SimpMap (emCochainSimpSet n) (dressRowSimpSet n q) where
  toFun p c :=
    { base := (emCoboundaryMap n).toFun p c
      lift :=
        { toFun := fun _ uv => (emCochainSimpSet n).map uv.1 c
          naturality := fun α uv => ((emCochainSimpSet n).map_comp α uv.1 c).symm }
      comm := fun m u _ => ((emCoboundaryMap n).naturality u c).symm }
  naturality f c := by
    apply DressObj.ext
    · exact (emCoboundaryMap n).naturality f c
    · intro m u v
      change (emCochainSimpSet n).map u ((emCochainSimpSet n).map f c) =
        (emCochainSimpSet n).map (u ≫ f) c
      rw [(emCochainSimpSet n).map_comp]

/-- Simplicial homotopy `dressRowSimpSet n q × Δ¹ → dressRowSimpSet n q` between
`emCochainToDressRow ∘ dressRowToEMCochain` (at `0`) and `id` (at `1`). -/
def dressRowContract (n q : ℕ) :
    SimpMap (simpProd (dressRowSimpSet n q) stdSimpSet1) (dressRowSimpSet n q) where
  toFun p xw :=
    { base := xw.1.base
      lift :=
        { toFun := fun m uv =>
            xw.1.lift.toFun m
              (uv.1, SimplexCategory.mkHom
                ⟨fun i => if (uv.1 ≫ xw.2).toOrderHom i = 0 then 0 else uv.2.toOrderHom i,
                 by
                   intro a b hab
                   dsimp only
                   by_cases ha : (uv.1 ≫ xw.2).toOrderHom a = 0
                   · rw [if_pos ha]; exact Fin.zero_le _
                   · have ha1 : (uv.1 ≫ xw.2).toOrderHom a = 1 := by
                       match h : (uv.1 ≫ xw.2).toOrderHom a with
                       | ⟨0, _⟩ => exact absurd h ha
                       | ⟨1, _⟩ => rfl
                     have hb1 : (uv.1 ≫ xw.2).toOrderHom b = 1 := by
                       have hle : (uv.1 ≫ xw.2).toOrderHom a ≤ (uv.1 ≫ xw.2).toOrderHom b :=
                         (uv.1 ≫ xw.2).toOrderHom.monotone hab
                       rw [ha1] at hle
                       exact le_antisymm (Fin.le_last _) hle
                     have hb : (uv.1 ≫ xw.2).toOrderHom b ≠ 0 := by rw [hb1]; decide
                     rw [if_neg ha, if_neg hb]
                     exact uv.2.toOrderHom.monotone hab⟩)
          naturality := fun α uv => by
            rw [← xw.1.lift.naturality α]; rfl }
      comm := fun m u v => xw.1.comm m u _ }
  naturality f xw := by
    apply DressObj.ext rfl
    intro m u v
    rfl

private lemma simpMap_ext {S T : SimpSet} {f g : SimpMap S T}
    (h : ∀ m x, f.toFun m x = g.toFun m x) : f = g := by
  cases f; cases g; congr; funext m x; exact h m x

/-- `simpCohomologyMap (emCochainToPt n ∘ dressRowToEMCochain n q)` is a bijection on `H^p`. -/
lemma dressRowToPt_cohom_bijective (n q p : ℕ) :
    Function.Bijective
      (simpCohomologyMap (simpMapComp (emCochainToPt n) (dressRowToEMCochain n q)) p) := by
  let proj := simpMapComp (emCochainToPt n) (dressRowToEMCochain n q)
  let incl := simpMapComp (emCochainToDressRow n q) (ptToEMCochain n)
  have h1 : (simpCohomologyMap incl p).comp (simpCohomologyMap proj p) = LinearMap.id := by
    rw [← simpCohomologyMap_comp]
    have hcomp : simpMapComp proj incl = simpMapId ptSimpSet :=
      simpMap_ext fun _ _ => rfl
    rw [hcomp, simpCohomologyMap_id]
  have h2 : (simpCohomologyMap proj p).comp (simpCohomologyMap incl p) = LinearMap.id := by
    have hrow : simpCohomologyMap (simpMapComp (emCochainToDressRow n q) (dressRowToEMCochain n q)) p =
        LinearMap.id := by
      have hhom := simpCohomologyMap_homotopic (dressRowContract n q) p
      have h0 : simpMapComp (dressRowContract n q) (cylIncl0 (dressRowSimpSet n q)) =
          simpMapComp (emCochainToDressRow n q) (dressRowToEMCochain n q) := by
        apply simpMap_ext; intro m x
        apply DressObj.ext
        · change x.base = (emCoboundaryMap n).toFun m (x.lift.toFun m (𝟙 _, const0To m q))
          rw [← (emSimpSet (n + 1)).map_id x.base]
          exact (x.comm m (𝟙 _) (const0To m q)).symm
        · intro k u v
          change x.lift.toFun k (u, _) =
            (emCochainSimpSet n).map u (x.lift.toFun m (𝟙 _, const0To m q))
          rw [← x.lift.naturality u (𝟙 _, const0To m q)]
          congr 1; apply Prod.ext
          · change u = u ≫ 𝟙 _; exact (Category.comp_id u).symm
          · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            change (if (const0Hom m).toOrderHom (u.toOrderHom i) = 0 then
              (0 : Fin (q + 1)) else v.toOrderHom i) = 0
            exact if_pos rfl
      have h1' : simpMapComp (dressRowContract n q) (cylIncl1 (dressRowSimpSet n q)) =
          simpMapId (dressRowSimpSet n q) := by
        apply simpMap_ext; intro m x
        apply DressObj.ext
        · rfl
        · intro k u v
          change x.lift.toFun k (u, _) = x.lift.toFun k (u, v)
          congr 1; apply Prod.ext
          · rfl
          · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            change (if (1 : Fin 2) = 0 then
              (0 : Fin (q + 1)) else v.toOrderHom i) = v.toOrderHom i
            exact if_neg (by decide)
      rw [h0, h1', simpCohomologyMap_id] at hhom
      exact hhom
    have hem : simpCohomologyMap (simpMapComp (ptToEMCochain n) (emCochainToPt n)) p =
        LinearMap.id := by
      have hhom := simpCohomologyMap_homotopic (emCochainContract n) p
      have h0 : simpMapComp (emCochainContract n) (cylIncl0 (emCochainSimpSet n)) =
          simpMapComp (ptToEMCochain n) (emCochainToPt n) :=
        simpMap_ext fun m c => emCochainContract_zero n m c
      have h1' : simpMapComp (emCochainContract n) (cylIncl1 (emCochainSimpSet n)) =
          simpMapId (emCochainSimpSet n) :=
        simpMap_ext fun m c => emCochainContract_one n m c
      rw [h0, h1', simpCohomologyMap_id] at hhom
      exact hhom
    apply LinearMap.ext; intro x
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change simpCohomologyMap (simpMapComp (emCochainToPt n) (dressRowToEMCochain n q)) p
      (simpCohomologyMap (simpMapComp (emCochainToDressRow n q) (ptToEMCochain n)) p x) = x
    rw [simpCohomologyMap_comp, simpCohomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hA := LinearMap.congr_fun
      (simpCohomologyMap_comp (ptToEMCochain n) (emCochainToPt n) p).symm
      (simpCohomologyMap (emCochainToDressRow n q) p x)
    rw [hem, LinearMap.id_apply] at hA
    rw [LinearMap.comp_apply] at hA
    rw [hA]
    have hB := LinearMap.congr_fun
      (simpCohomologyMap_comp (emCochainToDressRow n q) (dressRowToEMCochain n q) p).symm x
    rw [hrow, LinearMap.id_apply, LinearMap.comp_apply] at hB
    exact hB
  exact ⟨Function.LeftInverse.injective (fun x => by
    have := LinearMap.congr_fun h1 x; simpa using this),
    Function.RightInverse.surjective (fun x => by
    have := LinearMap.congr_fun h2 x; simpa using this)⟩

/-- Every row `p ≥ 1` of `dressDGA n` is `dh`-acyclic. -/
lemma dressDGA_horiz_acyclic (n p q : ℕ) (hp : 1 ≤ p) (x : (dressDGA n).T)
    (hx : x ∈ (dressDGA n).piece p q) (hdx : (dressDGA n).dh x = 0) :
    ∃ y : (dressDGA n).T, y ∈ (dressDGA n).piece (p - 1) q ∧ (dressDGA n).dh y = x := by
  rcases hx with ⟨f, rfl⟩
  have hcob : simpCoboundary (dressRowSimpSet n q) p f = 0 := by
    have h := congrArg (fun u : DressTotal n => u (p + 1, q)) hdx
    change (dressDh n (dressOf n p q f)) (p + 1, q) = 0 at h
    rw [dressDh_of, dressOf_apply_same] at h
    exact h
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hcls0 : simpToCohomologyClass (dressRowSimpSet n q) (m + 1) ⟨f, hcob⟩ = 0 := by
    obtain ⟨u, hu⟩ := (dressRowToPt_cohom_bijective n q (m + 1)).2
      (simpToCohomologyClass (dressRowSimpSet n q) (m + 1) ⟨f, hcob⟩)
    rw [ptSimpCohomology_eq_zero (m + 1) (by omega) u, map_zero] at hu
    exact hu.symm
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hcls0
  refine ⟨dressOf n m q g, ⟨g, rfl⟩, ?_⟩
  change dressDh n (dressOf n m q g) = dressOf n (m + 1) q f
  rw [dressDh_of]
  congr 1
  exact congrArg Subtype.val hg

/-- The `dh`-kernel in column `0` of `dressDGA n` is `dv`-acyclic in degrees `q ≥ 1`. -/
lemma dressDGA_col0_acyclic (n q : ℕ) (hq : 1 ≤ q) (x : (dressDGA n).T)
    (hx : x ∈ (dressDGA n).piece 0 q) (hdx : (dressDGA n).dh x = 0)
    (hvy : (dressDGA n).dv x = 0) :
    ∃ y : (dressDGA n).T, y ∈ (dressDGA n).piece 0 (q - 1) ∧
      (dressDGA n).dh y = 0 ∧ (dressDGA n).dv y = x := by
  rcases hx with ⟨f, rfl⟩
  have hcobH : simpCoboundary (dressRowSimpSet n q) 0 f = 0 := by
    have h := congrArg (fun u : DressTotal n => u (1, q)) hdx
    change (dressDh n (dressOf n 0 q f)) (1, q) = 0 at h
    rw [dressDh_of, dressOf_apply_same] at h
    exact h
  have hcobV : simpCoboundary (dressColSimpSet n 0) q f = 0 := by
    have h := congrArg (fun u : DressTotal n => u (0, q + 1)) hvy
    change (dressDv n (dressOf n 0 q f)) (0, q + 1) = 0 at h
    rw [dressDv_of, dressOf_apply_same] at h
    exact h
  obtain ⟨u, hu⟩ := (dressRowToPt_cohom_bijective n q 0).2 ⟨f, hcobH⟩
  let c : ZMod 2 := u.1 ()
  have hf_const : ∀ s : DressObj n 0 q, f s = c := fun s =>
    (congrFun (congrArg Subtype.val hu) s).symm
  let zeroObj : ∀ k : ℕ, DressObj n 0 k := fun k =>
    { base := ⟨0, fun _ _ => rfl, fun _ => by simp⟩
      lift := { toFun := fun m _ => (0 : EMCochain n m), naturality := fun _ _ => rfl }
      comm := fun _ _ _ => by apply Subtype.ext; ext γ; change (∑ _i : Fin (n + 2), (0 : ZMod 2)) = 0; simp }
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hc0 : c = 0 := by
      have h := congrFun hcobV (zeroObj (m + 2))
      change (∑ i : Fin (m + 3), f (dressMapV (SimplexCategory.δ i) (zeroObj (m + 2)))) = 0 at h
      simp_rw [hf_const] at h
      rw [fin_sum_const_zmod2] at h
      have hodd : ((m + 3 : ℕ) : ZMod 2) = 1 := by
        have hm : m + 3 = 2 * (k + 1) + 1 := by omega
        rw [hm]; exact zmod2_two_mul_add_one (k + 1)
      rwa [hodd, one_mul] at h
    refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
    rw [map_zero]
    have hf0 : f = 0 := funext fun s => by rw [hf_const s, hc0]; rfl
    rw [hf0, map_zero]
  · let g : DressCochain n 0 m := fun _ => c
    refine ⟨dressOf n 0 m g, ⟨g, rfl⟩, ?_, ?_⟩
    · change dressDh n (dressOf n 0 m g) = 0
      rw [dressDh_of]
      have h0 : simpCoboundary (dressRowSimpSet n m) 0 g = 0 := by
        ext s
        change (∑ _i : Fin 2, c) = 0
        rw [fin_sum_const_zmod2]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      rw [h0, map_zero]
    · change dressDv n (dressOf n 0 m g) = dressOf n 0 (m + 1) f
      rw [dressDv_of]
      congr 1; ext s
      rw [hf_const s]
      change (∑ _i : Fin (m + 2), c) = c
      rw [fin_sum_const_zmod2]
      have hodd : ((m + 2 : ℕ) : ZMod 2) = 1 := by
        have hm : m + 2 = 2 * (k + 1) + 1 := by omega
        rw [hm]; exact zmod2_two_mul_add_one (k + 1)
      rw [hodd, one_mul]

/-- Positive-degree total acyclicity of `dressDGA n`. -/
theorem dressDGA_tot_acyclic (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {x : (dressDGA n).T}
    (hxm : x ∈ (dressDGA n).totPiece m) (hdx : (dressDGA n).d x = 0) :
    ∃ y : (dressDGA n).T, (dressDGA n).d y = x :=
  (dressDGA n).tot_acyclic_of_horiz_acyclic
    (fun p q hp => dressDGA_horiz_acyclic n p q hp)
    (fun q hq => dressDGA_col0_acyclic n q hq)
    hm hxm hdx

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

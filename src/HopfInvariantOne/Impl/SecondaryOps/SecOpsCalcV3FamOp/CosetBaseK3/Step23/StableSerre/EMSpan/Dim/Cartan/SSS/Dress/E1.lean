import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.Acyclic

/-!
# E₁ Page Fiber Homotopy Equivalence for the Dress Bisimplicial DGA

For `n ≥ 1`, every vertical fiber `dressColFiber n p σ` over `σ ∈ K(ℤ/2, n+1)_p` is
simplicially homotopy equivalent to `K(ℤ/2, n)` via evaluation at vertex `0` of `Δ^p`,
and horizontal face maps `dressMapH f` commute with this equivalence up to simplicial
homotopy (using `K(ℤ/2, n+1)_1 = {0}` for `n ≥ 1`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup

/-- For `n ≥ 1`, `EMCochain n 0` is trivial (`{0}`). -/
lemma emCochain_zero_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : EMCochain n 0) : c = 0 := by
  apply EMCochain.ext; intro α
  apply c.2 α
  intro hinj
  have hcard := Fintype.card_le_of_injective (fun i : Fin (n + 1) => α.toOrderHom i) hinj
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
  omega

/-- For `n ≥ 0`, `EMCocycle (n + 1) 0` is trivial (`{0}`). -/
lemma emCocycle_succ_zero_eq_zero (n : ℕ) (b : EMCocycle (n + 1) 0) :
    b.1 = 0 := by
  funext γ
  apply b.2.1 γ
  intro hinj
  have hcard := Fintype.card_le_of_injective (fun i : Fin (n + 2) => γ.toOrderHom i) hinj
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
  omega

/-- For `n ≥ 1`, `EMCocycle (n + 1) 1` is trivial (`{0}`). -/
lemma emCocycle_succ_one_eq_zero {n : ℕ} (hn : 1 ≤ n) (b : EMCocycle (n + 1) 1) :
    b.1 = 0 := by
  funext γ
  apply b.2.1 γ
  intro hinj
  have hcard := Fintype.card_le_of_injective (fun i : Fin (n + 2) => γ.toOrderHom i) hinj
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
  omega

/-- The vertical fiber simplicial set `{ x : DressObj n p q // x.base = σ }`. -/
def dressColFiber (n p : ℕ) (σ : (emSimpSet (n + 1)).obj p) : SimpSet where
  obj q := { x : DressObj n p q // x.base = σ }
  map g x := ⟨dressMapV g x.1, x.2⟩
  map_id x := Subtype.ext (dressMapV_id x.1)
  map_comp f g x := Subtype.ext (dressMapV_comp f g x.1)

/-- Evaluation of a fiber simplex at vertex `0` of `Δ^p`, landing in `emSimpSet n`. -/
def dressColFiberEval0 (n p : ℕ) (σ : (emSimpSet (n + 1)).obj p) :
    SimpMap (dressColFiber n p σ) (emSimpSet n) where
  toFun q x :=
    ⟨(x.1.lift.toFun q (const0To q p, 𝟙 (SimplexCategory.mk q))).1,
     (x.1.lift.toFun q (const0To q p, 𝟙 (SimplexCategory.mk q))).2,
     fun γ => by
       have hcomm := x.1.comm q (const0To q p) (𝟙 (SimplexCategory.mk q))
       have hfac : const0To q p = const0To q 0 ≫ const0To 0 p := by
         apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
       have h := congrArg (fun b : EMCocycle (n + 1) q => b.1 γ) hcomm
       dsimp only at h
       change ((emCoboundaryMap n).toFun q
         (x.1.lift.toFun q (const0To q p, 𝟙 (SimplexCategory.mk q)))).1 γ = 0
       rw [h, hfac, (emSimpSet (n + 1)).map_comp]
       have h0 := emCocycle_succ_zero_eq_zero n ((emSimpSet (n + 1)).map (const0To 0 p) x.1.base)
       change ((emSimpSet (n + 1)).map (const0To 0 p) x.1.base).1 (γ ≫ const0To q 0) = 0
       rw [h0]; rfl⟩
  naturality g x := by
    apply Subtype.ext; funext α
    have hnat := x.1.lift.naturality g (const0To _ p, 𝟙 _)
    have harg : (simpProd (stdSimp p) (stdSimp _)).map g (const0To _ p, 𝟙 _) =
        (const0To _ p, g) := by
      apply Prod.ext
      · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
      · change g ≫ 𝟙 _ = g; exact Category.comp_id g
    rw [harg] at hnat
    have hval := congrArg (fun c : EMCochain n _ => c.1 α) hnat
    simpa only [dressColFiber, dressMapV, emSimpSet, Category.id_comp] using hval

private abbrev addC {n m : ℕ} (a b : EMCochain n m) : EMCochain n m := a + b

/-- Inclusion `emSimpSet n → dressColFiber n p σ` using the cone section `emConeSection`. -/
def dressColFiberIncl (n p : ℕ) (σ : (emSimpSet (n + 1)).obj p) :
    SimpMap (emSimpSet n) (dressColFiber n p σ) where
  toFun q c :=
    ⟨{ base := σ
       lift :=
         { toFun := fun _ uv =>
             addC ((emCochainSimpSet n).map uv.1 (emConeSection n p σ))
               ((emCochainSimpSet n).map uv.2 ((emFiberIncl n).toFun q c))
           naturality := fun α uv => by
             apply EMCochain.ext; intro β
             change ((emCochainSimpSet n).map (α ≫ uv.1) (emConeSection n p σ)).1 β +
                 ((emCochainSimpSet n).map (α ≫ uv.2) ((emFiberIncl n).toFun q c)).1 β =
               ((emCochainSimpSet n).map α ((emCochainSimpSet n).map uv.1 (emConeSection n p σ))).1 β +
                 ((emCochainSimpSet n).map α ((emCochainSimpSet n).map uv.2 ((emFiberIncl n).toFun q c))).1 β
             rw [(emCochainSimpSet n).map_comp, (emCochainSimpSet n).map_comp] }
       comm := fun m u v => by
         apply Subtype.ext; ext γ
         change ((emCoboundaryMap n).toFun m
           (addC ((emCochainSimpSet n).map u (emConeSection n p σ))
             ((emCochainSimpSet n).map v ((emFiberIncl n).toFun q c)))).1 γ =
           ((emSimpSet (n + 1)).map u σ).1 γ
         rw [emCoboundaryMap_add]
         have h1 : ((emCoboundaryMap n).toFun m
             ((emCochainSimpSet n).map u (emConeSection n p σ))).1 γ =
             ((emSimpSet (n + 1)).map u σ).1 γ := by
           rw [(emCoboundaryMap n).naturality u (emConeSection n p σ),
               emCoboundaryMap_coneSection]
         have h2 : ((emCoboundaryMap n).toFun m
             ((emCochainSimpSet n).map v ((emFiberIncl n).toFun q c))).1 γ = 0 := by
           rw [(emCoboundaryMap n).naturality v ((emFiberIncl n).toFun q c)]
           exact emCoboundaryMap_fiberIncl n q c (γ ≫ v)
         rw [h1, h2, add_zero] }, rfl⟩
  naturality g c := by
    apply Subtype.ext; apply DressObj.ext rfl
    intro m u v
    apply EMCochain.ext; intro α
    change _ + ((emCochainSimpSet n).map v ((emFiberIncl n).toFun _ ((emSimpSet n).map g c))).1 α =
      _ + ((emCochainSimpSet n).map (v ≫ g) ((emFiberIncl n).toFun _ c)).1 α
    rw [(emCochainSimpSet n).map_comp, (emFiberIncl n).naturality]

private lemma coneSection_const0_eq_zero {n p m : ℕ} (hn : 1 ≤ n) (σ : (emSimpSet (n + 1)).obj p) :
    (emCochainSimpSet n).map (const0To m p) (emConeSection n p σ) = (0 : EMCochain n m) := by
  have hfac : const0To m p = const0To m 0 ≫ const0To 0 p := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
  rw [hfac, (emCochainSimpSet n).map_comp]
  have h0 : (emCochainSimpSet n).map (const0To 0 p) (emConeSection n p σ) = (0 : EMCochain n 0) :=
    emCochain_zero_eq_zero hn _
  rw [h0]; rfl

/-- Helper simplex morphism `u_w : [m] → [p]` switching from `0` to `u` along `v ≫ w`. -/
private def switchHom {p q m : ℕ} (u : SimplexCategory.mk m ⟶ SimplexCategory.mk p)
    (v : SimplexCategory.mk m ⟶ SimplexCategory.mk q)
    (w : SimplexCategory.mk q ⟶ SimplexCategory.mk 1) :
    SimplexCategory.mk m ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun i => if (v ≫ w).toOrderHom i = 0 then 0 else u.toOrderHom i,
     by
       intro a b hab
       dsimp only
       by_cases ha : (v ≫ w).toOrderHom a = 0
       · rw [if_pos ha]; exact Fin.zero_le _
       · have ha1 : (v ≫ w).toOrderHom a = 1 := by
           match h : (v ≫ w).toOrderHom a with
           | ⟨0, _⟩ => exact absurd h ha
           | ⟨1, _⟩ => rfl
         have hb1 : (v ≫ w).toOrderHom b = 1 := by
           have hle := (v ≫ w).toOrderHom.monotone hab
           rw [ha1] at hle
           exact le_antisymm (Fin.le_last _) hle
         have hb : (v ≫ w).toOrderHom b ≠ 0 := by rw [hb1]; decide
         rw [if_neg ha, if_neg hb]
         exact u.toOrderHom.monotone hab⟩

private lemma switchHom_comp {p q m₁ m₂ : ℕ} (α : SimplexCategory.mk m₁ ⟶ SimplexCategory.mk m₂)
    (u : SimplexCategory.mk m₂ ⟶ SimplexCategory.mk p)
    (v : SimplexCategory.mk m₂ ⟶ SimplexCategory.mk q)
    (w : SimplexCategory.mk q ⟶ SimplexCategory.mk 1) :
    switchHom (α ≫ u) (α ≫ v) w = α ≫ switchHom u v w := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

/-- Simplicial homotopy `dressColFiber n p σ × Δ¹ → dressColFiber n p σ` between
`incl ∘ eval0` (at `0`) and `id` (at `1`). -/
def dressColFiberContract (n p : ℕ) (σ : (emSimpSet (n + 1)).obj p) :
    SimpMap (simpProd (dressColFiber n p σ) stdSimpSet1) (dressColFiber n p σ) where
  toFun q xw :=
    ⟨{ base := σ
       lift :=
         { toFun := fun m uv =>
             let uw := switchHom uv.1 uv.2 xw.2
             addC (addC (xw.1.1.lift.toFun m (uw, uv.2))
               ((emCochainSimpSet n).map uw (emConeSection n p σ)))
               ((emCochainSimpSet n).map uv.1 (emConeSection n p σ))
           naturality := fun α uv => by
             apply EMCochain.ext; intro β
             have hnat := xw.1.1.lift.naturality α (switchHom uv.1 uv.2 xw.2, uv.2)
             have hval := congrArg (fun c : EMCochain n _ => c.1 β) hnat
             dsimp only at hval
             change (xw.1.1.lift.toFun _ (switchHom (α ≫ uv.1) (α ≫ uv.2) xw.2, α ≫ uv.2)).1 β +
                 ((emCochainSimpSet n).map (switchHom (α ≫ uv.1) (α ≫ uv.2) xw.2) (emConeSection n p σ)).1 β +
                 ((emCochainSimpSet n).map (α ≫ uv.1) (emConeSection n p σ)).1 β =
               ((emCochainSimpSet n).map α (xw.1.1.lift.toFun _ (switchHom uv.1 uv.2 xw.2, uv.2))).1 β +
                 ((emCochainSimpSet n).map α ((emCochainSimpSet n).map (switchHom uv.1 uv.2 xw.2) (emConeSection n p σ))).1 β +
                 ((emCochainSimpSet n).map α ((emCochainSimpSet n).map uv.1 (emConeSection n p σ))).1 β
             rw [switchHom_comp]
             erw [hval]
             rw [(emCochainSimpSet n).map_comp, (emCochainSimpSet n).map_comp] }
       comm := fun m u v => by
         apply Subtype.ext; ext γ
         change ((emCoboundaryMap n).toFun m
           (addC (addC (xw.1.1.lift.toFun m (switchHom u v xw.2, v))
             ((emCochainSimpSet n).map (switchHom u v xw.2) (emConeSection n p σ)))
             ((emCochainSimpSet n).map u (emConeSection n p σ)))).1 γ =
           ((emSimpSet (n + 1)).map u σ).1 γ
         rw [emCoboundaryMap_add, emCoboundaryMap_add]
         have h1 := congrArg (fun b : EMCocycle (n + 1) m => b.1 γ)
           (xw.1.1.comm m (switchHom u v xw.2) v)
         dsimp only at h1
         rw [xw.1.2] at h1
         have h2 : ((emCoboundaryMap n).toFun m
             ((emCochainSimpSet n).map (switchHom u v xw.2) (emConeSection n p σ))).1 γ =
             ((emSimpSet (n + 1)).map (switchHom u v xw.2) σ).1 γ := by
           rw [(emCoboundaryMap n).naturality (switchHom u v xw.2) (emConeSection n p σ),
               emCoboundaryMap_coneSection]
         have h3 : ((emCoboundaryMap n).toFun m
             ((emCochainSimpSet n).map u (emConeSection n p σ))).1 γ =
             ((emSimpSet (n + 1)).map u σ).1 γ := by
           rw [(emCoboundaryMap n).naturality u (emConeSection n p σ),
               emCoboundaryMap_coneSection]
         rw [h1, h2, h3, CharTwo.add_self_eq_zero, zero_add] }, rfl⟩
  naturality g xw := by
    apply Subtype.ext; apply DressObj.ext rfl
    intro m u v
    apply EMCochain.ext; intro β
    rfl

private lemma simpMap_ext' {S T : SimpSet} {f g : SimpMap S T}
    (h : ∀ m x, f.toFun m x = g.toFun m x) : f = g := by
  cases f; cases g; congr; funext m x; exact h m x

/-- `dressColFiberEval0` and `dressColFiberIncl` are mutually inverse on simplicial cohomology. -/
lemma dressColFiberEval0_incl_cohom {n p q : ℕ} (hn : 1 ≤ n) (σ : (emSimpSet (n + 1)).obj p) :
    (simpCohomologyMap (dressColFiberIncl n p σ) q).comp
      (simpCohomologyMap (dressColFiberEval0 n p σ) q) = LinearMap.id := by
  rw [← simpCohomologyMap_comp]
  have hcomp : simpMapComp (dressColFiberEval0 n p σ) (dressColFiberIncl n p σ) =
      simpMapId (emSimpSet n) := by
    apply simpMap_ext'; intro m c
    apply Subtype.ext; funext α
    change ((emCochainSimpSet n).map (const0To m p) (emConeSection n p σ)).1 α +
        ((emCochainSimpSet n).map (𝟙 _) ((emFiberIncl n).toFun m c)).1 α = c.1 α
    rw [coneSection_const0_eq_zero hn σ, (emCochainSimpSet n).map_id]
    change 0 + c.1 α = c.1 α
    rw [zero_add]
  rw [hcomp, simpCohomologyMap_id]

lemma dressColFiberIncl_eval0_cohom {n p q : ℕ} (hn : 1 ≤ n) (σ : (emSimpSet (n + 1)).obj p) :
    (simpCohomologyMap (dressColFiberEval0 n p σ) q).comp
      (simpCohomologyMap (dressColFiberIncl n p σ) q) = LinearMap.id := by
  rw [← simpCohomologyMap_comp]
  have hhom := simpCohomologyMap_homotopic (dressColFiberContract n p σ) q
  have h0 : simpMapComp (dressColFiberContract n p σ) (cylIncl0 (dressColFiber n p σ)) =
      simpMapComp (dressColFiberIncl n p σ) (dressColFiberEval0 n p σ) := by
    apply simpMap_ext'; intro m x
    apply Subtype.ext; apply DressObj.ext
    · rfl
    · intro k u v
      apply EMCochain.ext; intro α
      have huw : switchHom u v (const0Hom m) = const0To k p := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        change (if (0 : Fin 2) = 0 then (0 : Fin (p + 1)) else u.toOrderHom i) = 0
        exact if_pos rfl
      change (x.1.lift.toFun k (switchHom u v (const0Hom m), v)).1 α +
          ((emCochainSimpSet n).map (switchHom u v (const0Hom m)) (emConeSection n p σ)).1 α +
          ((emCochainSimpSet n).map u (emConeSection n p σ)).1 α =
        ((emCochainSimpSet n).map u (emConeSection n p σ)).1 α +
          ((emCochainSimpSet n).map v (x.1.lift.toFun m (const0To m p, 𝟙 _))).1 α
      have hnat := congrArg (fun c : EMCochain n k => c.1 α)
        (x.1.lift.naturality v (const0To m p, 𝟙 _))
      have harg : (simpProd (stdSimp p) (stdSimp m)).map v (const0To m p, 𝟙 _) =
          (const0To k p, v) := by
        apply Prod.ext
        · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
        · change v ≫ 𝟙 _ = v; exact Category.comp_id v
      dsimp only at hnat
      rw [harg] at hnat
      rw [huw, coneSection_const0_eq_zero hn σ]
      change (x.1.lift.toFun k (const0To k p, v)).1 α + 0 +
          ((emCochainSimpSet n).map u (emConeSection n p σ)).1 α = _
      rw [add_zero, hnat, add_comm]
  have h1 : simpMapComp (dressColFiberContract n p σ) (cylIncl1 (dressColFiber n p σ)) =
      simpMapId (dressColFiber n p σ) := by
    apply simpMap_ext'; intro m x
    apply Subtype.ext; apply DressObj.ext
    · exact x.2.symm
    · intro k u v
      apply EMCochain.ext; intro α
      have huw : switchHom u v (const1Hom m) = u := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        change (if (1 : Fin 2) = 0 then (0 : Fin (p + 1)) else u.toOrderHom i) = u.toOrderHom i
        exact if_neg (by decide)
      change (x.1.lift.toFun k (switchHom u v (const1Hom m), v)).1 α +
          ((emCochainSimpSet n).map (switchHom u v (const1Hom m)) (emConeSection n p σ)).1 α +
          ((emCochainSimpSet n).map u (emConeSection n p σ)).1 α =
        (x.1.lift.toFun k (u, v)).1 α
      rw [huw, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h0, h1, simpCohomologyMap_id] at hhom
  exact hhom

/-- Horizontal simplicial map on vertical fibers `dressColFiber n p₂ σ → dressColFiber n p₁ (f^* σ)`. -/
def dressColFiberMapH {n p₁ p₂ : ℕ} (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (σ : (emSimpSet (n + 1)).obj p₂) :
    SimpMap (dressColFiber n p₂ σ) (dressColFiber n p₁ ((emSimpSet (n + 1)).map f σ)) where
  toFun q x := ⟨dressMapH f x.1, by change (emSimpSet (n + 1)).map f x.1.base = _; rw [x.2]⟩
  naturality g x := Subtype.ext (dressMapH_dressMapV_comm f g x.1).symm

/-- Edge `[1] → [p₂]` connecting vertex `0` to `f(0)`. -/
def edgeToImage0 {p₁ p₂ : ℕ} (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂) :
    SimplexCategory.mk 1 ⟶ SimplexCategory.mk p₂ :=
  SimplexCategory.mkHom
    ⟨fun i => if i = 0 then 0 else f.toOrderHom 0,
     by
       intro a b hab
       fin_cases a <;> fin_cases b
       · exact le_rfl
       · exact Fin.zero_le _
       · exact absurd hab (by decide)
       · exact le_rfl⟩

/-- Simplicial homotopy between `eval0` and `eval0 ∘ dressColFiberMapH f` using `K(ℤ/2, n+1)_1 = {0}`. -/
def dressColFiberEvalHomotopy {n p₁ p₂ : ℕ} (hn : 1 ≤ n)
    (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (σ : (emSimpSet (n + 1)).obj p₂) :
    SimpMap (simpProd (dressColFiber n p₂ σ) stdSimpSet1) (emSimpSet n) where
  toFun q xw :=
    ⟨(xw.1.1.lift.toFun q (xw.2 ≫ edgeToImage0 f, 𝟙 (SimplexCategory.mk q))).1,
     (xw.1.1.lift.toFun q (xw.2 ≫ edgeToImage0 f, 𝟙 (SimplexCategory.mk q))).2,
     fun γ => by
       have hcomm := xw.1.1.comm q (xw.2 ≫ edgeToImage0 f) (𝟙 (SimplexCategory.mk q))
       have h := congrArg (fun b : EMCocycle (n + 1) q => b.1 γ) hcomm
       dsimp only at h
       change ((emCoboundaryMap n).toFun q _).1 γ = 0
       rw [h, (emSimpSet (n + 1)).map_comp]
       have h0 := emCocycle_succ_one_eq_zero hn ((emSimpSet (n + 1)).map (edgeToImage0 f) xw.1.1.base)
       change ((emSimpSet (n + 1)).map (edgeToImage0 f) xw.1.1.base).1 (γ ≫ xw.2) = 0
       rw [h0]; rfl⟩
  naturality g xw := by
    apply Subtype.ext; funext α
    have hnat := xw.1.1.lift.naturality g (xw.2 ≫ edgeToImage0 f, 𝟙 _)
    have harg : (simpProd (stdSimp p₂) (stdSimp _)).map g (xw.2 ≫ edgeToImage0 f, 𝟙 _) =
        ((g ≫ xw.2) ≫ edgeToImage0 f, g) := by
      apply Prod.ext
      · exact (Category.assoc g xw.2 (edgeToImage0 f)).symm
      · change g ≫ 𝟙 _ = g; exact Category.comp_id g
    rw [harg] at hnat
    have hval := congrArg (fun c : EMCochain n _ => c.1 α) hnat
    simpa only [simpProd, dressColFiber, dressMapV, emSimpSet, Category.id_comp] using hval

/-- `dressColFiberMapH f` commutes with `dressColFiberEval0` on simplicial cohomology. -/
lemma dressColFiberMapH_eval0_cohom {n p₁ p₂ : ℕ} (hn : 1 ≤ n)
    (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂)
    (σ : (emSimpSet (n + 1)).obj p₂) (q : ℕ) :
    (simpCohomologyMap (dressColFiberMapH f σ) q).comp
      (simpCohomologyMap (dressColFiberEval0 n p₁ ((emSimpSet (n + 1)).map f σ)) q) =
      simpCohomologyMap (dressColFiberEval0 n p₂ σ) q := by
  rw [← simpCohomologyMap_comp]
  have hhom := simpCohomologyMap_homotopic (dressColFiberEvalHomotopy hn f σ) q
  have h0 : simpMapComp (dressColFiberEvalHomotopy hn f σ) (cylIncl0 (dressColFiber n p₂ σ)) =
      dressColFiberEval0 n p₂ σ := by
    apply simpMap_ext'; intro m x
    apply Subtype.ext; funext α
    have heq : const0Hom m ≫ edgeToImage0 f = const0To m p₂ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
    change (x.1.lift.toFun m (const0Hom m ≫ edgeToImage0 f, 𝟙 _)).1 α =
      (x.1.lift.toFun m (const0To m p₂, 𝟙 _)).1 α
    rw [heq]
  have h1 : simpMapComp (dressColFiberEvalHomotopy hn f σ) (cylIncl1 (dressColFiber n p₂ σ)) =
      simpMapComp (dressColFiberEval0 n p₁ ((emSimpSet (n + 1)).map f σ)) (dressColFiberMapH f σ) := by
    apply simpMap_ext'; intro m x
    apply Subtype.ext; funext α
    have heq : const1Hom m ≫ edgeToImage0 f = const0To m p₁ ≫ f := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
    change (x.1.lift.toFun m (const1Hom m ≫ edgeToImage0 f, 𝟙 _)).1 α =
      (x.1.lift.toFun m (const0To m p₁ ≫ f, 𝟙 _)).1 α
    rw [heq]
  rw [h0, h1] at hhom
  exact hhom.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

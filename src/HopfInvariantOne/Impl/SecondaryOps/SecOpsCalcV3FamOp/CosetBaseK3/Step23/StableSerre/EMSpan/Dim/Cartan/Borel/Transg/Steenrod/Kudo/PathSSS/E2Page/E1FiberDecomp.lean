import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology

/-!
# Cellwise Fiber Decomposition for `emPathProj n`

Provides the cone section `emConeSec`, the trivialization `cellTrivMap : Δ^p × K(ℤ₂, n) → E(ℤ₂, n)`
over each base `p`-simplex `τ`, the restriction `cellPullback : F^p → RelProdCochain`, and the
assembly map `cellAssemble : (∏_τ RelProdCochain) → F^p`, together with the key `1 ≤ n` vanishing
lemma `emPath_map_const_eq_zero` for constant simplex morphisms.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1FiberDecomp

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso

/-! ### Part 1: Additive structure and cone section on `emPathSimpSet n` -/

/-- Zero `n`-cochain on `Δ^m`. -/
def zeroEMPathCochain (n m : ℕ) : (emPathSimpSet n).obj m :=
  ⟨fun _ => 0, fun _ _ => rfl⟩

/-- Pointwise mod-2 sum of `n`-cochains on `Δ^m`. -/
def emPathAdd {n m : ℕ} (e₁ e₂ : (emPathSimpSet n).obj m) : (emPathSimpSet n).obj m :=
  ⟨fun α => e₁.1 α + e₂.1 α, fun α hα => by dsimp only; rw [e₁.2 α hα, e₂.2 α hα, add_zero]⟩

lemma emPathAdd_zero_left {n m : ℕ} (e : (emPathSimpSet n).obj m) :
    emPathAdd (zeroEMPathCochain n m) e = e := by
  apply Subtype.ext; funext α; exact zero_add _

lemma emPathAdd_self {n m : ℕ} (e : (emPathSimpSet n).obj m) :
    emPathAdd e e = zeroEMPathCochain n m := by
  apply Subtype.ext; funext α; exact CharTwo.add_self_eq_zero _

lemma emPathAdd_comm {n m : ℕ} (e₁ e₂ : (emPathSimpSet n).obj m) :
    emPathAdd e₁ e₂ = emPathAdd e₂ e₁ := by
  apply Subtype.ext; funext α; exact add_comm _ _

lemma emPathAdd_assoc {n m : ℕ} (e₁ e₂ e₃ : (emPathSimpSet n).obj m) :
    emPathAdd (emPathAdd e₁ e₂) e₃ = emPathAdd e₁ (emPathAdd e₂ e₃) := by
  apply Subtype.ext; funext α; exact add_assoc _ _ _

lemma emPath_map_add {n m k : ℕ} (α : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
    (e₁ e₂ : (emPathSimpSet n).obj m) :
    (emPathSimpSet n).map α (emPathAdd e₁ e₂) =
      emPathAdd ((emPathSimpSet n).map α e₁) ((emPathSimpSet n).map α e₂) :=
  rfl

/-- Pointwise mod-2 sum of `n`-cocycles on `Δ^m`. -/
def emCocycleAdd {n m : ℕ} (f₁ f₂ : (emSimpSet n).obj m) : (emSimpSet n).obj m :=
  ⟨fun α => f₁.1 α + f₂.1 α,
   fun α hα => by dsimp only; rw [f₁.2.1 α hα, f₂.2.1 α hα, add_zero],
   fun γ => by dsimp only; rw [Finset.sum_add_distrib, f₁.2.2 γ, f₂.2.2 γ, add_zero]⟩

lemma emCocycleAdd_zero_right {n m : ℕ} (f : (emSimpSet n).obj m)
    (z : (emSimpSet n).obj m) (hz : z.1 = fun _ => 0) :
    emCocycleAdd f z = f := by
  apply Subtype.ext; funext α; change f.1 α + z.1 α = f.1 α; rw [hz]; exact add_zero _

lemma emPathFiberIncl_add {n m : ℕ} (f₁ f₂ : (emSimpSet n).obj m) :
    (emPathFiberIncl n).toFun m (emCocycleAdd f₁ f₂) =
      emPathAdd ((emPathFiberIncl n).toFun m f₁) ((emPathFiberIncl n).toFun m f₂) :=
  rfl

lemma emPathProj_add_fiber {n m : ℕ} (e : (emPathSimpSet n).obj m) (f : (emSimpSet n).obj m) :
    (emPathProj n).toFun m (emPathAdd e ((emPathFiberIncl n).toFun m f)) =
      (emPathProj n).toFun m e := by
  apply Subtype.ext; funext γ
  change (∑ i : Fin (n + 2), (e.1 (SimplexCategory.δ i ≫ γ) + f.1 (SimplexCategory.δ i ≫ γ))) =
    ∑ i : Fin (n + 2), e.1 (SimplexCategory.δ i ≫ γ)
  rw [Finset.sum_add_distrib, f.2.2 γ, add_zero]

/-- Fiber difference of two path cochains with the same base projection. -/
def emPathFiberDiff {n m : ℕ} (e₁ e₂ : (emPathSimpSet n).obj m)
    (h : (emPathProj n).toFun m e₁ = (emPathProj n).toFun m e₂) : (emSimpSet n).obj m :=
  ⟨fun α => e₁.1 α + e₂.1 α,
   fun α hα => by dsimp only; rw [e₁.2 α hα, e₂.2 α hα, add_zero],
   fun γ => by
     dsimp only; rw [Finset.sum_add_distrib]
     have hγ := congrArg (fun c : (emSimpSet (n + 1)).obj m => c.1 γ) h
     change (∑ i : Fin (n + 2), e₁.1 (SimplexCategory.δ i ≫ γ)) =
       ∑ i : Fin (n + 2), e₂.1 (SimplexCategory.δ i ≫ γ) at hγ
     rw [hγ]; exact CharTwo.add_self_eq_zero _⟩

lemma emPathAdd_fiberDiff {n m : ℕ} (e₁ e₂ : (emPathSimpSet n).obj m)
    (h : (emPathProj n).toFun m e₁ = (emPathProj n).toFun m e₂) :
    emPathAdd e₂ ((emPathFiberIncl n).toFun m (emPathFiberDiff e₁ e₂ h)) = e₁ := by
  apply Subtype.ext; funext α
  change e₂.1 α + (e₁.1 α + e₂.1 α) = e₁.1 α
  rw [add_comm (e₁.1 α), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma emPathFiberDiff_add {n m : ℕ} (e : (emPathSimpSet n).obj m) (f : (emSimpSet n).obj m)
    (h : (emPathProj n).toFun m (emPathAdd e ((emPathFiberIncl n).toFun m f)) =
      (emPathProj n).toFun m e) :
    emPathFiberDiff (emPathAdd e ((emPathFiberIncl n).toFun m f)) e h = f := by
  apply Subtype.ext; funext α
  change (e.1 α + f.1 α) + e.1 α = f.1 α
  rw [add_comm (e.1 α), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Insert vertex `0` at the beginning of a simplex morphism `α : [n] → [k]`. -/
private def emInsert0 {n k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k :=
  SimplexCategory.mkHom
    ⟨fun i => Fin.cases (0 : Fin (k + 1)) (fun j => α.toOrderHom j) i, fun a b =>
      Fin.cases (fun _ => Fin.zero_le _)
        (fun a' => Fin.cases
          (fun hab => False.elim (Nat.not_lt.mpr hab (Fin.succ_pos a')))
          (fun _ hab => α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)) b) a⟩

/-- Cone section `emConeSec n k : (emSimpSet (n + 1)).obj k → (emPathSimpSet n).obj k`. -/
def emConeSec (n k : ℕ) (τ : (emSimpSet (n + 1)).obj k) : (emPathSimpSet n).obj k :=
  ⟨fun α => τ.1 (emInsert0 α), fun α hα => by
    apply τ.2.1; intro hinj; apply hα; intro a b hab
    exact Fin.succ_injective _ (hinj (by change α.toOrderHom a = α.toOrderHom b; exact hab))⟩

lemma emPathProj_coneSec (n k : ℕ) (τ : (emSimpSet (n + 1)).obj k) :
    (emPathProj n).toFun k (emConeSec n k τ) = τ := by
  apply Subtype.ext; funext γ
  have hcoc := τ.2.2 (emInsert0 γ)
  rw [Fin.sum_univ_succ] at hcoc
  have h0 : SimplexCategory.δ 0 ≫ emInsert0 γ = γ := by
    apply SimplexCategory.Hom.ext; ext i; rfl
  have hsucc : ∀ i : Fin (n + 2),
      SimplexCategory.δ i.succ ≫ emInsert0 γ = emInsert0 (SimplexCategory.δ i ≫ γ) := by
    intro i; apply SimplexCategory.Hom.ext; ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · change ((emInsert0 γ).toOrderHom (i.succ.succAbove 0)).1 = 0
      rw [Fin.succAbove_of_castSucc_lt _ 0 (Fin.succ_pos i)]; rfl
    · change ((emInsert0 γ).toOrderHom (i.succ.succAbove j'.succ)).1 =
        (γ.toOrderHom (i.succAbove j')).1
      rw [Fin.succ_succAbove_succ]; rfl
  rw [h0] at hcoc
  change (∑ i : Fin (n + 2), τ.1 (emInsert0 (SimplexCategory.δ i ≫ γ))) = τ.1 γ
  have hsum : (∑ i : Fin (n + 2), τ.1 (emInsert0 (SimplexCategory.δ i ≫ γ))) =
      ∑ i : Fin (n + 2), τ.1 (SimplexCategory.δ i.succ ≫ emInsert0 γ) :=
    Finset.sum_congr rfl fun i _ => by rw [hsucc i]
  rw [hsum]
  have h2 := congrArg (fun z : ZMod 2 => τ.1 γ + z) hcoc
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h2

/-! ### Part 2: Vanishing under constant morphisms when `1 ≤ n` -/

lemma emPath_map_const_eq_zero {n : ℕ} (hn : 1 ≤ n) {m k : ℕ}
    (c : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (hconst : ∀ a b : Fin (m + 1), c.toOrderHom a = c.toOrderHom b)
    (e : (emPathSimpSet n).obj k) :
    (emPathSimpSet n).map c e = zeroEMPathCochain n m := by
  apply Subtype.ext; funext γ
  apply e.2 (γ ≫ c)
  intro hinj
  let i0 : Fin ((SimplexCategory.mk n).len + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let i1 : Fin ((SimplexCategory.mk n).len + 1) := ⟨1, by change 1 < n + 1; omega⟩
  have heq : i0 = i1 := hinj (hconst (γ.toOrderHom i0) (γ.toOrderHom i1))
  have hval := congrArg Fin.val heq
  dsimp only [i0, i1] at hval; omega

lemma emSimp_map_const_eq_zero {n : ℕ} (hn : 1 ≤ n) {m k : ℕ}
    (c : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (hconst : ∀ a b : Fin (m + 1), c.toOrderHom a = c.toOrderHom b)
    (f : (emSimpSet n).obj k) :
    ((emSimpSet n).map c f).1 = fun _ => 0 := by
  funext γ
  apply f.2.1 (γ ≫ c)
  intro hinj
  let i0 : Fin ((SimplexCategory.mk n).len + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let i1 : Fin ((SimplexCategory.mk n).len + 1) := ⟨1, by change 1 < n + 1; omega⟩
  have heq : i0 = i1 := hinj (hconst (γ.toOrderHom i0) (γ.toOrderHom i1))
  have hval := congrArg Fin.val heq
  dsimp only [i0, i1] at hval; omega

lemma back_comp_const_of_front_eq_id {p q : ℕ}
    (α : SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p)
    (hfront : frontSimplexHom p q ≫ α = 𝟙 (SimplexCategory.mk p)) :
    ∀ a b : Fin (q + 1),
      (backSimplexHom p q ≫ α).toOrderHom a = (backSimplexHom p q ≫ α).toOrderHom b := by
  have hlast : ∀ a : Fin (q + 1), (backSimplexHom p q ≫ α).toOrderHom a = Fin.last p := by
    intro a
    have hp : (α.toOrderHom ((frontSimplexHom p q).toOrderHom (Fin.last p))).1 = p := by
      have := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk p =>
        (f.toOrderHom (Fin.last p)).1) hfront
      simpa using this
    have hle : (frontSimplexHom p q).toOrderHom (Fin.last p) ≤ (backSimplexHom p q).toOrderHom a := by
      show p ≤ p + a.1; omega
    have hge : p ≤ (α.toOrderHom ((backSimplexHom p q).toOrderHom a)).1 :=
      calc p = (α.toOrderHom ((frontSimplexHom p q).toOrderHom (Fin.last p))).1 := hp.symm
        _ ≤ (α.toOrderHom ((backSimplexHom p q).toOrderHom a)).1 := α.toOrderHom.monotone hle
    have hlt := (α.toOrderHom ((backSimplexHom p q).toOrderHom a)).isLt
    simp only [SimplexCategory.len_mk] at hlt
    exact Fin.ext (by show (α.toOrderHom ((backSimplexHom p q).toOrderHom a)).1 = p; omega)
  intro a b; rw [hlast a, hlast b]

/-! ### Part 3: Cellwise trivialization, pullback, and assembly -/

/-- Local trivialization `Δ^p × K(ℤ₂, n) → E(ℤ₂, n)` over a base `p`-simplex `τ`. -/
def cellTrivMap (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) :
    SimpMap (simpProd (stdSimp p) (emSimpSet n)) (emPathSimpSet n) where
  toFun m px := emPathAdd ((emPathSimpSet n).map px.1 (emConeSec n p τ))
    ((emPathFiberIncl n).toFun m px.2)
  naturality α px := by
    dsimp only [simpProd, stdSimp]
    rw [emPath_map_add, ← (emPathSimpSet n).map_comp, (emPathFiberIncl n).naturality]

lemma emPathProj_cellTrivMap (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) (m : ℕ)
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk p) (f : (emSimpSet n).obj m) :
    (emPathProj n).toFun m ((cellTrivMap n p τ).toFun m (α, f)) =
      (emSimpSet (n + 1)).map α τ := by
  dsimp only [cellTrivMap]
  rw [emPathProj_add_fiber, (emPathProj n).naturality, emPathProj_coneSec]

lemma inSkel_of_not_surj {S : SimpSet} {p m : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk p) (τ : S.obj p)
    (hns : ¬ Function.Surjective α.toOrderHom) :
    ∃ p', p = p' + 1 ∧ InSkel S p' (S.map α τ) := by
  obtain ⟨r, β, ι, hr, hβ_surj, hι_inj, hfac⟩ := epi_mono_factor α
  have hrlt : r < p := by
    by_contra hge
    have hreq : r = p := by omega
    subst hreq
    have hι_surj : Function.Surjective ι.toOrderHom := Finite.injective_iff_surjective.mp hι_inj
    exact hns (by rw [← hfac]; exact hι_surj.comp hβ_surj)
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact ⟨p', rfl, r, β, S.map ι τ, by omega, by rw [← S.map_comp, hfac]⟩

private lemma le_of_surj_hom {m r : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk r)
    (hsurj : Function.Surjective α.toOrderHom) : r ≤ m := by
  have hcard := Fintype.card_le_of_surjective α.toOrderHom hsurj
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
  omega

/-- Pullback of a filtration-`p` cochain to `RelProdCochain (emSimpSet n) p m` over `τ`. -/
def cellPullback (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) (m : ℕ) :
    skelFilt (emPathProj n) p m →ₗ[ZMod 2] RelProdCochain (emSimpSet n) p m where
  toFun φ :=
    ⟨simpCochainPullback (cellTrivMap n p τ) m φ.1, fun α f hns => by
      obtain ⟨p', hp', hskel⟩ := inSkel_of_not_surj α τ hns
      subst hp'
      apply φ.2
      rw [emPathProj_cellTrivMap]
      exact hskel⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma cellPullback_coboundary (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) (m : ℕ)
    (φ : skelFilt (emPathProj n) p m) :
    relProdCoboundary (emSimpSet n) p m (cellPullback n p τ m φ) =
      cellPullback n p τ (m + 1)
        ⟨simpCoboundary (emPathSimpSet n) m φ.1, (emPathDGA n).d_filt p m φ.1 φ.2⟩ :=
  Subtype.ext (simpCoboundary_pullback (cellTrivMap n p τ) m φ.1).symm

lemma cellPullback_eq_zero_of_succ_filt (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) (m : ℕ)
    (φ : skelFilt (emPathProj n) p m) (hsucc : φ.1 ∈ skelFilt (emPathProj n) (p + 1) m) :
    cellPullback n p τ m φ = 0 := by
  apply Subtype.ext; ext ⟨α, f⟩
  apply hsucc
  rw [emPathProj_cellTrivMap]
  exact ⟨p, α, τ, le_rfl, rfl⟩

lemma cellPullback_eq_zero_of_deg (n p : ℕ) (τ : (emSimpSet (n + 1)).obj p) (m : ℕ)
    (hdeg : IsDegenerate (emSimpSet (n + 1)) τ) (φ : skelFilt (emPathProj n) p m) :
    cellPullback n p τ m φ = 0 := by
  apply Subtype.ext; ext ⟨α, f⟩
  rcases hdeg with ⟨r, β, τ', hr, hτ⟩
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  apply φ.2
  rw [emPathProj_cellTrivMap, ← hτ, ← (emSimpSet (n + 1)).map_comp]
  exact ⟨r, α ≫ β, τ', by omega, rfl⟩

/-- Assemble a family of relative cochains indexed by base `p`-simplices into a filtration-`p`
cochain on `emPathSimpSet n`. -/
noncomputable def cellAssemble (n p m : ℕ)
    (g : (emSimpSet (n + 1)).obj p → RelProdCochain (emSimpSet n) p m) :
    skelFilt (emPathProj n) p m :=
  ⟨fun e =>
    let dec := nondeg_decomp (emSimpSet (n + 1)) ((emPathProj n).toFun m e)
    let r := dec.choose
    let α := dec.choose_spec.choose
    let τ := dec.choose_spec.choose_spec.choose
    let hspec := dec.choose_spec.choose_spec.choose_spec
    if hr : r = p then
      let α' : SimplexCategory.mk m ⟶ SimplexCategory.mk p := hr ▸ α
      let τ' : (emSimpSet (n + 1)).obj p := hr ▸ τ
      have hproj : (emPathProj n).toFun m e =
          (emPathProj n).toFun m ((emPathSimpSet n).map α' (emConeSec n p τ')) := by
        rw [(emPathProj n).naturality, emPathProj_coneSec]
        subst hr; exact hspec.2.2.symm
      (g τ').1 (α', emPathFiberDiff e ((emPathSimpSet n).map α' (emConeSec n p τ')) hproj)
    else 0,
   by
     cases p with
     | zero => trivial
     | succ p =>
       intro e ⟨k, γ, σ, hk, hmap⟩
       dsimp only
       split_ifs with hr
       · exfalso
         have dec := nondeg_decomp (emSimpSet (n + 1)) ((emPathProj n).toFun m e)
         have hspec := dec.choose_spec.choose_spec.choose_spec
         obtain ⟨r', β', τ', hβ'_surj, hnd', hσ⟩ := nondeg_decomp (emSimpSet (n + 1)) σ
         have hr'k : r' ≤ k := le_of_surj_hom β' hβ'_surj
         obtain ⟨r'', γ'', ι'', hr''r', hγ''_surj, hι''_inj, hfac⟩ := epi_mono_factor (γ ≫ β')
         obtain ⟨r₃, δ₃, τ₃, hδ₃_surj, hnd₃, hτ₃⟩ :=
           nondeg_decomp (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map ι'' τ')
         have hr₃ : r₃ ≤ r'' := le_of_surj_hom δ₃ hδ₃_surj
         have heq : (emSimpSet (n + 1)).map dec.choose_spec.choose dec.choose_spec.choose_spec.choose =
             (emSimpSet (n + 1)).map (γ'' ≫ δ₃) τ₃ := by
           rw [(emSimpSet (n + 1)).map_comp, hτ₃, ← (emSimpSet (n + 1)).map_comp, hfac,
             (emSimpSet (n + 1)).map_comp, hσ, hmap, hspec.2.2]
         have hsurj₃ : Function.Surjective (γ'' ≫ δ₃).toOrderHom := hδ₃_surj.comp hγ''_surj
         obtain ⟨heq_r, _, _⟩ := eilenberg_zilber_unique _ _ hspec.1 hsurj₃ _ _
           hspec.2.1 hnd₃ heq
         omega
       · rfl⟩

lemma cellPullback_cellAssemble (n p m : ℕ)
    (g : (emSimpSet (n + 1)).obj p → RelProdCochain (emSimpSet n) p m)
    (hg_deg : ∀ τ, IsDegenerate (emSimpSet (n + 1)) τ → g τ = 0)
    (τ : (emSimpSet (n + 1)).obj p) :
    cellPullback n p τ m (cellAssemble n p m g) = g τ := by
  by_cases hdeg : IsDegenerate (emSimpSet (n + 1)) τ
  · rw [cellPullback_eq_zero_of_deg n p τ m hdeg, hg_deg τ hdeg]
  · apply Subtype.ext; ext ⟨α, f⟩
    by_cases hsurj : Function.Surjective α.toOrderHom
    · simp only [cellPullback, simpCochainPullback, cellAssemble, LinearMap.coe_mk, AddHom.coe_mk]
      have hdec := nondeg_decomp (emSimpSet (n + 1))
        ((emPathProj n).toFun m ((cellTrivMap n p τ).toFun m (α, f)))
      have hspec := hdec.choose_spec.choose_spec.choose_spec
      have heq : (emSimpSet (n + 1)).map hdec.choose_spec.choose
          hdec.choose_spec.choose_spec.choose = (emSimpSet (n + 1)).map α τ := by
        rw [hspec.2.2, emPathProj_cellTrivMap]
      obtain ⟨hr, hα, hτ⟩ := eilenberg_zilber_unique _ _ hspec.1 hsurj _ _ hspec.2.1 hdeg heq
      rw [dif_pos hr]
      have hα' : (hr ▸ hdec.choose_spec.choose : SimplexCategory.mk m ⟶ SimplexCategory.mk p) = α := hα
      have hτ' : (hr ▸ hdec.choose_spec.choose_spec.choose : (emSimpSet (n + 1)).obj p) = τ := hτ
      simp only [hτ', hα']
      rw [show emPathFiberDiff ((cellTrivMap n p τ).toFun m (α, f))
        ((emPathSimpSet n).map α (emConeSec n p τ)) _ = f from emPathFiberDiff_add _ f _]
    · rw [(cellPullback n p τ m (cellAssemble n p m g)).2 α f hsurj, (g τ).2 α f hsurj]

lemma mem_succ_filt_of_cellPullback_eq_zero (n p m : ℕ) (φ : skelFilt (emPathProj n) p m)
    (hzero : ∀ τ : (emSimpSet (n + 1)).obj p, cellPullback n p τ m φ = 0) :
    φ.1 ∈ skelFilt (emPathProj n) (p + 1) m := by
  intro e ⟨k, γ, σ, hk, hmap⟩
  obtain ⟨r', β', τ', hβ'_surj, hnd', hσ⟩ := nondeg_decomp (emSimpSet (n + 1)) σ
  have hr'k : r' ≤ k := le_of_surj_hom β' hβ'_surj
  obtain ⟨r'', γ'', ι'', hr''r', hγ''_surj, hι''_inj, hfac⟩ := epi_mono_factor (γ ≫ β')
  obtain ⟨r₃, δ₃, τ₃, hδ₃_surj, hnd₃, hτ₃⟩ :=
    nondeg_decomp (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map ι'' τ')
  have hr₃ : r₃ ≤ r'' := le_of_surj_hom δ₃ hδ₃_surj
  have hb : (emPathProj n).toFun m e = (emSimpSet (n + 1)).map (γ'' ≫ δ₃) τ₃ := by
    rw [(emSimpSet (n + 1)).map_comp, hτ₃, ← (emSimpSet (n + 1)).map_comp, hfac,
      (emSimpSet (n + 1)).map_comp, hσ, hmap]
  by_cases hlt : r₃ < p
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    exact φ.2 e ⟨r₃, γ'' ≫ δ₃, τ₃, by omega, hb.symm⟩
  · have heq : r₃ = p := by omega
    subst heq
    have hproj : (emPathProj n).toFun m e =
        (emPathProj n).toFun m ((emPathSimpSet n).map (γ'' ≫ δ₃) (emConeSec n r₃ τ₃)) := by
      rw [(emPathProj n).naturality, emPathProj_coneSec, hb]
    let f := emPathFiberDiff e ((emPathSimpSet n).map (γ'' ≫ δ₃) (emConeSec n r₃ τ₃)) hproj
    have he : (cellTrivMap n r₃ τ₃).toFun m (γ'' ≫ δ₃, f) = e := emPathAdd_fiberDiff e _ hproj
    have := congrArg (fun u : RelProdCochain (emSimpSet n) r₃ m => u.1 (γ'' ≫ δ₃, f)) (hzero τ₃)
    simpa [cellPullback, simpCochainPullback, he] using this

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1FiberDecomp

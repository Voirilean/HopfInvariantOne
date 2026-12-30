import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-!
# Face Poset Complex and Last-Vertex Map for Non-Singular Finite Simplicial Sets

Given a finite non-singular simplicial set `B`, constructs:
- `NonDegSimp B`: the finite type of non-degenerate simplices of `B`,
- `FaceLE B`: the face-inclusion partial order on `NonDegSimp B`,
- `sdComplex B hBfin : FinSimpComplex`: the ordered simplicial complex of chains in `FaceLE B`,
- `lastVertexMap B hBfin hBns : SimpMap (complexSimpSet (sdComplex B hBfin)) B`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

lemma isDegenerateSimp_iff_isDegenerate (S : SimpSet) {d : ℕ} (x : S.obj d) :
    IsDegenerateSimp S x ↔ IsDegenerate S x := by
  constructor
  · rintro ⟨m, hm, α, y, hα⟩
    exact ⟨m, α, y, hm, hα⟩
  · rintro ⟨m, α, y, hm, hα⟩
    exact ⟨m, hm, α, y, hα⟩

lemma simpVertexHom_comp {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : Fin (m + 1)) :
    simpVertexHom i ≫ α = simpVertexHom (α.toOrderHom i) := by
  apply SimplexCategory.Hom.ext
  ext k
  rfl

/-- In a non-singular simplicial set, every injective face of a non-degenerate simplex is
non-degenerate. -/
lemma face_nondeg {B : SimpSet} (hBns : IsNonSingularSimpSet B) {m n : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hα : Function.Injective α.toOrderHom) (x : B.obj n) (hx : ¬ IsDegenerateSimp B x) :
    ¬ IsDegenerateSimp B (B.map α x) := by
  rintro ⟨r, hr, σ, y, hσ⟩
  have hnotinj : ¬ Function.Injective σ.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective σ.toOrderHom hinj
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
  have hv_eq : B.map (simpVertexHom i) (B.map α x) = B.map (simpVertexHom j) (B.map α x) := by
    rw [← hσ, ← B.map_comp, ← B.map_comp, simpVertexHom_comp, simpVertexHom_comp]
    exact congrArg (fun a => B.map (simpVertexHom a) y) hij_eq
  rw [← B.map_comp, ← B.map_comp, simpVertexHom_comp, simpVertexHom_comp] at hv_eq
  exact hij_ne (hα (hBns x hx hv_eq))

/-- In a non-singular simplicial set, an injective face map into a non-degenerate simplex is
uniquely determined by its image. -/
lemma face_hom_unique {B : SimpSet} (hBns : IsNonSingularSimpSet B) {m n : ℕ}
    (α β : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : B.obj n) (hx : ¬ IsDegenerateSimp B x)
    (heq : B.map α x = B.map β x) : α = β := by
  apply SimplexCategory.Hom.ext
  ext i
  apply congrArg Fin.val
  apply hBns x hx
  have h := congrArg (B.map (simpVertexHom i)) heq
  simpa only [← B.map_comp, simpVertexHom_comp] using h

/-- Non-degenerate simplices of `B`. -/
abbrev NonDegSimp (B : SimpSet) : Type :=
  { p : (n : ℕ) × B.obj n // ¬ IsDegenerateSimp B p.2 }

/-- Finiteness of `NonDegSimp B` for a finite simplicial set `B`. -/
lemma finite_nonDegSimp (B : SimpSet) (hBfin : IsFiniteSimpSet B) :
    Finite (NonDegSimp B) := by
  rcases hBfin with ⟨hfin_obj, N, hN⟩
  haveI : ∀ k : Fin (N + 1), Finite (B.obj k.1) := fun k => hfin_obj k.1
  let f : NonDegSimp B → (k : Fin (N + 1)) × B.obj k.1 := fun u =>
    ⟨⟨u.1.1, by
      by_contra hge
      exact u.2 (hN u.1.1 (by omega) u.1.2)⟩, u.1.2⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have h1 : u.1.1 = v.1.1 := congrArg (fun p => p.1.1) huv
    rcases u with ⟨⟨du, xu⟩, hnu⟩
    rcases v with ⟨⟨dv, xv⟩, hnv⟩
    dsimp only at h1
    subst h1
    have h2 : xu = xv := eq_of_heq (Sigma.mk.inj_iff.mp huv).2
    subst h2
    rfl
  exact Finite.of_injective f hf

/-- Face-inclusion partial order on `NonDegSimp B`. -/
def FaceLE (B : SimpSet) (u v : NonDegSimp B) : Prop :=
  ∃ α : SimplexCategory.mk u.1.1 ⟶ SimplexCategory.mk v.1.1,
    Function.Injective α.toOrderHom ∧ B.map α v.1.2 = u.1.2

lemma faceLE_refl (B : SimpSet) (u : NonDegSimp B) : FaceLE B u u :=
  ⟨𝟙 _, fun _ _ h => h, B.map_id u.1.2⟩

lemma faceLE_trans (B : SimpSet) {u v w : NonDegSimp B}
    (huv : FaceLE B u v) (hvw : FaceLE B v w) : FaceLE B u w := by
  rcases huv with ⟨α, hα, hαeq⟩
  rcases hvw with ⟨β, hβ, hβeq⟩
  refine ⟨α ≫ β, ?_, ?_⟩
  · intro a b hab
    exact hα (hβ hab)
  · rw [B.map_comp, hβeq, hαeq]

lemma faceLE_dim_le (B : SimpSet) {u v : NonDegSimp B} (h : FaceLE B u v) :
    u.1.1 ≤ v.1.1 := by
  rcases h with ⟨α, hα, _⟩
  have hc := Fintype.card_le_of_injective α.toOrderHom hα
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
  omega

lemma faceLE_eq_of_dim_eq (B : SimpSet) {u v : NonDegSimp B}
    (h : FaceLE B u v) (hdim : u.1.1 = v.1.1) : u = v := by
  rcases u with ⟨⟨du, xu⟩, hnu⟩
  rcases v with ⟨⟨dv, xv⟩, hnv⟩
  dsimp only at hdim
  subst hdim
  rcases h with ⟨α, hα, hαeq⟩
  have hsurj : Function.Surjective α.toOrderHom := Finite.injective_iff_surjective.mp hα
  have hαid : α = 𝟙 (SimplexCategory.mk du) := by
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val (orderHom_eq_id_of_surj α.toOrderHom hsurj i)
  rw [hαid, B.map_id] at hαeq
  subst hαeq
  rfl

lemma faceLE_antisymm (B : SimpSet) {u v : NonDegSimp B}
    (huv : FaceLE B u v) (hvu : FaceLE B v u) : u = v :=
  faceLE_eq_of_dim_eq B huv (le_antisymm (faceLE_dim_le B huv) (faceLE_dim_le B hvu))

lemma faceLE_dim_lt_of_ne (B : SimpSet) {u v : NonDegSimp B}
    (huv : FaceLE B u v) (hne : u ≠ v) : u.1.1 < v.1.1 := by
  have hle := faceLE_dim_le B huv
  exact lt_of_le_of_ne hle (fun h => hne (faceLE_eq_of_dim_eq B huv h))

/-- A dimension-first linear key on `NonDegSimp B` whose induced linear order automatically
extends `FaceLE B`. -/
noncomputable def dimLexKey (B : SimpSet) (hBfin : IsFiniteSimpSet B) :
    NonDegSimp B → ℕ ×ₗ ℕ :=
  haveI : Finite (NonDegSimp B) := finite_nonDegSimp B hBfin
  letI : Fintype (NonDegSimp B) := Fintype.ofFinite (NonDegSimp B)
  fun u => toLex (u.1.1, (Fintype.equivFin (NonDegSimp B) u).1)

lemma dimLexKey_injective (B : SimpSet) (hBfin : IsFiniteSimpSet B) :
    Function.Injective (dimLexKey B hBfin) := by
  intro u v huv
  haveI : Finite (NonDegSimp B) := finite_nonDegSimp B hBfin
  letI : Fintype (NonDegSimp B) := Fintype.ofFinite (NonDegSimp B)
  have h2 : (Fintype.equivFin (NonDegSimp B) u).1 = (Fintype.equivFin (NonDegSimp B) v).1 :=
    congrArg (fun p => (ofLex p).2) huv
  exact (Fintype.equivFin (NonDegSimp B)).injective (Fin.ext h2)

/-- Linear order on `NonDegSimp B` comparing dimension first, extending `FaceLE B`. -/
noncomputable def dimLexLinearOrder (B : SimpSet) (hBfin : IsFiniteSimpSet B) :
    LinearOrder (NonDegSimp B) :=
  LinearOrder.lift' (dimLexKey B hBfin) (dimLexKey_injective B hBfin)

lemma dimLex_le_of_faceLE (B : SimpSet) (hBfin : IsFiniteSimpSet B)
    {u v : NonDegSimp B} (h : FaceLE B u v) :
    @LE.le (NonDegSimp B) (dimLexLinearOrder B hBfin).toLE u v := by
  letI : LinearOrder (NonDegSimp B) := dimLexLinearOrder B hBfin
  by_cases huv : u = v
  · subst huv; exact le_rfl
  · have hlt : u.1.1 < v.1.1 := faceLE_dim_lt_of_ne B h huv
    exact le_of_lt (Prod.Lex.left _ _ hlt)

/-- The finite ordered abstract simplicial complex of chains in the face poset `NonDegSimp B`. -/
noncomputable def sdComplex (B : SimpSet) (hBfin : IsFiniteSimpSet B) : FinSimpComplex where
  V := NonDegSimp B
  fintypeV :=
    haveI : Finite (NonDegSimp B) := finite_nonDegSimp B hBfin
    Fintype.ofFinite (NonDegSimp B)
  linOrderV := dimLexLinearOrder B hBfin
  isSimplex s := ∀ u ∈ s, ∀ v ∈ s, FaceLE B u v ∨ FaceLE B v u
  isSimplex_mono hst ht u hu v hv := ht u (hst hu) v (hst hv)

/-- Every `k`-simplex of `complexSimpSet (sdComplex B hBfin)` is a `FaceLE`-monotone chain. -/
lemma simplex_chain_faceLE (B : SimpSet) (hBfin : IsFiniteSimpSet B) {k : ℕ}
    (f : (complexSimpSet (sdComplex B hBfin)).obj k) {i j : Fin (k + 1)} (hij : i ≤ j) :
    FaceLE B (f.1 i) (f.1 j) := by
  have hi : f.1 i ∈ Finset.image f.1 Finset.univ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hj : f.1 j ∈ Finset.image f.1 Finset.univ := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases f.2 (f.1 i) hi (f.1 j) hj with h | h
  · exact h
  · have hle1 : @LE.le (sdComplex B hBfin).V _ (f.1 i) (f.1 j) := f.1.monotone hij
    have hle2 : @LE.le (sdComplex B hBfin).V _ (f.1 j) (f.1 i) := dimLex_le_of_faceLE B hBfin h
    have heq : f.1 i = f.1 j := le_antisymm hle1 hle2
    rw [heq]
    exact faceLE_refl B (f.1 j)

/-- Canonical face morphism for `FaceLE B u v`, unique when `B` is non-singular. -/
noncomputable def faceHom {B : SimpSet} {u v : NonDegSimp B} (h : FaceLE B u v) :
    SimplexCategory.mk u.1.1 ⟶ SimplexCategory.mk v.1.1 :=
  Classical.choose h

lemma faceHom_inj {B : SimpSet} {u v : NonDegSimp B} (h : FaceLE B u v) :
    Function.Injective (faceHom h).toOrderHom :=
  (Classical.choose_spec h).1

lemma faceHom_map {B : SimpSet} {u v : NonDegSimp B} (h : FaceLE B u v) :
    B.map (faceHom h) v.1.2 = u.1.2 :=
  (Classical.choose_spec h).2

lemma faceHom_comp_eq {B : SimpSet} (hBns : IsNonSingularSimpSet B) {u v w : NonDegSimp B}
    (huv : FaceLE B u v) (hvw : FaceLE B v w) (huw : FaceLE B u w) :
    faceHom huv ≫ faceHom hvw = faceHom huw := by
  apply face_hom_unique hBns _ _ w.1.2 w.2
  rw [B.map_comp, faceHom_map hvw, faceHom_map huv, faceHom_map huw]

/-- The last-vertex simplicial morphism `[k] ⟶ [top.dim]` associated to a `k`-simplex of
`complexSimpSet (sdComplex B hBfin)`. -/
noncomputable def lastVertexHom (B : SimpSet) (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) {k : ℕ}
    (f : (complexSimpSet (sdComplex B hBfin)).obj k) :
    SimplexCategory.mk k ⟶ SimplexCategory.mk (f.1 (Fin.last k)).1.1 :=
  SimplexCategory.mkHom
    ⟨fun i =>
      (faceHom (simplex_chain_faceLE B hBfin f (Fin.le_last i))).toOrderHom
        (Fin.last (f.1 i).1.1),
     fun i j hij => by
       have h1 := faceHom_comp_eq hBns
         (simplex_chain_faceLE B hBfin f hij)
         (simplex_chain_faceLE B hBfin f (Fin.le_last j))
         (simplex_chain_faceLE B hBfin f (Fin.le_last i))
       have h2 := congrArg
         (fun (g : SimplexCategory.mk (f.1 i).1.1 ⟶ SimplexCategory.mk (f.1 (Fin.last k)).1.1) =>
           g.toOrderHom (Fin.last (f.1 i).1.1)) h1
       dsimp only at h2 ⊢
       rw [← h2]
       exact (faceHom (simplex_chain_faceLE B hBfin f (Fin.le_last j))).toOrderHom.monotone
         (Fin.le_last _)⟩

/-- The last-vertex simplicial map `d : complexSimpSet (sdComplex B hBfin) → B`. -/
noncomputable def lastVertexMap (B : SimpSet) (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) :
    SimpMap (complexSimpSet (sdComplex B hBfin)) B where
  toFun k f := B.map (lastVertexHom B hBfin hBns f) (f.1 (Fin.last k)).1.2
  naturality {m k} α f := by
    let g := (complexSimpSet (sdComplex B hBfin)).map α f
    have htop : FaceLE B (g.1 (Fin.last m)) (f.1 (Fin.last k)) :=
      simplex_chain_faceLE B hBfin f (Fin.le_last (α.toOrderHom (Fin.last m)))
    have hcomm : lastVertexHom B hBfin hBns g ≫ faceHom htop =
        α ≫ lastVertexHom B hBfin hBns f := by
      apply SimplexCategory.Hom.ext
      ext i
      apply congrArg Fin.val
      have h1 := faceHom_comp_eq hBns
        (simplex_chain_faceLE B hBfin g (Fin.le_last i))
        htop
        (simplex_chain_faceLE B hBfin f (Fin.le_last (α.toOrderHom i)))
      exact congrArg
        (fun (q : SimplexCategory.mk (g.1 i).1.1 ⟶ SimplexCategory.mk (f.1 (Fin.last k)).1.1) =>
          q.toOrderHom (Fin.last (g.1 i).1.1)) h1
    calc
      B.map (lastVertexHom B hBfin hBns g) (g.1 (Fin.last m)).1.2
          = B.map (lastVertexHom B hBfin hBns g) (B.map (faceHom htop) (f.1 (Fin.last k)).1.2) := by
              rw [faceHom_map htop]
      _ = B.map (lastVertexHom B hBfin hBns g ≫ faceHom htop) (f.1 (Fin.last k)).1.2 := by
            rw [← B.map_comp]
      _ = B.map (α ≫ lastVertexHom B hBfin hBns f) (f.1 (Fin.last k)).1.2 := by
            rw [hcomm]
      _ = B.map α (B.map (lastVertexHom B hBfin hBns f) (f.1 (Fin.last k)).1.2) := by
            rw [B.map_comp]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex

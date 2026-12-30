import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

theorem verify_m10m_sqfam_em_hom_vanish_low_celltop :
    ∀ (S : SimpSet) (k : ℕ), 1 ≤ k → ∀ (x : S.obj k),
      ¬ (∃ (d : ℕ) (σ : SimplexCategory.mk k ⟶ SimplexCategory.mk d) (y : S.obj d),
          d < k ∧ S.map σ y = x) →
      IsOpen { y : { z : GeomReal S | ∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
          Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = z } |
        y.1 ∈ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
          Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) } ∧
      (∃ e : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } ≃ₜ
          Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
            Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩),
        ∀ t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i },
          (e t).1 = Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) ∧
      (∀ C : Set { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }, IsCompact C →
        IsClosed ((fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
          Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) '' C)) ∧
      (∀ p : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i },
        ∃ R : C(unitInterval ×
            { y : GeomReal S //
              (∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
                Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = y) ∧
              y ≠ Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, p.1⟩ },
            GeomReal S),
          (∀ y, R (0, y) = y.1) ∧
          (∀ s y, y.1 ∉ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
              Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) → R (s, y) = y.1) ∧
          (∀ y, y.1 ∈ Set.range (fun t : { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i } =>
              Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) →
            ∃ (d : ℕ) (_ : d ≤ k - 1) (w : S.obj d) (t : StdSimplex d),
              Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = R (1, y))) :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main.geomRealCellTop

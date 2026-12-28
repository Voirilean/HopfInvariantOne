import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Main
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2_theorem_2_5_1_part0 :
    LinearIndependent (ZMod 2) (fun _ : Unit => cobarOne) ∧
    Submodule.span (ZMod 2) ({cobarOne} : Set (CobarCohomology 0)) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Main.theorem_2_5_1_part0

theorem verify_m2_theorem_2_5_1_part1 :
    LinearIndependent (ZMod 2) hClass ∧
    Submodule.span (ZMod 2) (Set.range hClass) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Main.theorem_2_5_1_part1

theorem verify_m2_cobarCup_h_comm (i j : ℕ) :
    cobarCup 1 1 (hClass j) (hClass i) = cobarCup 1 1 (hClass i) (hClass j) :=
  HopfInvariantOne.Impl.ExtCobar.Main.cobarCup_h_comm i j

theorem verify_m2_theorem_2_5_1_part2 :
    (∀ i : ℕ, cobarCup 1 1 (hClass (i + 1)) (hClass i) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Main.theorem_2_5_1_part2

theorem verify_m2_theorem_2_5_1_part3 :
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
      cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1)))) ∧
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun t : { t : ℕ × ℕ × ℕ //
          t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
          t.2.1 ≠ t.1 + 1 ∧ t.2.2 ≠ t.2.1 + 1 ∧
          ¬ (t.2.1 = t.1 ∧ t.2.2 = t.1 + 2) ∧
          ¬ (t.2.1 = t.1 + 2 ∧ t.2.2 = t.1 + 2) } =>
        cobarCup 1 2 (hClass t.1.2.2) (cobarCup 1 1 (hClass t.1.2.1) (hClass t.1.1))) ∧
    (∀ k : ℕ, 3 ≤ k →
      cobarCup 1 2 (hClass k) (cobarCup 1 1 (hClass k) (hClass 0)) ≠ 0) :=
  HopfInvariantOne.Impl.ExtCobar.Main.theorem_2_5_1_part3

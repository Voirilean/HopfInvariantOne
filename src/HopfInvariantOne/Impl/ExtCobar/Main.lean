import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part0
import HopfInvariantOne.Impl.ExtCobar.Part1
import HopfInvariantOne.Impl.ExtCobar.PartComm
import HopfInvariantOne.Impl.ExtCobar.Part2
import HopfInvariantOne.Impl.ExtCobar.Part3

open HopfInvariantOne.Specs.CobarComplex

namespace HopfInvariantOne.Impl.ExtCobar.Main

theorem theorem_2_5_1_part0 :
    LinearIndependent (ZMod 2) (fun _ : Unit => cobarOne) ∧
    Submodule.span (ZMod 2) ({cobarOne} : Set (CobarCohomology 0)) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part0.theorem_2_5_1_part0

theorem theorem_2_5_1_part1 :
    LinearIndependent (ZMod 2) hClass ∧
    Submodule.span (ZMod 2) (Set.range hClass) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part1.theorem_2_5_1_part1

theorem cobarCup_h_comm (i j : ℕ) :
    cobarCup 1 1 (hClass j) (hClass i) = cobarCup 1 1 (hClass i) (hClass j) :=
  HopfInvariantOne.Impl.ExtCobar.PartComm.cobarCup_h_comm i j

theorem theorem_2_5_1_part2 :
    (∀ i : ℕ, cobarCup 1 1 (hClass (i + 1)) (hClass i) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part2.theorem_2_5_1_part2

theorem theorem_2_5_1_part3 :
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
  HopfInvariantOne.Impl.ExtCobar.Part3.theorem_2_5_1_part3

end HopfInvariantOne.Impl.ExtCobar.Main

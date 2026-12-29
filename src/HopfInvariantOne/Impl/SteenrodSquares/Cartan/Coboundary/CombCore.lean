import HopfInvariantOne.Specs.SteenrodSquaresCartanComb
import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordCoboundary
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.BoundaryWitness

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness

private lemma sum_map_sum_switch {ι : Type*} [Fintype ι]
    (l : List (List (Fin 4))) (F : List (Fin 4) → ι → ZMod 2) :
    (∑ v : ι, (l.map (fun s => F s v)).sum) =
      (l.map (fun s => ∑ v : ι, F s v)).sum := by
  induction l with
  | nil => simp
  | cons s t ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma sum_map_congr' {α β : Type*} [AddCommMonoid β]
    (l : List α) {f g : α → β} (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Assembly of the combinatorial Cartan witness statement from the two
independent child lemmas: the Leibniz rule for the surjection word action
(`word_coboundary`) and the explicit table-reduction identity
(`boundary_witness`). -/
theorem comb_cartan_witness :
    HopfInvariantOne.Specs.SteenrodSquares.CartanComb.CombCartanWitnessStatement := by
  intro p q K hK hpos
  refine ⟨fun (a', b') =>
    ((zWords (p + q - K)).map
      (fun s => wordAction s p q (p + q + K) a' b')).sum, ?_⟩
  intro a b ha hb
  have h1 : (∑ v : Fin (p + q + K + 1),
      ((zWords (p + q - K)).map
        (fun s => wordAction s p q (p + q + K) (restrictData v a) (restrictData v b))).sum)
      = ((zWords (p + q - K)).map (fun s =>
          ∑ v : Fin (p + q + K + 1),
            wordAction s p q (p + q + K) (restrictData v a) (restrictData v b))).sum :=
    sum_map_sum_switch (zWords (p + q - K))
      (fun s v => wordAction s p q (p + q + K) (restrictData v a) (restrictData v b))
  rw [h1]
  have h2 : ((zWords (p + q - K)).map (fun s =>
          ∑ v : Fin (p + q + K + 1),
            wordAction s p q (p + q + K) (restrictData v a) (restrictData v b))).sum
      = ((zWords (p + q - K)).map (fun s =>
          boundaryAction s p q (p + q + K + 1) a b)).sum := by
    apply sum_map_congr'
    intro s _
    exact word_coboundary s p q (p + q + K) a b ha hb
  rw [h2]
  exact boundary_witness p q K hK hpos a b ha hb

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

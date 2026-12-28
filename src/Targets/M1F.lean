import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Card `M1F` (Adams 1960, §1.2, pp. 21–22): `Sqⁿ` is decomposable for every `n ≥ 1` that
is not a power of `2`. -/
theorem verify_m1f_sq_decomposable (n : ℕ) (hn : 1 ≤ n) (hpow : ∀ r : ℕ, n ≠ 2 ^ r) :
    sq n ∈ steenrodDecomposable n :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable.sq_mem_decomposable_of_not_pow_two n hn hpow

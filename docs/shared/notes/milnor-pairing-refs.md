# Milnor pairing / dual Steenrod algebra — lemma map for `M1D`

## Sources

- J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Ann. of Math. (2) **72** (1960), 20–104. Local copy: `docs/shared/papers/Adams1960-HopfInvariantOne.pdf`. Theorem 2.4.1 is on p. 43 (PDF p. 25).
- J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) **67** (1958), 150–171. Local copy: `docs/shared/papers/Milnor1958-SteenrodAlgebraDual.pdf`. This is Adams’s reference [25].

## What Adams quotes

Adams, Theorem 2.4.1 (p. 43), records Milnor’s description of the mod 2 dual:

1. `A*` is polynomial on generators `ξ_i` of degree `2^i - 1`.
2. `φ*(ξ_k) = ∑_{i+j=k} ξ_j^{2^i} ⊗ ξ_i` with `ξ_0 = 1`.
3. `ξ_1^k (Sq^k) = 1`, and every other monomial in the `ξ_i` vanishes on `Sq^k`.

Adams does not re-prove perfectness of the pairing; that is Milnor’s triangular-matrix argument.

## Milnor 1958, the argument used by `M1D`

- Lemma 7 / Theorem 2.4.1(iii): evaluation of monomials on a single `Sq^k` / `P^k`.
- Lemma 8 (p. 160): after ordering sequences lexicographically from the right, the pairing matrix between admissible monomials `θ(I)` and dual monomials `ω(J)` satisfies `⟨θ(I), ω(J)⟩ = 0` for `I < J` and `±1` for `I = J`. The matrix in each degree is therefore nonsingular and triangular.
- Appendix 1 (p. 171): the same results hold at `p = 2`, with polynomial generators `ζ_i` (Adams’s `ξ_i`) and dual admissible squares `Sq^R`.

At `p = 2` the exponent sequence `R = (r_1, r_2, …)` corresponds to the admissible sequence

```
I_k(R) = r_k + 2 r_{k+1} + 4 r_{k+2} + ⋯
```

with inverse `r_k = I_k - 2 I_{k+1}`. Then `∑_k I_k(R) = ∑_i r_i (2^i - 1)`.

## Consequence for card `M1D`

The locked target asks that any pairing `P` satisfying `MilnorPairingProps` induces a bijection `A*_n → Hom(A_n, ℤ_2)`. The literature route is:

1. Degree pieces are finite-dimensional; monomials `ξ^R` of weighted degree `n` form a basis of `A*_n`; `R ↦ I(R)` bijects those exponents with admissible sequences of degree `n`.
2. Compute `P(ξ^R, Sq^{I(S)})` from `coprod` and `monomial_sq` by induction on degree/length (Milnor, proof of Lemma 8) and obtain the triangular matrix.
3. Finite-dimensional linear algebra: the triangular matrix makes `A*_n → Hom(A_n, ℤ_2)` injective and produces `dim A*_n` independent functionals, hence the map is bijective. Spanning/independence of the Serre–Cartan monomials in `A_n` is **not** required for this step (those are cards `M1B`/`M1E`).

Do not strengthen Lemma 8 to a dual-basis statement, and do not drop the degree restriction on the pairing.

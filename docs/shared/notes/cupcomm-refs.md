# Cup-product graded commutativity — literature index for card M3E

## Primary sources

- J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Ann. of Math. 72 (1960), §1.1. The cohomology ring of `H^*(–; ℤ₂)` is treated as standard; Adams cites Steenrod [31] for cup products. The local scan `Adams1960-HopfInvariantOne.pdf` begins at paper page 21, so §1.1 p. 20 is not in the scan.
- N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. 48 (1947), 290–320. Cup-`i` products; `δ(u ∪₁ v) = u ∪ v + v ∪ u` over `ℤ₂`. Paywalled; not uploaded.
- A. Hatcher, *Algebraic Topology*, §3.2, Theorem 3.11. Explicit proof of graded commutativity by vertex reversal `ρ` and a prism cochain homotopy. Uploaded as `docs/shared/papers/Hatcher-AT-ch3.2-CupProduct.pdf`.
- A. Medina-Mardones, *An axiomatic characterization of Steenrod’s cup-i products*, arXiv:1810.06505. Modern account of the Steenrod homotopy witnessing commutativity. Uploaded as `docs/shared/papers/MedinaMardones-CupIAxioms.pdf`.

## Split route for M3E (Hatcher Theorem 3.11, coefficients `ℤ₂`)

Over `ℤ₂` every orientation sign `εₙ = (−1)^{n(n+1)/2}` equals `1`.

1. `M3E1` — `ρ` is a cochain map (`ReverseChainMapBundle`).
2. `M3E2` — `ρ` is cochain-homotopic to the identity (`ReverseHomotopyBundle`).
3. `M3E3` — `ρ^*(φ ⌣ ψ) = ρ^*ψ ⌣ ρ^*φ` (`CupReverseBundle`).
4. `M3E4` — descend the three cochain facts to `CupCommBundle`.

Shared operators live in `Specs/CupCommAux.lean`.

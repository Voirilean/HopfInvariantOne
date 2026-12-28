# Steenrod squares on mod 2 singular cohomology & Adem's theorem for `n ≠ 2^r`
## Literature index and split plan for milestone `M4`

Primary source: J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Ann. of Math. 72 (1960), §1.2 (pp. 20–24) and §3.5; the Steenrod square axioms are those of
Steenrod [32], [5] and Cartan [11].

## Local copies

| File | Role |
| --- | --- |
| `docs/shared/papers/Adams1960-HopfInvariantOne.pdf` | Adams 1960 (paper page `p` = PDF page `p-18`); §1.2 pp. 20–24 |
| `docs/shared/papers/MedinaMardones-CupIAxioms.pdf` | A. M. Medina-Mardones, *An axiomatic characterization of Steenrod's cup-i products*, arXiv:1810.06505; §2.1 the defining coboundary identity; §9.1 Steenrod's original formula |
| `docs/shared/papers/MedinaMardones2021-NewFormulasCupI.pdf` | A. M. Medina-Mardones, *New formulas for cup-i products and fast computation of Steenrod squares*, arXiv:2105.08025 |
| `docs/shared/papers/MedinaMardones2019-EffectiveCartanFormula.pdf` | A. M. Medina-Mardones, *An effective proof of the Cartan formula: the even prime*, arXiv:1907.12113 (cochain-level Cartan coboundaries over `ℤ₂`) |
| `docs/shared/papers/BrumfielMedinaMardonesMorgan2021-CochainAdemRelations.pdf` | G. Brumfiel, A. M. Medina-Mardones, J. Morgan, *A cochain level proof of Adem relations in the mod 2 Steenrod algebra*, J. Homotopy Relat. Struct. 16 (2021) 517–562, arXiv:2006.09354 |

## Explicit cup-i formula (formalized in `Specs/SteenrodSquaresCupI.lean`)

For `i ≥ 0`, `φ ∈ C^p(X; ℤ₂)`, `ψ ∈ C^q(X; ℤ₂)` and an `(p + q - i)`-simplex `σ`,
`(φ ⌣ᵢ ψ)(σ)` is the sum over strictly increasing `(i+1)`-tuples
`c₀ < c₁ < ... < cᵢ` in `{0, ..., p + q - i}` with `|A| = p + 1`, `|B| = q + 1` of
`φ(σ|_A) · ψ(σ|_B)`, where

* `A = [0, c₀] ∪ [c₁, c₂] ∪ [c₃, c₄] ∪ ...` (with the last block `[cᵢ, p+q-i]` in `A` iff `i` is odd),
* `B = [c₀, c₁] ∪ [c₂, c₃] ∪ ...` (with the last block `[cᵢ, p+q-i]` in `B` iff `i` is even).

Over `ℤ₂` the identities are:
`δ(φ ⌣_{i+1} ψ) = δφ ⌣_{i+1} ψ + φ ⌣_{i+1} δψ + φ ⌣_i ψ + ψ ⌣_i φ` (`⌣_{-1} = 0`),
`⌣_0 =` Alexander–Whitney cup product, and `φ ⌣_{deg φ} φ = φ`.

The Steenrod squares are then `Sq^k([α]) = [α ⌣_{n-k} α]` for `0 ≤ k ≤ n = deg α`
and `Sq^k = 0` for `k > n` (Steenrod 1947; Medina-Mardones arXiv:1810.06505).

## Flat split of `M4` (`experimentalFeatures=true`)

| child | statement | source |
| --- | --- | --- |
| `M4A1` | `CupIBasicBundle`: `⌣₀ = cupCochain`, naturality, `φ ⌣_n φ = φ`, vanishing for `i > p + q` | Steenrod 1947; MM §9.1 |
| `M4A2` | `CupICoboundaryBundle`: the coboundary formula and `δ(α ⌣_{n-k} α) = 0` | MM arXiv:1810.06505 §2.1 |
| `M4B` | given `A1`, `A2`: `∃ S, SteenrodBasicAxioms S ∧ SqAgreesWithCupI` (naturality, `Sq⁰ = 1`, instability, `Sq^{deg} = ⌣`) | Steenrod 1947 |
| `M4C` | given `A1`, `A2`, `S` with agreement: `SteenrodCartanAxiom S` | MM arXiv:1907.12113 |
| `M4D` | given `A1`, `A2`, `S` with agreement: `SteenrodAdemAxiom S` | BMM arXiv:2006.09354; Adem 1952 |
| `M4E` | given `S` with `SteenrodSquaresAxioms S`: `AdemNotPowTwo S` | Adams 1960 §1.2; uses completed cards `M1F` (`Sqⁿ` decomposable) and `M3G` (`H^{m+i}(C_f) = 0`, `0 < i < n`) |

The parent card `M4` is assembled in `Impl/SteenrodSquares/Main.lean` from the six child targets.

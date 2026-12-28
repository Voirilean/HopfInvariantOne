# Adams (1960) *On the Non-Existence of Elements of Hopf Invariant One* — Reference Index & Formalization Roadmap

## Primary Reference

- **Paper**: J. F. Adams, *On the non-existence of elements of Hopf invariant one*, **Annals of Mathematics**, 2nd Ser., Vol. 72, No. 1 (July 1960), pp. 20–104.
- **Local copy in project**: `docs/shared/papers/Adams1960-HopfInvariantOne.pdf` (86 pages including title page; paper page $p$ corresponds to PDF page $p - 18$).
- **Note on Theorem 4.4.1**: The paper includes an **Addendum** (pp. 100–103, PDF pp. 82–85) giving a self-contained cohomological proof (attributed to Liulevicius/Browder) of Theorem 4.4.1 ($\Psi(u) = u^3$ for $u \in H^2(X; \mathbb{Z}_2)$ with $\mathrm{Sq}^1 u = 0$), which avoids Toda's homotopy calculation $\pi_6(SP^4)$ from §4.4.

---

## Theorem & Section Cross-Reference

| Paper Section | Pages (PDF) | Key Definitions & Theorems | Formalization Wave / Card |
| --- | --- | --- | --- |
| **Ch. 1 (§1.1–1.3)** | 20–24 (2–6) | Continuous product with unit, $H$-space, **Theorem 1.1.1** (a)–(d), Adem's $n \neq 2^r$ reduction | `Specs/HopfInvariantOneGoal.lean`, `M01`, `M03`, `TERMINAL` |
| **Ch. 2 (§2.1–2.2)** | 24–35 (6–17) | Graded $A$-modules, minimal resolutions (**Lemmas 2.2.1–2.2.2**), bar/cobar construction $F(A^*)$, cup product & anticommutativity in $H^*(A)$ | `Specs/CobarComplex.lean`, `M02` |
| **Ch. 2 (§2.3)** | 36–42 (18–24) | Filtered cobar spectral sequence (**Theorem 2.3.1**, Lemmas 2.3.2–2.3.4) | `M02` |
| **Ch. 2 (§2.4)** | 42–44 (24–26) | Mod 2 Steenrod algebra $A$, dual Hopf algebra $A^* = \mathbb{Z}_2[\xi_1, \xi_2, \dots]$ (**Theorem 2.4.1**), quotients $Q_n$ & $K_n$ (**Lemma 2.4.2**) | `Specs/SteenrodAlgebra.lean`, `M01` |
| **Ch. 2 (§2.5)** | 44–49 (26–31) | **Theorem 2.5.1** ($H^0, H^1, H^2, H^3(A)$ bases & relations; Lemmas 2.5.2–2.5.6) | `M02` |
| **Ch. 2 (§2.6)** | 49–52 (31–34) | Module $M(k)$, **Lemma 2.6.1**, **Theorem 2.6.2** ($\mathrm{Ext}_A^{1,t}(M(k), \mathbb{Z}_2)$ & $\mathrm{Ext}_A^{2,t}(M(k), \mathbb{Z}_2)$ for $t < 3\cdot 2^k$) | Wave 2 (`M04` / Ch. 2–4 algebraic bridge) |
| **Singular Cohomology & Steenrod Squares** | Ref. [15], [31], [4] | Singular mod 2 cohomology ring $H^*(X; \mathbb{Z}_2)$, relative LES, excision, suspension, cup product, $H^*(S^n)$, $H^*(C_f)$, Hopf construction; Steenrod squares $\mathrm{Sq}^k$ via cup-$i$ products | `Specs/SingularCohomology.lean`, `M03` (Wave 1), Steenrod squares (Wave 2) |
| **Ch. 3 (§3.1–3.9)** | 52–86 (34–68) | Universal examples, $K(\mathbb{Z}_2, n)$, canonical fiberings (**Theorems 3.3.6–3.3.7**, **3.4.6**, **3.4.9**), stable secondary operations Axioms 1–5 (**Theorems 3.6.1–3.6.2**), composition relations (**Theorems 3.7.1–3.7.2**), Cartan formula (**Theorem 3.9.4**) | Wave 2–3 |
| **Ch. 4 (§4.1–4.6) & Addendum** | 86–103 (68–85) | Operations $\Psi, \Phi_{i,j}$ (§4.2), **Lemmas 4.3.1–4.3.4**, **Theorem 4.4.1** (Addendum Lemmas 1–2), **Theorem 4.5.1** ($\Phi_{0,j}(y^t)$ in $\mathbb{C}P^\infty$), **Theorem 4.6.1** ($\sum a_{i,j,k}\Phi_{i,j}(u) = [\mathrm{Sq}^{2^{k+1}} u]$ for $k \ge 3$), deduction of **Theorem 1.1.1** | Wave 3–4 & `TERMINAL` |

---

## Multi-Wave Milestone Plan

### Wave 1 (Current GENESIS Split — 3 Concurrent Independent Milestones)

All shared foundational contracts are locked in `src/HopfInvariantOne/Specs/`:
- `Specs/HopfInvariantOneGoal.lean`: `Sphere`, `ClosedBall`, `ContinuousProductWithUnit`, `IsHSpace`, `MappingCone`, and `HopfInvariantOneHSpaceStatement`.
- `Specs/SteenrodAlgebra.lean`: Mod 2 `SteenrodAlgebra` (Adem presentation), `sq`, `IsAdmissible`, `steenrodDegreePiece`, `MilnorDual` ($\mathbb{Z}_2[\xi_1, \xi_2, \dots]$), `milnorDegreePiece`, `milnorComul`, `milnorAugIdeal`.
- `Specs/CobarComplex.lean`: Cobar complex `CobarTerm`, differential `cobarDiff` ($\delta^2 = 0$), `CobarCohomology`, concatenation cup product `cobarCup`, and classes `hClass i = {[ξ₁^{2^i}]}`.
- `Specs/SingularCohomology.lean`: Mod 2 singular cochains on Mathlib's `SimplexCategory.toTopObj`, coboundary $\delta$ ($\delta^2 = 0$), `SingCohomology`, `RelSingCohomology`, `cohomologyMap`, and Alexander-Whitney `cupProduct`.

Wave 1 launches three fully parallel milestones with disjoint `Impl/` ownership:
1. **`M01_STEENROD_MILNOR`** (`Impl/SteenrodMilnor`): Serre-Cartan admissible basis & grading of `SteenrodAlgebra`, **Theorem 2.4.1** (Milnor duality pairing $\mathcal{A}_n^* \cong \mathrm{MilnorDual}_n$ compatible with product/coproduct and $\mathrm{Sq}^k$ evaluation), and Adem decomposability of $\mathrm{Sq}^n$ for $n \neq 2^r$.
2. **`M02_EXT_COBAR_H3`** (`Impl/ExtCobar`): Cobar spectral sequence (**Theorem 2.3.1**) and full **Theorem 2.5.1** ($H^0, H^1, H^2, H^3$ bases, relations $h_{i+1}h_i = 0$, $h_{i+2}h_i^2 = h_{i+1}^3$, $h_{i+2}^2 h_i = 0$, linear independence in $H^3$, and in particular $h_k^2 h_0 \neq 0$ for $k \ge 3$).
3. **`M03_COHOMOLOGY_FOUNDATIONS`** (`Impl/Cohomology`): Eilenberg-Steenrod axioms (homotopy invariance, relative LES, excision), cup product ring axioms, $H^*(S^n; \mathbb{Z}_2)$, 2-cell complex $H^*(S^m \cup_f E^{m+n}; \mathbb{Z}_2)$ for $m \ge 1, n \ge 2$, and the Hopf construction reduction (`IsHSpace (Sphere (n - 1)) → ∃ f, ∃ u ∈ H^n(MappingCone f), u ⌣ u ≠ 0` for $n \ge 2$).

### Subsequent Waves (Triggered automatically when Wave 1 completes and `GENESIS` becomes `READY`)

- **Wave 2**:
  - Steenrod squares $\mathrm{Sq}^k$ on `SingCohomology` via Steenrod cup-$i$ products (making $H^*(X; \mathbb{Z}_2)$ a graded `SteenrodAlgebra`-module with $\mathrm{Sq}^n(u) = u \smile u$ for $|u|=n$ and proving Adem's theorem for $n \neq 2^r$);
  - Chapter 2 completion: Minimal resolutions (Lemmas 2.2.1–2.2.2), isomorphism $\mathrm{Ext}_{\mathcal{A}} \cong H^*(F(\mathcal{A}^*))$, and **Theorem 2.6.2** ($\mathrm{Ext}_{\mathcal{A}}^{1,2}(M(k), \mathbb{Z}_2)$);
  - $K(\mathbb{Z}_2, n)$ & $H^*(\mathbb{C}P^\infty; \mathbb{Z}_2) \cong \mathbb{Z}_2[y]$ and $H^*(\mathbb{R}P^\infty; \mathbb{Z}_2) \cong \mathbb{Z}_2[x]$.
- **Wave 3**:
  - Chapter 3: Universal examples, canonical fiberings, stable secondary cohomology operations (Axioms 1–5, **Theorems 3.6.1, 3.6.2, 3.7.1, 3.7.2, 3.9.4**).
- **Wave 4 & `TERMINAL`**:
  - Chapter 4: $\Psi$, $\Phi_{i,j}$, **Lemmas 4.3.1–4.3.4**, **Theorem 4.4.1** (via Addendum), **Theorem 4.5.1**, **Theorem 4.6.1**, and assembly of **Theorem 1.1.1** (`HopfInvariantOneHSpaceStatement` and Theorem 1.1.1(d)).

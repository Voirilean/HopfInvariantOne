# Adams (1960) *On the Non-Existence of Elements of Hopf Invariant One* — Reference Index & Formalization Roadmap
2: 
## Primary Reference
4: 
- **Paper**: J. F. Adams, *On the non-existence of elements of Hopf invariant one*, **Annals of Mathematics**, 2nd Ser., Vol. 72, No. 1 (July 1960), pp. 20–104.
- **Local copy in project**: `docs/shared/papers/Adams1960-HopfInvariantOne.pdf` (86 pages including title page; paper page $p$ corresponds to PDF page $p - 18$).
- **Note on Theorem 4.4.1**: The paper includes an **Addendum** (pp. 100–103, PDF pp. 82–85) giving a self-contained cohomological proof (attributed to Liulevicius/Browder) of Theorem 4.4.1 ($\Psi(u) = u^3$ for $u \in H^2(X; \mathbb{Z}_2)$ with $\mathrm{Sq}^1 u = 0$), which avoids Toda's homotopy calculation $\pi_6(SP^4)$ from §4.4.
8: 
---

## Theorem & Section Cross-Reference

| Paper Section | Pages (PDF) | Key Definitions & Theorems | Formalization Wave / Card |
| --- | --- | --- | --- |
| **Ch. 1 (§1.1–1.3)** | 20–24 (2–6) | Continuous product with unit, $H$-space, **Theorem 1.1.1** (a)–(d), Adem's $n \neq 2^r$ reduction | `Specs/HopfInvariantOneGoal.lean`, `M1`, `M3`, `TERMINAL` |
| **Ch. 2 (§2.1–2.2)** | 24–35 (6–17) | Graded $A$-modules, minimal resolutions (**Lemmas 2.2.1–2.2.2**), bar/cobar construction $F(A^*)$, cup product & anticommutativity in $H^*(A)$ | `Specs/CobarComplex.lean`, `M2` |
| **Ch. 2 (§2.3)** | 36–42 (18–24) | Filtered cobar spectral sequence (**Theorem 2.3.1**, Lemmas 2.3.2–2.3.4) | `M2` |
| **Ch. 2 (§2.4)** | 42–44 (24–26) | Mod 2 Steenrod algebra $A$, dual Hopf algebra $A^* = \mathbb{Z}_2[\xi_1, \xi_2, \dots]$ (**Theorem 2.4.1**), quotients $Q_n$ & $K_n$ (**Lemma 2.4.2**) | `Specs/SteenrodAlgebra.lean`, `M1` |
| **Ch. 2 (§2.5)** | 44–49 (26–31) | **Theorem 2.5.1** ($H^0, H^1, H^2, H^3(A)$ bases & relations; Lemmas 2.5.2–2.5.6) | `M2` |
| **Ch. 2 (§2.6)** | 49–52 (31–34) | Module $M(k)$, **Lemma 2.6.1**, **Theorem 2.6.2** ($\mathrm{Ext}_A^{1,t}(M(k), \mathbb{Z}_2)$ & $\mathrm{Ext}_A^{2,t}(M(k), \mathbb{Z}_2)$ for $t < 3\cdot 2^k$) | Wave 2 (`M4` / Ch. 2–4 algebraic bridge) |
| **Singular Cohomology & Steenrod Squares** | Ref. [15], [31], [4] | Singular mod 2 cohomology ring $H^*(X; \mathbb{Z}_2)$, relative LES, excision, suspension, cup product, $H^*(S^n)$, $H^*(C_f)$, Hopf construction; Steenrod squares $\mathrm{Sq}^k$ via cup-$i$ products | `Specs/SingularCohomology.lean`, `M3` (Wave 1), Steenrod squares (Wave 2) |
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
1. **`M1`** (`Impl/SteenrodMilnor`): Serre-Cartan admissible basis & grading of `SteenrodAlgebra`, **Theorem 2.4.1** (Milnor duality pairing $\mathcal{A}_n^* \cong \mathrm{MilnorDual}_n$ compatible with product/coproduct and $\mathrm{Sq}^k$ evaluation), and Adem decomposability of $\mathrm{Sq}^n$ for $n \neq 2^r$.
2. **`M2`** (`Impl/ExtCobar`): Cobar spectral sequence (**Theorem 2.3.1**) and full **Theorem 2.5.1** ($H^0, H^1, H^2, H^3$ bases, relations $h_{i+1}h_i = 0$, $h_{i+2}h_i^2 = h_{i+1}^3$, $h_{i+2}^2 h_i = 0$, linear independence in $H^3$, and in particular $h_k^2 h_0 \neq 0$ for $k \ge 3$).
3. **`M3`** (`Impl/Cohomology`): Eilenberg-Steenrod axioms (homotopy invariance, relative LES, excision), cup product ring axioms, $H^*(S^n; \mathbb{Z}_2)$, 2-cell complex $H^*(S^m \cup_f E^{m+n}; \mathbb{Z}_2)$ for $m \ge 1, n \ge 2$, and the Hopf construction reduction (`IsHSpace (Sphere (n - 1)) → ∃ f, ∃ u ∈ H^n(MappingCone f), u ⌣ u ≠ 0` for $n \ge 2$).

### Subsequent Waves (Triggered automatically when Wave 1 completes and `GENESIS` becomes `READY`)

- **Wave 2**:
  - Steenrod squares $\mathrm{Sq}^k$ on `SingCohomology` via Steenrod cup-$i$ products (making $H^*(X; \mathbb{Z}_2)$ a graded `SteenrodAlgebra`-module with $\mathrm{Sq}^n(u) = u \smile u$ for $|u|=n$ and proving Adem's theorem for $n \neq 2^r$);
  - Chapter 2 completion: Minimal resolutions (Lemmas 2.2.1–2.2.2), isomorphism $\mathrm{Ext}_{\mathcal{A}} \cong H^*(F(\mathcal{A}^*))$, and **Theorem 2.6.2** ($\mathrm{Ext}_{\mathcal{A}}^{1,2}(M(k), \mathbb{Z}_2)$);
  - $K(\mathbb{Z}_2, n)$ & $H^*(\mathbb{C}P^\infty; \mathbb{Z}_2) \cong \mathbb{Z}_2[y]$ and $H^*(\mathbb{R}P^\infty; \mathbb{Z}_2) \cong \mathbb{Z}_2[x]$.
- **Wave 3**:
  - Chapter 3: Universal examples, canonical fiberings, stable secondary cohomology operations (Axioms 1–5, **Theorems 3.6.1, 3.6.2, 3.7.1, 3.7.2, 3.9.4**).
- **Wave 4 & `TERMINAL`**:
  - Chapter 4: $\Psi$, $\Phi_{i,j}$, **Lemmas 4.3.1–4.3.4**, **Theorem 4.4.1** (via Addendum), **Theorem 4.5.1**, **Theorem 4.6.1**, and assembly of **Theorem 1.1.1** (`HopfInvariantOneHSpaceStatement` and Theorem 1.1.1(d)).

---

## Errata & Corrections (machine-checked)

### `Specs/Chapter2Ext.lean` :: `Theorem262Statement` is FALSE (do not use)

Card `M5` ("Chapter 2 Completion: Minimal Resolution Cycles & Theorem 2.6.2") was rolled back with
`MACHINE_REFUTED`: `HopfInvariantOne.Specs.Chapter2Ext.Theorem262Statement` requires the
representative `pre1` of the class $(i_2^*)^{-1} h_{k-1}^{(2)}$ to lie in internal degree
$2^{k-1}$, forgetting that the dual basis element $m_2^* \in M(k)^*$ has degree $2^k$.  Since
$i + j = 2^{k-1}$ forces $i = 0$ (only $m_1^*$ has degree $< 2^k$), that piece is spanned by
cochains $m_1^* \otimes w$, all killed by $i_2^*$, whereas the preimage equation demands
$i_2^*(\text{pre1}) = m_2^* \otimes [\xi_1^{2^{k-1}}] \ne 0$ (and $i_2^* d^0 = 0$).

**Corrected statement**: `src/HopfInvariantOne/Specs/Chapter2ExtCorrected.lean`
(`Theorem262StatementCorrected`, a structure of conditions `Theorem262Conditions` on
`Theorem262Data`), which keeps every other component of Adams's Theorem 2.6.2 and only shifts the
internal degrees by $\deg m_2^* = 2^k$:

| class | total internal degree in `C^*(M(k)^*)` |
| --- | --- |
| $(i_2^*)^{-1} h_{k-1}^{(2)}$ | $2^{k-1} + 2^k = 3\cdot 2^{k-1}$ |
| $(i_2^*)^{-1}(h_i h_{k-1})^{(2)}$ | $2^i + 2^{k-1} + 2^k$ |
| $(i_2^*)^{-1}(h_{k-2} h_k)^{(2)}$ | $2^{k-2} + 2^{k+1}$ |

All three are still $< 3\cdot 2^k$, so Adams's hypothesis "in dimensions $t < 3\cdot 2^k$" (p. 51)
is respected.  The file also carries the non-degeneracy witnesses: the corrected degree piece does
contain $m_2^* \otimes [\xi_1^{2^{k-1}}]$ (and the preimage equation is compatible with it), the
refuted degree $2^{k-1}$ does **not**, and the conditions force `pre1 != 0`.

**Replacements for `M5`** (split from `GENESIS`): `M7` = minimal resolution cycles $z_{i,j}$
(SS2.2, SS4.2; `Impl/MinimalResolution`), `M8` = Theorem 2.6.2 with the corrected degrees
(`Impl/Chapter2Ext`).  `Specs/Chapter2Ext.lean` itself stays in the mainline (its
`PartialMinimalResolutionStatement`, `Theorem262Data`, `ext1Family`, `ext2Family`,
`mCochainPiece`, `mCobarDiff`, `jStarCochain`, `i2StarCochain`, ... are all still used); only its
`Theorem262Statement` is refuted and must not be proved.

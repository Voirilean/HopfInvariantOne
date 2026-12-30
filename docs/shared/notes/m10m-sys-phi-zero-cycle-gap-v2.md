# `M10M_SYS_PHI` (`SecOpsCalcV3Aux.PhiStatement`) — 零圈反例补充验证 v2

> 会话 `517c49f1-13b1-4e52-9b02-a8de96299e69`（第三次 `INVALID_STATEMENT` 上报）。
> 前置记录：`docs/shared/notes/m10m-sys-phi-zero-cycle-gap.md`（v1）与
> `docs/shared/notes/m10m-sys-phi-zero-cycle-dev.lean.txt`（v1 机器验证代码）。
> 本文件随附的扩展机器验证代码：
> `docs/shared/notes/m10m-sys-phi-zero-cycle-dev-v2.lean.txt`
> （本会话 `scratch/ZeroCycle.lean`，`vl.sh check --kind LEAN` 结果 `PASSED`，无
> `sorry`/`admit`/`axiom`/`native_decide`）。

## 0. 结论

卡片目标 `HopfInvariantOne.Specs.SecOpsCalcV3Aux.PhiStatement` 按现有 `Specs` **为假**；
缺失前提是**排除零圈**（或只对 Adams 规范化圈 `StandardCycles` 陈述 `PhiFamily.op`、`cp_value`、
`cp_vanish` 与 `SysLin`）。反例来自零圈 `z = 0`：它的不定元
`indeterminacy S α 0 N hN = ⊥` 迫使相应 `SecondaryOp` 精确可加、精确自然、精确稳定，而
`FamilyProps.cp_value` 又要求它在每个 `ℂP^∞` 模型上取非零值 `y^{2^k+2^{k-1}}`；这与
`ℂP^∞ = K(ℤ,2)` 的 H-空间乘法矛盾（见 §2）。

## 1. 本会话新增的机器验证事实（v2 文件）

在 v1 已验证的 `zero_freeHomogDeg`、`zero_isMinimalCycle`、`zero_relHolds`、
`zero_indeterminacy`、`domain_cp_pow`、`zeroCycle_forcing` 之外，v2 新增：

```lean
theorem zeroCycle_natural_exact ... :
  Φ.val m (cohomologyMap g m u) =
    cohomologyMap g (m + (2^k+1-1)) (Φ.val m u)          -- 不定元 = ⊥，故自然性为等式
theorem zeroCycle_additive_exact ... :
  Φ.val m (u + v) = Φ.val m u + Φ.val m v                 -- 精确可加
theorem zeroCycle_zero ... : Φ.val m 0 = 0
theorem hypotheses_inhabited :
  ∃ P S α σ CP, MilnorPairingProps P ∧ SteenrodSquaresAxioms S ∧
    SteenrodActionProps S α ∧ SuspensionPropsV3 S σ ∧
    ComplexProjectiveSpaceAxioms S CP
```

其中 `hypotheses_inhabited` 由主线已完成的
`Impl.SteenrodMilnor.Main.pairing_exists`、`Impl.SteenrodSquares.Main.steenrodSquaresStatement`、
`Impl.SecondaryOps.ActionV2.steenrodActionStatement`、
`Impl.SecondaryOps.SuspensionV3Nat.naturalSuspensionStatement`、
`Impl.ProjectiveSpaces.Main.projectiveSpacesStatement` 直接拼装，说明 `PhiStatement`
的前提不是空集（排除了“永真”的可能）。

要点回放（均已在 v2 文件机器验证）：
* `z = 0`（`N = 2^k+1`，`J = k`）满足 `FreeHomogDeg`、`IsMinimalCycle`、`RelHolds`，
  落在 `f.op k hk z N hN J hcut hz hrel hNk hJk` 的量词范围内；
* 零圈不定元 `indeterminacy S α 0 N hN (X) m = ⊥`（每个生成元经 `act_add` 得
  `α.act d 0 w = 0`）；
* 对每个满足 `ComplexProjectiveSpaceAxioms S CP` 的模型与 `k ≥ 1`，
  `InDomain S k (2 * 2^k) (cupPowEven CP.y (2^k))`；
* 因而任何 `f : PhiFamily S α σ` + `FamilyProps` 都迫使零圈操作 `Φ` 在 `ℂP^∞` 上
  `Φ(y^{2^k}) = y^{2^k+2^{k-1}}`（`k = 3` 时 `Φ(y^8) = y^12`），且 `Φ` 精确可加、精确自然、
  精确稳定（`k = 3` 时 `N - 1 = 8`）。

## 2. 数学反例（`k = 3`）

记 `Φ := f.op 3 hk 0 9 hN 3 ... : SecondaryOp S α σ 0 9 hN 3`。取
`X := CP.space × CP.space`，`A := π₁^* y`，`B := π₂^* y`。在
`ℂP^∞ = K(ℤ,2)` 上存在（线丛张量积的）H-空间乘法 `μ : X → CP.space` 使 `μ^* y = A + B`。
则：

1. `A^8, B^8 ∈ InDomain S 3 16`（自然性拉回），其和也在 `InDomain` 中；
2. 可加性：`Φ(A^8 + B^8) = A^{12} + B^{12}`；
3. 自然性（`μ`）：`Φ(μ^* y^8) = μ^*(Φ(y^8)) = μ^*(y^{12}) = (A+B)^{12}`；
4. 特征 2 Frobenius：`(A+B)^8 = A^8 + B^8`（`0<i<8` 时 `C(8,i)` 偶），故 `μ^* y^8 = A^8+B^8`；
5. 比较 2、3 得 `(A+B)^{12} = A^{12} + B^{12}`；mod 2 下 `C(12,i)` 奇 iff `i ∈ {0,4,8,12}`
   （`C(12,4) = 495` 奇），故 `(A+B)^{12} = A^{12} + A^8B^4 + A^4B^8 + B^{12}`，迫使
   `A^8 B^4 + A^4 B^8 = 0`；
6. Künneth 给出 `H^{24}(ℂP^∞ × ℂP^∞; ℤ₂) ≅ ℤ₂[A,B]` 中该和非零，矛盾。

对照：真正的 Adams 圈 `z_{0,3}` 的不定元含 `z_{0,3}(0)·H^m + Sq^1·H^{m+8}` 等项，恰好可以吸收
上述交叉项；零圈 `⊥` 不定元无法吸收。

## 3. 另一条（手算）约束：`SysLin` 对零 syzygy 也给出强条件

`SysLin` 对**所有** `SyzygyData` 量化，包括取所有 `Z p = 0` 的退化 syzygy（此时
`hz/hN/hcut/hlin` 自动成立，而 `a p` 可在相应次数内任意选取）。以 `k = 3` 取
`a_{(0,3)} = Sq^8 ∈ A_8`、其余 `a_p = 0`，则 `assembleSystem` 仅对 `p = (0,3)` 选出
`Φ = f.op 3 ...`，且 `linIndet = ⊥`，于是 `SysLin` 给出 `c ∈ A_{16}` 满足

```text
c · u = Sq^8 (Φ(u))     (∀ X, m ≥ 1, u ∈ InDomain S 3 m u).
```

再由主线已证明的 `Chapter4V2.Alg.algebraicReductionStatement`（`k = 3`），
`c · u = lam • Sq^{16} u`；在 `ℂP^∞` 上取 `u = y^8` 得
`Sq^8 y^{12} = y^{16} = Sq^{16} y^8 ≠ 0`，故 `lam = 1`。即 `PhiStatement` 蕴含

```text
Sq^8 (Φ_{0,3}(u)) = Sq^{16}(u)      (∀ X, m, u ∈ InDomain S 3 m u).
```

这与零圈 `Φ_{0,3}` 的“不定元 = ⊥”一致；在 `ℂP^∞` 上它迫使
`Φ(y^{8s}) = y^{8s+4}`（`s` 奇）与 `0`（`s` 偶），仍可满足——真正的矛盾仍需 §2 的乘积空间。

## 4. 机器证伪仍缺的两块基础设施（主线均无）

1. **乘积空间上同调 / Künneth**：至少需要
   `A^8 B^4 + A^4 B^8 ≠ 0` 于 `H^{24}(CP × CP; ℤ₂)`（或等价的交叉积非零性）；
2. **`ℂP^∞ = K(ℤ,2)` 的 H-空间乘法**：`μ : C(CP × CP, CP)` 及 `μ^* y = A + B`
   （线丛张量积或 Segre 映射）。

主线已有 `CPInf` 的模 2 上同调环（`cpInfRing`）与 Steenrod 公式（`steenrodFormulas`），
但只有 `CPInf` 作为 `CPn` 余极限的模型，没有乘积空间上同调、交叉积、
`⊗`-线丛/ Segre 映射，也没有 `ℂP^∞` 的 `K(ℤ,2)` 辨识与 H-空间结构；
用坍缩映射 `ℂP^∞ → S^{2^{k+1}}` 的捷径又正被 `π_{2^{k+1}+1}(S^{2^{k+1}}) = ℤ₂`
（即 Hopf 不变量一现象）阻碍。因此在单会话内无法给出内核可接受的 `¬ PhiStatement`。

## 5. 修复建议（需维护卡，禁止 Agent 擅自创建）

* `PhiFamily.op` 与 `assembleSystem` 排除零圈：例如要求 `z k = Sq^1`
  （`StandardCycles` 规范化的 `(0,k)` 圈），或直接只对 `StandardCycles` 圈族陈述；
* `FamilyProps.cp_value` / `cp_vanish` 限定到 `StandardCycles`（或 Milnor 规范化）圈；
* `SysLin` 仅对 `StandardCycles` / `MilnorNormalized` 的 syzygy 陈述
  （退化零 syzygy `Z p = 0` 会带来 §3 的额外强约束）；
* 或先补齐 §4 的乘积空间 Künneth 与 `ℂP^∞` 的 H-空间乘法，再由维护卡恢复真正的 Adams
  `Φ_{0,k}` 构造。

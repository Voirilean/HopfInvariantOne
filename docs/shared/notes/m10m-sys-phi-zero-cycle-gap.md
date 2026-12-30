# `M10M_SYS_PHI` (`SecOpsCalcV3Aux.PhiStatement`) — 零圈反例与缺口分析

> 会话 `161d3bad-0866-463e-9d42-a1e92c6aa5d5`（卡片 `M10M_SYS_PHI`）。
> 本文件补充 docs 主线的数学分析；随附编译通过的 Lean 证据见
> `docs/shared/notes/m10m-sys-phi-zero-cycle-dev.lean.txt`。

## 0. 结论

卡片目标 `HopfInvariantOne.Specs.SecOpsCalcV3Aux.PhiStatement` 按现有 Specs **为假**：

* `PhiFamily.op` 对**所有**满足 `IsMinimalCycle z`、`RelHolds S α z N hN`、
  `N = 2^k + 1`、`J = k` 的极小圈 `z` 量化，其中包含**零圈 `z = 0`**；
* 零圈的不定元 `indeterminacy S α 0 N hN` 恒为 `⊥`，于是它的 `SecondaryOp`
  是**精确**可加、精确自然、精确稳定、精确 Peterson–Stein；
* `FamilyProps.cp_value` 又要求它在每个 `ℂP^∞` 模型上取值
  `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`（且 `y^{2^k} ∈ InDomain S k (2·2^k)`）。
* 与 `ℂP^∞ = K(ℤ,2)` 的 H-空间乘法 `μ`（线丛张量积，`μ^* y = A + B`）矛盾：
  取 `k = 3` 得 `(A+B)^{12} = A^{12} + B^{12}`，但 Cartan/Frobenius 展开的左端
  含有非零交叉项 `A^8 B^4 + A^4 B^8`。
* Adams 真正的 `Φ_{0,3}` 关联的是非零圈 `z_{0,3}`，其不定元含 `z_{0,3}(0) ∈ A_8`
  （含 `Sq^8`），恰好可吸收 `Sq^8(A^4B^4) = A^8B^4 + A^4B^8`；零圈 `⊥` 不定元无法吸收。

## 1. 已机器验证的事实

文件 `docs/shared/notes/m10m-sys-phi-zero-cycle-dev.lean.txt`
（本会话 `scratch/ZeroCycle.lean`，`vl.sh check --kind LEAN` PASSED，无 `sorry`）证明：

```lean
theorem zero_freeHomogDeg (N : ℕ) : FreeHomogDeg (0 : ℕ →₀ SteenrodAlgebra) N
theorem zero_isMinimalCycle : IsMinimalCycle (0 : ℕ →₀ SteenrodAlgebra)
theorem zero_relHolds (S) (α) (N) (hN) :
    RelHolds S α (0 : ℕ →₀ SteenrodAlgebra) N hN
theorem zero_indeterminacy (S) (α) (hα : SteenrodActionProps S α) (N) (hN) (X) (m) :
    indeterminacy S α (0 : ℕ →₀ SteenrodAlgebra) N hN (X := X) m = ⊥
theorem domain_cp_pow (CP : ComplexProjectiveSpaceData)
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 1 ≤ k) :
    InDomain S k (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
theorem zeroCycle_forcing ... :
    -- 对任意 FamilyProps 的 f、k ≥ 3，零圈操作 Φ 满足
    indeterminacy S α 0 (2^k+1) hN = ⊥ 且
    ∀ CP, ComplexProjectiveSpaceAxioms S CP →
      Φ.val (2*2^k) (cupPowEven CP.y (2^k)) = cast (cupPowEven CP.y (2^k + 2^(k-1)))
```

要点：`z = 0`（`N = 2^k+1`, `J = k`）落在
`f.op k hk 0 N hN J hcut hz hrel hNk hJk` 的量化范围内；`indeterminacy` 的每个生成元为
`cohomologyCast (α.act _ ⟨0,_⟩ _ w)`，由 `act_add` 得 `α.act d 0 = 0`，故不定元为 `⊥`；
`y^{2^k} ∈ InDomain S k (2·2^k)` 由 `sq_odd`（`r = 0`）与 `sq_even` 及
`Nat.Prime.dvd_choose_pow Nat.prime_two`（`1 ≤ r ≤ k` ⇒ `C(2^k, 2^{r-1})` 偶）给出。

## 2. 数学反例（k = 3）

记 `Φ := f.op 3 hk 0 9 hN 3 ... : SecondaryOp S α σ 0 9 hN 3`。由 `cp_value`：
对任意满足 `ComplexProjectiveSpaceAxioms S CP` 的 `CP`，有

* `y^8 ∈ InDomain S 3 16`，
* `Φ.val 16 (y^8) = y^{12}`（在 `H^{24} CP` 中，`2^3 + 2^2 = 12`）。

取 `X := CP.space × CP.space`，记 `A := π₁^* y`、`B := π₂^* y`。在
`ℂP^∞ = K(ℤ,2)` 上存在（线丛张量积的）H-空间乘法 `μ : X → CP.space` 使
`μ^* y = A + B`。则：

1. `A^8, B^8 ∈ InDomain S 3 16`（自然性拉回），其和也在 `InDomain` 中；
2. 可加性：`Φ(A^8 + B^8) = A^{12} + B^{12}`；
3. 自然性（`μ`）：`Φ(μ^* y^8) = μ^*(Φ(y^8)) = μ^*(y^{12}) = (A+B)^{12}`；
4. 特征 2 Frobenius：`(A+B)^8 = ∑_{i=0}^8 C(8,i) A^i B^{8-i} = A^8 + B^8`
   （`0 < i < 8` 时 `C(8,i)` 偶），故 `μ^* y^8 = A^8 + B^8`；
5. 比较 2、3 得 `(A+B)^{12} = A^{12} + B^{12}`。但 mod 2 下
   `C(12,i)` 为奇数当且仅当 `i` 是 `12 = 1100₂` 的二进制子集，即 `i ∈ {0,4,8,12}`；
   又 `C(12,4) = 495` 为奇数，故
   `(A+B)^{12} = A^{12} + A^8 B^4 + A^4 B^8 + B^{12}`；
   从而 `A^8 B^4 + A^4 B^8 = 0` 于 `H^{24}(X; ℤ₂)`。
6. 由 Künneth 定理 `H^*(ℂP^∞ × ℂP^∞; ℤ₂) ≅ ℤ₂[A, B]`，`A^8B^4 + A^4B^8 ≠ 0`，矛盾。

对照：真正 Adams 圈 `z_{0,3}` 的 `z_{0,3}(0) ∈ A_8` 含 `Sq^8`（或线性组合），其不定元
generator `z_{0,3}(0)·H^{16}(X)` 在 `A^4B^4 ∈ H^{16}(X)` 上给出
`Sq^8(A^4B^4) = A^8B^4 + A^4B^8`（`Sq^1,Sq^2,Sq^4` 对 `A^4` 的 Cartan 项系数均为偶），
恰好吸收异常项。零圈的不定元为 `⊥`，无法吸收。

## 3. 本会话无法给出机器证伪的原因

需要一个 Lean 4 内核可接受的 `¬ PhiStatement` 证明，核心缺失（主线均无）：

1. `H^*(X × Y; ℤ₂)` 的 Künneth / 至少 `ℂP^∞ × ℂP^∞` 的环结构（`H^2` 二维性、公式
   `H^{24} ≅ ℤ₂[A,B]` 中的非零性 `A^8B^4 + A^4B^8 ≠ 0`）；
2. `ℂP^∞` 上的 H-空间乘法 `μ : CPInf × CPInf → CPInf`（当前主线 `CPInf` 是 `CPn` 的
   余极限；没有 Segre / 线丛张量积映射），及其拉回计算 `μ^* y = A + B`；
3. 现有的 `CPInf`/`CPn`/球面/二胞腔/不交并（`docs/shared/notes/m10l-chapter4relation-dev.lean.txt`）
   基础设施不包含乘积空间上同调或上述乘法。

因此本会话不能诚实给出 `vl.sh refute` 的 Lean 反证文件；按 `INVALID_STATEMENT` 上报。

## 4. 修复建议（需维护卡，禁止 Agent 擅自创建）

* `PhiFamily.op` 与 `assembleSystem` 排除零圈：例如要求 `z k = SteenrodAlgebra.sq 1`
  （`StandardCycles` 规范化的 `(0,k)` 圈），或直接对 `StandardCycles` 圈族陈述；
* `FamilyProps.cp_value` / `cp_vanish` 限定到 `StandardCycles`（或 Milnor 规范化）圈；
* `SysLin` 仅对 `StandardCycles` / `MilnorNormalized` 的 syzygy 陈述
  （允许 `SyzygyData` 含零圈时同样会产生病态线性组合）；
* 或者另行形式化 `ℂP^∞ = K(ℤ,2)` 的 H-空间乘法与乘积空间 Künneth 后，再由维护卡补回
  真正 Adams `Φ_{0,k}` 的构造。

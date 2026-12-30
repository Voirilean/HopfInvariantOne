# `M10M_SYS_VAL_LIN`（`SysLin` 对装配系统）— 状态、机器验证障碍与建议

> 会话 `c35f4270-67cf-43a9-b81f-017930251679`（第 2 次 `INVALID_STATEMENT` 上报）。
> 随附机器验证代码：`docs/shared/notes/m10m-sys-val-lin-gap.lean.txt`
> （本会话 `scratch/Gap.lean`，`vl.sh check --kind LEAN` 结果 `PASSED`，无
> `sorry`/`admit`/`axiom`/`native_decide`）。
> 前置记录：卡片上的第 1 次 `INVALID_STATEMENT` 反馈（`assembleSystem` 把
> `p ≠ (0,k)` 的运算全部置零）；`docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md`
> （零圈不定元 `⊥` 的类似现象）。

## 0. 结论

卡片目标

```
∀ S hS α hα σ hσ (f : PhiFamily S α σ),
  FamilyEvalStd S α σ (assembleSystem S α σ f) →
  SysLin S α (assembleSystem S α σ f)
```

按现有 `Specs` **缺前提（不可证）**：`SysLin` 要求装配系统的线性组合
`∑_p a_p Φ_p` 模全不定元是**素运算**，这正是 Adams 定理 3.7.1 + 定理 3.6.2 的结论；
而定理 3.6.2（同一 pair `(d,z)` 的两个稳定二次运算相差一个素运算 `[cε]`）依赖
Adams §3.6 的**公理 5**（`Lemma 3.6.3`：`zθ₁ ∈ (Φ^l(ε_E))i*`，即万有例子条件）。
`Specs.SecondaryOpsV2.SecondaryOp` 只有弱化的 `peterson_stein` 字段（限制到子空间），
并未编码公理 5，因此定理 3.6.2 对形式化概念**失效**（下节机器验证），
`assembleSystem` 在 `p ≠ (0,j)`（`j ≥ 3`）上塞入的 `zeroSecondaryOp` 也就不能无偿丢弃。

## 1. 本会话机器验证的事实（`PASSED`，零 sorry）

1. `cp_indeterminacy_bot`：对内部次数 `N = 2^k+1` 的任意圈 `z`
   （含零圈），`indeterminacy S α z N hN (X := CP.space) (2*2^k) = ⊥`
   （`r ≥ 1` 的生成元落在奇数次上同调、`r = 0` 的生成元用 `z 0 ∈ A_{2^k}` 作用于
   `y^{2^k}` 的倍数，而 `A_{2^k}` 的每个元素都零化 `y^{2^k}`）。这与 Adams 1960,
   p. 98 的结论一致（“`a_0 H^{2t}(P) = 0` for any `a_0` with `deg(a_0) = n < 2^{j+1}`”）。
2. `no_uniqueness`：设 `Φ : SecondaryOp S α σ z N hN J` 满足
   `Φ(y^{2^k}) ≠ 0`，则**不存在** `c ∈ A_{2^k}` 使
   `Φ(y^{2^k}) - c·y^{2^k} ∈ indeterminacy`。即：`zeroSecondaryOp`（它是同一圈上的
   合法 `SecondaryOp`）与任何实现定理 4.5.1 取值（`FamilyEvalStd.cp_value` 强迫
   `Φ(y^{2^k}) = y^{2^k+2^{k-1}} ≠ 0`）的运算，**既不相差素运算、也不相差不定元**。
   这恰好否证了 Adams 定理 3.6.2 在形式化接口下的类比。
3. `assembleSystem_op_eq_zero` / `linTerm_assembled_eq_zero`：装配系统对所有满足
   `¬(i = 0 ∧ 3 ≤ j)` 的对 `p = (i,j)` 取 `zeroSecondaryOp`，相应的 `linTerm` 恒为 `0`；
   故 `linSum (assembleSystem f) d m u = ∑_{j=3}^{k} a_{(0,j)} · Φ_{0,j}(u)`
   （`k = 3` 时只剩单项 `a_{(0,3)}·Φ_{(0,3)}(u)`）。

## 2. 文献对齐（Adams 1960, Ann. of Math. 72）

* **定理 3.6.2**（p. 71）：若 `Φ, Ψ` 是与同一 pair `(d,z)` 相配的运算，则
  `Φ(ε) - Ψ(ε) = [cε]`，`c ∈ (Coker d)_q`。证明（pp. 73–74）用到
  **Axiom 5** 与 `Lemma 3.6.3`（`zθ₁ ∈ (Φ^l(ε_E))i*`），即万有例子上的取值被完全确定。
* **定理 3.7.1**（p. 75）：存在与 `(d,z)`（`z = ∑_r a_r z_r`）相配的运算 `Φ` 使
  `∑_r [a_rΦ_r(ε)] - [Φ(ε)] = 0 mod ∑_r a_r Q^{l+q_r}(z_r, X)`；再由 3.6.2 得
  “模全不定元是素运算”——即 `SysLin` 形式化的内容。
* **定理 4.5.1**（p. 98）：`Φ_{0,j}(y^{h·t}) = t·y^{h(t+1/2)}`（`h = 2^j`），且
  `Φ_{i,j}(y^t)` 的不定元为零（p. 98）。`FamilyEvalStd.cp_value/cp_vanish` 正是它的
  `t = 1` 与 `t` 偶（`k' > k`）情形。
* 关键点：3.7.1 与 3.6.2 都要求 `Φ_r` 是 Adams 意义下（Axioms 1–5）的运算；
  形式化的 `SecondaryOp` 弱于 Adams 的概念，故 `SysLin`（对**任意** `f` 与**所有**
  `SyzygyData` 量化）无法由 `FamilyEvalStd`（只规定标准圈上 `ℂP^∞` 的取值）推出。

## 3. 为什么本会话无法机器证伪（`refute`）

需要一个具体的见证 `f : PhiFamily S α σ` 满足 `FamilyEvalStd (assembleSystem f)`：
这要求构造真正的 Adams 二次运算 `Φ_{0,k}`（`Φ_{0,k}(y^{2^k}) = y^{2^k+2^{k-1}}`，
而任何素运算 `a ∈ A_{2^k}` 都零化 `y^{2^k}`，故它必须是非素的）——正是兄弟卡
`M10M_SYS_VAL_FAM` 的全部内容，主线尚无。此外，反例的判定需要在
`ℂP^∞ × ℂP^∞`（或 Postnikov 塔）上做 Künneth/H-空间乘法（`μ* y = A + B`）计算，
主线同样没有（参见 `m10m-sys-phi-zero-cycle-gap-v2.md` §4 与
`m10l-secops-suspension-naturality-gap.md` §5）。

## 4. 修复建议（需维护卡，禁止 Agent 擅自创建）

1. **加强 `SecondaryOp`**：加入 Adams 公理 5 的万有例子形式（`Lemma 3.6.3`），
   使定理 3.6.2 在形式化接口下成立；或
2. **让 `PhiFamily` 提供所有对 `p : PairIdx k` 的运算** `Φ_p`（而非只给 `(0,k)`），
   使 `assembleSystem` 就是真正的 Adams 系统；或
3. **把 `SysLin` 限定**为满足 Axiom 5 的系统（或只对 `StandardCycles`/`MilnorNormalized`
   的 syzygy 陈述，并排除零圈/退化 syzygy）。

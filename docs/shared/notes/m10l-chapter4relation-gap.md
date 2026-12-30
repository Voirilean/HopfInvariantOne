# `M10L` (`Chapter4RelationStatement`, `Specs.SecondaryOpsV2`) — analysis and refutation blueprint

> Written while holding card `M10L` (session `5cba1c73`).  Companion to
> `m10l-secops-suspension-naturality-gap.md` (§0–§6), which analysed the split child
> `M10L_SECOPS`.  Here we analyse the *current* parent target
> `HopfInvariantOne.Specs.SecondaryOpsV2.Chapter4RelationStatement`.

## 0. 摘要（中文）

当前 `M10L` 的目标 `Chapter4RelationStatement` **仍缺少 `σ.susp` 的自然性前提，且按现有
`SuspensionProps` 为假**。与 `M10L_SECOPS` 的差别只是去掉了 `ℂP^∞` 非零性条款、直接用
`Sq^{2^{k+1}}` 作右端；但用 §6 的“剪切悬挂” `σ_shear`（在 `W = S^16 ⊔ ℂP^12` 的 16 次
上同调上用 `A`-模自同构剪切）仍可推出矛盾：

* 对**任意**满足 `Chapter4Relation` 假设的 `(Z_p, a_p)`（`k = 3`、`m = 16`），在 `ℂP^∞`
  上 `totalIndeterminacy` 于次数 `32` 处为 `⊥`：`r ≥ 1` 项落在奇数次上同调（`= 0`），
  `r = 0` 项为 `a_p Z_p(0) ∈ A_{16}` 作用在 `y^8` 上，而 `a_p ∈ A_{17-N_p}`、
  `Z_p(0) ∈ A_{N_p-1}` 均为正次数之积，故为 `A_{16}` 的分解元；分解元在公共域
  `u = y^8`（`Sq^1,Sq^2,Sq^4,Sq^8` 杀死 `y^8`）上作用为 `0`。
* 因此 `ℂP^∞` 上（`m = 16`, `u = y^8`）的定理 4.6.1 同余式给出
  `linSum(y^8) = Sq^{16} y^8 = y^{16} ≠ 0`（`k = 3`）。
* 另一方面，对剪切 `σ_shear`，任意 `sys` 的任意 `Φ_p` 在 `y^8` 上为 `0`：
  1. `W` 上 `indet_p^W(16) = 0`（`r ≥ 1` 为奇数次或高于 16 的次数的 `0`；`r = 0` 的
     `Z_p(0)` 次数 `< 16` 杀死 `W` 的 16 次类，与 §5 同理）；
     `W = S^16 ⊔ ℂP^12` 的 16 次群由 `a = inl^* gen`、`s = inr^* y₁₂^8` 生成，且所有正平方
     在 `H^16(W)` 上为零（`S^16`：高次为 0；`ℂP^12`：`y^16 = 0` 且小平方的二项系数为偶）。
  2. 沿 `inl` 的自然性 + `H^{15+N_p}(S^16) = 0` 得 `Φ_p^W(a) = 0`。
  3. `s = Sq^2(y^7_W)`（`y^7_W` 为 `inr` 拉回的 `y₁₂^7`），故
     `ν := σ_shear.susp 16 (s) = σ₀(s) = Sq^2(w)`，`w = σ₀^{W}(y^7_W) ∈ H^15(ΣW)`。
     沿 `Σinl` 的自然性与 `suspCohomMap_sq` 给出 `(Σinl)^*(ν) = Sq^2((Σinl)^* w) = 0`
     （`H^15(ΣS^16) ≅ H^14(S^16) = 0`）。
  4. 取 `u := (Σr)^*(σ₀^{S^16} gen)`（`r : W → S^16` 收缩），则
     `(Σinl)^* u = σ₀^{S^16} gen ≠ 0`，故 `u ≠ 0`、`u ≠ ν`、`ν ≠ 0`，
     `{u+ν, ν}` 线性无关，剪切 `a ↦ u+ν, s ↦ ν` 是 `H^16(W) → H^17(ΣW)` 的同构
     （由经典悬挂给出两空间维数均为 2）。
  5. 剪切满足 `SuspensionProps`：对 `n = 16` 的 `Sq^k` 约束只涉及 `im(Sq^k)`（`1 ≤ k ≤ 15`），
     而 `H^{16-k}(W) = H^{16-k}(ℂP^12)` 经 `Sq^k` 落入 `inr^* H^16(ℂP^12) = 𝔽₂·s`，
     剪切在 `s` 上与 `σ₀` 一致；对 `n+k = 16` 的约束只要求剪切在 `im(Sq^k)` 上与 `σ₀` 一致，
     同理成立；其余情形与 `σ₀` 相同。
  6. 稳定性（`m = 16`）给出：
     `Φ_p^{ΣW}(u+ν) = σ₀(Φ_p^W(a)) = 0`；
     沿 `Σr` 的自然性 + `H^{16+N_p}(ΣS^16) ≅ H^{15+N_p}(S^16) = 0` 给
     `Φ_p^{ΣW}(u) = 0`；由可加性（需 `u, ν ∈ InDomain`）得 `Φ_p^{ΣW}(ν) = 0`；
     对 `s` 的稳定性给 `σ₀(Φ_p^W(s)) = Φ_p^{ΣW}(ν) = 0`，故 `Φ_p^W(s) = 0`。
  7. 沿 `cpToInf 12`/`inr` 的自然性把 `Φ_p^W(s) = 0` 搬到
     `Φ_p^{ℂP^12}(y₁₂^8) = 0` 与 `Φ_p^{ℂP^∞}(y^8) = 0`
     （对 `p = (0,2),(0,3)`，次数 20、24 ≤ 24，`cpToInf 12` 双射；其余 `p` 由
     `H^{15+N_p}(ℂP^∞) = 0`：`i ≥ 1` 时 `15+N_p` 为奇数，`p=(0,0)` 时 17 为奇数）。
  8. 于是 `linSum(y^8) = Σ a_p · Φ_p(y^8) = 0`，与步骤 2 的 `y^16 ≠ 0` 矛盾。

所以 `Chapter4RelationStatement` 按现有 `SuspensionProps` 为假；需要（经维护卡）给
`SuspensionProps` 补自然性 `σ.susp (n) (f^* x) = (Σf)^* (σ.susp n x)` 或把命题限制到
自然悬挂数据。

## 1. Lean 形式化进展（本会话已验证编译的模块）

以下部分已在会话 `scratch/dev1.lean` 中编译通过（约 1300 行，导入仅主线模块）：

1. **Simplex 连通性与因子分解**：`stdSimplex_pathConnectedSpace`、`simplex_factor`
   （`C(Δ^n, X ⊕ Y)` 必经 `inl` 或 `inr` 因子化）。
2. **不交并上同调分裂**：`mergeCochain/splitCochain`、`coboundary_mergeCochain`、
   `cohSplit : H^n(X ⊕ Y) ≃ H^n(X) × H^n(Y)` 及 `cohSplit_bijective`（仅用 Δ^n 连通）。
3. **`W = S^16 ⊔ ℂP^12` 的具体上同调**：`subsingleton_W_odd`、`subsingleton_W_fifteen`、
   `finrank_W_sixteen = 2`、基 `aW, sW`（`exists_combination_W_sixteen`）、
   `y12_cupPow_eight_ne_zero`、`sphereGen_ne_zero`。
4. **Steenrod 平方计算**：`sq_two_y12_seven`（`Sq^2 y₁₂^7 = y₁₂^8`）、
   `sq_cupPowEven_y12_eight_eq_zero`（`Sq^k y₁₂^8 = 0`，`k ≥ 1`）、
   `sq_aW_eq_zero`、`sq_sW_eq_zero`、`sq_W_sixteen_eq_zero`、`sq_image_W`、
   `sq_uS_eq_zero`、`sq_nuS_eq_zero`。
5. **剪切悬挂数据**（仅缺把 `sigmaShear` 的 `SuspensionProps` 验证收尾）：
   `suspMap`（悬挂上的诱导映射，`suspMap_comp/id`）、`retr`（到 `S^16` 的收缩）、
   `sigma0`（经典悬挂结构，`sigma0_props`）、`uS = (Σr)^* σ₀(gen)`、`nuS = σ₀(sW)`、
   `wS = σ₀(y7W)`、`nuS_eq_sq_wS`、`uS_ne_zero`、`nuS_ne_zero`、`uS_ne_nuS`、
   `(Σinl)^*(uS) = σ₀(gen)`、`(Σinl)^*(ν) = 0`、
   `coordOne`、`tau`（`(gen,0) ↦ u+ν`, `(0,y₁₂^8) ↦ ν`）、`tau_injective/surjective`、
   `shearEquiv : H^16(W) ≃ H^17(ΣW)`（`shearEquiv_aW, shearEquiv_sW`）。
6. `isShearPos`、`sigmaShear_susp_neg`、`sigmaShear_susp_at_W` 已验证；`sigmaShear` 的新
   显式定义（用 `cohomologyCast` 组合而非 `subst`）已写好，`sigmaShear_props` 证明骨架已写
   约 80%，剩余为 `obtain` 清除前提、`change` 度数对齐等机械修补。
7. 尚未写：`totalIndeterminacy = ⊥`（`ℂP^∞`、`W`、`ΣW`、`ℂP^12` 四处的实现）、
   `SecondaryOp.natural/stable/additive` 的逐 `Φ_p` 链条，以及最终的
   `¬ Chapter4RelationStatement` 定理。

## 2. 关键形式化提示（供后续会话）

* `SuspensionProps` 的剪切验证按 `(n, n+k)` 与 `(16, W)` 的四象限分情况；在正分支里用
  `dif_pos h2` 后得到的项是 `cohomologyCast hnk16.trans (shearEquiv.trans (cohomologyCast _))`
  的复合形式（见本会话 `sigmaShear` 的显式写法），对 `z = S.sq k n x` 应用后即可用
  `sq_image_W` 的 `cohomologyCast hnk16 z = 0 ∨ = sW`。
* `ℂP^∞` 上的 `totalIndeterminacy = ⊥` 需要“`A_{2^{k+1}}` 的分解元在公共域类上作用为 0”：
  可复制 `Impl/SecondaryOps/Chapter4V2/Alg/Basic.lean` 中的私有引理
  `act_eq_zero_of_lt_pow_two`（或直接由 `act_mul` 与 `act_sq` 对乘积元归纳）。
* 对 `n = 16`（即 `m = 2·2^3`）`InDomain` 中的 `Sq^{2^r}` 条件对 `r = 0,1,2,3` 分别用
  `sq_odd` 与 `choose 8 (2^{r-1})` 为偶数验证；`InDomain` 对 `uS, ν` 的验证用
  `suspCohomMap_sq` 把 `Sq^j (σ₀ x)` 归约到 `σ₀ (Sq^j x)`。
* `p = (3,3)`（`N_p = 16`）时 `15 + N_p = 31 > 24`，`ℂP^12` 该次数为 `0`，但该对在
  `ℋ^{31}(ℂP^∞) = 0`（奇数次），无需注入性即可消失。

## 3. 结论

`Chapter4RelationStatement` 按当前 `Specs.SecondaryOpsV2.SuspensionProps` 为假（缺失
`σ.susp` 的自然性），推荐经 `MAINTENANCE` 卡修复接口后由自然悬挂数据重证；本会话以
`INVALID_STATEMENT` 上报并附上上述反例与形式化蓝图。

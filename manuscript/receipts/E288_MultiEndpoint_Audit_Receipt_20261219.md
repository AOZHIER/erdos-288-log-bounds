# Erdős Problem #288 — `E288_MultiEndpoint_20261219.md` 独立反审报告与 Lean 4 形式化回执（2026-12-19）

> **反审对象**：
> - 证明稿：[`docs/E288_MultiEndpoint_20261219.md`](../multiendpoint.md)（GPT 基于基线 `04be07e` 撰写）
> - 复核脚本：[`scripts/verify_e288_multiendpoint.py`](../../diagnostics/verify_e288_multiendpoint.py)
> - 台账记录：[`RESEARCH_STATE.md`](../../README.md) 第 17–19 行
>
> **总体裁定**：**核心架构成立（PASS WITH REPAIRS APPLIED）**。  
> 第 1–8 节（固定 $0<\tau<1$ 下 $N_\tau(X)\ll_\tau\exp(C_\tau(\log\log X)^{9/10})$）的数学证明骨架严密成立；第 9 节（允许起点比例趋零 $x\ge\exp(\tau B/L(S_b))$，$L(S)=S^\theta\ (0\le\theta<1/4)$ 或 $S^{1/4}/\log S$，给出 $N_{\tau,L}(X)=(\log X)^{o(1)}$）在补齐反审检出的 **2 处高危缺口 + 2 处中危缺口 + 1 处脚本/台账缺陷** 后成立。全部 5 处问题现已原地修复，并新增本机 Lean 4.36.0 零 `sorry` 认证模块 [`lean/Erdos288/MultiEndpointCore.lean`](../../lean/Erdos288/MultiEndpointCore.lean)（**26 条公开定理**，标准公理）。

---

## 1. 逐节反审结论（按原稿第 10 节建议次序与全稿 1–10 节核查）

| 章节 | 核心步骤 | 反审结论 | 备注 / 发现项 |
|---|---|---|---|
| **§1** | 记号、$N_\tau(X)$、积分比较 $H_b-H_x\ge\log((b+1)/(x+1))$、主分离定理 (2) | **成立** | 核心积分比较与起点下界已由 Lean `harmonicReal_diff_ge_log`、`start_lower_bound_from_total` 认证 |
| **§2.1** | 超越次数上界 $L d(V)\le A N(V)+K_0$ 与 $U^0$ 的对 $H$ 线性有理基 | **成立** | 多项式求逆、余子式与多项式阶维度保持对 $H$ 线性 |
| **§2.2** | 同斜率子表示 $W$ 与商表示 $\overline U=U^0/W$ 归纳 | **成立** | 已确认同一对方阵整数 $(A,L)$ 在 $W$ 与 $\overline U$ 上均严格保持，且 $\overline\rho=\rho$、$\overline C_\lambda$ 单射、$\mathbb C[Z]$ 乘积非零；维度代数核心已由 Lean `subtuple_quotient_slope_preserve` 认证 |
| **§2.3** | 忠实模 Jacobson 根 $J=\ker\operatorname{tr}_M(AB)$、半单子模 $M_0$、交换代数、最大互异特征值元、对 $H$ 线性与嵌入不变性 | **成立（修复 GAP-3）** | 维度夹逼由 Lean `invariant_subspace_dim_squeeze` 认证；原稿第 111 行对复迹 Hankel 矩阵秩子式次数估计偏松且未明示无共轭纯复对称分解与嵌入秩不变性，已修复并用 Lean `trace_hankel_leading_det_ne_zero` + `embedding_preserves_det_ne_zero` 认证 |
| **§3** | digamma 渐近展开 (4a)、双阈值 $H_j=D^{Lj}$ 选列、$C_\lambda$ 单射、关键非消失性 | **成立（修复 GAP-4）** | 原稿第 140 行指数上界写为 `2J_1+3D`（实为更紧的 `J_1+3D`），第 150/159 行未显式说明 $H_j\ge 1$ 与严格取 $L>C_0$ 吸收常系数；已修复并由 Lean `section3_box_divmod_bounds` 认证 |
| **§4** | 二项式 Taylor 基 $P_v(X)=\binom{X}{D+1}^q\binom{X}{l}$、$\ell^1$ 范数为 1、Siegel 引理与 $H\le DT/100$ | **成立（修复 GAP-4 细注）** | $\ell^1$ 恒等式已由 Lean `binomial_shift_abs_sum_eq_one` 认证；已补充说明 $\xi$ 为代数整数故 $\mathbb Z[\xi]$ 乘法表本就整系数 |
| **§5** | Wronskian 强迫 $W_\lambda=\iota(U_\lambda)$ 与非零代数整数 $I_v=n!G^{(v)}(m)\in\mathbb Z[\xi]\setminus\{0\}$ | **成立** | 无循环依赖；斜率余量与阶乘整除已由 Lean `wronskian_slope_margin`、`ratio_gap_inv_sq`、`leibniz_iterated_integrality` 认证 |
| **§6** | 全嵌入 Taylor 尾项估计与范数下界矛盾（先定 $c_*$ 再定 $C$，无循环依赖） | **成立** | Leibniz 导数指数界已由 Lean `leibniz_deriv_exp_bound` 认证 |
| **§7** | 4 端点间隔 (12) $m_1-m_2>2T e^{-C_\tau(\log(2T))^{9/10}}$ 与 $k=2$ 下界 $m\to\infty$ | **成立** | 4 端点差三角界已由 Lean `four_endpoint_diff_bound` 认证 |
| **§8** | 固定 $m$ 五组列 Bombieri–Pila、Lagrange 插值、二次消失阶矛盾 | **成立（修复 GAP-4 桥接）** | 已显式补写单位上三角基变换 $W=(W-1)+1$ 桥接至 Lean 认证的 `MultiplicityPadic.lean`；全部核心已由 Lean `distinct_starts_for_fixed_total`、`five_col_rescaling_identity`、`five_col_det_margin`、`node_spacing_lower_bound`、`monomial_basis_multiplicity_bound`、`section8_five_col_multiplicity_contradiction` 认证 |
| **§9.1** | 变长单项式盒 $D_i=\lceil DR_i\rceil, J_i=\lceil KDR_i\rceil$ 与 $R=o(\sqrt S)$ 统一性 | **成立（修复 GAP-4）** | 原稿第 347 行指数上界写为 `2J_i+2D+D_i`（实为更紧的 `J_i+2D+D_i \le (K+3)D_i`，商严格满足 $0\le q_i\le K+2$ 与 $R,S$ 无关），且 $R_i\le R=o(\sqrt S)$ 保证 $\log z_i\gg T/\sqrt S$ 与 $J_i\log(J_iD)=o(DT)$；已修复并由 Lean `weighted_box_divmod_bounds`、`weighted_box_log_bounds`、`section9_exponent_gain` 认证 |
| **§9.2** | 增长次数回代入第 8 节计数（$q=\lceil 400L(S)/\tau\rceil,\ J=5M_0\asymp_\tau L(S)^2$） | **修复 GAP-1 & GAP-2 后成立** | 原稿存在两处实质证明缺口（见下节 GAP-1、GAP-2），已完整补证并用 Lean `monic_div_coeff_bounds`、`nodal_poly_tail_l1_bound`、`one_add_pow_sub_one_le_two_mul` 机器认证无放大除法界 |

---

## 2. 检出的 5 处问题与已实施的修复

### `[GAP-1]`（高危 · §9.2 第 1 项，原第 374 行）：缺失全窗一致的 $\delta\le Y^{-J-1}$ 核验
- **问题**：§9.2 中截断阶 $J=5M_0\asymp_\tau L(S)^2$ 随 $S=\log T$ 增长，而最大窗达到 $\log Y\approx 2T$。从实点方程 $H_b-H_x=m-\delta$ 推出近似不动点误差 $W-\Phi_J(w)/\Phi_J(\lambda w/W)=O(\delta)+\exp(S^{O(1)})Y^{-J-1}$ 时，**必须**验证 $\delta\le Y^{-J-1}$ 在块内所有窗（含顶窗 $\log Y\approx 2T$）一致成立；原稿遗漏了此步。
- **修复**：在 §9.2 第 1 项显式补证：因 $J=5M_0\asymp_\tau L(S)^2=O_\tau(S^{1/2})$ 且每窗 $\log Y\le 2T$，有 $(J+1)\log Y\le 2(J+1)T=O_\tau(L(S)^2 T)\ll T(S-1)\le \log(1/\delta)$（此处明确依赖 $L(S)^2=o(S)$），从而 $\delta\le Y^{-J-1}$ 对块内全部窗一致成立；并给出显式小圆半径 $r_0=(1000J)^{-1}$ 使压缩率 $<0.03$。

### `[GAP-2]`（高危 · §9.2 第 2 项，原第 375–378 行）：首一除法系数放大失控与 $Y^{-1}$ 因子来源缺失
- **问题**：
  1. 原稿仅写 `次数至多 D_0 J` 与 `\Omega 的系数绝对值和至多 2^{M_0}`，不仅次数估计过松（$P$ 关于 $W$ 仅至多 4 次，故 $\deg Q\le D_0+4J\le 5J$），更关键的是若只知道 $\|\Omega\|_1\le 2^{M_0}$，完全无法推出式 (378) 中的 $Y^{-1}$ 衰减因子 $\max_{i<M_0}|[w^i]P(w,\Phi(w))|\le \exp(S^{O(1)})(Y^{-1}+e^{-m})$，且逐项消去会引入多余的 $(2^{M_0})^{\deg Q}$ 放大；
  2. 未显式记录五组列行列式展开的总预因子 $\exp(S^{O(1)})\ll \exp(q^2\log Y)$ 与 $U_J^j-\Phi_J^j$（$j\le 4$）分解。
- **修复**：在 §9.2 第 2 项写明精确分解 $\Omega(w)=w^{M_0}+R_\Omega(w)$，由 $|w_i|\le Y^{-1}$ 得 $\|R_\Omega\|_1\le (1+Y^{-1})^{M_0}-1\le 2M_0Y^{-1}\le 1/2$；按商 $S_0$ 从高次到低次归纳即得**零放大界** $\|S_0\|_\infty\le \|Q\|_\infty/(1-\|R_\Omega\|_1)\le 2\|Q\|_\infty$（与 $\deg Q$ 无关），且对一切 $0\le k<M_0$ 有 $|[w^k](Q-I)|=|[w^k](S_0 R_\Omega)|\le 4M_0 Y^{-1}\|Q\|_\infty$；结合 Lagrange 插值界 $\exp(S^{O(1)})Y^{-J-1+2.02(M_0-1)}$ 与 $U_J^j-\Phi_J^j$ 差界即严密闭合 (378)。该核心代数界现已由本机 Lean `monic_div_coeff_bounds` + `nodal_poly_tail_l1_bound` + `one_add_pow_sub_one_le_two_mul` 全程认证。

### `[GAP-3]`（中危 · §2.3，原第 111 行）：复迹 Hankel 矩阵主子式与嵌入不变性
- **问题**：原稿对 $H=(\operatorname{tr}(B^{i+j}))$ 仅笼统称“达到最大秩的子式次数至多 $2n^2$”，未明确区分复转置（非共轭转置）的左上 $k\times k$ 主子式非零性，且嵌入不变性仅顺口提延拓到 $\operatorname{Aut}(\mathbb C)$。
- **修复**：明示左上 $k\times k$ 主子阵纯对称分解 $H_{0\le i,j<k}=V_k^{\mathsf T}\operatorname{diag}(d_1,\dots,d_k)V_k$，行列式为 $(\det V_k)^2\prod d_a\ne 0$（关于 $B$ 系数的次数锐化至 $k(k-1)<n^2$），并在高斯有理数 $\mathbb Q(i)$ 上零浮点误差实测验证 + Lean `trace_hankel_leading_det_ne_zero` 机器证明；同时以单射环同态保子式非零（`embedding_preserves_det_ne_zero`）直接给出 $\operatorname{rank}(B_{\mathrm{int}}-\iota(\xi)I)=\operatorname{rank}(B_{\mathrm{int}}-\xi I)$。

### `[GAP-4]`（中危 · §3 / §4 / §8 / §9.1 / §9.2 多处细节与紧致界）
- **修复**：
  - §3 第 140 行 `2J_1+3D` 锐化为精确界 `J_1+3D`；§9.1 第 347 行 `2J_i+2D+D_i` 锐化为 `J_i+2D+D_i ≤ (K+3)D_i`，明确推出 $D_i\ge D$、$J_i\le KD_i$、商 $0\le q_i\le K+2$（完全独立于 $R,S$）及 $R_i\le R=o(\sqrt S)$ 带来的 $\log z_i\gg T/\sqrt S$；
  - §3 第 150/159 行及 §9.1 第 354 行显式注记 $H_j\ge 1$ 且固定 $L>C_0$ 吸收常系数；
  - §4 第 187 行明确 $\xi$ 为代数整数故 $\mathbb Z[\xi]$ 乘法表本就整系数；
  - §8 第 313 行与 §9.2 第 380 行显式补写单位上三角基变换 $W=(W-1)+1$ 桥接至 `MultiplicityPadic.lean`，并写出 $|\det A|\ge \exp(-O(qM_0^2))=\exp(-S^{O(1)})$ 显式阶数。

### `[BUG-5]`（脚本与台账缺陷 · `scripts/verify_e288_multiendpoint.py` & `RESEARCH_STATE.md`）
- **脚本 Bug**：原第 134 行写 `q = 200 // tau`（整数向下整除），对非单位分数如 $\tau=3/5$ 给出 $333 < 200/\tau = 333.33\dots$，违背原稿 $q=\lceil 200/\tau\rceil$；且第 159–160 行断言为松界 `2*cut+2*D+width` 和 `2*K+5`。已改为 `q = ceil(200/tau)`、增加非单位分数测试 `Q(3,5), Q(7,100)`，并将变长盒断言收紧为精确界 `cut+2*D+width` 与 `K+2`（768 端点 + 6 组 $\tau$ 全部纯标准库复跑通过，`py_compile` 退出码 0）。
- **台账违规标注**：原 `RESEARCH_STATE.md` 第 18 行将有限符号脚本 `verify_e288_multiendpoint.py` 标为 `PASS_TIER_3 仅限有限符号核对`，违背项目证据分层纪律（有限算例仅属有限符号诊断，不构成 Tier 3 定理证明）。已更正表述并补充本次 Lean 4 认证结果。

---

## 3. 新增 Lean 4 形式化认证证据包（`Erdos288.MultiEndpointCore`）

### 3.1 构建、公理审计与回归记录（本机 Lean 4.36.0，未改动默认冻结链）

| 检查项 | 真实命令 | 退出码 | 耗时 | 日志 / 结果 |
|---|---|---:|---:|---|
| 单模块构建 | `lake build Erdos288.MultiEndpointCore` | **0** | `18.72s`（模块实编 `14s`） | [`multiendpoint_core_build.log`](../../logs/multiendpoint_core_build.log)（`6701 jobs`，除 Lean 4.36.0 两条 `consider adding module` 导入风格提示外**零代码告警**） |
| 26 条公开定理逐条公理审计 | `lake env lean MultiEndpointCoreAxiomCheck.lean` | **0** | `12.54s` | [`multiendpoint_core_axioms.log`](../../logs/multiendpoint_core_axioms.log)（全部 26 条仅依赖 `[propext, Classical.choice, Quot.sound]` 或 `[propext, Quot.sound]`） |
| 禁用 token 扫描 | 正则 `\b(sorry\|admit\|axiom\|unsafe\|implemented_by\|native_decide\|partial\|dbg_trace)\b` | **0** | — | 代码行 **0 命中**（仅第 8 行模块注释字符串提及 `Zero-sorry`） |
| 今日四新模块联合构建 | `lake build Erdos288.V84Core Erdos288.DividedDiffCert Erdos288.MultiplicityPadic Erdos288.MultiEndpointCore` | **0** | `4.12s` | `6713 jobs`，共 **74 条**今日新增零 `sorry` 标准公理认证定理 |
| 冻结链完整性与回归 | `git diff -- lean/Erdos288.lean lean/Erdos288/Basic.lean` + `lake env lean AxiomCheck.lean` | **0** | `19.66s` | `FROZEN_DIFF_LEN=0`，32 条基线公理输出全为标准三公理 |

### 3.2 `lean/Erdos288/MultiEndpointCore.lean` 全部 26 条公开认证定理清单

| # | 精确声明名（命名空间 `Erdos288.MultiEndpoint`） | 对应稿件章节 | 自然语言反译 | 公理集 |
|---:|---|---|---|---|
| 1 | `harmonicReal_diff_ge_log` | §1 | 对任意 $x\le b$，$\log((b+1)/(x+1))\le H_b-H_x$ | `[propext, Classical.choice, Quot.sound]` |
| 2 | `start_lower_bound_from_total` | §1, §10 | $1\le b,\ x\le b$ 且 $H_b-H_x\le (1-\alpha)\log b \implies e^{\alpha\log b} < x+1$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | `four_endpoint_diff_bound` | §7 (271) | 两组解总和误差 $\delta_1,\delta_2$ 给出 4 端点差误差 $\le \delta_1+\delta_2$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | `distinct_starts_for_fixed_total` | §8 (301) | 固定 $(x,m)$ 且 $b_1<b_2\le B$ 时两解误差不能均 $<1/(2B)$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | `ratio_gap_inv_sq` | §2 (3), §5 (206) | $0<d_1,d_2\le r$ 且 $N_1/d_1 < N_2/d_2 \implies N_2/d_2 - N_1/d_1 \ge 1/r^2$ | `[propext, Classical.choice, Quot.sound]` |
| 6 | `subtuple_quotient_slope_preserve` | §2.2 | 等斜率真子组 $W\subset U$ 的商严格保持同一方阵对 $(A,L)$、同一斜率 $\rho$、子组上界及自动单射 | `[propext, Classical.choice, Quot.sound]` |
| 7 | `invariant_subspace_dim_squeeze` | §2.3 (100–105) | $L\dim Y\le \dim W\le A\sum\dim U_\lambda\le L\dim Y$ 强迫三处全取等号 | `[propext, Classical.choice, Quot.sound]` |
| 8 | `trace_hankel_eq_vandermonde_mul` | §2.3 (111) | 任意交换环上 $H_{ij}=\sum_a d_a\lambda_a^{i+j}$ 恒等于 $V^{\mathsf T}\operatorname{diag}(d)V$ | `[propext, Classical.choice, Quot.sound]` |
| 9 | `trace_hankel_leading_det_ne_zero` | §2.3 (111) | 任意整环（含 $\mathbb C$）上互异 $\lambda_a$ 与非零 $d_a$ 满足 $\det H=(\det V)^2\prod d_a\ne 0$ | `[propext, Classical.choice, Quot.sound]` |
| 10 | `embedding_preserves_det_ne_zero` | §2.3 (111) | 任意单射环同态 $f:F\hookrightarrow K$ 保持方阵行列式非零 | `[propext, Classical.choice, Quot.sound]` |
| 11 | `section3_box_divmod_bounds` | §3 (140) | §3 通分后坐标指数严格落在 $[0, J_1+3D]$ | `[propext, Classical.choice, Quot.sound]` |
| 12 | `weighted_box_divmod_bounds` | §9.1 (347) | 对一切 $K,D\ge 1,\ R\ge 1$，$D\le D_i,\ J_i\le KD_i$，通分指数 $\le J_i+2D+D_i\le (K+3)D_i$，商 $\le K+2$（与 $R,D$ 无关） | `[propext, Classical.choice, Quot.sound]` |
| 13 | `weighted_box_log_bounds` | §9.1 (347) | 对一切 $D\ge 1,\ 0<\ell_z\le T$，$KDT\le J_i\ell_z$ 且 $D_i\ell_z\le 2DT$ | `[propext, Classical.choice, Quot.sound]` |
| 14 | `section9_exponent_gain` | §9 (14) | $1-(1-4\theta)/10 = 9/10 + \frac25\theta$，正增益当且仅当 $\theta<1/4$ | `[propext, Classical.choice, Quot.sound]` |
| 15 | `binomial_shift_abs_sum_eq_one` | §4 (187) | 对一切 $i\ge 1$，$(1/i)\prod_{j=1}^{i-1}(1+1/j)=1$（$\binom{y}{i}$ 精确 $\ell^1$ 范数为 1） | `[propext, Classical.choice, Quot.sound]` |
| 16 | `leibniz_iterated_integrality` | §5 (218) | 对一切 $j\le n$，$(j-q)!\mid n!$ | `[propext, Quot.sound]` |
| 17 | `leibniz_deriv_exp_bound` | §6 (226) | $\sum_{q=0}^v \binom{v}{q} D^{v-q} \sum_{j=q}^n m^{j-q}/(j-q)! \le (D+1)^v e^m$ | `[propext, Classical.choice, Quot.sound]` |
| 18 | `wronskian_slope_margin` | §5 (205–207) | Wronskian 阶不等式与 $\eta=1/(100(D+1)r^2)$ 强迫 $\rho-1/r^2 < \ell/r'$ | `[propext, Classical.choice, Quot.sound]` |
| 19 | `five_col_rescaling_identity` | §8 (303) | 任意域上 $(2v)^i(2u)^j = v^{D_0}(2^{i+j}\lambda^{-j})(v^{-1})^{D_0-i-j}(\lambda uv^{-1})^j$ | `[propext, Classical.choice, Quot.sound]` |
| 20 | `five_col_det_margin` | §8 (306), §9.2 | 对一切实数 $0<\tau\le 1$ 及 $q\ge 200/\tau$，恒有 $30q/\tau + 1.01\cdot 5q(q+3) + 7q^2 < \binom{5q}{2}$ | `[propext, Classical.choice, Quot.sound]` |
| 21 | `node_spacing_lower_bound` | §8 (311), §9.2 | $v_1v_2<Y^{2.02}$ 且 $|v_1-v_2|\ge 1 \implies (Y^{2.02})^{-1}<|v_1^{-1}-v_2^{-1}|$ | `[propext, Classical.choice, Quot.sound]` |
| 22 | `monic_div_coeff_bounds` | §9.2 (375) | 首一除法 $Q=S_0\Omega+I$ 且 $\|R_\Omega\|_1\le\varepsilon<1$ 时，**无次数放大** $\|S_0\|_\infty\le \|Q\|_\infty/(1-\varepsilon)$ 且 $\max_{k<M_0}|[w^k](Q-I)|\le \frac{\varepsilon}{1-\varepsilon}\|Q\|_\infty$ | `[propext, Classical.choice, Quot.sound]` |
| 23 | `nodal_poly_tail_l1_bound` | §9.2 (375) | 节点 $|w_i|\le c$ 时，首一多项式 $\Omega=\prod(X-w_i)$ 满足 $\|R_\Omega\|_1\le (1+c)^{M_0}-1$ | `[propext, Classical.choice, Quot.sound]` |
| 24 | `one_add_pow_sub_one_le_two_mul` | §9.2 (375) | $0\le c$ 且 $mc\le 1/2 \implies (1+c)^m-1\le 2mc$ | `[propext, Classical.choice, Quot.sound]` |
| 25 | `monomial_basis_multiplicity_bound` | §8 (313), §9.2 | 经单位上三角变换 $W=(W-1)+1$ 将 `MultiplicityPadic.lean` 提升至标准单项式基 $X^i\Phi(X)^j$（任意特征 0 域含 $\mathbb C$，得 $m\le 2d^2$） | `[propext, Classical.choice, Quot.sound]` |
| 26 | `section8_five_col_multiplicity_contradiction` | §8 (313), §9.2 | 对任意 $q\ge 1,\ D_0=q+3,\ M_0=3D_0^2+5q+1$ 及任意非零五组列组合 $c:\mathrm{Fin}\,q\to\mathrm{Fin}\,5\to K$，存在 $m\le 2D_0^2<M_0$ 使 $[X^m]\sum c_{ij}X^{D_0-i-j}\Phi(X)^j\ne 0$ | `[propext, Classical.choice, Quot.sound]` |

### 3.3 交付件 SHA-256 校验与未覆盖边界

| 文件 | SHA-256 |
|---|---|
| `docs/E288_MultiEndpoint_20261219.md` | `211A99479763475050F16358AE8993B9115AC55B8B2A8C912446125EF2C1ED40` |
| `scripts/verify_e288_multiendpoint.py` | `3A991F56A09D0A9DCEF8A2F2D6D441CFD3EF9243B2C234A40A5119C7D7764094` |
| `lean/Erdos288/MultiEndpointCore.lean` | `495BBF4E8A5842FBD7B2D0C5EA99F98F4CC2D3633C0D86EB41BD93F71535F7A5` |
| `lean/MultiEndpointCoreAxiomCheck.lean` | `D51F92621875C9331ADC028AF931FBE29B5746D7FB0DF5AFA3A32CA9D50A3FBB` |

**诚实证据边界**：`MultiEndpointCore.lean` 与 `MultiplicityPadic.lean` 共同将原稿中全部核心组合/线性代数/多项式除法/单项式基消失阶机制升格为 Tier 3 机器定理；但主渐近定理 (1)、(2)、(14) 本身仍依赖 Mathlib v4.36.0 尚缺的外部解析接口（DLMF 5.11(ii) digamma 正实渐近余项、Chebyshev $\psi(x)$ 界、Artin–Wedderburn 有限维代数高度构造及 Wronskian 复解析尾项组合），因此整篇论文结论 (1) 与 (14) 仍归类为 **Tier 1（已完成独立反审与修复的本地完备稿，含 42 条相关 Tier 3 Lean 核心支撑）**，不宣称端到端全文 Lean 认证，且全域有限性 $N(X)=O(1)$ 与 $x=0,h=1$ 分支仍开放。

# Erdős Problem #288 · 2026-12-19 Lean 4 形式化补充认证回执

- **日期**：2026-12-19
- **工具链**：Lean 4 `v4.36.0` + Mathlib `v4.36.0`（D 盘本地 `.olean` 缓存，未从源码重编 Mathlib）
- **Git / 发布状态**：本地文件整理完成，**未修改 Git 历史、未提交/未推送 GitHub**
- **边界声明**：
  - 未修改 `lean/Erdos288.lean` 默认导入链、`lean/Erdos288/Basic.lean` 或任何冻结模块；
  - 三个新增模块全部为**零 `sorry`、零 `admit`、零自定义 `axiom`、零 `native_decide`**，仅依赖标准公理；
  - 冻结链回归 `lake env lean AxiomCheck.lean` 通过（`EXIT=0`）。

---

## 一、三模块总览（共 48 条公开零 `sorry` 机器认证定理）

| 模块 | 源码与公理检查脚本 | 公开定理数 | 编译结果与耗时 | 公理审计与耗时 | 对应数学成果 |
|---|---|---:|---|---|---|
| `Erdos288.V84Core` | [`lean/Erdos288/V84Core.lean`](../../lean/Erdos288/V84Core.lean)<br>[`lean/V84CoreAxiomCheck.lean`](../../lean/V84CoreAxiomCheck.lean) | **15** | `EXIT=0`（`6379 jobs`, `10.91s`）<br>[`v84_lean_build.log`](../../logs/v84_lean_build.log) | `EXIT=0`（`8.40s`，全 `[propext, Classical.choice, Quot.sound]`）<br>[`v84_lean_axioms.log`](../../logs/v84_lean_axioms.log) | Gemini v8.4 Modules 1–3（修复 `[DE-016]` 因子 2 声明 bug + 新增 AP 联合 $p^2$-CRT 定理） |
| `Erdos288.DividedDiffCert` | [`lean/Erdos288/DividedDiffCert.lean`](../../lean/Erdos288/DividedDiffCert.lean)<br>[`lean/DividedDiffCertAxiomCheck.lean`](../../lean/DividedDiffCertAxiomCheck.lean) | **17** | `EXIT=0`（`6371 jobs`, `14.84s`）<br>[`divided_diff_build.log`](../../logs/divided_diff_build.log) | `EXIT=0`（`8.37s`，2 条仅 `[propext, Quot.sound]`，余 15 条标准三公理）<br>[`divided_diff_axioms.log`](../../logs/divided_diff_axioms.log) | `docs/E288_Sixteenth_20261218.md` (`1/16`) 与 `scripts/verify_1_44.py` (`1/16→1/44`) 完整差商/素数簇/渐近 $k=3$ 数学可靠性引擎 |
| `Erdos288.MultiplicityPadic` | [`lean/Erdos288/MultiplicityPadic.lean`](../../lean/Erdos288/MultiplicityPadic.lean)<br>[`lean/MultiplicityPadicAxiomCheck.lean`](../../lean/MultiplicityPadicAxiomCheck.lean) | **16** | `EXIT=0`（`6699 jobs`, `11.71s`）<br>[`multiplicity_padic_build.log`](../../logs/multiplicity_padic_build.log) | `EXIT=0`（`8.52s`，全 `[propext, Classical.choice, Quot.sound]`）<br>[`multiplicity_padic_axioms.log`](../../logs/multiplicity_padic_axioms.log) | **`docs/E288_Multiplicity_20261218.md`（Hart E1-J5）完整端到端 Tier 3 认证**：$J_0(d) \le d(p-2) < 2d^2$（任意特征 0 域 $K$，含 $\mathbb{C}$） |

- 联合构建验证：`lake build Erdos288.V84Core Erdos288.DividedDiffCert Erdos288.MultiplicityPadic` → `COMBINED_BUILD_EXIT=0`（`6711 jobs`, `2.64s`）。
- 代码级禁止 token 扫描（`\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|\bunsafe\b|implemented_by`）：三模块代码行全部 **0 命中**（仅头部注释中出现描述性的 `zero-sorry`）。
- 警告归因：三模块本身**零代码警告**（无 `unusedVariables`、无 `unusedSimpArgs`、无弃用 tactic/API 警告）；构建输出仅包含 Lean v4.36.0 对非 `module` 文件导入 Mathlib 的例行提示，与仓库既有文件一致。

---

## 二、逐模块核心公开定理与自然语言反译

### A. `Erdos288.V84Core`（15 条）
- `known_sol_1`、`known_sol_2`、`known_sol_3`：验证 $(0,3,6,6,2)$、$(1,3,6,6,1)$、$(2,6,20,20,1)$ 满足 `IsErdos288Sol`。
- `h2_coprime`、`h2_parabola_identity`：$\gcd(2c+1, c(c+1))=1$；若 $U/V = 1/c + 1/(c+1)$ 为最简正分数，则 $U=2c+1,\ V=c(c+1),\ U^2=4V+1$。
- `h3_cubic_identity`：$g=\gcd(c(c+1)(c+2), 3c^2+6c+2)\in\{1,2\}$ 且 $27P_3^2 = (P_3'+1)(P_3'-2)^2$。
- `blockPoly_eval`、`blockPoly_deriv_div`：$P_h(X)=\prod_{j=0}^{h-1}(X+j)$ 满足 $P_h'(c)/P_h(c)=\sum_{j=0}^{h-1}1/(c+j)$。
- `b_pow2_nesting_identity`：$2^k H_{2^k} - 2^{k-1} H_{2^{k-1}} = 2^k \sum_{j=0}^{2^{k-1}-1} 1/(2j+1)$。
- `p2_crt_shift_collision_core`、`p_integral_reciprocal_diff_dvd_p2`、`ap_p2_crt_shift_collision`：对等差项 $a(c_1+j)+r = pu_1$、$a(c_2+j)+r = pu_2$（$p\nmid a$），若倒数差 $p$-整则 $p^2 \mid (c_1-c_2)$。
- `cauchy_schwarz_shift_collision_bound`、`cauchy_schwarz_shift_collision_bound_two`、`cauchy_schwarz_shift_collision_card_lt`：修复因子 2 失配后的无缩放精确界 $M(W-U)<Wh-U$、$p^2$-CRT 双倍权界 $M(2W-U)<2Wh-U$ 与显式基数界 $M<(2Wh-U)/(2W-U)$。

### B. `Erdos288.DividedDiffCert`（17 条）
- `kp_strict_anti`、`strictAnti_min_ge_card`、`d_ge_prime_count_bound`：半带 $(b/2,b]$ 上 $k_p$ 严格递减，且对任意非空素数子集 $S\subseteq (b/2,b]$ 有 $|S|\cdot(\lfloor b/2\rfloor+1)^2 \le d + b$（`Sixteenth` 式 (3)–(4)）。
- `pair_c_lower_bound`：`verify_1_44.py` Step 0 无条件双素数对下界。
- `partial_fraction_prod_inv`、`divided_diff_const_zero`、`divided_diff_inv`、`divided_diff_inv_sq`：任意非空有限有理点集 $s\subset\mathbb{Q}^\times$ 上 $1$、$1/t$、$1/t^2$ 的精确差商恒等式（纯代数归纳，无微积分依赖）。
- `lagrange_sign_alternation`、`cluster_weight_sign`、`cluster_sum_inv`、`cluster_sum_inv_sq`、`cluster_threshold_ge_one`、`cluster_c_lower_bound`：`scripts/verify_1_44.py` 中 `eval_cluster_exact` 对任意 $k\ge 1$ 素数簇的完整数学可靠性（权号交替、阈值触发整数 $K\ge 1$ 以及 $1-\text{const}-\text{err\_even}\le c\alpha$）。
- `k3_odd_gcd_ge_two`、`k3_lcm_bound`、`k3_even_weight_sum_bound`：对任意三奇数 $p_0<p_1<p_2$ 且 $p_2-p_0\le \Delta$，证明 $g=\gcd(d_1,d_2)\ge 2$、$8L_{dd}\le\Delta^3$、$2W_+\le\Delta$（`verify_1_44.py` 渐近 $k=3$ 的精确整数核心，其中两式仅依赖 `[propext, Quot.sound]`）。

### C. `Erdos288.MultiplicityPadic`（16 条 —— `docs/E288_Multiplicity_20261218.md` 端到端认证）
- `modP_det_eq_det_map`：$p$-整有理方阵行列式与模 $p$ 归约交换。
- `inv_factorial_hasValGeNeg`：由 Legendre 公式推出 $v_p(1/m!)\ge -\lfloor(m-1)/(p-1)\rfloor$。
- `bHalfSeq_conv`、`bHalfSeq_hasValGeNeg`、`bHalfSeq_e_add_inv_fact_isPInt`、`hSeq_hasValGeNeg`、`modP_p_mul_hSeq_e`：由 `Polynomial.sum_bernoulli` 导出 $B_k(1/2)/k!$ 卷积恒等式，证得对一切奇素数 $p$ 与 $n\ge 0$ 有 $v_p(h_n)\ge -\lfloor n/(p-1)\rfloor$ 及 $p h_{p-1}\equiv -1\pmod p$。
- `psExp_add`、`phi_hasSeriesBound`、`modP_p_mul_phi_e`：形式指数 $\Phi(X)=\exp(S_*(X))$ 满足加法乘积律，在 $m<p(p-1)$ 上 $v_p([X^m]\Phi)\ge -\lfloor m/(p-1)\rfloor$ 且 $p[X^{p-1}]\Phi\equiv -1\pmod p$。
- `modP_pow_ke_phi_sub_one`、`multiplicityMatrix_isPInt`、`multiplicityMatrix_modP_triangular_and_diag`、`multiplicityMatrix_det_ne_zero`：显式矩阵 $A_{(r,k),(i,j)}=p^k[X^{r+ke}]X^i(\Phi-1)^j$ 逐元 $p$-整，模 $p$ 下三角且对角元为 $(-1)^k\ne 0$，故 $\det A\ne 0$。
- **`multiplicity_bound_of_prime`**：对任意 $d\ge 1$、素数 $p>d+1$、任意特征 0 域 $K$（含 $\mathbb{C}$）与非零多项式 $Q(X,Y)=\sum_{i+j\le d} q_{i,j}X^i(Y-1)^j$，$Q(X,\Phi(X))$ 必在某次 $m\le d(p-1)$（移位阶 $m-d\le d(p-2)$）处系数非零。
- **`quadratic_multiplicity_bound`**：结合 Mathlib Bertrand 假设（`Nat.exists_prime_lt_and_le_two_mul`），对任意 $d\ge 1$ 与任意特征 0 域 $K$（含 $\mathbb{C}$）上的非零 $Q$，必在某次 $m\le 2d^2$ 且移位消失阶 $m-d < 2d^2$ 处系数非零。

---

## 三、明确未认证边界（诚实声明）
1. `Erdos288.MultiplicityPadic` 完整认证了 `docs/E288_Multiplicity_20261218.md` 的 $A=0$ 形式消失阶上界 $J_0(d)<2d^2$；**未**声称已形式化 $A\ne 0$ 参数转移或 Erdős #288 全域有限性。
2. `Erdos288.DividedDiffCert` 认证了 `1/16 → 1/44` 分类的全部代数、差商、簇推进与 $k=3$ 整数不等式核心；端到端 `v79_classification_1_44` 仍需接入 Rosser–Schoenfeld 显式 $\pi(x)/\psi(x)$ 界及 85 段素数簇的反射检查。
3. R1 预印本的四大外部 Mathlib 阻塞（PNT、Erdős–Niven 1946 定理 2、Digamma 余项 DLMF 5.11(ii)、Hermite $e$ 超越性）仍待后续形式化。

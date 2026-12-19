# Erdős Problem #288 — `E288_Singleton_Linear_Form_20261219.md` 独立反审报告与 Lean 4 形式化回执（2026-12-19）

> **反审对象**：
> - 证明稿：[`docs/E288_Singleton_Linear_Form_20261219.md`](../singleton-linear-form.md)（GPT 2026-12-19 新稿，拟证定理 A：$\|H_b-H_x\|>\exp(-0.99b)$ 及推论 B：全部 $h=1$ 单项解 $H_b-H_x+1/c\in\mathbb Z$ 有限）
> - 复核脚本：[`scripts/verify_e288_singleton_form.py`](../../diagnostics/verify_e288_singleton_form.py)
>
> **总体裁定**：**核心证明链成立（PASS WITH MINOR EXPOSITION REPAIRS APPLIED）**。  
> 经逐节逐公式红队反审、本机实跑精确验算脚本（`EXIT=0`，`0.45s`）与更大规模压力测试（$a\le 80$、$b\in[350,363]$ 全部模 7 余类与 295 个素数），**整篇论文的数学证明骨架严密成立，未发现致命漏洞**，脚本 `verify_e288_singleton_form.py` 未检出代码 bug；仅发现并原地修复了原稿中的 **4 处中/低危文本疏漏与边界说明缺口**，同时新增本机 Lean 4.36.0 零 `sorry` 认证模块 [`lean/Erdos288/SingletonLinearFormCore.lean`](../../lean/Erdos288/SingletonLinearFormCore.lean)（**28 条公开定理**，标准公理）。

---

## 1. 逐节反审结论与实跑复核

| 章节 | 核心内容 | 反审结论 | 备注 / 实跑与 Lean 核验 |
|---|---|---|---|
| **§1** | 线性型反证 (2)–(3) $\Rightarrow$ 定理 A（$x\le 3a$ 与 $3a<x<b$）；定理 A $\Rightarrow$ 推论 B（任意位置 $c\ge 1$，含 $x=0$） | **成立（补明 $x>3a$ 距离界）** | $a\ge 70$ 时的线性型反证、`3a<x<b` 的 $1/b\le H_b-H_x<0.9$、`x/p<b/p`、`den=c`、`p*H_n` 分拆及 $x>3a$ 推论 B 排他已全部由 Lean 认证（8 条定理） |
| **§2** | 有理函数 $R(z)$、中间极点消去、留数公式 (88)、$I=QH_b-P>0$、Vandermonde 清分母 (104–105) | **成立** | 全部整数二项式性质、中间极点为零、以及对一切 $j\le b$ 成立的精确恒等式 $\binom{b}{j}(H_b-H_{b-j})=\sum_{l=1}^j\frac{(-1)^{l-1}}{l}\binom{b}{j-l}$ 已由 Lean 认证（5 条定理） |
| **§3** | 5 个素数区间（I₁, I₂, II, III, IV）、PNT 增益 $\in(2.717923,2.717924)>2.70$、表 3.1 仿射余数比较、§3.2 块内整除 $\Rightarrow p^{s_p}\mid DP$ | **成立** | 表 3.1 全部 5 行余数不等式已由 Lean 对**一切** $p>10^6,\ 0\le r\le 6$ 普遍证明（4 条定理）；160 个子区间有理增益与 140 个仿射顶点已由精确 `Fraction` 脚本复跑验证 |
| **§4** | 负上指标一般化 Lucas 定理 (7)、II/IV 项消失、I₁/I₂ 整块 $v$ 阶差分消失、分块截断 | **成立（修复 FIX-1 & FIX-2）** | 修复原第 192–193 行块高位笔误 `m`/`m-1` $\to$ `m-h`/`m-h-1`；补全精确分块划分恒等式 $\sum_{B_h^-}+\sum_{B_h^+}=\sum_{B_h}$ 以透明覆盖 $3a$ 与 $b-3a$ 落入同块的情形（大 $b$ 压测实见 112 次）。一般化 Lucas (7)、高阶差分消失、块划分恒等式均已 Lean 认证 |
| **§5** | 模 $p^2$ 一次提升公式 (9)（含负上指标）、III 行二次整除、恒等式 (230–232) 与 $2\ell<N$ | **成立（修复 FIX-3）** | 补全块内高位 `m-h` 及 $\min(v,N)$ 两种情形说明（大 $b$ 压测实见 $N<v$ 共 25 次，此时上界本就为 $N$ 且最后不完整块 $0\le y\le v$ 仍包含全部 $0\le y\le N$）。**核心定理 (9) 对一切 $M\in\mathbb Z, j\in\mathbb N, 0\le s<e<p$ 及恒等式 (231–232) 已全部由 Lean 认证** |
| **§6** | 大素数 $p>3a$（仅 I₁, $j=0$）：$C_{p+y}\equiv -C_y$、右段 $b-3a\le i<p$ 二次消去、调和平移 $H_{p+y}-H_b\equiv H_y-H_v$ 与配对消去 | **成立（修复 FIX-4）** | 补明 $b-2a=5a+r>p$ 与 $i+a-p<a$ 推出 $p\mid\binom{i+a}{a}$ 以及 $\sum_{y=0}^v C_y\equiv\sum_{B_0}C_i\equiv 0\pmod p$；调和平移 $p$-整除性与配对消去均已 Lean 认证 |
| **§7** | 正级数 $R(k)$ 阶乘公式、Stirling 函数 $F(t)$、导数多项式 $-5t^2-11t+21$、$t_*\in(1.2259,1.2260)$、$|F'|<24$ 与 $e^{-0.34a}<I<e^{-0.32a}$ | **成立（修复 FIX-4）** | 补全 $|F'|<24$ 证明（$[1.2259,1.2261]$ 上六个对数自变量均落入 $[1/5,9]$，每项 $|\log u|<4$）及分子分母 $r\log a$ 精确相消说明；导数多项式、根界与 $|F'|<24$ 均已 Lean 认证 |
| **§8** | 竖线 $\Re z=-b/2$ 留数积分、逐点衰减 $|R(-B+iy)|\le |R(-B)|/(1+(y/B)^2)$、$|Q|\le(b/4)|R(-B)|<e^{6.55a}$ | **成立** | 大 $b$ 实测轮廓界紧致到 $0.001a$；逐点平方模衰减界已对一切 $a\ge 1,\ B>3a,\ y\in\mathbb R$ 由 Lean 认证 |
| **§9** | 精确检查脚本与证据边界声明 | **成立** | 脚本 `python -B scripts/verify_e288_singleton_form.py` 本机实跑 `EXIT=0`（`0.45s`），未检出代码 bug；脚本与原稿均诚实声明未证明原题任意双长度有限性 |

---

## 2. 检出的 4 处中/低危问题与原地修复摘要

1. **`[FIX-1 · 中危 · §4 第 192–193 行]` 块高位下标笔误**：原稿写“高位固定为 $m$”与“高位固定为 $m-1$”，漏减块号 $h$（实际 $b-3a-1-i=(m-h)p+(z-y)$，在块 $B_h$ 内对 $y$ 固定为 $m-h$ 与 $m-h-1$）；并补明 $w+e\ge p,\ y\le z$ 时原二项式与 $\binom{m-h-1}{j}\binom{z-y}{e}$ 同为零模 $p$。
2. **`[FIX-2 · 中危 · §4 第 202 行 & §5 第 241 行]` 共享块双截断**：实测 $b\in[350,363]$ 中 112/295 个素数（I₁ 的 $j=0, t<1/4$ 与 I₂ 的 $j=0$）出现 $3a$ 与 $b-3a$ 落入同一块 $B_{h_0}$。已显式补写精确划分恒等式 $\sum_{i\in B_h^-}C_i+\sum_{i\in B_h^+}C_i=\sum_{i\in B_h}C_i$（因中间 $(3a,b-3a)$ 内 $C_i=0$），无论两边界是否同块均一步推出右侧块和消失。
3. **`[FIX-3 · 低/中危 · §5 第 219、235 行]` III 行 $N<v$ 分支说明**：实测 $b\in[350,363]$ 中 25 个 III 行素数（$t\in(5/8,2/3-\varepsilon]$）满足 $N<v$。已补充说明当 $N<v$ 时 $\min(v,N)=N$ 本就止于 $N$（无需补项），且最后不完整块 $0\le y\le v$ 仍包含全部 $0\le y\le N$；同时写明第 5 节块内高位为 $m-h$（允许 $m-h\le 0$）。
4. **`[FIX-4 · 低危 · §1 第 50 行、§6 第 254/259 行、§7 第 286/292 行]` 若干隐含推导显式化**：补明 §1 中 $\|H_b-H_x\|\ge\min(1/b,0.1)$；补明 §6 中 $b-2a=5a+r>p$、$i+a-p<a\implies p\mid\binom{i+a}{a}$ 及 $\sum_{y=0}^v C_y\equiv\sum_{B_0}C_i\equiv 0\pmod p$；补明 §7 中 $[1.2259,1.2261]$ 上六个对数自变量落入 $[1/5,9]$ 推出 $|F'|<6\times 4=24$ 以及分子分母 $r\log a$ 精确相消。

---

## 3. 新增 Lean 4 形式化认证证据包（`Erdos288.SingletonLinearFormCore`）

### 3.1 构建、公理审计与回归记录（本机 Lean 4.36.0，未改动默认冻结链）

| 检查项 | 真实命令 | 退出码 | 耗时 | 日志 / 结果 |
|---|---|---:|---:|---|
| 单模块构建 | `lake build Erdos288.SingletonLinearFormCore` | **0** | `16.44s`（实编 `13s`） | [`singleton_form_build.log`](../../logs/singleton_form_build.log)（`6377 jobs`，除 Lean 4.36.0 导入风格提示外**零代码告警**） |
| 28 条公开定理逐条公理审计 | `lake env lean SingletonLinearFormCoreAxiomCheck.lean` | **0** | `~8.5s` | [`singleton_form_axioms.log`](../../logs/singleton_form_axioms.log)（全部 28 条仅依赖 `[propext, Classical.choice, Quot.sound]` 或 `[propext, Quot.sound]`） |
| 禁用 token 扫描 | 正则 `\b(sorry\|admit\|axiom\|unsafe\|implemented_by\|native_decide\|partial\|dbg_trace)\b` | **0** | — | 代码行 **0 命中**（仅第 14 行模块注释提及 `Zero-sorry`） |
| 今日五新模块联合构建 | `lake build Erdos288.V84Core Erdos288.DividedDiffCert Erdos288.MultiplicityPadic Erdos288.MultiEndpointCore Erdos288.SingletonLinearFormCore` | **0** | `2.69s` | `6717 jobs`，今日合计新增 **102 条**零 `sorry` 标准公理认证定理 |
| 冻结链完整性与回归 | `git diff -- lean/Erdos288.lean lean/Erdos288/Basic.lean` + `lake env lean AxiomCheck.lean` | **0** | `12.92s` | `FROZEN_DIFF_LEN=0`，32 条基线公理全为标准三公理 |

### 3.2 `lean/Erdos288/SingletonLinearFormCore.lean` 全部 28 条公开认证定理清单

| # | 精确声明名（命名空间 `Erdos288.SingletonForm`） | 对应章节 | 自然语言反译 | 公理集 |
|---:|---|---|---|---|
| 1 | `lcm_mul_harmonicRat_isInt` | §1 | $D=\operatorname{lcm}(1..M)$ 对一切 $x\le M$ 清除 $H_x$ 分母 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `linear_form_contradiction_small_x` | §1 (2–3) | 对一切 $a\ge 70,\ b\ge 7a,\ m\in\mathbb Z$，条件 (2)–(3) 推出 $|H_b-H_x-m|>e^{-0.99b}$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | `harmonicReal_diff_le_log` | §1 | 对一切 $1\le x\le b$，$H_b-H_x\le\log(b/x)$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | `large_x_distance_bound` | §1 (50) | 对一切 $a\ge 10,\ 3a<x<b\le 7a+6$，$1/b\le H_b-H_x<9/10$ 且 $\forall m\in\mathbb Z,\ |H_b-H_x-m|>e^{-0.99b}$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | `floor_div_lt_of_small_x` | §1 (52) | $x\le 3\lfloor b/7\rfloor,\ 0<p\le b \implies \lfloor x/p\rfloor < \lfloor b/p\rfloor$ | `[propext, Quot.sound]` |
| 6 | `singleton_reduced_denom_eq_c` | §1 (58) | $q+1/c=m\in\mathbb Z\ (c\ge 1) \implies q$ 的既约分母恰等于 $c$ | `[propext, Classical.choice, Quot.sound]` |
| 7 | `prime_mul_harmonicRat_split` | §1, §3.2 | 对任意素数 $p$ 与 $n$，$pH_n=H_{\lfloor n/p\rfloor}+p\sum_{1\le t\le n,\,p\nmid t}1/t$ | `[propext, Classical.choice, Quot.sound]` |
| 8 | `corollaryB_large_x_impossible` | §1 (60) | 若 $0<H_b-H_x<9/10$、$H_b-H_x+1/c=m$ 且存在素数 $p\ge 10$ 满足 $x<p\le b<2p$，矛盾 | `[propext, Classical.choice, Quot.sound]` |
| 9 | `zChoose_pascal` | §2 | 任意 $n\in\mathbb Z, k\in\mathbb N$ 上 $\binom{n+1}{k+1}=\binom{n}{k+1}+\binom{n}{k}$ | `[propext, Classical.choice, Quot.sound]` |
| 10 | `zChoose_vandermonde` | §2, §5 | 任意 $M\in\mathbb Z, a,k\in\mathbb N$ 上 Vandermonde 卷积 $\binom{M+a}{k}=\sum_{r=0}^k\binom{a}{r}\binom{M}{k-r}$ | `[propext, Classical.choice, Quot.sound]` |
| 11 | `zChoose_mul_factorial` | §2, §4 | 任意 $n\in\mathbb Z, k\in\mathbb N$ 上 $k!\binom{n}{k}=\prod_{t=0}^{k-1}(n-t)$ | `[propext, Classical.choice, Quot.sound]` |
| 12 | `residueCoeff_middle_zero` | §2 (91) | 对一切 $3\lfloor b/7\rfloor+1\le i\le b-3\lfloor b/7\rfloor-1$，留数 $C_i=0$ | `[propext, Classical.choice, Quot.sound]` |
| 13 | `vandermonde_harmonic_clearing` | §2 (104–105) | 对一切 $j\le b$，$\binom{b}{j}(H_b-H_{b-j})=\sum_{l=1}^j\frac{(-1)^{l-1}}{l}\binom{b}{j-l}$ | `[propext, Classical.choice, Quot.sound]` |
| 14 | `section3_zone_I1` | §3.1 | 对一切 $p>10^6, r\le 6$，行 I₁ 全部余数不等式（含 $v>u+e,\ w+e+u\ge p-1,\ 5u+r\ge p$） | `[propext, Classical.choice, Quot.sound]` |
| 15 | `section3_zone_I2` | §3.1 | 对一切 $p>10^6, r\le 6$，行 I₂ 全部余数不等式 | `[propext, Classical.choice, Quot.sound]` |
| 16 | `section3_zone_II_III` | §3.1 | 对一切 $p>10^6, r\le 6$，行 II 与行 III 全部余数不等式（含 $z-v=e-1-z=2p-3u-1,\ 2\ell<p-1-u$） | `[propext, Classical.choice, Quot.sound]` |
| 17 | `section3_zone_IV` | §3.1 | 对一切 $p>10^6, r\le 6$，行 IV 全部余数不等式（$p-1-u\le z<e$） | `[propext, Classical.choice, Quot.sound]` |
| 18 | `zChoose_lucas_modP` | §4 (7) | **任意整数 $M\in\mathbb Z$**（正负皆适用）上一般化 Lucas 定理 $\binom{Mp+s}{lp+e}\equiv\binom{M}{l}\binom{s}{e}\pmod p$ | `[propext, Classical.choice, Quot.sound]` |
| 19 | `first_order_lucas_lift` | §5 (9) | **任意整数 $M\in\mathbb Z$、$j\in\mathbb N$、$0\le s<e<p$** 上模 $p^2$ 一次提升公式 $p\mid\binom{Mp+s}{jp+e}$ 且 $(\binom{Mp+s}{jp+e}/p)e!\equiv M\binom{M-1}{j}(-1)^{e-1-s}s!(e-1-s)!\pmod p$ | `[propext, Classical.choice, Quot.sound]` |
| 20 | `finite_diff_poly_eq_zero` | §4, §5 | 任意交换环上次数 $<N$ 多项式的 $N$ 阶差分 $\sum_{y=0}^N(-1)^y\binom{N}{y}P(y)=0$ | `[propext, Classical.choice, Quot.sound]` |
| 21 | `block_partition_vanishing` | §4, §5 | 中间为零时任意块上精确拆分 $\sum_{B^-}+\sum_{B^+}=\sum_B$ 与整除传递 | `[propext, Classical.choice, Quot.sound]` |
| 22 | `section5_binom_factorial_identity` | §5 (231) | $\binom{v}{y}(z-y)!(e-1-z+y)!=v!(\ell!)^2\binom{z-y}{\ell}\binom{\ell+y}{\ell}$ | `[propext, Classical.choice, Quot.sound]` |
| 23 | `section5_upper_binom_modP` | §5 (232) | $\binom{u+y}{u}\equiv(-1)^y\binom{p-1-u}{y}\pmod p$ | `[propext, Classical.choice, Quot.sound]` |
| 24 | `section6_harmonic_shift_pDiv` | §6 (255) | 对素数 $p$ 与 $y\le v<p$，$(H_{p+y}-H_{p+v})-(H_y-H_v)=p\cdot q$ 且 $p\nmid q.\mathrm{den}$ | `[propext, Classical.choice, Quot.sound]` |
| 25 | `section6_pairing_cancel` | §6 (257–259) | 任意交换环上配对恒等式 $\sum C_y H_y+\sum(-C_y)(H_y-H_v)=H_v\sum C_y$ | `[propext, Classical.choice, Quot.sound]` |
| 26 | `section7_derivative_poly_identity` | §7 (283–286) | $t^2(t+4)-(t-1)(t+3)(t+7)=-5t^2-11t+21$ 及根 $t_*=(\sqrt{541}-11)/10\in(1.2259,1.2260)$ | `[propext, Classical.choice, Quot.sound]` |
| 27 | `section7_F_deriv_bound` | §7 (286) | 对一切 $t\in[1.2259,1.2261]$，$|F'(t)|<24$ | `[propext, Classical.choice, Quot.sound]` |
| 28 | `section8_contour_pointwise_bound` | §8 (305–307) | 对一切 $a\ge 1,\ B>3a,\ y\in\mathbb R$，竖线 $\Re z=-B+iy$ 上逐点平方模衰减界（开方即 $|R(-B+iy)|\le|R(-B)|/(1+(y/B)^2)$） | `[propext, Classical.choice, Quot.sound]` |

### 3.3 交付件 SHA-256 校验与诚实证据边界

| 文件 | SHA-256 |
|---|---|
| `docs/E288_Singleton_Linear_Form_20261219.md` | `6DAB3BE5E2A849F5B26BC228BDB815BAAFA036EBECC51BC095FD53C5FFBC306E` |
| `scripts/verify_e288_singleton_form.py` | `49D06370996C8A2DE45002A4FE72D8BF49267AAFE9E34B6828AB1B22E6C08223` |
| `lean/Erdos288/SingletonLinearFormCore.lean` | `415C58561264E60D853EF76A7B6E8E68C12FF597B5C5056951A55CEE19E133AF` |
| `lean/SingletonLinearFormCoreAxiomCheck.lean` | `A9A565DBA83D2A6A099BEF19F2441C53C9F7FACBE8C01F79D15ACD7D19AAAE66` |

**诚实证据边界**：`SingletonLinearFormCore.lean` 将本文的全部算术归约、Vandermonde 清分母、5 区间通用仿射不等式、全整数一般化 Lucas 定理、模 $p^2$ 一次提升、高阶差分消失、大素数配对与轮廓逐点衰减界均升格为 Tier 3 机器证明；主渐近定理 A 与推论 B 尚依赖三项 Mathlib v4.36.0 外部解析接口（素数定理 PNT / $\vartheta(x)\sim x,\ \psi(x)\sim x$、Stirling 渐近公式与复留数定理），故定理 A、推论 B 的完整渐近陈述归类为 **Tier 1（经独立红队反审并修复的本地完备稿，含 28 条核心 Tier 3 Lean 证明支撑，未做人类同行评议）**。同时，**任意双长度原题 $N(X)=O(1)$（$h\ge 2$ 可变）仍未解决**。

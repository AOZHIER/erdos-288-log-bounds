# Erdős–Graham #288 单项尾特例 · 文献调研、深度反审、数学升级与期刊投稿定稿报告

日期：2026-12-25  
作者：袁奥（Ao Yuan，第一作者）、高祺凯（Qikai Gao，第二作者）  
版本：`v0.4.0`（[AOZHIER/erdos-288-log-bounds](https://github.com/AOZHIER/erdos-288-log-bounds)，Zenodo Concept DOI [`10.5281/zenodo.25368935`](https://doi.org/10.5281/zenodo.25368935)）  
- 英文期刊投稿 LaTeX 完整定稿：[`singleton-complete-classification.tex`](../singleton-complete-classification.tex)（`amsart` 格式，可直接上传 Overleaf / arXiv / 期刊系统编译投稿）
- 独立精确验证与完全分类认证脚本：[`verify_e288_singleton_complete.py`](../../diagnostics/verify_e288_singleton_complete.py)
- 实跑验收日志：[`singleton_complete_verification_20261225.log`](../../logs/singleton_complete_verification_20261225.log)

---

## 1. 网上公开数学文献调研与核心收获

围绕 Erdős #288 单项尾特例、Padé/超几何线性型、分母削减与显式 Chebyshev 素数界，系统调研并核验了以下文献谱系：

1. **Padé / 超几何线性型与分母削减方法**：
   - M. Hata (*J. Reine Angew. Math.* 407, 1990, 99–125)、G. Rhin & C. Viola (*Acta Arith.* 97, 2001, 269–293)、J. Sondow (*Proc. AMS* 131, 2003, 3335–3344)、W. Zudilin (*J. Théor. Nombres Bordeaux* 16, 2004, 251–291)。
   - **方法论启示与系统搜索结论**：我们借鉴 Zudilin/Rhin–Viola 的 digamma 密度积分 $\Phi = \int_0^1 v(\tau)\psi'(\tau)\,d\tau$ 与多参数有理函数扫描方法，对单二项式对称族 $(b, M, g, d) = (\beta a, m a, (\beta-2m)a, d a)$（$5\le \beta\le 40$）、非对称族、多二项式族、双侧对称 Apéry/Zudilin 族 $\binom{z-1}{d_1}\binom{z+b+d_2}{d_2}$ 以及扩缩因子 $\binom{2z-1}{d}$ 进行了系统搜索。
   - **关键发现 1（结构唯一性）**：在单二项式对称族中，由判别恒等式 $\kappa - I_{\mathrm{exp}} = (\lambda_Q - \lambda_I)/\beta$（独立于一切算术公因子 $G$）与分块整除谱分析，$(b, M, g, d) = (7a, 3a, a, a)$ 是 $5\le \beta\le 40$ 内**唯一**同时满足 $I_{\mathrm{exp}} < 0$ 与 $\kappa < 1$ 的极优比率。
   - **关键发现 2（新发现第六素数带 Row $\mathrm{II}_0$）**：在检验 $(7,3,3,1)$ 的完整 $p$-adic 谱（覆盖 $a=110, 150$ 全 7 个模 7 余类）时，发现原 2026-12-19 稿遗漏了**第六条素数带 Row $\mathrm{II}_0$：$t = \{a/p\} \in (2/7, 1/3)$ 且 $j = \lfloor a/p\rfloor \ge 1$**！
     - 原因：$j=0$ 时 $p > 3a$ 不整除 $D$，故 $p\nmid DP$；但只要 $j\ge 1$，就有 $p \le \frac{7}{9}a < 3a$，从而 $p\mid D$，且仿射余数满足 $0 \le v < z < e < p$（与 Row $\mathrm{II}$ 完全同构），逐项 $p\mid C_i$，两行即证 $p\mid Q$ 且 $p\mid DP$！
     - 收益：渐近算术质量 $\Phi_\infty$ 由旧五带的 $2.73980$ 提升至 **$2.79329$**（新增 $\psi_\Gamma(4/3) - \psi_\Gamma(9/7) = 0.053484$），使 $I$-收缩余量 $-(3 - \Phi_\infty + \lambda_I)$ 从 $0.0443$ 暴涨至 **$0.1196$（扩大 2.7 倍）**！

2. **显式无条件 Chebyshev 函数界（无 RH）**：
   - H. Robbins (*Amer. Math. Monthly* 62, 1955, 26–29)：精确显式 Stirling 双边不等式。
   - J. B. Rosser & L. Schoenfeld (*Illinois J. Math.* 6, 1962, 64–94, Theorem 12)：$\psi(x) < 1.03883\,x$（用于自包含证明 $H_b - H_x \neq 1/c$）。
   - J. Büthe (*Math. Comp.* 87, 2018, 1991–2009, Theorem 2)：无条件给出 $|\psi(x)-x|\le 0.94\sqrt{x}$ ($11<x\le 10^{19}$) 与 $|\vartheta(x)-x|\le 1.95\sqrt{x}$ ($1423\le x\le 10^{19}$)。
   - P. Dusart (*Ramanujan J.* 45, 2018, 227–251, Theorem 4.2)：无条件给出 $|\vartheta(x)-x|\le 151.3\,x/(\log x)^4$ ($x\ge 2$)。
   - S. Broadbent, H. Kadiri, A. Lumley, N. Ng & K. Wilk (*Math. Comp.* 90, 2021, 2281–2315)：更锐的 $\vartheta(x)$ 界（若配单侧 $\vartheta(x)<x$ 可把有效阈值进一步压至 $b_0 < 7.9\times 10^6$；本定稿采用更保守稳健的双侧 Büthe + Dusart，已压至 $b_0 = 29{,}050{,}000 < 3\times 10^7$）。

3. **调和数分母与 Erdős #288 / #314 文献**：
   - L. Theisinger (1915)、J. Kürschák (1918)、P. Erdős & I. Niven (*Bull. AMS* 52, 1946, 248–251)、P. Erdős & R. L. Graham (1980, p. 34)、A. Eswarathasan & E. Levine (1991)、D. W. Boyd (1994)、P. Shiu (2016)、C. Sanna (2016)、B.-L. Wu & Y.-G. Chen (2018)、J. Lim & S. Steinerberger (*Mathematika* 71, 2025, e70009，Erdős #314 上逼近方向)。

---

## 2. 对 2026-12-19 原稿的逐节深度反审与全部修复/升级清单

逐节以期刊审稿人标准反审原稿 `docs/E288_Singleton_Linear_Form_20261219.md` 及 `publication/erdos288-singleton/paper.md`，确认核心骨架无致命漏洞，并完成 **8 项实质性修复与重大升级**：

| 项目 | 原稿状态 / 问题 | 定稿 `paper.tex` 的修复与升级 |
|---|---|---|
| **1. 主定理强度与有效化** | 原定理 A 仅给非有效 $\|H_b-H_x\|>e^{-0.99b}$，推论 B 仅证非有效有限性（“未算出最后一个解”） | **Theorem 1**：渐近锐化至任意 $\kappa > \kappa_* = (\lambda_Q-\lambda_I)/7 = 0.9812725\dots$，并给出**无条件显式界** $b \ge 29{,}050{,}000 \implies \|H_b-H_x\| > e^{-0.982b}$；**Corollary 1.2**：推广至指数有理靶 $q\le e^{0.017b}$（显式 $e^{10^{-4}b}$）。**Theorem 2**：给出**显式有效上界 $b < 29{,}050{,}000$**（同时覆盖 $+1/c$ 与非平凡 $-1/c$，以及有界分子 $\pm u/c$）。 |
| **2. 从有效有限性跃升为完全分类** | 未解决有限范围内是否还有未知解 | **Theorem 3（完全分类）**：结合 $b < 29{,}050{,}000$、大起点排除（$b\ge 77$）、$1\le b\le 500$ 精确穷举以及 $490\le b\le 30{,}000{,}000$ 的**零浮点 64 位整数区间排序筛 + 精确有理 Euler–Maclaurin 认证**，彻底分类 $\mathbb{N}$ 上全部解：**$+1/c$ 恰 6 解（不交仅 3 解 $(0,3,6),(1,3,6),(2,6,20)$）；$-1/c$（$b-x\ge 2$）恰 3 解（不交仅 2 解 $(0,4,12),(1,4,12)$）**。 |
| **3. 新增第六素数带 Row $\mathrm{II}_0$** | 原稿仅 5 带（$j<32$），余量仅 $0.044a$，显式化会爆掉 | 补入 Row $\mathrm{II}_0$：$t\in(2/7,1/3),\ j\ge 1$，给出全部 $6\times 7\times 4 = 168$ 个仿射顶点的精确分数认证（门槛降至 $p\ge 7/\varepsilon = 105{,}000$，仅需 $J=13$），把有效界直接压进 $3\times 10^7$。 |
| **4. §1 大起点与负号 $m=0$ 缺口** | 原稿用 $(0.7b, b]$ 素数存在性（依赖渐近 PNT），且未处理 $-1/c$ | 改用 **3 行 Kürschák $2$-进长度界**（$b-x<2c$，无任何素数估计，$b\ge 77$ 全成立）+ **6 行自包含证明 $H_b - H_x \neq 1/c$（$b-x\ge 2$）**（Bertrand + 素数幂唯一出现 + $\binom{2L-1}{L-1} > \operatorname{lcm}(1..L)$）。 |
| **5. 坏素数损耗（推论 B 有效化瓶颈）** | 原稿要求“$p$ 不整除 $k\le 200$ 全部 $H_k-H_l$ 分子”，若直接显式化会要求 $b > 10^{89}$ | 提出**单调阶梯路径界（Proposition 2.4）**：对 $K=80$，当 $p$ 遍历 $(b/80,b]$ 时 $(\lfloor x/p\rfloor, \lfloor b/p\rfloor)$ 至多取 $114$ 个不同值，手算即得坏素数对数总损耗 $\le 114\times 82 = 9{,}348 < 10{,}000$（DP 精确界 $5{,}773.2$），将门槛从 $10^{89}$ 压缩到 $<10^6$。 |
| **6. §8 复留数积分与半整数 Gamma** | 原稿依赖复分析留数定理、大半圆弧衰减和半整数 $\Gamma(B+1)$ Stirling 渐近 | 改写为 **5 行纯实分析 $\arctan$ 实部积分**（$\int_{-\infty}^\infty \operatorname{Re} R(-B+iy)\,dy = -2\pi Q$）+ **纯整数阶乘上界 $U(b)$** + **Robbins 与 $x\log x$ 凸性 5 行证明**，对一切 $a\ge 1000$ 和全 7 余类证得 $|Q| < \exp(a\lambda_Q)$；彻底去除复分析与 Gamma 依赖，也大幅降低后续 Lean 闭合 `SizeBounds` 的难度。 |
| **7. §7 正级数 $I$ 的显式 $r$-一致界** | 原稿对 $r$ 偏移和 $k$ 近 $a+1$ 仅写 $O(\log a)$ | 显式写出 $1\le R_r(k)/R_0(k) \le 120{,}000$ 及无偏移阶乘分解，用 Robbins (1955) 对全部 $a\ge 10^5$、$0\le r\le 6$ 给出精确双边常数界（并修正了草稿中一次区间切分边界 $5a \le 10^{19}$ 须取 $a \le 2\times 10^{18}$ 的细微边界点）。 |
| **8. §4–§6 细节完备化** | 历史审计要求逐项复查负上指标一次提升、$N<v$ 末块、共享块、$p>3a$ 配对 | 全文均按期刊审稿标准写透：$\mathbb{Z}_{(p)}$ 局部化表述、共享块精确划分恒等式、$N<v$ 与 $v\le N$ 双分支（含末块 $0\le y\le v$ 完整性）、$p>3a$ 的 $b-3a\le i < p$ 二次整除与中间零极点补项。 |

---

## 3. 精确验证与三级门禁回执（`PASS_TIER_3`）

使用本机 Python + SymPy（`D:\AI_Workspace\venv_ai\Scripts\python.exe -B publication/erdos288-singleton-journal/verify_e288_singleton_complete.py --symbolic`）完整复跑，全部 9 个模块 **零浮点信任、EXIT=0、总耗时约 4.5 秒**：

1. **`[1/9]` 单元测试与对抗夹具**：正例（6 个 $+1/c$、3 个 $-1/c$）、负例、非法参数异常、80 组随机 $\operatorname{lcm}$ 核对、Euler–Maclaurin 精确有理括弧单元测试全通过。
2. **`[2/9]` 有理函数与一次提升**：$7\le b\le 56$ 直接留数与部分分式验证、Vandermonde 清分母、3,204 组含负上指标模 $p^2$ 一次提升全通过。
3. **`[3/9]` 六带 168 仿射顶点认证**：在 $\varepsilon = 1/15000$、$p \ge 105{,}000$ 下，含新带 Row $\mathrm{II}_0$ 在内的全部 168 个顶点精确 `Fraction` 验证通过。
4. **`[4/9]` 六带分块整除实测**：$7\le b\le 364$ 全 7 个模 7 余类在六条带（含 `II0`: 64 例、`I1_large`: 2,578 例、`III`: 345 例）均完整命中并通过整除校验。
5. **`[5/9]` 纯有理数解析定理认证**：$F(t_*)\in(-0.3263468, -0.3263443)$、$\lambda_Q\in(6.5425609, 6.5425610)$、Robbins+凸性 $|Q|<e^{a\lambda_Q}$、双区间（Regime 1: $a_0=4{,}150{,}000 \le a \le 2\times 10^{18}$；Regime 2: $a > 2\times 10^{18}$）全部不等式及 $K=80$ 分母界在 $b_0 = 29{,}050{,}000$ 处均以纯 `Fraction` 严格通过。
6. **`[6/9]` $1\le b\le 500$ 精确穷举**：确认 $+1/c$ 恰 6 解、$-1/c$（$b-x\ge 2$）恰 3 解。
7. **`[7/9]` 精确素数乘积验证**：确认对一切 $490\le b\le 10{,}000$ 有 $\prod_{b/2<p\le b} p \ge 2^{339} \gg 2^{58}$（$b>10{,}000$ 由 Büthe 定理 2 保证）。
8. **`[8/9]` $490\le b\le 30{,}000{,}000$ 完备零浮点分类认证**：64 位整数排序筛（0.70 秒）覆盖全部 $4.5\times 10^{14}$ 个区间对，共截获 13,286 个近整数候选（最小 $x=166$）；全部 13,286 个候选经精确 `Fraction` Euler–Maclaurin + $\operatorname{atanh}$ 区间认证（3.05 秒）**全部排除**，最小近整数距离为 $(x,b)=(1{,}361{,}698,\; 27{,}350{,}445)$（靠近 $m=3$）处的 $\|H_b-H_x\| \ge 6.7588\times 10^{-17} \gg 2^{-58}$。
9. **`[9/9]` SymPy 符号校验**：导数多项式、部分分式多项式恒等式、Vandermonde 一次项与高阶差分全通过。

---

## 4. 诚实证据边界与期刊投稿建议

### 诚实证据边界
- **Theorem 1、Corollary 1.2、Theorem 2**：为完整、自包含的数学论文证明（依赖已发表无条件定理：Robbins 1955、Rosser–Schoenfeld 1962、Büthe 2018 *Math. Comp.* Theorem 2、Dusart 2018 *Ramanujan J.* Theorem 4.2），所有数值常数与有限不等式均由精确有理数脚本认证。
- **Theorem 3（完全分类）**：在上述解析定理基础上，叠加了可 4 秒完全复现的零浮点有限计算机认证（$1\le b\le 30{,}000{,}000$）。
- **Lean 4 形式化范围**：公开仓库 `AOZHIER/erdos-288-log-bounds` 的 `v0.3.0` / `v0.3.1`（`erdos288-singleton` 与 `singleton-interval`，159 条经审计声明 + `leanchecker` 内核重放，零 `sorry`，仅标准公理）已**无条件闭合**旧版 $+1/c$ **非有效有限性**及渐近分离 $\|H_b-H_x\|>e^{-0.99b}$（含 Formal Conjectures 闭区间变体 `Erdos288.erdos_288.variants.i2_card_eq_1`）。而本稿 `v0.4.0` 新增的第六带 Row $\mathrm{II}_0$、更锐常数 $\kappa_*=0.98127\dots$、显式无条件阈值 $b<29{,}050{,}000$、指数有理靶推论、负号 $-1/c$ 分类、纯实分析 $\arctan$ 界以及全 $\mathbb{N}$ 完备分类（Theorem 3，含 30M 零浮点整数筛）属于论文证明 + 精确 `Fraction`/SymPy 认证，尚未端到端形式化到 Lean 4；正文 Section 11 已如实区分二者边界。
- **原创性核查（截至 2026-12-25）**：经对 arXiv、`erdosproblems.com/288`、GitHub（含 `dcanter64/erdos-288`、`jasonjche/erdos-288`）、ResearchGate（Zeraoulia 2026）及 `itsdavis.com` 等公开文献的定向检索，未发现任何第三方论文或预印本给出均匀指数分离 $\|H_b-H_x\|>e^{-\kappa b}$（$\kappa<1$）、第六素数带 Row $\mathrm{II}_0$、显式无条件界 $b<29{,}050{,}000$ 或 $\mathbb{N}$ 上单项尾方程 $H_b-H_x\pm 1/c\in\mathbb{Z}$ 的完全分类（均直接承接本团队 `v0.2.0-preprint`/`v0.3.0`/`v0.3.1` 工作）。正文 Section 11 已附诚实的原创性定位声明（注：定向核查不构成绝对优先权担保，论文尚待同行评审）。
- **原题 #288 全域**：两段长度均可变的完整 Erdős–Graham #288（含 $h=2$ 双项尾）仍开放，正文摘要与 Section 11 均明确说明。

### 投稿建议
1. **目标期刊梯队**：
   - 首选：**Mathematics of Computation**（高度契合显式解析数论 + 严格零浮点计算机分类证明，且直接衔接 Büthe 2018 与 Broadbent 等 2021）或 **Mathematika**（刚发表了互补方向的 Lim–Steinerberger 2025 Erdős #314，题材无缝衔接！）；
   - 次选：**Journal of Number Theory**、**Acta Arithmetica**、**Proceedings of the AMS**。
2. **投稿前检查清单**：
   - 将 `paper.tex` 放入 Overleaf 或本地 TeXLive 执行两遍 `pdflatex`，核对公式折行与页眉；
   - 在 `paper.tex` 顶部 `\author` 下方补充两位作者的单位（`\address`）与邮箱（`\email`）；
   - 随论文作为补充材料附上 `diagnostics/verify_e288_singleton_complete.py`（已归档于本仓库 `v0.4.0` 及 Zenodo 概念 DOI `10.5281/zenodo.25368935`），供审稿人 5 秒复现全部常数与 30M 分类验证。

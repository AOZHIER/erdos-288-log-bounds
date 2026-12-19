# Erdős #288　Hart v7.5–7.6 中 E1-J5 的二次消失阶界

> **共同研究成果（Joint Work）**：本研究稿及对应的端到端 Lean 4 形式化证明（`lean/Erdos288/MultiplicityPadic.lean`，16 条公开定理，零 `sorry`，标准公理）为**袁奥（Ao Yuan，第一作者）**与**高祺凯（Qikai Gao，第二作者）**的共同研究成果。其中：**去除 Gabrielov（1995）Pfaffian 重数定理外部黑箱的研究方向、以纯初等差分代数（正向 $V(w)$ 精确差分 + Casoratian + 指数多项式 Wronskian + Cramer 法则）给出显式上界 $J_0(d)\le B_d=\exp(O(d\log d))$ 的 v11 路线、以及通过 $d\le 15$ 证书发现二次规律 $J_0(d)=\lfloor(d^2+2d)/2\rfloor$ 并明确提出 E1-J5（$J_0(d)=O(d^2)$）核心目标，均直接由高祺凯（Qikai Gao）启发与提出**；全项目统计学/密度分布分析部分亦归属于高祺凯。

2026-12-18（2026-12-19 增补端到端 Lean 4 Tier 3 认证与文献核对说明）。全篇在形式级数中工作，不要求收敛。此处的 $d$ 表示多项式次数。

按附件 v7.6 §3.1、§3.4，令

$$
S_*(X)=-\sum_{n\ge1}\frac{B_n(1/2)}{n}X^n,\quad
\Phi(X)=e^{S_*(X)},\quad V(w)=w\Phi(1/w).
$$

这里 $S_*(X)=S(X^2)$，$B_1(1/2)=0$。无穷远阶定义为代入 $w=1/X$ 后最低非零幂次。

**命题。** 对 $d\ge1$，任取素数 $p>d+1$，记 $e=p-1$。有

$$
J_0(d)=\max_{0\ne P\in\mathbb C[w,Y],\,\deg P\le d}
  \operatorname{ord}_{w=\infty}P(w,V(w))\le d(p-2).
$$

由 Bertrand 定理可取 $d+1<p<2(d+1)$，从而 $J_0(d)<2d^2$。维数计数给出 $J_0(d)\ge\binom{d+2}2-1-d=d(d+1)/2$，故量级为二次。

## 1　分母的素数赋值

记 $v_p(p)=1$，$v_p(0)=+\infty$。若有理级数的第 $n$ 项系数赋值至少为 $-\lfloor n/e\rfloor$，则两个这样的级数相乘仍满足此界，常数项为 1 时取逆也保持此界。这由卷积和几何级数直接得到。

由[伯努利多项式生成函数](https://dlmf.nist.gov/24.2#E3)，

$$
\sum_{n\ge0}\frac{B_n(1/2)}{n!}X^n
=e^{X/2}\left(\sum_{n\ge0}\frac{X^n}{(n+1)!}\right)^{-1}.
$$

由于 $v_p(a!)=\sum_{j\ge1}\lfloor a/p^j\rfloor\le (a-1)/(p-1)$（$a\ge1$，用 $p$ 进制数位和公式），两因子均满足上界所需的分母限制。乘以 $-(n-1)!$ 得 $h_n=[X^n]S_*$ 也满足 $v_p(h_n)\ge-\lfloor n/e\rfloor$。在 $n=e$ 处，唯一带 $p$ 分母的贡献来自取逆时的 $-1/p!$。因此

$$
p h_e\equiv p(e-1)!/p!=1/(p-1)\not\equiv0\pmod p.
$$

对 $n<pe$，用 $\Phi=\prod_{a\ge1}\exp(h_a X^a)$ 逐因子检查。若 $a<e$，则 $h_a$ 在 $p$ 处整，$v_p(h_a^j/j!)\ge-\lfloor aj/e\rfloor$。若 $a\ge e$ 且 $aj\le n$，则 $j<p$，所以 $j!$ 是单位，$jv_p(h_a)\ge-\lfloor aj/e\rfloor$。因此

$$
v_p([X^n]\Phi)\ge-\lfloor n/e\rfloor\quad(0\le n<pe),
\qquad c=p[X^e]\Phi\equiv p h_e\ne0\pmod p.
$$

最后的同余用 $e<p$，其余组合只含较低的整系数和可逆的阶乘。不能无条件把截止点延伸至 $pe$。

## 2　一个显式可逆子式

令 $Q(X,Y)=X^d P(1/X,Y/X)$，这是总次数至多 $d$ 的多项式空间的可逆变换。取基 $X^i(Y-1)^j$，$i+j\le d$。行列都按非负整数对的字典序排列，取

$$
A_{(r,k),(i,j)}=p^k[X^{r+ke}]X^i(\Phi(X)-1)^j,\qquad r+k\le d,\quad i+j\le d .
$$

最大行阶为 $de<pe$，且 $0\le r\le d<e$，由第 1 节所有项在 $p$ 处整。

- 如果 $i>r$，则所需幂次小于 $ke$，乘 $p^k$ 后模 $p$ 为零，负幂系数也按零计。
- 若 $i=r$，将 $ke$ 分解成 $j$ 个正次数 $n_a$。只有 $\sum_a\lfloor n_a/e\rfloor=k$ 的项可能在模 $p$ 下保留。由于 $\sum_a n_a=ke$，各 $n_a$ 必全是 $e$ 的正倍数。因此 $j>k$ 时为零，$j=k$ 时只能全部等于 $e$，得到对角元 $c^k$。空积给出 $k=j=0$ 时的 1。

故 $A$ 模 $p$ 下三角且对角全非零。它是有理矩阵，因而在复数上也可逆，无需对 $P$ 的复系数取模。非零 $Q(X,\Phi)$ 的阶不超过 $de$，扣除前面的 $X^d$ 即得 $J_0(d)\le de-d$。下界则由消去最前面 $\binom{d+2}2-1$ 个系数得到。

## 3　验证和适用范围

[精确检查脚本](../diagnostics/verify_e288_multiplicity.py) 使用 SymPy 伯努利多项式和有理数递推。执行 **python -B scripts/verify_e288_multiplicity.py**，$1\le d\le10$ 的矩阵均满秩，前四个 $J_0$ 精确为 $1,4,7,12$。另核对逆坐标到 12 阶、48 次模秩对照和两个越界负例。**2026-12-19 端到端形式化进展**：本文全部证明（含 Legendre 阶乘估值、Bernoulli 多项式卷积、$\Phi=\exp(S_*)$ 的 $p$-adic 赋值与领项、模 $p$ 下三角矩阵非奇异、任意特征零域含 $\mathbb C$ 转移以及 Bertrand 假设收口 $J_0(d)\le d(p-2)<2d^2$）已完整升格为 Lean 4.36.0 零 `sorry` 机器认证定理 `Erdos288.MultiplicityPadic.multiplicity_bound_of_prime` 与 `quadratic_multiplicity_bound`（见 `lean/Erdos288/MultiplicityPadic.lean`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）。

这给出附件 E1-J5 所要求的量级，彻底免除了在 $A=0$ 形式消失阶环节对 A. Gabrielov（1995，*Multiplicities of Pfaffian Intersections*）外部黑箱的依赖（参考对照亦见 C. Hardouin & M. F. Singer 2008 差分微分 Galois 理论及 Y. Nesterenko 重数估计传统）。它只处理 $A=0$ 的形式消失阶；没有据此认证附件后续模块 B–D 的常数、全局计数指数或 Erdős #288 的全域有限性。本稿研究方向受高祺凯 v11 路线与 $J_0(d)=\lfloor(d^2+2d)/2\rfloor$ 发现启发，整体属共同成果，撰写与形式化过程使用了 AI 辅助工具，定向检索截至 2026-12-19 公开文献未见重复实现。

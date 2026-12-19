# Erdős #288 的一个增长总和有限性范围

> **共同研究成果（Joint Work）**：本研究稿属于**袁奥（Ao Yuan，第一作者）**与**高祺凯（Qikai Gao，第二作者）**整体共同研究成果的组成部分（项目全部统计学、反集中与分母剖面密度分布分析归属于第二作者高祺凯）。

2026-12-18　研究稿，供独立复核。下文给出纸面证明，尚未经过同行评审或 Lean 形式化。用到的有限代数检查见文末。全文使用自然对数。

## 1　范围和结论

设 $H_0=0,\ H_b=\sum_{j=1}^b 1/j$。记 $B=\log b,\ S=\log B$，以下关于 $S$ 的式子都只用于充分大的 $b$。

**分离命题。** 存在绝对常数 $c_0>0,C>0$。令 $D_*=\lfloor c_0 S^{1/3}\rfloor$。对充分大的整数 $b$、整数 $0\le x<b$ 及

$$
1\le m\le B\exp(-C S^{2/3}),\qquad m\in\mathbb Z ,
$$

一致有

$$
|H_b-H_x-m|>b^{-2D_*}. \tag{1}
$$

**有限性推论。** 对 $0\le x<b<c\le d$，如果 $H_b-H_x+(H_d-H_{c-1})=m$，且 $m$ 在上述范围内，则仅有有限多个四元组。对右段长度 $d-c+1$ 无需设上界。这里 $O(1)$ 是整个所述子族的解数有绝对上界，允许把有界 $b$ 的解全部加回。

[Cinna Davis 与 OpenAI Codex 的公开研究稿](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/proof/)给出 $B\exp(-S^\theta)$，其中 $6/7<\theta<1$。这里沿用其端点单项式展开、指数多项式和整数配对思路，重新证明所需步骤。对每个固定 $\theta>2/3$，最终 $C S^{2/3}<S^\theta$。**仍未覆盖** $m\asymp B$，特别是 $x=0$ 时 $m\sim B$。不主张已解决全题或给出了最后一解的有效位置。

主要变化是把“某个辅助多项式在端点非零”变成一次可检验的维数下降。先在小整数网格上逐点加消失条件，再将某一步的下降转移到 $(b,x)$。转移只需要排除次数和对数高度均为 $D^{O(1)}$ 的端点关系，无需排除具有辅助函数全部高度的关系。另用二项式多项式重写 Taylor 条件，控制整数矩阵的高度。

### 右段为何足够小

这里给出仓库 R1 研究稿 §S 的一个较弱、自足的版本。记 $h=d-c+1$，$\delta=H_d-H_{c-1}$，$M_v=\operatorname{lcm}(1,\dots,v)$，$M_0=1$。

若 $h\ge c$，则 $d\ge2c-1$，Bertrand 定理给出 $d/2<p\le d$ 的素数，它只整除右段中的 $p$。若 $b\le h<c$，由 [Sylvester–Schur 定理](https://arxiv.org/pdf/1612.05438#page=3)有 $p>h$ 整除右段一项，也只能整除这一项。两者都与整数性矛盾。故 $h<b$。每个右段分母都整除 $M_b$，否则有某个最高素数幂大于 $b$，只在一个分母出现，无法消去。因此有界 $b$ 只产生有限多个解。又

$$
\binom dh\mid\operatorname{lcm}(c,\dots,d)\mid M_b .
$$

首个整除式可逐素数幂计数，在右段内的倍数个数扣去 $h!$ 中该层的个数后只能为 0 或 1。由[素数定理](https://dlmf.nist.gov/27.12)，$\log M_b=O(b)$。令 $b\to\infty$，则 $h=o(d)$，否则右段包含靠近 $d$、超过 $b$ 且只出现一次的素数。于是 $\delta=o(1)$，又 $h\log(d/h)\le \log M_b$ 给出 $h=o(b)$。左和至少为 $1-o(1)$，所以 $x<b/2$。

每个 $b/2<p\le b$ 的素数都在左段单独出现。右段中恰有一项 $y_p$ 是 $p$ 的倍数，且 $p^2\nmid y_p$。将等式乘 $p$ 后模 $p$ 化简，得 $y_p=k_p p^2-p$。故

$$
c\gg b^2,\qquad |c/p^2-k_p|\le 5/b. \tag{2}
$$

现证最终 $\log c> B S$，这已足够。反设存在趋于无穷的例外序列。取最小整数 $r\ge1$ 使 $F=c/b^{r+2}\le b^{-1/2}$，取 $s=\lceil(b^{-1/2}/F)^{1/r}\rceil$。则 $r=O(S)$，$b^{-1/2}\le s^r F\le 2^r b^{-1/2}$ 且 $s\ll b^{1/2}$。最后一项在 $r=1$ 时用 $c\gg b^2$，在 $r\ge2$ 时用最小性。

将半带按模 $s$ 分组，每组再按相邻的 $M=\lceil 100(r+1)B\rceil$ 个等差数列位置切块。总块数至多 $b/M+s$，由素数定理有一块含 $r+1$ 个不同素数 $p_i=P+s z_i$，其中 $P=\min p_i$，$0\le z_i<M$。取矩阵 $(z_i^j)_{0\le j<r}$ 的带符号最大子式为整数 $a_i$。于是 $A_j=\sum_i a_i z_i^j$ 在 $j<r$ 为零，$A_r$ 为非零 Vandermonde 行列式，且 $|a_i|\le r!M^{r^2}=b^{o(1)}$。

将 $c/p_i^2$ 展到第 $r$ 项。$Z=\sum_i a_i c/p_i^2$ 的首项为 $Z_0=(-1)^r(r+1)c s^r A_r/P^{r+2}$，其绝对值介于 $b^{-1/2}$ 与 $b^{-1/2+o(1)}$ 之间。余项与首项之比的绝对值至多

$$
(r+1)\max_i|a_i| M^r\sum_{j\ge1}(1+j)(sM/P)^j=o(1).
$$

由 (2)，$Z$ 又与整数 $\sum_i a_i k_{p_i}$ 相差至多 $b^{-1+o(1)}$，矛盾。因此 $\delta\le b/c<b^{1-S}$，与 (1) 对撞得到推论。这个论证只用到了对数尺度的分离。

## 2　端点展开

假设有违背 (1) 的序列，记 $p=b,\ q=x,\ t=e^m$，本节起 $p$ 不表示素数。由 $m=o(B)$ 和积分比较，最终 $q\ge1$，且

$$
\log q=B-m+O(1),\qquad p/q=t(1+O(1/q)).
$$

用两个次数范围。$m\le B^{1/2}$ 时令 $D=D_0$ 为足够大的固定整数。$m>B^{1/2}$ 时令 $D=D_*$。两种情形最终都有 $D\le D_*$，而对任意固定 $A>0$ 都有 $D^A m=o(B)$。下文中的“多项式界”指关于 $D$ 的多项式界，指数和隐常数均不依赖于 $p,q,m$。有理数以既约分子、分母绝对值与 1 的最大值取对数作为对数高度。多项式、矩阵取各项的最大对数高度。

**一个小高度排除事实。** 对任意固定多项式界，次数、对数高度都在该界内的非零整系数二元多项式 $R$，最终均满足 $R(p,q)\ne0$。事实上，若总次数为 $e_0$，最高齐次部分写作 $q^{e_0}P(p/q)$。假若 $R(p,q)=0$，除以 $q^{e_0}$ 后低次项及以 $t$ 替换 $p/q$ 的误差均为 $\exp(-B+o(B))$。于是 $|P(t)|\le\exp(-B+o(B))$。当 $D$ 固定时只有有限多个 $P$，各自都在 $m\to\infty$ 时远离零，固定正整数 $m$ 则用 [Hermite 的 $e$ 超越性定理](https://web.math.utk.edu/~afreire/m400su06/transcendence%20of%20e.pdf)。当 $D$ 增长时 $m>B^{1/2}$，高于任何固定的 $D$ 的多项式，故 $P(e^m)$ 的最高项绝对值超过其余项绝对值之和的两倍，常数多项式也直接排除。这证明了该事实。

写 $\Phi(z)=z/2-\sum_{j=1}^D B_{2j} z^{2j}/(2j)$，$g(y)=y\exp\Phi(1/y)$，$w=g(q)$，其中 $B_{2j}$ 为 Bernoulli 数。由 [digamma 恒等式](https://dlmf.nist.gov/5.4#E14)及[渐近式与正实轴上的余项界](https://dlmf.nist.gov/5.11#ii)，

$$
H_y=\gamma+\log g(y)+O\big(\exp(D^{O(1)}) y^{-2D-2}\big),\qquad
g(p)=t w(1+b^{-2D+o(1)}O(1)).
$$

对 $0\le i\le D$，由单位三角方程确定 $c_{iv}\in\mathbb Q$，

$$
\sum_{v=0}^{2D} c_{iv} z^v e^{(i-v)\Phi(z)}=1\bmod z^{2D+1}.
$$

$c_{i0}=1$。这些数和共同分母均有多项式对数高度。具体地，先用 Bernoulli 数的三角递推和行列式界，再用指数级数截到 $2D$ 阶，只需清除 $(2D)!$ 及系数公分母的 $2D$ 次幂，最后再对上述三角系统用行列式界。取半径 $\exp(-D^{O(1)})$ 的小圆使所有指数的自变量模小于 1，Cauchy 估计给出

$$
y^i=\sum_{v=0}^{2D} c_{iv} g(y)^{i-v}
       +O\big(\exp(D^{O(1)})y^{i-2D-1}\big),\qquad y=p,q .
$$

取 $E=\mathbb C[X,Y]_{\le D}$，$s=\dim E=\binom{D+2}2$。以单项式为基，$\mathbf P=(p^i q^j)_{i+j\le D}$ 表示求值行向量。对 $\lambda=0,\dots,D$，定义有理矩阵 $C_\lambda:E\to\mathbb C^r$，行 $(h,k)$ 取 $-D\le h\le D,\ -3D\le k\le D$，$r=(2D+1)(4D+1)$。列 $(i,j)$ 中把 $c_{iv}c_{ju}$ 加到

$$
(h,k)=(i+j-v-u,\ i-v-\lambda)
$$

所在的行，$0\le v,u\le 2D$，略去 $h<-D$ 的项。上面的展开给出逐列估计

$$
t^{-\lambda}\mathbf P=(w^h t^k)_{h,k} C_\lambda+ O(b^{-D+o(1)}). \tag{3}
$$

这里所有乘法余项至多为 $b^{D-2D+o(1)}$，略去项至多为 $b^{-D-1+o(1)}$，因为 $\log w=B-m+O(1)$，$Dm=o(B)$。每个 $C_\lambda$ 单射，最高层 $h=i+j$ 的首项在 $k=i-\lambda$，同一层的各列首项互异。矩阵项数和对数高度均有多项式界。

## 3　用一个分块矩阵检验维数比

对非零子空间 $E'\subset E$，令

$$
\rho(E')=\max_{V_\lambda\subset E'}
 \frac{N}{d'},\qquad
 N=\sum_{\lambda=0}^D\dim V_\lambda,\qquad
 d'=\dim\sum_{\lambda=0}^D C_\lambda V_\lambda ,
$$

其中子空间在 $\mathbb C$ 上取，去掉全零组。有限多个可能值保证最大值存在，且 $1\le\rho(E')\le D+1$。规定 $\rho(0)=0$。以下分块矩阵与[矩阵空间的张量放大](https://arxiv.org/abs/1606.06701)有关，给出这里所需的直接证明。

取正整数 $a,l$，对每个 $\lambda$ 取 $l\times a$ 个独立不定元 $Z_{\lambda,i,j}$，全体记为 $Z$。构造线性映射

$$
(v_{\lambda j}\in E')_{\lambda,j}\ \longmapsto\
\left(\sum_{\lambda=0}^D\sum_{j=1}^a
 Z_{\lambda,i,j} C_\lambda v_{\lambda j}\right)_{i=1}^l. \tag{4}
$$

在 $\mathbb C(Z)$ 上考虑其核。令 $K=(D+1)s^2$。

* 若 $\rho(E')>l/a$，则对任何数值代入都存在非零核。把各列限制在一组达到该比值的 $V_\lambda$ 内，未知数有 $aN$ 个，方程秩至多 $ld'$。
* 反过来，若存在非零有理函数核向量，令 $V_\lambda$ 为对应 $a$ 列的张成空间，则
  $$
  l d'\le aN+K . \tag{5}
  $$
  事实上，在各组内用至多 $s$ 个基向量和坐标描述全部列，得到这些列的所有系数在 $\mathbb C$ 上的超越次数至多 $K+aN$。固定这些系数后，每个 $i$ 的一组 $Z$ 受到 $d'$ 个线性独立约束，各组变量互不相交。令 $J$ 为不定元总数，则 $J\le K+aN+J-ld'$。这给出 (5)。把一切分母及证明两类秩的非零子式避开，特化后可在 $\mathbb C$ 上实现同一组维数，所以 $N/d'\le\rho(E')$。

**两个用途。** 不同的正维数比相差至少 $1/r^2$。给定两个可能值 $\alpha>\beta\ge0$，可取 $a=8(K+1)r^2$，$l=\lfloor a(\alpha+\beta)/2\rfloor$，使 $\beta+K/a<l/a<\alpha$。若 $\rho(E')\le\beta$，则 (4) 在不定元上列满秩。若 $\rho(E')\ge\alpha$，则任何特化都不列满秩。

第一，若 $E'$ 有整数基且对数高度有多项式界，则有达到 $\rho(E')$ 的一组 $U_\lambda$，也有这样的整数基。令 $\alpha=\rho(E')$，$\beta=\max(0,\alpha-1/r^2)$，按上式选择 $a,l$。由核非零及 (5)，每个非零核向量给出的比值都大于 $\beta$，只能等于 $\alpha$。在给定基中清分母，用一个最大非零子式和一列自由变量解 (4)，乘去分母得到多项式核向量。矩阵行列数、变量数、次数及对数高度均有多项式界，行列式展开及回到单项式基后仍然如此。为保持各组秩和像空间的总秩，取各自一个非零最大子式的乘积。其总次数 $K'$ 有多项式界，故在 $\{0,\dots,K'\}^{J}$ 上有非零值，逐变量一元插值即可。特化后从各列抽基，得到所需结论。

第二，取一个有上述小整数基的 $E'$，以及一个小整数点 $z_0$，其中 $E'$ 上的求值非零。对 $z=(X_0,Y_0)$ 记 $E'_z$ 为再加 $P(z)=0$ 的子空间。则对第 2 节的端点最终有

$$
\rho(E'_{(p,q)})\le \rho(E'_{z_0}). \tag{6}
$$

为证此式，取基 $P_1,\ldots,P_e$ 使 $P_1(z_0)\ne0$。对 $P_1(z)\ne0$，用 $P_1(z)P_j-P_j(z)P_1$（$2\le j\le e$）作 $E'_z$ 的基。$e=1$ 直接由小高度排除事实处理。其余情形令 $\beta=\rho(E'_{z_0})$，$\alpha=\beta+1/r^2$。在 $z_0$ 处 (4) 列满秩，故某个列满秩子式作为 $Z$ 的多项式，有一个系数 $R(z)$ 在 $z_0$ 处非零。清分母后 $R$ 的次数和对数高度仍有多项式界。第 2 节保证 $R(p,q)P_1(p,q)\ne0$，所以在 $(p,q)$ 处 (4) 也列满秩。比值不能达到 $\alpha$，得 (6)。这里转移的是一个非零子式，不要求其余子式的值保持不变。

## 4　找到一次严格下降

按任意次序列出三角网格 $\{(i,j):i,j\ge0,\ i+j\le D\}$ 上的整数点 $z_1,\dots,z_s$。令 $E_j$ 为在前 $j$ 个点消失的多项式子空间。用基 $\binom Xi\binom Yj$ 按总度排序可见网格求值可逆。故 $E_0=E,\ E_s=0$，每步恰降一维，各空间由小整数矩阵取核，均有对数高度为多项式量级的整数基。

写 $\rho_j=\rho(E_j)$，则 $\rho_0\ge (D+1)s/r\ge D/30$（$D$ 足够大），$\rho_s=0$。取第一个 $\rho_j\le\rho_0/2$ 的下标，在走到这一步以前连同这一步，至少有一步下降 $\rho_0/(2s)$ 或更多。因而存在 $E'=E_i$，使

$$
\rho=\rho_i\ge D/60,\qquad
\rho(E'\cap\ker\mathbf P)\le\rho_{i+1}\le (1-1/(2s))\rho. \tag{7}
$$

第一项比较来自 (6)。选用第 3 节给出的有小整数基的最大化子空间组 $U_\lambda\subseteq E'$，记 $N=\sum\dim U_\lambda$，则 $\dim\sum C_\lambda U_\lambda=N/\rho$。这是后面唯一使用的优化步骤。

## 5　整数 Taylor 系统

令

$$
n=\left\lfloor\frac{DB}{100S}\right\rfloor,\qquad
\eta=\frac1{100r},\qquad
u=\lfloor(1-\eta)\rho n\rfloor,\qquad V=\lfloor\rho n/3\rfloor .
$$

寻找 $A_\lambda(z)=\sum_{j=0}^n a_{\lambda j} z^j/j!$，$a_{\lambda j}\in U_\lambda\cap\mathbb Z^s$，使得

$$
F(z)=\sum_{\lambda=0}^D e^{\lambda z}C_\lambda A_\lambda(z),
                  \qquad \operatorname{ord}_0 F\ge u . \tag{8}
$$

每阶导数值都在维数 $N/\rho$ 的固定空间中，故在整数基上未知数 $N(n+1)$ 个，约束秩至多 $uN/\rho$。可用的自由比例至少为 $\eta$。

**矩阵高度。** 对任意次数小于 $u$ 的多项式 $P(T)$，相应条件是

$$
\sum_{\lambda,j} [t_0^j]P(\lambda+t_0)\ C_\lambda a_{\lambda j}=0 .
$$

取 $P=T^v$ 即第 $v$ 个导数条件。为减小高度，令 $v=k(D+1)+l$，$0\le l\le D$，改取

$$
P_v(T)=\binom{T}{D+1}^{k}\binom{T}{l}.
$$

各次数首项非零，故条件完全等价。此处 $k\le n$。记 $M=\operatorname{lcm}(1,\ldots,D+1)$。由 Vandermonde 卷积
$\binom{\lambda+t_0}{h}=\sum_{i=0}^h\binom\lambda{h-i}\binom{t_0}i$
及
$\binom{t_0}i=(-1)^{i-1}(t_0/i)\prod_{j=1}^{i-1}(1-t_0/j)$（$i\ge1$），
$t_0^j$ 的系数分母整除 $M^j$，乘积也保持该性质。$\binom{t_0}i$ 的系数绝对值之和为 1，故单因子平移后的系数绝对值之和至多 $2^D$。统一乘 $M^n$ 后各项对数大小为 $O(Dn)$，这里 $\log M=O(D)$。加入 $C_\lambda$ 的公分母及第 4 节基的代价 $D^{O(1)}$，仍为 $O(Dn)$。

**小整数解。** 对秩至多 $(1-\eta)J$、有 $J$ 个未知数、整数项绝对值至多 $e^h$ 的齐次系统，存在非零整数解，其对数大小为 $O((h+\log(2J))/\eta)$。取独立行，并比较整数盒 $\{0,\dots,T\}^J$ 中的点数与至多 $(1+2JTe^h)^{(1-\eta)J}$ 个像，取对数足够大的 $T$ 即得。应用此引理再乘回基，得到不全为零的解，满足

$$
H=\log\max(1,\max_{\lambda,j}\|a_{\lambda j}\|_\infty)
 \le K_1 D^3 n. \tag{9}
$$

$K_1$ 为绝对常数。取 $c_0$ 足够小使 $K_1 c_0^3\le1$，两种次数选择最终都给出 $H\le DB/100$。

## 6　为什么必有一个非零配对

令 $W_\lambda$ 为实际系数 $a_{\lambda j}$ 的复张成空间，$\ell=\sum\dim W_\lambda$，$r'=\dim\sum C_\lambda W_\lambda$。把所有 $e^{\lambda z} A_{\lambda,i,j}(z)$ 的标量分量张成的函数空间记为 $\mathcal F$，下标 $i,j$ 在这里指单项式坐标。不同频率的指数在多项式上独立，沿实轴正向比较最高频率即可。故 $\dim\mathcal F=\ell$，且 $F$ 的标量分量张成维数 $r'$ 的子空间，因为一个常系数线性泛函消去 $F$ 当且仅当它消去每一个 $C_\lambda W_\lambda$。尤其
$\ell/r'\le\rho,\ \ell\le \rho r$。

从原标量分量中选基。其 Wronskian 抽去各列指数后是次数至多 $\ell n$ 的非零多项式。非零性可将解析函数基换为在零点有不同首阶的基，再对首项用下降阶乘 Vandermonde 行列式。另换基使前 $r'$ 个函数在零点至少消失 $u$ 阶，得到零点的阶至少为 $r'(u-\ell+1)$。因此

$$
r'(u-\ell+1)\le \ell n,\qquad
\ell/r'\ge (1-\eta)\rho-\ell/n>(1-1/(2s))\rho. \tag{10}
$$

最后一步用 $n$ 超过 $D$ 的任意固定次幂。由 (7)，不能所有 $W_\lambda$ 都在 $\ker\mathbf P$ 中。因此

$$
G(z)=\sum_{\lambda=0}^D t^{-\lambda}e^{\lambda z}\mathbf P A_\lambda(z)
$$

不是零函数。这里没有使用 (9) 中巨大高度的多项式在 $(p,q)$ 处线性无关之类的假设。

由于 $m\ne0$，同一 Wronskian 在 $m$ 处的阶 $h_m$ 至多为

$$
\ell n-r'(u-\ell+1)
 \le \ell\eta n+\ell^2/\rho
 \le \rho n/100+\rho r^2 .
$$

故 $h_m+\ell-1\le V$。将行列式求 $h_m$ 次导数，在 $m$ 点必有一个导数行指标不超过 $h_m+\ell-1$ 的行列式非零。于是某个 $0\le v\le V$ 满足 $G^{(v)}(m)\ne0$。另一方面，对每个这样的 $v$，

$$
I_v=n!G^{(v)}(m)=n!\sum_\lambda\mathbf P(\partial+\lambda)^v A_\lambda(m)
 \in\mathbb Z . \tag{11}
$$

关键是 $t=e^m$，且 $p,q,m$ 都是整数。

## 7　配对上界与常数

对 $0\le v\le V$，将 (3) 代入 (11) 得

$$
I_v=n!(w^h t^k)_{h,k}F^{(v)}(m)
 +O\big(b^{-D+o(1)} n!\exp(H+m+Dm)(D+1)^{v+O(1)}\big). \tag{12}
$$

展开时 $t^\lambda$ 只乘一次。这里利用 $\|(\partial+\lambda)^v A_\lambda(m)\|_\infty\le e^{H+m}(D+1)^v$。$n\log n\le DB/100$，$v\log(D+1)=O(D n\log(D+1))=o(DB)$，$Dm=o(B)$。故误差趋于零。

定义 $u_v=u-v$，则 $u_v\ge D n/120\ge D^2 B/(24000 S)$。由 (8)，$F$ 的任意标量分量 $f$ 满足 $|f^{(j)}(0)|\le e^{H+D^{O(1)}}(D+1)^j$，且前 $u$ 项为零。当 $u_v\ge2(D+1)m$ 时，其 Taylor 尾项给出

$$
|f^{(v)}(m)|\le2 e^{H+D^{O(1)}}(D+1)^v
 \left(\frac{e(D+1)m}{u_v}\right)^{u_v}. \tag{13}
$$

事实上，首个非零候选项以后的逐项上界之比至多 $1/2$。由于 $u_v/(e(D+1)m)\ge n/(700m)$，对充分大的 $b$ 有

$$
\log\frac{u_v}{e(D+1)m}
\ge
\begin{cases}
S/3,&m\le B^{1/2},\\
(C/2)S^{2/3},&m>B^{1/2}.
\end{cases}
$$

第二行只用 $\log(B/m)\ge C S^{2/3}$ 及 $\log S=o(S^{2/3})$。两行均满足 (13) 的前提。取 $D_0=2\,000\,000$，再取 $C$ 使 $c_0 C\ge2\,000\,000$。在第一种情形，(13) 的负对数贡献至少为 $D^2 B/72000$。在第二种情形，因 $D\ge(c_0/2) S^{1/3}$，该贡献至少为 $(c_0 C/96000) DB$。两者均超过 $10DB$。先固定这些常数，再让 $b$ 充分大以使 $D_*\ge D_0$。

(12) 主项中 $\max|w^h t^k|\le e^{DB+o(B)}$，其余正对数代价总计至多 $2DB/100+o(DB)$。因此每个 $I_v$ 的绝对值都小于 1，与 (11) 中至少一项为非零整数矛盾。这完成了 (1) 的纸面证明。取如此大的 $D_0$ 只是为简化不等式，所得阈值不适合计算枚举。

## 8　大总和的一项推论与剩余问题

**固定左端的间距。** 保持 $x$ 相同，取两组不相交解，其第一段右端 $b_1<b_2$ 充分大。记 $B_i=\log b_i$，$S_i=\log B_i$。则

$$
B_2-B_1\ge \tfrac12 B_2\exp(-C S_2^{2/3}). \tag{14}
$$

若 $B_1<B_2/2$ 则显然。否则，两个右段和之和至多 $2\exp(-(S_1-1)B_1)$，最终小于 $b_2^{-2D_*(b_2)}$。两式相减消去 $H_x$，使 $H_{b_2}-H_{b_1}$ 距离整数 $m_2-m_1$ 不超过这个量。因 $H_{b_2}-H_{b_1}\ge1/b_2$，该整数为正。应用 (1)，它必超过 $B_2\exp(-C S_2^{2/3})$。再用 $H_{b_2}-H_{b_1}\le B_2-B_1$ 得 (14)。

给定 $(x,b)$，右段和在 $(0,1)$，整数总和唯一。由 [Erdős–Niven 1946 年定理 2](https://www.renyi.hu/~p_erdos/1946-10.pdf#page=2)，相等的连续区间调和和唯一确定区间。于是 (14) 给出对任意固定 $x$ 一致的计数界

$$
\#\{(b,c,d): b\le X,\ H_b-H_x+H_d-H_{c-1}\in\mathbb Z,\ x<b<c\le d\}
  \ll \exp\!\big(O((\log\log X)^{2/3})\big).
$$

事实上相邻的 $\log B_i$ 间隔至少为 $\tfrac12\exp(-C(\log\log X)^{2/3})$，总长度至多 $\log\log X+O(1)$。这对 $x=0$ 也适用，仍允许无穷稀疏的序列。

### 同一末端 $b$，允许右段长度增长

记 $f(b)=B\exp(-C S^{2/3})$。在同一个充分大的 $b$ 上，把所有 $x,m,c,d$ 都算入，只限制 $h=d-c+1\le U$，将此数目记作 $R_b(U)$。则

$$
R_b(U)\le 2+
\max\left(0,\left\lceil
\frac{3(\log(10U)+1-f(b))}{f(b)}
\right\rceil\right),\qquad 1\le U\le\sqrt b . \tag{15}
$$

特别地，$U\le e^{f(b)}/30$ 时至多两解，$U\le e^{A f(b)}$ 时对每个固定 $A>0$ 至多 $O_A(1)$ 解。这个结论沿用本地 P2 稿中以公分母控制小 $x$ 的思路，再对较大 $x$ 用 (1) 区分总和。

第 1 节的半带素数都必须整除右段分母的乘积，故
$h\log d\ge(1/2+o(1))b$。于是 $c\ge d/2$ 且 $\delta\le 2U/d<\exp(-b/(3U))$。令 $Y=b/(10U)$。

* 若 $x\le Y$，任意两解的右段和之差乘 $M_{\lfloor Y\rfloor}$ 是整数，由 $\log M_{\lfloor Y\rfloor}\sim Y$ 可知其绝对值小于 1。故右段和相同，右段唯一。两起点参数间的调和差是整数。连续段内有唯一一项具有最大的 2 进赋值，若该赋值为正，既约分母为偶数。若为零，整段只能是一个奇数，只有分母 1 可行。所以至多两个起点参数，双计只能是 $0,1$。
* 若 $x>Y$，由 (1) 和积分比较有 $f(b)<m\le \log(b/x)+\delta\le \log(10U)+1$。同一 $x$ 至多一解。取两个不同参数 $u<v$，两式相减使 $H_v-H_u$ 距整数 $m_u-m_v$ 至多 $\exp(-b/(3U))$，小于 $v^{-2D_*(v)}$。因 $H_v-H_u\ge 1/v$，该整数为正。故 (1) 给出 $m_u-m_v> f(v)\ge f(b)/3$。最后一步由 $\log v\ge B/2-\log10$ 和 $v\le b$ 得到。所处区间为空时该组无解，否则用区间长度除以严格间距并向上取整，得到 (15)。

不限 $U$ 时，固定 $b$ 对两解的 $u<v$ 仍有 $H_v-H_u$ 到整数的误差小于 $v^{-2D_*(v)}$（充分大的 $v$），因为第 1 节给出的 $2b^{1-S}$ 已足够小。因此对正的 $u<v$ 有 $\log(v/u)\ge f(v)/2$。沿用 (14) 后的求和，总重数至多 $O((1+S)e^{C S^{2/3}})$，这没有达到常数界。

**尚缺的范围。** 重叠情形若并集为 $[a,b]$，则其调和和至少 $1/2$，所以 $a-1\le b e^{-1/2}$。对充分大 $b$，取 $(0.7b,b]$ 中一个奇素数，只能出现一次或两次且无法消去。因此全题余下的无穷风险在不相交、$m>B\exp(-C S^{2/3})$ 的部分。即使仅看 $x=0$、$c=d$，大解也要求 $\lceil H_b\rceil-H_b=1/\operatorname{den}(H_b)$。由半带素数，右边至多为 $\exp(-(1/2+o(1))b)$。这里 $\operatorname{den}$ 指既约分母。

当前参数下 $n/m\to0$ 若 $m\asymp B$，而 $u\le(D+1)n$，所以 (13) 的前提不成立。此外 $x=0$ 时根本不能使用 $g(q)$。若能另证对所有 $0\le x<b/2$、上述剩余整数 $m$ 有 $|H_b-H_x-m|>b^{1-S}$（充分大 $b$），则仅用第 1 节即可推出全题有限性。这是一个充分条件。仓库 R1 的更强右段估计还允许放宽该条件。给定固定 $x$ 的 (14) 不能替代逐点排除。

## 9　与本地记录和附件的衔接

- 固定 $x,b$ 两类重数的计数方法可对照本机 E288_Codex 目录的 [A/B/C 稿 §5](D:/AI_Workspace/E288_Codex/E288_Codex_independent_A_B_C_20261217.md) 和 [P2 稿 §5](D:/AI_Workspace/E288_Codex/E288_P2_three_point_all_L_20261217.md)。这些稿件引用了公开稿的 $6/7$ 范围。该目录中 P2-B §1.2 已有共享右段的三点幂次收缩，因此未把它列作本次进展。
- 仓库中 [R1 研究稿](preprint.md) §S 使用整数矩和素数平方同余，得到更强的 $\log c\gg B^2/S$。第 1 节改用直接的 Vandermonde 子式，把必要输入完整重写。R1 的文件在本机原有的未跟踪目录中。
- v7.2 §2.1、v7.5 §5.1 和 v7.6 §6.1 使用的 $\log c\gg b^{2/3}(\log b)^{1/3}$ 不能由所引 [Shorey–Tijdeman 综述 §3.2](https://arxiv.org/pdf/1612.05438#page=3) 的 Sander 界直接推出。该结果的上端条件是 $\log c\ll(\log h)^{3/2}/\sqrt{\log\log h}$。例如只看尺度 $h\asymp b/B^3,\ \log c\asymp B^3$，$h\log c\asymp b$ 仍成立，却已在其适用范围外。这仅指出推导缺口，不能据此否定更强下界本身。
- v7.6 §4.2 的二阶矩下界取 $L=2,L'=3$ 即有 $M_2(3)-M_2(2)=5/432<1/64$。对按大小排序的两区间，直接引用上述 1946 年定理即可得到左端度数至多一。相等与模 1 同余是不同的问题。一般 $k$ 固定前 $k-1$ 段只给最后一段的唯一性，未推出任意缺位的最大余度。
- [独立有限检查脚本](../diagnostics/verify_e288_interpolation.py) 用有理数和符号运算核对若干可出错的代数步骤，尤其是 (3)、(4)、(8)、(11)。计算没有覆盖任意次数的量词，不能用作整个渐近命题的形式证书。

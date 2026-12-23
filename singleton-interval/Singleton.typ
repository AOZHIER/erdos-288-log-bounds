#set document(title: "Erdős–Graham 第 288 题 · 单项尾特例的证明", author: ("袁奥", "高祺凯"))
#let ink = rgb("#192f40")
#let accent = rgb("#00665f")
#let soft = rgb("#eef6f4")
#let sans = ("Libertinus Serif", "Microsoft YaHei")
#set page(paper:"a4", margin:(x:22mm, top:24mm, bottom:23mm),
  header: context [
    #set text(font:sans,size:9pt,fill:accent)
    ERDŐS–GRAHAM  /  288 #h(1fr) 数论　·　单项尾特例
    #v(-3pt)
    #line(length:100%,stroke:0.6pt+accent)
  ],
  footer: context [
    #set text(font:sans,size:9pt,fill:ink)
    区间调和和与一个额外倒数 #h(1fr) #counter(page).display("1 / 1",both:true)
  ])
#set text(font:("Libertinus Serif","SimSun"),lang:"zh",size:12pt,fill:ink)
#set par(justify:true,leading:0.87em,spacing:0.86em)
#show math.equation.where(block:true): set block(above:1.00em,below:1.00em)
#show heading: set text(font:sans,fill:accent,weight:"bold",size:16pt)
#let sub(s) = block(above:1.2em,below:0.85em,text(font:sans,size:12pt,fill:accent,weight:"bold",s))
#let panel(body) = block(width:100%,fill:soft,inset:11pt,stroke:(left:2pt+accent),body)
#let tag(s) = text(font:sans,fill:accent,weight:"bold",s)
#let next(s) = {pagebreak();heading(s);v(5pt)}


#text(font:sans,fill:accent,size:11pt)[Erdős–Graham 第 288 题　/　证明详解]
#v(7pt)
#text(font:sans,weight:"bold",size:23pt)[单项尾特例的有限性]
#v(5pt)
#text(size:11pt)[袁奥　高祺凯　#h(1fr) 据 P1 第三版整理　·　2026 年 12 月]
#v(5pt)
#panel[
  #tag[定理]　只有有限多个正整数三元组 $(A,b,c)$ 满足
  $ 1 <= A <= b, quad sum_(j=A)^b 1/j + 1/c in ZZ. $
  额外分母 $c$ 可取任一正整数。若 $A <= c <= b$，两处的 $1/c$ 都要计入。
]
#sub[与原题的对应]
取第二个区间为 $[c,c]$。记 $H_0=0$，$H_n=sum_(j=1)^n 1/j$，令 $x=A-1$。解与满足下式的自然数三元组 $(x,b,c)$ 一一对应，
$ 0 <= x < b, quad c >= 1, quad S(x,b) := H_b-H_x = m-1/c, quad m in ZZ. $
逆变换是 $A=x+1$，包括 $x=0$ 和 $x=b-1$。因左段及额外倒数均为正，整数 $m$ 自动为正。例如 $[2,3]$ 配 $c=6$ 得 $1$，$[2,2]$ 配 $c=2$ 也得 $1$。只要求 $b<c$ 的版本是本定理的直接推论。

#sub[为什么要同时估计距离和分母]
若有解，则 $S=(m c-1)/c$ 已经既约，且 $|S-m|=1/c$。当左段足够长时，大量素数必须进入该分母。素数定理将给出 $c>exp(0.99 b)$。因此只需证明下面的统一估计，另行排除短区间。
#panel[
  #tag[指数分离]　存在 $B$，对所有 $b>=B$、$0<=x<b$ 与 $m in ZZ$，
  $ abs(H_b-H_x-m)>exp(-0.99 b). $
]
#sub[证明路线]
第 1 节给出导致矛盾的整数。第 2 节构造线性型，第 3 至 6 节找出足够大的公因子，第 7、8 节控制系数和正级数。第 9 节把指数分离转化成有限性。全篇对数取自然底，只用到素数定理的渐近形式。

#next[1　把近整数问题化为一个小整数]
为避免反复取整，设
$ a=floor(b/7), quad b=7a+r, quad 0<=r<=6, quad D=op("lcm")(1,2,dots,3a). $
以下只需处理充分大的 $a$，所有估计对七种 $r$ 同时成立。分界点取在 $3a$，因为 $x<=3a$ 时 $D H_x$ 一定是整数。

#sub[需要构造的量]
我们将给出整数 $Q$、有理数 $P$ 和正整数 $G$，使
#panel[
  $ I=Q H_b-P, quad G divides Q, quad D P in G ZZ, quad (1) $
  $ exp(-0.34a)<I<exp(-0.32a), quad abs(Q)<exp(6.55a), $
  $ log D<3.01a, quad log G>2.70a. quad (2) $
]
先假设这些性质已证。取 $x<=3a$ 和任意整数 $m$，令 $delta=H_b-H_x-m$。从 $I$ 中减去 $Q delta$ 正好消去 $H_b$，故
$ J=D/G (I-Q delta) = Q/G dot D(H_x+m) - (D P)/G in ZZ. $
这里必须让 $G$ 整除 $Q$ 本身。若只知 $G divides D Q$，除去 $G$ 后就不能保证余下的因子仍能清掉 $H_x$ 的分母。

#sub[证明 $0<J<1$]
若 $abs(delta)<= exp(-0.99b)$，由 $b>=7a$ 得
$ abs(Q delta)<exp((6.55-7 dot 0.99)a)=exp(-0.38a)<I. $
因此 $J>0$。另一方面，$D/G<exp(0.31a)$，所以
$ J < exp(0.31a)(exp(-0.32a)+exp(-0.38a)) \
  = exp(-0.01a)+exp(-0.07a)<1. $
这与 $J$ 为整数矛盾。上界中最小的指数余量只有 $0.01a$，这也是下文必须把一部分素数重复计入 $G$ 的原因。

#sub[另一区间]
若 $3a<x<b$，把 $1/j$ 与 $[j-1,j]$ 上的 $1/t$ 积分比较，得到
$ 1/b <= S(x,b) <= log(b/x) < 0.9. $
最后一步用 $(7a+6)/(3a+1) -> 7/3$ 及 $log(7/3)<0.9$。此时到任一整数的距离至少为 $min(1/b,0.1)$，充分大时也超过 $exp(-0.99b)$。至此指数分离归结为 (1)、(2)。

#next[2　构造线性型并清除分母]
置 $g=b-6a-1=a+r-1$。对任意 $z$ 和非负整数 $j$，按多项式定义
$ binom(z,j)=(z(z-1) dots (z-j+1))/(j!), quad binom(z,0)=1. $
特别地，$binom(-n,j)=(-1)^j binom(n+j-1,j)$ 对正整数 $n$ 成立。令
$ E(z)=binom(z-1,a) binom(z+b-3a-1,g), quad R(z)=(b! E(z))/(product_(i=0)^b (z+i)). $
第二个二项式的分子恰是从 $z+3a+1$ 到 $z+b-3a-1$ 的连续 $g$ 个因子，消掉了中间的极点。将 $R$ 展成部分分式，
$ R(z)=sum_(i=0)^b C_i/(z+i), quad C_i=(-1)^(i+a) binom(b,i) binom(i+a,a) binom(b-3a-1-i,g). $
确实，将 $(z+i)R(z)$ 代入 $z=-i$，余下的分母为 $(-1)^i i!(b-i)!$。各 $C_i$ 都是整数，且 $3a<i<b-3a$ 时为零。由 $R(z)=O_b(z^(-5a-2))$，令 $z -> infinity$ 考察 $z R(z)$，得 $sum_i C_i=0$。

#sub[先求有限和，再令上限趋于无穷]
记 $L={0,dots,3a}$，$U={b-3a,dots,b}$。令
$ Q=sum_(i in L) C_i, quad P=sum_(i in L) C_i H_i + sum_(i in U) C_i (H_i-H_b). $
对 $k=1,dots,a$ 有 $R(k)=0$，对 $k>a$ 有 $R(k)>0$。而
$ sum_(k=1)^T R(k)=sum_(i=0)^b C_i (H_(T+i)-H_T-H_i). $
其中减去 $H_T$ 用的是 $sum C_i=0$。固定 $b$ 后，$0<=H_(T+i)-H_T<=b/T$，故
$ 0<I:=sum_(k=1)^infinity R(k) = -sum_i C_i H_i = Q H_b-P. $
最后一步用 $sum_(i in U) C_i=-Q$。这里没有将发散的调和级数逐个取极限。

#sub[右端的分母为什么也能由 D 清掉]
左端显然。右端令 $j=b-i<=3a$。比较范德蒙德恒等式
$ binom(b+t,j)=sum_(l=0)^j binom(b,j-l) binom(t,l) $
中 $t$ 的一次项。左边在乘积中逐个选一次 $t$，右边用 $[t] binom(t,l)=(-1)^(l-1)/l$（$l>=1$），得到
$ binom(b,j)(H_b-H_(b-j))=sum_(l=1)^j ((-1)^(l-1))/l binom(b,j-l). $
由于 $C_i$ 已含 $binom(b,i)=binom(b,j)$，且每个 $l$ 都整除 $D$，故 $D P in ZZ$。


#next[3　五组素数与整除目标]
记 $theta(y)=sum_(p<=y) log p$，$psi(y)=sum_(p^k<=y,k>=1) log p$，两式中的 $p$ 都是素数。用素数定理 $theta(y) tilde.op y$。在 $psi(y)-theta(y)$ 中每个 $p<=sqrt(y)$ 至多贡献 $log y$，故 $log D=psi(3a)=3a+o(a)$。

#sub[如何选择公因子]
令 $epsilon=1/10000$。对每行 $(alpha,beta)$ 和每个 $j=0,dots,31$，取
$ a/(j+beta-epsilon)<p<=a/(j+alpha+epsilon). $
等价地，$a=j p+u$，且 $alpha+epsilon<=u/p<beta-epsilon$。记 $s_p$ 为素数 $p$ 被选的次数，$G=product_p p^(s_p)$。第 III 行在第 II 行之内，其余各行互不相交。
#let tab(..args) = table(columns:(0.8fr,1fr,1fr,4.6fr),align:(center,center,center,left),stroke:none,inset:5pt,fill:(x,y)=> if y==0 {rgb("#cce5e1")} else if calc.odd(y) {soft},..args)
#tab([组],[$alpha$],[$beta$],[所需的余数关系],
[I₁],[$1/5$],[$2/7$],[$v>u+e$, $w+e+u>=p-1$],
[I₂],[$2/5$],[$3/7$],[$v>u+e$, $w+e+u>=p-1$],
[II],[$4/7$],[$2/3$],[$v<z<e$, $v<w$],
[III],[$3/5$],[$2/3$],[另有 $N<=z$，$2 ell<N$],
[IV],[$4/5$],[$1$],[$N<=z<e$])
每一区间两端都是 $a$ 的固定正倍数。用 $theta$ 作差，重叠部分计两次，得
$ lim_(a -> infinity) (log G)/a = sum_((alpha,beta)) sum_(j=0)^31 (1/(j+alpha+epsilon)-1/(j+beta-epsilon)) >2.70. $
有限和介于 $2.717923$ 与 $2.717924$ 之间。若只核验所需下界，可将每个差乘 $10^6$ 后向下取整再相加，得到 $2 717 843>2 700 000$。因此 (2) 的两项对数估计成立。

#sub[表中记号与检验]
充分大时所有入选素数都满足 $p>10^6$ 和 $p^2>b+a$，因为 $p>a/32$。令 $e,w,z,v$ 分别为 $g,3a,b-3a-1,b$ 模 $p$ 的最小非负余数，$N=p-1-u$。有 $e=u+r-1$，$z=(w+e) mod p$。在 I₁、I₂ 中分别取 $k=1,2$，则
$ v=7u+r-k p, quad w=3u-(k-1)p. $
故 $v-u-e=5u+1-k p>0$，$w+e+u=5u-(k-1)p+r-1>=p-1$。在 II 中，
$ v=7u+r-4p, quad w=3u-p, quad z=4u+r-1-2p. $
故 $z-v=e-1-z=2p-3u-1=:ell$。在 III 中 $5u>3p$，从而 $z>=N$ 且 $2 ell<N$。在 IV 中 $z=4u+r-1-3p$，用 $5u>4p$ 和 $u<p$ 即得表中关系。以上各式的取整均留有 $epsilon p>100$ 的余量，足以吸收 $r$ 的偏移。

#next[4　按素数分块与一次整除]
固定一个入选素数 $p$。写 $i=h p+y$，$0<=y<p$。令 $B_h$ 为 $[0,b]$ 中商为 $h$ 的整数所成的块，$B_h^(-) = B_h ∩ L$，$B_h^(+) = B_h ∩ U$。最后一块只到 $y=v$。我们要证明
#panel[
$ p^(s_p-1) divides C_i quad (0<=i<=b), quad
  sum_(i in B_h^(-)) C_i equiv sum_(i in B_h^(+)) C_i equiv 0 quad (mod p^(s_p)). quad (3) $
]
因两端之间的 $C_i$ 全为零，每块只需证整块与左部的和消失，右部可相减求得。对所有左部求和就有 $G divides Q$。

#sub[低位数字能排除哪些项]
对整数 $M$、$l>=0$ 和 $0<=s,d<p$，有
$ binom(M p+s,l p+d) equiv binom(M,l) binom(s,d) quad (mod p). quad (4) $
在形式幂级数中，$(1+X)^p equiv 1+X^p$，因为中间系数全被 $p$ 整除。两边常数项为 1，故可以取负整数次幂。升至 $M$ 次，乘 $(1+X)^s$ 后比较 $X^(l p+d)$ 的系数即得 (4)。这也解释了负上指标为何可用同一公式。

依次考察 $C_i$ 的三个二项式。模 $p$ 非零必须有
$ y<=v, quad y<=N=p-1-u, quad (z-y) mod p >= e. quad (5) $
第二条是因为 $u+y>=p$ 时低位变为 $u+y-p<u$。在 II 中，$y<=v<z<e$ 使第三条失败。在 IV 中，$y<=N<=z<e$ 也如此。因此两组都逐项被 $p$ 整除。III 所需的第二个因子留到下一节。

#sub[在 I₁、I₂ 中让整块相消]
只看 $y<=min(v,N)$。写 $b-3a-1=q p+z$。若 $w+e<p$，则 $z=w+e>=N$，末项的高位固定为 $q-h$，低位 $z-y>=e$ 要求 $y<=w$。若 $w+e>=p$，则 $z=w+e-p<e$。此时 $y<=z$ 的项为零模 $p$，$y>z$ 时借位，得固定高位 $q-h-1$ 和低位 $p+z-y$，仍须 $y<=w$。

两种情形的低位因子均可写为 $binom(z-y,e)$，因为 $e!$ 在模 $p$ 下可逆。又 $y>N$ 时 $binom(u+y,u)$ 自动为零模 $p$。故整块和模 $p$ 是一个与 $y$ 无关的常数乘
$ sum_(y=0)^v (-1)^y binom(v,y) binom(u+y,u) binom(z-y,e) =0. $
后两项乘积是次数 $<=u+e<v$ 的多项式。令 $Delta f(y)=f(y+1)-f(y)$，则上式等于 $(-1)^v Delta^v f(0)$，其中 $f$ 是该乘积。非恒定多项式经一次差分降一次，常数经差分得零，故和为零。末块恰含 $0<=y<=v$，而切在 $3a$ 的块只去掉 $y>w$ 的零项，故 (3) 在这两组成立。

#next[5　重叠区间为何多出一个素因子]
在 III 中，$s_p=2$。已知每个 $C_i$ 有一个因子 $p$。现在证明各块除以 $p$ 后仍能相消。若直接使用 (4)，这一层信息就会丢失。

#sub[保留模平方展开的一次项]
若 $0<=s<e<p$，则对任意整数 $M$ 与非负整数 $j$，
$ 1/p binom(M p+s,j p+e) equiv
 M binom(M-1,j) ((-1)^(e-1-s) s! (e-1-s)!)/(e!) quad (mod p). quad (6) $
本段暂记 $A=1+X^p$，$F=((1+X)^p-A)/p$。这是整系数多项式，次数为 $p-1$。在模 $p^2$ 的形式幂级数环内，
$ (1+X)^(M p+s) equiv (1+X)^s (A^M+p M A^(M-1) F). $
这是把 $(1+p F/A)^M$ 展开到一次项，$A$ 可逆，所以 $M<0$ 也成立。第一项不可能给出低位 $e>s$。因 $deg((1+X)^s F)<p+e$，第二项只需从 $(1+X)^s F$ 中取 $X^e$。其系数为 $binom(p+s,e)/p$。分子从 $p+s$ 降至 $p+s-e+1$，去掉唯一的 $p$ 后，模 $p$ 恰剩 $s!(-1)^(e-1-s)(e-1-s)!$。这就证明了 (6)。

#sub[把剩下的阶乘还原为差分]
此时 $v<z<e$，$N<=z$。若 $y<=z$，末二项式已含 $p$，再违反 (5) 的前两条中任一条就有 $p^2$。若 $y>z$，前两条同时失败。故只看 $y<=min(v,N)$。

对末项用 (6)，其中 $M=q-h$，$s=z-y$，且 $g=j p+e$。前两项用 (4)。符号 $(-1)^y$ 与 $(-1)^(e-1-z+y)$ 抵消了对 $y$ 的依赖，故整块和除以 $p$ 后模 $p$ 是常数乘
$ sum_(y=0)^min(v,N) binom(v,y) binom(u+y,u) (z-y)! (e-1-z+y)!. $
用 $ell=z-v=e-1-z$，将阶乘展开得到
$ binom(v,y)(z-y)!(ell+y)! = v!(ell !)^2 binom(z-y,ell) binom(ell+y,ell). $
又 $binom(u+y,u)=(-1)^y binom(-1-u,y) equiv (-1)^y binom(N,y)$。若 $v<N$，在 $v<y<=N$ 上有 $0<=z-y<ell$，故可以补零至 $N$。若 $N<=v$ 则无需补项。剩下的和为
$ sum_(y=0)^N (-1)^y binom(N,y) binom(z-y,ell) binom(ell+y,ell) =0, $
因为 $2 ell<N$。所有可能贡献的项都满足 $y<=v<w$，所以末块和左端截断均不影响消失。相减得右部结论，至此 (3) 全部成立。

#next[6　公因子如何穿过调和数的分母]
现在已有 $G divides Q$ 和 $D P in ZZ$。还须逐素数检查 $p^(s_p) divides D P$。下文对分母与 $p$ 互素的有理数取模，即把分母换成它的模逆元。若分母含 $p$，先消除该因子。

#sub[情形一　$p<=3a$]
由 $p^2>b$ 知 $D$ 恰含一个 $p$。若 $i in B_h$，则
$ p H_i = H_h + sum_(1<=k<=i, p divides.not k) p/k equiv H_h quad (mod p). $
这是把 $p,2p,dots,h p$ 的贡献单列出来，$h<p$ 保证 $H_h$ 可以取模。置 $t=floor(b/p)$。因每个 $C_i$ 均含 $p^(s_p-1)$，上式误差乘 $C_i$ 后被 $p^(s_p)$ 整除，故
$ p P equiv sum_h ( H_h sum_(i in B_h^(-)) C_i +
  (H_h-H_t) sum_(i in B_h^(+)) C_i ) equiv 0 quad (mod p^(s_p)). $
末步正是 (3)。乘整数 $D/p$ 就有 $p^(s_p) divides D P$。

#sub[情形二　$p>3a$]
这时 $j=0$ 且 $a/p<1/3$，只有 I₁ 可能，故 $s_p=1$。由端点余量得 $b/2<p<5a$。写 $b=p+v$，则 $v<p$ 且 $v<b-3a$。对 $0<=y<=v$，因 $a,g<p$，有 $E(-p-y) equiv E(-y)$。再用 (4) 和 $p$ 为奇数，得到
$ C_(p+y) equiv - C_y quad (mod p). $
为使用这组配对，需要核对左右两段与两个整块之间多出或缺少的项。

#tag[左段]　若 $v<i<=3a$，则 $p divides binom(b,i)$，且 $H_i$ 分母不含 $p$。反之，若 $3a<i<=v$，则 $C_i=0$。因此左段可改为 $0<=y<=v$。

#tag[右段]　若 $b-3a<=i<p$，则 $i>v$，且 $p<5a+r<=i+a<p+a$。于是 $binom(b,i)$ 与 $binom(i+a,a)$ 各含一个 $p$。而 $H_i-H_b$ 至多损失一个 $p$，乘积仍为零模 $p$。若补入 $p<=i<b-3a$，其 $C_i=0$。

剩余项中 $H_(p+y)-H_b=-sum_(k=y+1)^v 1/(p+k) equiv H_y-H_v$，已无 $1/p$。故
$ P equiv sum_(y=0)^v C_y H_y - sum_(y=0)^v C_y(H_y-H_v)
   = H_v sum_(y=0)^v C_y equiv 0 quad (mod p). $
最后一和与 $B_0$ 的整块和同余，因为 $v<y<p$ 时 $p divides binom(b,y)$。至此两种情形均已证明，合起来即 $G divides D P$，完成 (1)。

#next[7　把交错系数和改写成正项和]
直接估计 $sum_(i in L) abs(C_i)$ 会丢失符号相消的效果。以下先在整数中化简 $Q$，再估计各项。置 $m=3a$，故 $b=2m+g+1$。在 $0<=i<=m$ 时，
$ (-1)^(i+a) binom(b-3a-1-i,g)
  =(-1)^(m-i) binom(g+m-i,m-i)=binom(-g-1,m-i). $
首个等号用了 $i+a$ 与 $m-i$ 同奇偶。再将
$ binom(i+a,a)=sum_(l=0)^a binom(a,l) binom(i,l), quad
 binom(b,i) binom(i,l)=binom(b,l) binom(b-l,i-l) $
代入 $Q$。第二式只用于 $l<=i$，其余项为零。交换求和顺序，对固定的 $l$，余下的卷积为
$ sum_(i=l)^m binom(b-l,i-l) binom(-g-1,m-i)
 = binom(b-l-g-1,m-l)= binom(6a-l,3a). $
这一步只需比较 $(1+X)^(b-l)(1+X)^(-g-1)$ 中 $X^(m-l)$ 的系数。由此得到
#panel[
$ Q=sum_(l=0)^a binom(a,l) binom(b,l) binom(6a-l,3a). quad (7) $
]
#sub[三组固定权重]
若 $exp(-u)+exp(-v)<=1$，由二项展开中任一项不超过总和，
$ log binom(n,k)<= u k + v(n-k) quad (0<=k<=n). $
对 (7) 的三个因子依次选取
$ (u,v)=(0.2563,1.4877), quad (2.2022,0.1174), quad (0.5552,0.8537). $
这些十进制数均视为精确有理数。检验时令 $T(x)=sum_(i=0)^12 x^i/i!$。对每一对直接通分可得 $1/T(u)+1/T(v)<1$，而 $exp(-x)<=1/T(x)$ 对 $x>=0$ 成立。

将三个对数上界相加，得到第 $l$ 项的对数至多为
$ 0.2563l+1.4877(a-l)+2.2022l+0.1174(b-l) \
  +0.5552 dot 3a+0.8537(3a-l)
  =6.5362a-0.0003l+0.1174r. $
因 $r<=6$，充分大时每项均小于 $exp(6.54a)$。共 $a+1$ 项，而 $log(a+1)=o(a)$，故 $0<Q<exp(6.55a)$。整个估计只用到两次范德蒙德卷积和二项式定理。


#next[8　用一个峰值控制整个正级数]
把 $R(n+1)$ 中的连续乘积写成阶乘，定义
$ M_n=(n+b) (binom(n,a) binom(n+b-3a,g))/binom(n+b,b), quad
  R(n+1)=M_n/((n+b)(n+b+1)). $
权重的用处是 $1/(n+b)-1/(n+b+1)=1/((n+b)(n+b+1))$。因此对任一 $k>=a$，
$ M_k/((k+b)(k+b+1)) <= I <= (max_n M_n)/b. quad (8) $
下面同时证明最大值存在并估计它。

#sub[峰值的位置]
$n<a$ 时 $M_n=0$。在 $n>=a$ 时，令 $t=n+1$，将相邻两项的阶乘约去得到
$ M_(n+1)/M_n=(t^2(t+b-3a))/((t-a)(t+3a+1)(t+b-1)). $
分子减分母等于
$ -5a t^2-(11a^2+2a r+4a+r-1)t+21a^3+(3r+4)a^2+(r-1)a. $
这是 $t>=0$ 上的严格递减函数。令 $t=a s$ 并除以 $a^3$，固定 $s$ 时趋于 $21-11s-5s^2$。在 $1.22591$ 与 $1.2261$ 处极限分别为正、负。因此充分大时峰值必在 $1.2259<=n/a<=1.2261$ 内。左端多留的 $0.00001a$ 足以容纳一步取整。

#sub[在峰值附近估计大小]
写 $f(u)=u log u$。由 $log(n!)=n log n-n+O(log(n+2))$（用积分夹住 $sum log j$ 即得），在上述小区间内有一致估计
$ log M_n=a F(n/a)+O(log a), $
$ F(s)=f(7)+2f(s)-f(s-1)-f(s+3)+f(s+4)-f(s+7). $
具体地，$log binom(u a+O(1),v a+O(1))$ 的主项是 $a(f(u)-f(v)-f(u-v))$。对三个二项式依次取 $(u,v)=(s,1),(s+4,1),(s+7,7)$，前两项相加再减第三项即得上式。有限平移和前因子只贡献 $O(log a)$。

有 $-0.327 < F(1.226) < -0.326$。可对每个对数取 $y=(u-1)/(u+1)$，用
$ abs(log u-2 sum_(j=0)^59 y^(2j+1)/(2j+1)) <= (2abs(y)^121)/(121(1-y^2)) $
通分核算。此界来自几何级数积分。又 $F'$ 中六项对数的真数均落在 $[1/5,9]$ 内，故 $abs(F')<24$。由中值定理，全区间上 $-0.3294 < F < -0.3236$。取 $k=floor(1.226a)$，因 (8) 中分母的对数均为 $O(log a)$，故 $exp(-0.34a)<I<exp(-0.32a)$。至此 (2) 和指数分离均已证明。

#next[9　由指数分离推出有限性]
设 $S=H_b-H_x=m-1/c$。只需证明 $b$ 充分大时无解。

#sub[长区间　$x<=3a$]
对 $b/200<p<=b$ 的每个素数，记 $l=floor(x/p)$、$k=floor(b/p)$。若 $p>b/2$，则 $p>x$。若 $p<=b/2$，则 $k p>b-p>=b/2>x$。所以 $0<=l<k<=200$。如同第 6 节，只保留 $p$ 的倍数，得
$ p S equiv H_k-H_l quad (mod p). $
这里 $b$ 充分大，故 $p^2>b$。所有可能的 $H_k-H_l$ 组成固定的有限正有理数表，取 $b$ 大到 $b/200$ 超过表中每个既约分子和分母，右边就不为零模 $p$。若 $S$ 的既约分母不含 $p$，左边必为零，矛盾。

于是这些素数都整除 $c$。素数定理给出
$ log c>=theta(b)-theta(b/200)=(199/200+o(1))b>0.99b. $
故 $abs(S-m)=1/c<exp(-0.99b)$，这与指数分离矛盾。

#sub[短区间　$3a<x<b$]
由第 1 节 $0<S<0.9$。若 $c=1$，则 $S$ 为整数，矛盾。若 $c>=2$，则 $0<m<1.4$，只能有 $m=1$。因此 $S>=1/2$ 且 $1/c=1-S>0.1$，从而 $c<=9$。

现在只需观察分母中的 2。令 $d=max_(x<j<=b) v_2(j)$，其中 $v_2(j)$ 是 $j$ 的素因子 2 的指数。区间中恰有一个 $2^d$ 的倍数，因为两个不同的奇倍数之间一定有偶倍数。乘以 $2^d$ 后，该项是奇数的倒数，其余各项约分后均为偶数除以奇数。通分可见 $2^d S$ 约分后分子和分母都为奇数，因而 $2^d divides c$。区间中没有 $2^(d+1)$ 的倍数，长度必满足
$ b-x<2^(d+1)<=2c<=18. $
于是 $S<18/(b-17)$，充分大时小于 $1/2$，再得矛盾。

#panel[
  #tag[结论]　所有解的 $b$ 有界，故 $(x,b)$ 只有有限种。每对对应的 $m$ 落在 $(S,S+1]$ 内，至多一个，且 $c=1/(m-S)$ 随之唯一确定。由 $A=x+1$，原题单项尾特例得证。#h(1fr) $square$
]
本证明未计算最后一解。若第二段也允许任意长度，既约分母很大并不迫使这段和很小，等式 $abs(S-m)=1/c$ 这一步便不再适用。

#sub[出处与核验范围]
#set text(size:10pt)
题面见 Erdős 与 Graham（1980 年，第 34 页）及 #link("https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/288.lean")[#text(fill:accent)[Formal Conjectures 第 288 题]] 的单项变体。本文据袁奥、高祺凯的 P1 第三版及 Lean 源码整理。近整数分离的思路和素数区间密度的处理受高祺凯的反集中与分母分布工作启发。

Lean 已核对闭区间命题及解集双射。第 8 节用阶乘渐近式缩写峰值估计，第 9 节用最高 2 进赋值说明二进下降。中文推导经 AI 辅助整理，文字本身未经逐行形式化。

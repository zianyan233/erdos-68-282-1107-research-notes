# BA2　按实际幅度分配返回权：任意稀疏表与临界例外

**研究证明稿**。采用 [BA1](CongruentPairs.md) 的带逐对同余的错位矩、[T](Tubes.md) 及 [R4](Spectrum.md) §2 的管估计与主弧、[R5](HostileTail.md) 的 r 长根主弧。外部依赖包括 [BP](https://hexagonmath.org/pdf/2612.02325v1#page=3) 及其所用截断 Vojta (V)、[DW-F](https://hexagonmath.org/pdf/2612.02186v2#page=2)、[Han–Li](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2020/0027/0002/MRL-2020-0027-0002-a003.pdf#page=3)、[Davidson–Wooley 的临界矩及几何输入](https://hexagonmath.org/pdf/2612.01182v2#page=1)，未在本地独立重证这些预印本。本结论**不要求 R4 的稀疏表模素数幂高阶均匀性**，也不据此声称该均匀性本身成立。

## 一　结果

固定 $r\ge3$。用 $X=P^r$。参数和隐常数中允许固定 r。

1. **原项数、任意稀疏尾表。** 给定任意固定 $\theta>0$。任取 $A\subset[0,X/4]\cap\mathbb Z$，$|A|\ge X^\theta$，不作任何分布或结构假设，存在 $\omega=\omega(r,\theta)>0$，使除了 $O(X^{1-\omega})$ 个 $n\in[X/2,X]$ 之外，
\[
                n=c_1x_1^r+\cdots+c_rx_r^r+a,\qquad a\in A,\quad x_i\asymp P.       \tag{7}
\]
系数在 [R5 §1](HostileTail.md) 的固定有限正 r-full 菜单中选，r=3 仅用 $(1,1,16)$。若 A 中各项为原文 r-full，即为原项数的表示，可以重复。甚至有 $\gg_\zeta |A| X^{-\zeta}$ 个有序解（$\zeta>0$ 任意）。若 r=3 只许三个长纯立方，对每个 n 的模 9 类，仅需 $n-a\not\equiv4,5\bmod9$ 的 a 至少有 $X^\theta$ 个。
2. **临界 2r 项的例外。** 取 [R4 §1](Spectrum.md) 的 $2r$ 项系数表，根限于正的适当固定宽盒内。例外整数个数
\[
             \#\{1\le n\le X:\text{没有这种 }2r\text{ 项表示}\}
                     \ll_{r,\epsilon} X^\epsilon\qquad(\epsilon>0).         \tag{8}
\]
特别是**六个正立方**，以及一般的 $2r$ 个正 r-full 数。这里可在每个二进尺度上选择相同相对宽度的盒，若不要求长根则自动成立。每个整数能否用正立方表示本身不随 $\epsilon$ 改变：固定覆盖权支撑的盒时可取宽范围 $0<x_i\le C_r P$，或把乘积权重新归一化成固定盒（末根用适配前面因子的正权，见下文）。
3. 两个量词不要对换。第一条是**任给一张表，再对 n 几乎处处**，并非先选 n 再挑表。第二条既不是逐点，又多了 $r-1$ 项。特别地，这没有解决 #1107。

## 二　任意稀疏概率的谱引理

令 $\mu$ 为任意整数概率，支撑在 $[-P^C,P^C]$，$\max\mu\le P^{-\nu}$，$C,\nu>0$ 固定。写 $K(\alpha)=\sum_n\mu(n)e(n\alpha)$。在 r 个长和中分解第一个根，如 [R4 §2](Spectrum.md)，取小固定 $\xi>0$，
\[
 D=P^\xi,\quad Q=P/D,\quad\mathcal D=\{p\text{ 素数}:D\le p\le2D\},\quad
 F(\alpha)=(\log D)\sum_{p\in\mathcal D} f_Q(p^r\alpha).
\]
其余根 $G=f_2,f_3,\ldots,f_r$ 不分解。用 $d\lambda=\mathbf1_{\mathfrak m}P^{-r}|F G f_3\cdots f_r|^2d\alpha$。选 $\xi<1/4$，$2r^2\xi<\nu$，$2r\xi<\kappa_0$（BA1）。再按 R4 §2 选管参数 $\gamma<r\xi/4$, $A>2C+3r+5$，得到 $\lambda(\mathbb T)\ll P^\epsilon$ 和
\[
              \sup_{1\le l\le P^A,\ v\in\mathbb T}
                  \lambda\{\|l\alpha-v\|\le P^{-\gamma}\}\ll P^{-\eta}.      \tag{9}
\]
从而对非零整数 $|l|\le 2P^C$ 有
\[
     \int \left|D^{-1}\sum_{D\le d\le2D} e(l d^r\alpha)\right|
       d\lambda(\alpha)\ll P^{-\rho}                                        \tag{10}
\]
某 $\rho>0$，同 R4 (6) 之前：Weyl 逆定理给 $\|s l\alpha\|\le P^{v_0}/D^r,\ 1\le s\le P^{v_0}$，或该相位和有幂节省。取 $v_0$ 远小于 $\eta,r\xi$，对管取并。下文将对**非负实函数**才把素数平均放宽到全部整数。每个和都有 (K) 的 $2r$ 次矩上界 $\ll P^{r+\epsilon}$，短和为 $\ll Q^r P^\epsilon$；权至多 $P^{o(1)}$。这里 $\epsilon$ 可在正的节省指数确定后任意缩小。

目标是
\[
                         \int |K|^2d\lambda\ll P^{-\omega_0}                \tag{11}
\]
某 $\omega_0>0$，不另置其他输入条件。这个版本只需对频率本身用 (11)，无须先套用任何逆加法定理。

### 2.1　相位分组和真正的高重数估计

取小的 $u>0$，$S=\{\alpha:|K(\alpha)|\ge P^{-u}\}$。对 $p\in\mathcal D$ 记 $q=p^r,\ \mu_b=\sum_{n\equiv b(q)}\mu(n)$，略去质量为零的 b，置
\[
  W_p(\alpha)=\sum_b\frac1{\mu_b}
               \left|\sum_{n\equiv b(q)}\mu(n)e(n\alpha)\right|^2
             =w_p(q\alpha).
\]
由 Schwarz，$W_p\ge |K|^2$。$w_p$ 是非负三角多项式，傅里叶系数非负、系数和 1、常数项 $\le qP^{-\nu}$，频率大小 $\le 2P^C/q$。特别它不支付未归一化正交会造成的 $q\sum\mu_b^2$。

令 $G_p$ 是 G 中仅保留 $p\nmid x$ 的和，
\[
                 Y_p(\alpha)=q^{-1}\sum_{j=0}^{q-1}|G_p(\alpha+j/q)|^2 .
\]
大 P 时 p 不整除 G 中固定的正系数 $c_2$。展开后只剩 $x^r\equiv y^r\bmod q$ 的对。因此 $Y_p^r$ 的任意**非零**傅里叶系数为 $O(P^{r+\epsilon}q^{1-r})$，即 BA1（先去固定 $c_2$，不是倍数则为零）。零频用 Jensen 和 (K)，$\int Y_p^r\ll P^{r+\epsilon}$。于是
\[
       \int W_pY_p^r\ll P^{r+\epsilon}(q^{1-r}+qP^{-\nu})
                              \ll P^{r+\epsilon}q^{1-r}.                    \tag{12}
\]
最后一步用 $q^r\ll P^{r^2\xi}< P^\nu$。这一步是条件合模的错位矩，不能用普通 $2r$ 次矩替换。

从 S 同时去掉 $G=0$ 及任何一个 p 满足 $|G-G_p|\ge|G|/2$ 的点，余者记为 $S'$。去掉的点在 $\lambda$ 下总质量 $\ll D^{-(r-1)/r}P^\epsilon$：因为 $G-G_p$ 是根为 p 的倍数的和，$2r$ 矩 $\ll (P/p)^r P^\epsilon$。先对 G 的 $2r$ 矩取并，再和其余因子用 Hölder，**不在 Hölder 后再求 p 之和**。

对 $\alpha\in S'$ 置
\[
                  m_p(\alpha)=qY_p(\alpha)/|G(\alpha)|^2\ge1/4 .
\]
这是幅度加权的返回重数，完全不必使它在同一纤维恒定。两件事同时成立：
\[
 \begin{aligned}
 &\sum_{\alpha\in S':q\alpha=\beta}m_p(\alpha)^{-1}
      \le4\mathbf1_{\{\exists\,\alpha\in S:q\alpha=\beta\}},\\
 &\int_{S'} |G|^{2r}m_p^{r-1}
     \le4q^{r-1}P^{2u}\int W_pY_p^r\ll P^{r+2u+\epsilon}.                     \tag{13}
 \end{aligned}
\]
第一式来自 $|G|^2\le4|G_p|^2$；第二式同样先作该代换，利用 $W_p,Y_p$ 都以 $1/q$ 为周期，把 $|G_p|^2$ 沿同一纤维平均。若 $\beta$ 无原像，第一式左边是空和，不除零。再以所有长和的 $2r$ 矩作 Hölder 得
\[
           \int_{S'}m_p^{(r-1)/r}\,d\lambda\ll P^{2u/r+\epsilon}.             \tag{14}
\]

### 2.2　不同素数的返回及加权 Jensen

记
\[
 N(\beta)=\#\{p\in\mathcal D:\exists\,\alpha\in S,\ p^r\alpha=\beta\},
 \qquad N(\beta)\le P^{2u}\sum_{e\in\mathcal D} w_e(\beta).
\]
利用非负性把外层 p 放宽至全部整数 d；对 $w_e$ 展开，用 (10) 和其傅里叶系数和为 1 得
\[
 \int D^{-2}\sum_{p\in\mathcal D} N(p^r\alpha)\,d\lambda(\alpha)
         \ll P^{2u+\epsilon}(P^{r\xi-\nu}+P^{-\rho}).                        \tag{15}
\]
注意 N 不统计同分母不同原像。取
$0<w<\min(\rho,\nu-r\xi,\xi)/10$，$h=w/(20r)$，再令 $u,\epsilon$ 远小于 h。称 $N(p^r\alpha)>DP^{-w}$ 为坏边。由 (15) 可删去坏边数大于 $DP^{-w}$ 的左点，其 $\lambda$ 质量幂小。由 (14) 另外删去
\[
                 \sum_{p\in\mathcal D}m_p(\alpha)^{(r-1)/r}>DP^h
\]
的左点，其 $\lambda$ 质量亦幂小。剩余 $S_0\subset S'$。写 $a=1/(2r-1), b=(r-1)/r$。对每种边集 I（好、坏）有
\[
 \begin{aligned}
   \left|\sum_{p\in I} f_Q(p^r\alpha)\right|^{2r}
      &\le \left(\sum_{p\in I} m_p^a\right)^{2r-1}
                        \sum_{p\in I}|f_Q(p^r\alpha)|^{2r}/m_p,\\
   \sum_{p\in I}m_p^a&\le |I|^{1-a/b}(DP^h)^{a/b}.
 \end{aligned}                                                            \tag{16}
\]
若 I 为空，和取 0。对于好边第一因子至多 $O(D^{2r-1}P^{h/b})$，坏边再得 $P^{-w(2r-1-1/b)}$。在 $S_0$ 上积分第二因子，换元 $\beta=p^r\alpha$，雅可比 $p^{-r}$，用 (13) 第一式，最多
\[
             O(D^{-r}Q^rP^\epsilon)\begin{cases}
                   DP^{-w} & \text{好边},\\ D & \text{坏边}.
               \end{cases}
\]
因为好坏只取决于 $\beta$ 的 N 值，而允许的 p 总数正由 N 控制。由 $D^rQ^r=P^r$，略去的对数权只损 $P^\epsilon$，故 $\int_{S_0}|F|^{2r}\ll P^{r-\delta}$ 某 $\delta>0$。一次 Hölder 得 $\lambda(S_0)$ 幂小。加回各次删点的 $\lambda$ 质量，S 外用 $|K|^2<P^{-2u}$ 和总质量界，即得 (11)。总质量处取 $\epsilon<u$。

## 三　回到两类表示

(7) 取 A 的均匀概率，必要时按 [R5 §1](HostileTail.md) 的固定局部分组改取所需大组的均匀概率。此时可取 $\nu=r\theta/2$。辅弧对 n 的误差平方和由 Bessel 与 (11) 得 $\ll P^{r-\omega_0}$。R5 §§3–4 已直接证明，r 长根的截断主弧系数对除 $O(X^{1-\delta_1})$ 外局部允许的 $m=n-a$ 皆 $\gg_\zeta X^{-\zeta}$，且平方平均有界；平移和坏项的绝对贡献用 Schwarz，除幂节省比例的 n 后，**平均主弧**仍有该下界。这里只用到各 a 的概率和为 1，不需要多项式尾。选 $\zeta$ 充分小得正数；去掉除数权即得数量版本。r≥4 的固定素数菜单、r=3 的模 9 组均只有有界多个，所有节省按有限最小值取。

(8) 反设在某个二进段有 $\ge X^\epsilon$ 个例外，取其上的均匀概率，即可用 $\nu=r\epsilon/2$。两组 r 个根各按上文，主弧参数共用较小的正数（一开始共同选择 (9) 的管和主弧参数）。两组区别只在允许的固定系数。对全圆系数作概率平均得到 0，而 [R4 §2](Spectrum.md) 的主弧逐点 $\gg P^r$，辅弧用 (11) 于第一组、(K) 于第二组以及 Schwarz，绝对值 $\ll P^{r-\omega_0/2+\epsilon'}=o(P^r)$，矛盾。事实上第二组可用 r 个完全普通的长根，免去两组主弧支撑的协调。实权可在乘积分解后取 $w(d_0\cdots d_J p x/P)$ 作末根的光滑权，需要 $f_Q$ 不依 p，故实际让 $w(d_0\cdots d_J x/Q)$ 的支撑覆盖外因子 $p/D\in[1,2]$ 所需的固定区间；其余 d 的支撑各在 $[1,2]$。J 依 $\epsilon$ 固定，末根所需的归一化区间因子最低可能为 $2^{-J-1}$，不影响长根**乘积**的统一相对区间，所有光滑常数允许依 $\epsilon$。这也可等价地在每个因子取极窄固定区间，使所有比值乘积在固定范围内。求和二进段得 (8)。

**检验点。** 若 $|A|=1$，(12) 的零位移不再能舍弃，故不能把 $X^\epsilon$ 例外改为有限例外。若在 (8) 中撤掉 $r-1$ 个长根，Schwarz 时缺少 $P^{(r-1)/2}$ 量级的节省；不能把 (7) 的量词倒转为任意单个 n。结论是两项明确的边界改进，而非原题证明。


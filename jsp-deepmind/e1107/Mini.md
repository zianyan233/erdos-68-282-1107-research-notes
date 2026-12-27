# I. 每个 r 的幂节省例外集、短尾项与有序表示均方

此文只用 [G 的核估计](GeneralMean.md)、[B/C](FixedForms.md) 和 Davidson–Wooley 的纯幂结果及其几何输入，**不需要** H 的多核几何推广。最后一小节说明多核推广有何作用。非逐点结论。

固定 r≥3，令 $\sigma=2^{1-r}$，$s=r+1$。固定正 r-full 系数 $c_i$ 如 B；任取一个位置（重标为 s）为短项。记 $P=X^{1/r}$，$G=P^\theta$，$0<\theta\le1$。结论是：除
\[
 O_\epsilon\!\left(P^{r-\eta+\epsilon}\right)
 \quad\text{个 }n\in[X/2,X],\qquad
 \eta=\min\!\left(2\sigma\theta,\ \frac{2}{r+1}(r\theta-1+2\sigma),\ 2\sigma\right)>0
 \tag{I}
\]
外，存在 $n=\sum c_i x_i^r$，长根 $x_i\asymp P$，短根 $x_s\asymp G$，条件是 $\theta>(1-2\sigma)/r$。以下先给不依赖优化的推导，再校验指数。特别 r=3 时可以只取四个正立方，第四个**加数** $\le n^{1/6+\epsilon}$（根 $\le n^{1/18+\epsilon}$），仍对几乎所有 n 成立。这里对照 [Brüdern–Wooley 2010, Theorem 1.1](https://www.math.purdue.edu/~twooley/publ/2010wpminicube.pdf) 的短根 $n^{5/36}$。用相同长短尺度 $\theta=1$ 可得 $\eta=2\sigma$。隐常数依赖 r、θ、ε，无有效阈值。

## 1. 纯幂错位矩
只需 [Davidson–Wooley v2 引理 4.1](https://hexagonmath.org/pdf/2612.01182v2#page=9) 与其弱 Bombieri–Lang 输入。引理给任意固定非零整数系数的 r 元 r 次幂和在任一目标、根 ≤P 时，除一个固定真多项式零集外，解数 $\ll P^\epsilon$。可取异常面**齐次**：把 H 分为齐次部分，固定一个非零部分 B；若 $B(x)\ne0$，则对某个 $1\le t\le1+\deg H$ 有 $H(tx)\ne0$。用放大后的盒、目标乘 $t^r$ 和有限并。对系数有混合符号仍成立。

设 $f(\alpha)=\sum_{x\ge1}w(x/P)e(c x^r\alpha)$，其中 $c\ge1$ 固定，$w\ge0$ 光滑，支撑在正半轴的紧集。对所有 $h\in\mathbb Z$，
\[
 \int_0^1 |f(\alpha)|^{2r-2}e(-h\alpha)\,d\alpha
 \ll P^\epsilon(P^{r-2}+P^{r-1}\mathbf1_{h=0}).
\]
因为在 2r−2 个根中，若有一组 r 个不在其齐次异常面上，先固定其余 r−2 个即可。否则每 r 个根都有代数关系，交集是维数 ≤r−1 的固定锥；非零 h 切片降至 ≤r−2，次数一致有界。逐次切非恒定坐标即可得格点数界，详见 H §6。由定理 1.2 另有 $\int|f|^{2r}\ll P^{r+\epsilon}$。故对任意长度 Δ≤1 的弧 I，
\[
 \int_I |f|^{2r-2}\ll P^\epsilon(\Delta P^{r-1}+P^{r-2}).\tag{1}
\]
例如展开，频率至多 $O(P^r)$，非零 h 的积分用 $O(1/|h|)$，吸收对数。此处真正用到了 h≠0 时的维数下降。

## 2. 统一大主弧
以 $L=P^{1-\xi}$，$\xi>0$ 任意小，作 $q\le L,\,|q\alpha-u|\le L/P^r$ 的互不交弧，记为 $\mathfrak M(L)$。每个长和
\[
 f_i(u/q+\beta)=T(q,c_i u)V_i(\beta)+O_A(P^{-A}),\qquad
 V_i(\beta)=\int_0^\infty w_i(t/P)e(c_i t^r\beta)dt .
\]
这里 $T(q,b)=q^{-1}\sum_{x\bmod q}e(bx^r/q)$。分余类 Poisson 后，第 k≠0 个频率按权和相位 $c_i P^r\beta t^r$ 一起分部积分，得到 $O_N(P((q+P^r|q\beta|)/(|k|P))^N)$；选 N 充分大。$V_i$ 按 $1+P^r|\beta|$ 任意次衰减并带因子 P。$g=f_s$ 用短尺度 G。

在这些弧以外，Dirichlet + Weyl 给每个长和上界 $P^{1-\sigma+\xi\sigma+\epsilon}$。平滑权由分部求和处理（根长在 P 的固定倍数区间内）。对短和，以 $U=P^v$、$0<v\le\theta$，作短弧 $q\le U,\,|q\alpha-u|\le U/G^r$。其外同理 $|g|\ll G U^{-\sigma}P^\epsilon$。短弧总长 $O(U^2/G^r)$、段数 $O(U^2)$。

## 3. 真正辅弧上的平方积分
要估计 $\int_{\mathfrak M(L)^c}|\prod_{i=1}^r f_i\cdot g|^2$。不在短弧内用短和的 Weyl 和长和 2r 次矩，得 $\ll P^{r+\epsilon}G^2 U^{-2\sigma}$。在短弧内，长和之一用两次上确界，其余 r−1 个用 Hölder 与 (1)，短和用平凡界，得
\[
 \ll G^2 P^{2-2\sigma+2\xi\sigma+\epsilon} U^2
     (G^{-r}P^{r-1}+P^{r-2}).
\]
因此相对 $P^rG^2$，可节省的指数为
\[
 \min(2\sigma v,\ r\theta-1+2\sigma-2v,\ 2\sigma-2v)-O(\xi+\epsilon).
\]
取 $v=\min(\theta,(r\theta-1+2\sigma)/(2+2\sigma),\sigma/(1+\sigma))$ 已足以保证一个正数；下面说明如何优化。

## 4. 利用小和的完整分母，避免段数损失
记 $D(q)=\max_{(u,q)=1}|T(q,c_su)|$。需两个容易混淆的不同权：
\[
 \sum_{q\ge1} q^{-\epsilon} D(q)^2\ll1,\qquad
 \sum_{q\ge1}q D(q)^{r+1+\epsilon}\ll1.
 \tag{2}
\]
用 CRT，D 可乘。对 $p\nmid rc_s$，$D(p)\le(r-1)p^{-1/2}$，$D(p^j)=p^{-1}$ 当 $2\le j\le r$，$D(p^{r+j})=p^{-1}D(p^j)$；坏素数用 $O(p^{-j/r})$。第一式在 p 层用 $p^{-1-\epsilon}$，2..r 层用 $p^{-2}$；第二式在 p 层用 $O(p^{1-(r+1+\epsilon)/2})$，2..r 层用 $p^{-1-\epsilon}$。其余按 r 阶递降。相同论证给任一长和的 $D_i(q)$ 满足
\[
 \sum_{q\ge1} q^{1+h} D_i(q)^{2r}\ll1\quad (0\le h<1-1/r).
 \tag{3}
\]

改取完整短弧参数 $U=G^{1-\xi}$，$0<t\le\sigma\theta$。外部及 $D(q)<P^{-t}$ 的短弧内部均有 $|g|\ll G P^{-t+O(\xi+\epsilon)}$（短弧内用短尺度 Poisson 逼近）。其余分母固定 q，需把 u 同时处理。令 $W(y)=(1+y^2)^{-2}$。短弧上 $|g|^2\ll G^2D(q)^2 W(G^r\beta)+O_A(P^{-A})$，因 θ 固定正。用长和中一个的上确界后，将剩下的正积分对 u 放宽到所有 q 个类，对 β 放宽到实轴。在这个加权测度下用 Hölder，所需的每个长和满足
\[
 \sum_{u\bmod q}\int_{\mathbb R} W(G^r\beta)|f_i(u/q+\beta)|^{2r-2}\,d\beta
 \ll P^\epsilon\big(qG^{-r}P^{r-1}+P^{r-2}\big).
\]
事实上 h=0 项给第一项；非零 h 必 q|h，用 $|\widehat W(y)|\ll(1+|y|)^{-2}$，而 $(q/G^r)\sum_{j\ne0}(1+|qj|/G^r)^{-2}\ll1$。由 (2)，
\[
 \sum_{q\le U,\ D(q)\ge P^{-t}} qD(q)^2\ll P^{(r-1)t+O(\epsilon)},\qquad
 \sum_{q\le U}D(q)^2\ll P^\epsilon .
\]
得到真正辅弧相对节省
\[
 \min(2t,\ r\theta-1+2\sigma-(r-1)t,\ 2\sigma)-O(\xi+\epsilon).
\]
取 $t=\min(\sigma\theta,(r\theta-1+2\sigma)/(r+1))$ 即 (I) 的 η，损失任意小。

## 5. 主弧和薄尾
$\mathfrak M(L)$ 中 q>U，以长和 2r 次矩、短和 G 和 (3) 即得平方积分 $\ll P^rG^2 U^{-h}$（长和 Poisson 误差任意小）。因 $2\sigma\le1/2<1-1/r$ 可取 $h>2\sigma$，足够。q≤U 时 $|q\beta|\le L/P^r\le U/G^r$，长短均可 Poisson。对 n 的傅里叶系数替换后，补全 β 和 q，得到
\[
 \Big(\sum_{q\ge1}A_{\bf c}(q,n)\Big)
 \int_{\mathbb R} V_1(\beta)\cdots V_r(\beta)V_s(\beta)e(-n\beta)d\beta +o(G)
\]
一致成立；$V_s$ 用 G 尺度。用 G 文 §1 的固定型 $\sum q^{h'}|A_{\bf c}(q,n)|\ll n^\epsilon$（小固定 $h'>0$）和长和快速衰减积分，q 尾和 β 尾分别 $\ll G n^\epsilon U^{-h'}$ 与 $\ll G n^\epsilon L^{-h'}$。奇异级数由 C 有统一正下界。取长根权在 $c_i(t/P)^r\in[1/(4r),2/r]$ 为 1、稍外光滑截断；短根权使 $c_s(t/G)^r$ 落于 $(1/32,1/16)$，在一小闭区间等于 1。实奇异积分由卷积对 $X/2\le n\le X$ 一致 $\gg G$：固定短根后，余和除 X 落在 $[7/16,1]$，均分给 r 个长项有固定正余量，换变量后的密度下界给出。于是若无这种表示，该 n 的其余弧误差系数模 ≥cG，套 Bessel 得 (I)。所有隐含的 ξ、ε 损失取足够小。

## 6. 结果解读与扩展
- $\theta=1$ 得固定型 B 每段至多 $O(P^{r-2\sigma+\epsilon})$ 个漏点；二进相加后对原题为 $O(X^{1-2\sigma/r+\epsilon})$，r=3 是 $O(X^{5/6+\epsilon})$。若想把 $G^\text{根指数}$ 的常数吸收到 n 的幂，先调小 θ，仍严格大于阈值。
- 若 r=3，(1) 的错位四次矩也可用三次曲面的一致界等外部结果研究；此证明并未这样做。没有声称绝对文献优先。
- [H](FullCritical.md) 让 (1) 也适用于全体 r-full 及任意子集的有界权，且 (2) 之前的短和若换成固定多项的幂型并集，可有限求和。这里完成 (I) 只取 B 的一个固定型，不宣称全核 R_s 的**误差指数**同样强。
- 与 D/E 不矛盾：短项上限是正幂而非常数，且有例外；D/E 排除固定或极慢增长的上限可通吃所有 n。

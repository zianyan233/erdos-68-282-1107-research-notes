# AB. 四次充分数五项：多作一次差分，保留八次相位

接 [Return AA](Return.md)。这是**例外上界的研究稿**，不解决逐点问题。除 (K) 外，采用 [Davidson–Wooley *Bombieri–Lang and small fractional parts* v2, Theorem 2.4 以及 §3 式 (3.1) 前的证明](https://hexagonmath.org/pdf/2612.02184v2#page=16) 的质数幂间距输入 (V)。外部预印本证明均未本地重放。

## AB1

\(X=P^4,\ P=T^{17},D=T^3,H=T^5=P/D^4,Q=T^{14}=P/D\)。取 [B](FixedForms.md) 的四次系数 \((1,c_1,c_2,c_3,c_4)=(1,1,3^5,5^5,7^5)\)。除至多
\[
                      O_\epsilon(X^{63/68+\epsilon})\tag{1}
\]
个 \(X/2\le n\le X\) 外，均有 \(\gg P/(\log P)^4\) 个不同的有序正根表示
\[
       n=x^4+\sum_{i=1}^4 c_i(p_i y_i)^4,\quad x\asymp P,\quad
            p_i\asymp D\text{ 为素数},\quad y_i\asymp Q .
\]
其中 \(p_i/D\) 在 (1,2] 的四个不交固定正长度区间内分别取值。所有加数四次充分。二进求和，原题 r=4 的例外满足 (1)，比 [I](Mini.md) 的 \(15/16+\epsilon\) 略小。

## 1. 从大峰到高度

如 AA 取光滑非负权 w，支撑在正半轴的紧集。改记
\[
 f(\alpha)=\sum_x w(x/P)e(\alpha x^4),\qquad
 \mathcal R(\alpha)=\min_{q\ge1}(q+P^4\|q\alpha\|),\quad
 U=P^{14/17-\delta},\quad V_0=P^{29/34+\delta},\quad a=29/17+\delta ,
\]
δ 可任意小而固定。若 \(\mathcal R>U\) 且 \(|f|\ge V_0\)，则 \(\mathcal R\ge P^a\)。证明同 AA 式 (4)：设 \(\alpha=b/q+\theta\)，\((b,q)=1, L=1+P^4|\theta|\)，\(qL\le P^a\)。有
\[
          |f(\alpha)|\ll_{\epsilon,A}P q^{-1/4+\epsilon}L^{-A}
                       +P^\epsilon(q L)^{1/2}.
\]
零频率由 [G](GeneralMean.md) 的完整和和光滑非驻相。非零频率用
\[
 \left|\sum_{x\bmod q}e((b x^4+kx)/q)\right|
     \ll_\epsilon q^{1/2+\epsilon}(q,k).
\]
如 AA，素数层用 Weil；\(p^{2s},p^{2s+1}\) 时需 \(4bu^3+k\equiv0\bmod p^s\)，根数 \(\ll(p^s,k)\)，因剥去 2 的固定次幂，再剥离三次方公因子后只须数单位三次根。奇指数时若 \(p>3\) 且 \(p\mid u\) 则需更高一阶的同余，提升有 p 个，抵消 Gauss 和的损失；2、3 直接吸收常数。最后 \(\sum_{1\le|k|\le K}(k,q)\ll_\epsilon K q^\epsilon\)。若 \(U<\mathcal R\le P^a\)，取实现最小值的分母，所得界严格小于 \(V_0\)，因为 \(1-14/68<29/34\)，且中间 ε 取得远小于 δ。

## 2. 平方合模及差分

对 \(V\ge V_0\)，取 \(B_V=\{\mathcal R>U, |f|\ge V\}\)，定义
\[
 M_V(\beta)=\sum_{D<p\le2D}^{\mathrm{prime}}\sum_{j=0}^{p^4-1}
                    {\bf1}_{B_V}((\beta+j)/p^4).
\]
主张
\[
                     V^2 M_V(\beta)\ll_\epsilon D P^{29/17+\epsilon}.
 \tag{2}
\]
只看不为零的 M。故同 AA 对 \(t\ne0\) 有
\[
                    (2D)^4|t|+P^4\|t\beta\|\ge P^a .\tag{3}
\]
在 \((\beta+j)/p^4\) 处的 \(p\mid x\) 部分由 Weyl 至多 \(O_\epsilon(Q^{7/8}P^\epsilon)=o(V_0)\)。确实，取 Dirichlet 分母 \(q\le Q^3\) 则 \(P^4\|q\beta\|\ll P^4/Q^3=P^{26/17}\)，故 \(q\gg P^a/D^4\gg P\)。单位上四次幂每个值有至多 4 个原像，用 Schwarz 后放宽为所有余类，得
\[
 V^2 M_V(\beta)\ll\sum_{D<p\le2D}^{\mathrm{prime}}p^4
    \sum_{x\equiv y\bmod p^4}w(x/P)w(y/P)e(\beta(x^4-y^4)/p^4).
\]
对角 \(\ll D^5P=D P^{29/17}\)。其余取正差 \(x-y=p^4 l,\ z=x+y\)，
\[
         z\equiv l\bmod2,\qquad (x^4-y^4)/p^4=l(z^3+p^8l^2z)/2 .
\]
如 AA 分离 \(p/D,l/H,z/P\) 权（含奇偶）；拿走 \(D^4\)，每项待估和形如
\[
 W=\sum_{p\sim D}^{\mathrm{prime}} b_p\sum_{1\le l\le CH} b'_l
    \sum_{|z|\le CP} e\big(\beta l(z^3+p^8l^2z)/2+u z\big)
\]
其中 \(|b_p|,|b'_l|\le1\)。用一次 Schwarz **对 (p,l) 同时做**，得 \(|W|^2\) 至多 \(O(DH)\) 乘所有内和绝对值平方之和。展开 z 的差 h，对角给 \(O(D^2H^2P)\)。其余因
\((z+h)^3-z^3=3hz^2+3h^2 z+h^3\)，在固定 l,h 上分成两个独立因子；对 l 和 h 再 Schwarz，得到
\[
 |W|^2\ll D^2H^2P+DH\,(I J)^{1/2},
\]
\[
 I=\sum_{l\le CH,\ 1\le h\le2CP}
   \left|\sum_{z\in I_h}e(3\beta l h(z^2+h z)/2)\right|^2,\quad
 J=\sum_{l\le CH,\ 1\le h\le2CP}
    \left|\sum_{p\sim D}^{\mathrm{prime}} e(\beta l^3 h p^8/2)\right|^2.
\]
这里 l 自 1 起，\(I_h=[-CP,CP-h]\cap\mathbb Z\)。目标为
\(I\ll_\epsilon HP^{2+\epsilon},\ J\ll_\epsilon HPD P^\epsilon\)；于是
\(D^4|W|\ll_\epsilon D^4 D^{3/4} H P^{3/4+\epsilon}=D P^{29/17+\epsilon}\)，足证 (2)。


## 3. 二次矩

I 直接展开差，去对角后需估
\(\sum_{l,h,j}\min(P,\|3\beta l h j\|^{-1})\)
（\(1\le l\ll H,\ 1\le h,j\ll P\)）。对 \(3\beta\) 取上限 \(HP^2\) 的 Dirichlet 逼近，则 (3) 中 \(t=3q\) 的第二项至多 \(O(P^2/H)=O(P^{29/17})\)，故 \(q\gg P^a/D^4\gg P\)。除数界和按 q 分块与 AA (8) 相同，符合要求。

J 中令 \(\xi_l=\beta l^3/2\)，
\[
       R_l=\min_{q\ge1}(q+P D^8\|q\xi_l\|).
\]
按上述 DW 的 (V) 条带输入，每个长度 \(1/P\) 的弧上至多
\[
             O_\epsilon\big(P^\epsilon(1+D/R_l)\big)
\]
个 \(\{\xi_l p^8\}\)（按 p 计）。核对：以实代表 \(\beta\in[0,1)\) 工作，\(|\xi_l|\ll H^3\)，为 D 的固定次幂范围。条宽 \(1/P\) 远小于 \(D^{-1-\eta}\)，\(p^8\) 的根基至多 2D；条带除 \(O(P^\epsilon)\) 个点外被有界多条直线覆盖。同一条非竖线上有 ≥2 点则 \(p^8\) 在斜率分母 q 下同余且为单位，\(q\ll D^8\)；故 p 在 \(O_\epsilon(P^\epsilon)\) 个模 q 剩余类中。斜率为 \(b/q\) 时，p 的跨度至多 \(O(D/(1+P D^8|\xi_l-b/q|))\)，每个类的点数符合上界。竖线只有一个点。
于是按箱号及箱内编号着色，用普通加性大筛得
\[
              J\ll_\epsilon P^{1+\epsilon}D
                               \sum_{l\le CH}(1+D/R_l).
\]
\(R_l\le Y\le D\) 时有 \(0<t=q l^3\ll Y H^3\)，\(\|t\beta\|\ll Y/(PD^8)\)。按 (3) 和 AA (10) 的平面格计数，t 的数目
\[
 \ll 1+\frac{Y^2 H^3}{P D^8}
             +\frac{D^4 Y H^3}{P^a}\ll 1+Y T^{-2}.
\]
末项因 \(D^4H^3=P^3/D^8\)；每个 t 仅有 \(O(P^\epsilon)\) 个 l。分层乘 \(D/Y\) 后总和 \(\ll P^\epsilon D\ll P^\epsilon H\)，得 J 的目标界，故 (2) 成立。

## 4. 五项均方及主弧

第 i 个大质因子在指定区间内取，记质数集 \(\mathcal D_i\)，固定正半轴内光滑权 \(v_i\)。写
\[
 h_i(\beta)=\sum_y v_i(y/Q)e(c_i\beta y^4),\qquad
 F_i(\alpha)=(\log D)\sum_{p\in\mathcal D_i} h_i(p^4\alpha).
\]
由 [DW v2 (K)](https://hexagonmath.org/pdf/2612.01182v2#page=1)，
\(\int|h_i|^8\ll_\epsilon P^\epsilon Q^4,\ \int|F_i|^8\ll_\epsilon P^{4+\epsilon}\)，因 \(p y\asymp P\) 表示的权至多 \(O(\log P)\)。按 AA (13) 及 (2)，
\[
 \int_{B_V}|F_i|^8
 \ll_\epsilon P^\epsilon D^{7-4} Q^4 D P^{29/17} V^{-2}
 = P^{4+29/17+\epsilon}V^{-2}.
\]
辅弧 \(\mathcal R>U\) 上，低于 \(V_0\) 用全圆矩和普通根上确界，否则按 V 分档用上式。Hölder 得
\[
          \int_{\mathcal R>U}|f F_1 F_2 F_3 F_4|^2
          \ll_{\delta,\epsilon}P^{4+29/17+2\delta+\epsilon}.
\]

在 \(\mathcal R\le U\)，每个 \(p_i\) 固定时都可作 Poisson，因 \(U=Q P^{-\delta}\)。模 q 的完整系数按 [G §1](GeneralMean.md) 定义为 \((1,c_1p_1^4,\ldots,c_4p_4^4)\) 的 \(A_{\bf p}(q,n)\)。有
\[
 \sum_q A_{\bf p}(q,n)\gg1,\qquad
 \sum_q q^t |A_{\bf p}(q,n)|\ll_{t,\epsilon}n^\epsilon
                         \prod_{i:p_i\mid n}p_i^{4t},\quad 0<t<1/4.
\]
特大素数 \(p=p_i\) 之外由 [B/C](FixedForms.md) 与 G。对 p，其余四个系数均为单位。模 p 完整 T 对每个单位系数至多 \(3p^{-1/2}\)，故 \(|A_{\bf p}(p,n)|\le81/p\)。非奇异模 p 解有至少 \(p^4(1-81/p)-p\) 个（全奇异至多 p 个），一致提升得下界。高阶时五个完整因子都只依赖单位分子模 p，故 \(p\nmid n\) 时高阶和为 0。\(p\mid n\) 时，单位系数用 \(3p^{-\nu/4}\)，非单位先扣 4 阶，所以 \(|A_{\bf p}(p^\nu,n)|\ll p^{-\max(\nu-4,0)/4}\)；加权得到所需界。固定 n 的大质因子个数有界，按素数区间平均后 \(p^{4t}\log D/D=o(1)\) 如 AA3。

最后取 w 和 \(v_i\) 在五项实等分点附近一致为 1，具体让 \(w(u)\) 在 \(1/20\le u^4\le1/3\)，\(v_i(z)\) 在 \(1/320\le c_i z^4\le1/3\) 为 1。主弧零频率的实积分统一正，补齐误差相对 \(O(U^{-t}n^\epsilon)\)（已按质数组合平均），故主弧一致 \(\gg P Q^4 P^{-4}(\log D)^4\prod_i|\mathcal D_i|\asymp P\)。Bessel 得例外 \(\ll P^{4-5/17+2\delta+\epsilon}\)，即 (1)。按重数 \(O((\log P)^4)\) 还原为根表示数。

**局限**：高峰均方只排除较大例外集；不能保证任意给定 n。这不是对全体表示次数的幂次改进。四次方局部系数不能径自换成五个 1。


[ReturnPowers.lean](ReturnPowers.lean) 已形式化奇素数任意幂模数上单位乘方的纤维界、有限复权的合模平方不等式和四次差分相位。不是 AB 的解析全证。

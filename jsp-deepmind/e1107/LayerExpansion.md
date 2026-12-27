# BB　移位平方和与漏集的加法扩张

**研究稿，非全解。** 用 [BA2 的谱引理](WeightedReturn.md)（连同它明列的外部几何输入）将任意尾表估计作用在**指定目标表**上。对比 [R7](Progressions.md) 的一维进程和 [AM](PackingTransfer.md) 的转移：这里允许多维进程，且中间项数不再损失一个固定幂。推广到广义进程用 [AN](ProgressionPacking.md) 的非发散论证，仍待独立复检。$2r-1$ 项的任意表版不需 AN。

## 一　结论

固定 $r\ge3,\ 1\le k<r$。取 $X=P^r$，$\theta>0$ 固定。用 [B/C](FixedForms.md) 的正 r-full 系数型另加 $k-1$ 个系数 1，总计 $r+k$ 项。$r=3$ 全取 1。令 E 为 $[X/2,X]$ 内**任意非空子集**，其中每个 n 均缺少该型正根解（可要求所有根均在固定正比例宽盒内）。也可要求“有序表示数少于 $P^{k-\zeta}$”代替“无解”，$\zeta$ 为任意先定正数。原题的漏集在 $k=1$ 时自然也满足条件；允许重复。

任取 $B\subset[-P^C,P^C]\cap\mathbb Z,\ |B|\ge P^{r-k+\theta}$，C 固定。在以下任一种情形，存在 $\sigma>0$ 使得，充分大 P 时，
\[
 \begin{split}
 &\sup_{h\in\mathbb Z}\#\{(b,c)\in B^2:h-b-c\in E\}\ \le\ |B|^2 P^{-\sigma}, \tag{1}\\
 &\hspace{23mm}|E+B|\ \ge\ P^\sigma |E| .                                  \tag{2}
 \end{split}
\]
两式可以缩小指数取同一个 $\sigma$，常数和指数均不依 E、B 具体位置。

* **原项数在内**：B 是秩有固定上界的广义等差进程，步长、参数长度均为 P 的多项式量级。只看不同值。包括一维等差串、任意固定维长方数位盒、[AN §6](ProgressionPacking.md) 的固定数目实频同时约束表。
* **$k=r-1$**：B 完全任意。这里阈值仅 $P^{1+\theta}$。例：取**任意两张**各至少有 $X^{1/3+\varepsilon}$ 个不同整数的多项式高度表 B、C'，任意 h。除去幂节省比例的有序对，凡 $h-b-c\in[X/2,X]$ 者都可写为五个正立方。两表版本由 (1) 直接推出：等大时用并集；大小不等时均匀抽成等大再平均。结论对同一例外集的任意子集有效。这比单独说两个表的和集有许多可表示的值强，因为计重。

特别取 $E\subset h+B$，用 $|E+B|\le |B+B|$。广义进程倍增有界，故 $r+k$ 项在每个这样的进程上除去幂节省比例外均有解。对 $2r-1$ 项，任意满足 $|B+B|\le P^{\sigma/2}|B|$ 的表也一样，不限秩，更不要求 B 有已知结构。**不是**说任意一个小表上的每个点都有解。用 (1) 衡量时，若有很多对落在目标区间以外，例外比例的分母仍是全体有序对。

## 二　关键有限恒等式

设 w、R 为实值，先在有限交换群 G 上推导。设
\[
 e(n)=\sum_t w(t)R(n-t),\quad
 H_u(m)=\sum_{b\in B} w(u-b)R(u-b-m),\quad J=\sum_{u,m}H_u(m)^2.
\]
对所有 h，
\[
 \sum_{b,c\in B} e(h-b-c)^2
 =\sum_{u,v} L(u,v)L(v,u) \le J,\quad
 L(u,v)=\sum_{b\in B} w(u-b)R(h-v-b).                            \tag{3}
\]
确实，在左边平方的两个自变量 $t,t'$ 中取 $u=t+b,\ v=t'+c$。于是第一个 R 是 $R(h-u-c)$、第二个是 $R(h-v-b)$，w 与 R **交叉配对**。再用 $2ab\le a^2+b^2$，注意 $L(u,v)=H_u(u+v-h)$。这里没有在平方内把每个 R 先取绝对值。

若 $e(n)^2\ge M$ 于 E，(3) 右端除 M 即给配对数上界。对非空 $S\subset E$，把 $h=n+b+c$ 合并还有
\[
      |B|^2 |S| M \le |B|^2\sum_{n\in S}e(n)^2\le |S+B+B|J.
\]
在 E 中取非空 S 最小化 $|S+B|/|S|$。Plünnecke–Petridis 不等式（Mathlib 的 Finset.pluennecke_petridis_inequality_add，取 C=B）给
$|S+B+B||S|\le |S+B|^2$。所以
\[
              |B|^2 M\le (|E+B|/|E|)^2 J.                         \tag{4}
\]
整数上的有限支撑版本可取足够大的循环群；一般只须 B、w 有限支撑且 R 平方可和，(3) 左边实际有限，右边平方和直接放宽到所有 m。也可先把 R 截断到变动参数需要的区间，再次放宽时须保留未截断的各整层；直接作整数换元没有此项问题。

## 三　尾层如何适配不同的目标表

令 w(t) 为 k 个长纯幂尾项的 t 值权重，完整表由每个根的非负光滑紧支撑权相乘，支撑离 0，根 $\asymp P$。可以删去 $O(P^{k-\xi})$ 组根，$\xi>0$ 在后面定。不改变 r 个长和。给 $\epsilon_0>0$ 任意小，需
\[
   \sum_t w(t)\ll P^k,\quad 0\le w(t)\le P^{\theta/8},\qquad
   \sum_u W_u^2\ll P^{\epsilon_0+2k-r}|B|^2,\qquad
   W_u=\sum_{b\in B} w(u-b).                                      \tag{5}
\]
以下可缩小 $\theta<1$。任意隐常数可对充分大 P 吸收入小幂。两种证明：

**(a)** k=r−1。按 t 删去高重数部分，只要 $O(P^{k-\xi})$ 组：完整表的重数二矩由 (K) 和 Hölder 为 $O_\epsilon(P^{k+\epsilon})$（先用无权盒）。展开
\[
       \sum_u W_u^2=\sum_{b,c\in B}\sum_t w(t)w(t+b-c).
\]
内层在 $b=c$ 时至多 $O(P^{k+\epsilon})$，否则由 [I §1 的 (I1)](Mini.md) 至多 $O(P^{r-2+\epsilon})=O(P^{2k-r+\epsilon})$。这里删掉的尾项只减少右端，$|B|\ge P^{r-k+\theta}$ 消化对角。这种证明允许任意 B。

**(b)** 有界秩进程 B。用 [AN §2](ProgressionPacking.md) 的整数格整理，可用有界多张参数体积 $\ll|B|$ 的有界秩进程覆盖 B；不必把原不单射参数的体积当基数。具体地，从域盒中选一个短本原核向量（各坐标不超过盒边，差一个固定倍常数），沿它正交投影再取逐次极小值基。域盒内的投影格点分成有界多张低一秩的进程，步长在原映射下取整数值，所有参数组合仍在常数倍盒的投影内。一个整数提升加上整数倍核向量可把高度拉回常数倍盒；不同值数最多增大固定倍。若无短核向量，参数已单射。迭代次数有界。实频表按 AN §6 先用同一格覆盖。

对每张体积 $\ll |B|$ 的盒，依次缩短参数边长（不短于 1），至子盒体积 $\asymp P^{r-k-\eta}$ 或原本就更小，$\eta>0$ 远小于 $\epsilon_0$。同一原盒分为 $O(1+|B|/P^{r-k-\eta})$ 个此子盒的平移或子集，末段可以补足。每种形状只用一次 AN 的 (1)，中心平移不影响删点。可居中并放入两倍对称盒，用 AN 的参数 $\eta/2$。在所有有界多个删点集外，$W_u\ll |B|P^{k-r+\eta}$ 一致，且单个 t 的重数有界。再用 $\sum_u W_u=|B|\sum_t w(t)$ 得 (5)。AN 中 $\xi$ 可以很小，只须在主弧参数之前定。


## 四　谱引理和删根的次序

用 [BA2](WeightedReturn.md) 中 r 个长和的乘积 $\mathcal F$，取首根分解，真实主弧 $\mathfrak M$ 为 $q\le U=P^\tau,\ |\alpha-a/q|\le U/P^r$，记其补为 $\mathfrak m$。先定 $\nu=\theta/8$。谱引理给 $\omega>0$：
\[
 d\lambda=\mathbf1_{\mathfrak m}P^{-r}|\mathcal F|^2\,d\alpha,\quad
 \lambda(\mathbb T)\ll_\epsilon P^\epsilon,\qquad
 \int|\widehat\mu|^2d\lambda\ll P^{-\omega}
\]
对支撑于 $[-O(X),O(X)]$、最大原子 $\le P^{-\nu}$ 的一切整数概率同时成立。实权取法：先令 k 个尾项的总贡献在 $[0,X/4]$，各根仍有固定长度的正比例小盒。长项在 $[X/4,X]$ 的等分区域保持正密度。这些变动不影响谱引理。

定义 $R(j)=\int_{\mathfrak m}\mathcal F(\alpha)e^{-2\pi ij\alpha}d\alpha$。因对称性为实数，且平方可和。此时 §二 的 e 正是 r+k 项的辅弧系数。按 m 用 Parseval，有
\[
   \sum_m H_u(m)^2=P^r\int
                  \left|\sum_{b\in B} w(u-b)e^{-2\pi i(u-b)\alpha}\right|^2 d\lambda .
\]
取 $\epsilon_0<\omega/3$，再用 §三 选尾权。$W_u\ge P^{\theta/2}$ 时，除以 $W_u$ 后每个原子 $\le P^{-3\theta/8}$，所以此层 $\ll P^{r-\omega}W_u^2$。其余层 $\ll P^{r+\epsilon+\theta/2}W_u$。求和，用 (5)，
\[
 J\ll P^{2k+\epsilon_0-\omega}|B|^2+P^{r+k+\epsilon+\theta/2}|B|
    \ll P^{2k-\omega'}|B|^2,\qquad
           \omega'=\tfrac12\min(\omega,\theta/2)>0.                   \tag{6}
\]

**检查主弧与删根的循环依赖。** 不能在看见 (5) 的删点指数 $\xi$ 后无条件另选 $\tau\ll\xi$：$\omega$ 可能依赖 $\tau$。应在原来的主弧逐个控制 r 长项系数。未删尾的 r+k 项主弧用 [P §4](Mellin.md)、[R4 §2](Spectrum.md) 的乘积根计算，对 $X/2\le n\le X$ 有 $\gg_\epsilon P^{k-\epsilon}$。这里 $r+1$ 个系数已局部通用，更多单位系数根在固定小模数下取零即可；大素数处完整和乘积另有衰减。[R4](Spectrum.md) 的外层素数大于 U，先固定再平均，局部因子不变。普通长根给实积分任意阶衰减。

对删去的**每组**尾根，$m=n-t\in[X/4,X]$，r 长根主弧按 [R5 §3](HostileTail.md) 形如
$J_{\rm real}(m)\sum_{q\le U} A(q,m)+O(1)$，$J_{\rm real}\ll1$。有
\[
                \sum_{q\le U}|A(q,m)|\ll_\epsilon P^\epsilon.          \tag{7}
\]
细证：好素数 $p\nmid m$ 的一次项由分子 Gauss 和 $\ll p^{-(r-1)/2}$。更高次 $j\ge2$ 为零，因为 $p\nmid r$ 时，完整平均中单位分子只通过模 p 的类起作用：主单位是 r 次幂，乘入一个根变量即可，首根的分解同理。最后一位分子相加被 $p\nmid m$ 消掉。一次项的欧拉积仅损失对数幂。对 $p\mid m$ 或固定坏素数，$|A(p^j,m)|\ll (j+1)^C$，来自每个普通根 $\ll p^{-j/r}$ 和一个乘积根 $\ll(j+1)^C p^{-j/r}$（按各因子的 p 阶分层；固定坏素数可调常数）。故这部分在乘上 $q^{-\epsilon_1}$ 后，欧拉积 $\ll_{\epsilon_1}\prod_{p\mid m}(1+C_{\epsilon_1}p^{-\epsilon_1})\ll_{\epsilon_1,\epsilon_2}m^{\epsilon_2}$，再用 $U^{\epsilon_1}$ 即得 (7)。此处 $m\ne0$ 很关键。总删除误差 $\ll P^{k-\xi+\epsilon}$，无需改变主弧。

全圆表示的单次权重 $\ll_\epsilon P^\epsilon$，因为分解数由固定阶除数函数控制。若每个 $n\in E$ 有序正根解少于 $P^{k-\zeta}$，则选 $\epsilon$ 远小于 $\xi,\zeta,\omega'$ 后 $|e(n)|\gg P^{k-\epsilon}$。由 (3)、(4)、(6) 得 (1)、(2)。注意 k 的上限；$k=0$ 时既无足够的尾层，也无法用 (6)。

## 五　有限核与可核查范围

* [TwistedCorner.lean](TwistedCorner.lean)：在任意有限交换群，exchange、corner 完整证明 (3)。
* [LayerGrowth.lean](LayerGrowth.lean)：minSet、two_shifts、growth 从平方和到 (4) 的整个有限转移，包括 Petridis 的最小增长选择。
* [LayerCount.lean](LayerCount.lean)：total、energy、flat、cut，层总量、层二矩的配对、对角代价与阈值切分。数学分析中的实概率约束不是新公理。

这些文件未形式化 BA、AN、外部几何、无穷 Parseval、主弧与解数渐近。该类扩张对**很小**的 E（如一个整数）完全可能，不得用 (2) 反推 E 为空。


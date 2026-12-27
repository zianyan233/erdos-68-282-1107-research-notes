# AV　任意 r 张不同稀疏表的乘积：素数幂上临界的谱界

这是为了 [R4](Spectrum.md) 的模 $p^r$ 条件而做的有限研究证明。**不依赖 (K)、(V)、广义进程秩界或同分布。** 参考 [Glibichuk 的有限域乘积集](https://arxiv.org/abs/0801.2021)、[Bourgain–Glibichuk 在域上的多线性指数和](https://www.ias.edu/sites/default/files/math/avi/Bourgain_expon2.pdf#page=1)、[Bourgain–Chang 对合模子群与近子群的指数和](https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf#page=1)。这里是**有零因子的素数幂环**，恰好 r 个输入，各自只要求第一层二阶碰撞；结论是高阶能量，不是假定单频有节省。没有核对过所有相关工作，不主张最早。接回原题见 [AV-T](ProductTables.md)。

## 1. 有限命题

设 $R_j=\mathbb Z/p^j\mathbb Z$，$p$ 素，横线表示投影到 $\mathbb F_p$，$\widehat X(a)=\mathbb E e(aX/p^j)$。所有输入均为概率分布，不要求在支撑上均匀。对任意固定 $r\ge1,h>0$，存在 $\eta>0$、正整数 k 和 $p_0$，使对 $p>p_0$ 的独立 $R_r$ 值变量 $X_1,\ldots,X_r$，若每一项满足
\[
                   \sum_b\Pr(\bar X_i=b)^2\le p^{-1+\eta},                \tag{1}
\]
则对 $Z=\prod_i X_i$，
\[
                  \sum_{a\in R_r}|\widehat Z(a)|^{2k}\le p^h.             \tag{2}
\]
允许在**任意概率不小于 $p^{-\eta}$ 的事件上条件化 Z**，事件可关联全部坐标和额外随机性。也可在条件化后做任一仿射变换，斜率为单位。结论对更大次数继续成立。即使各坐标模 p 只有刚好 $p^{1-o(1)}$ 个有效取值，乘积仍可以用固定次和达到近乎整个 $p^r$ 尺度。

等价地，沿任意 $p\to\infty$ 的序列，若 (1) 中损失为 $p^{o(1)}$，对任意 $\rho=p^{-o(1)}$，无条件的谱
\[
                    \{a:|\widehat Z(a)|\ge\rho\}
\]
大小是 $p^{o(1)}$。下面先证此版。记号 $p^{-o(1)}$ 表示任意可以慢到超过所有固定负幂的正下界；所有组合次数先固定再让 p 趋于无穷。

## 2. 乘子引理：约 p 个元素的表不能有很多热门乘子

设 $r\ge2$，$W\subset R_r$，大小 $p^{1+o(1)}$，$|\bar W|\ge p^{1-o(1)}$，$|W+W|\le p^{1+o(1)}$。则对 $\tau=p^{-o(1)}$，
\[
       \#\{t\in R_r: |W\cap tW|\ge\tau |W|\}=p^{o(1)} .                 \tag{3}
\]
这里只在 $0<\tau\le1$ 使用。若 $\tau>1$ 取上界即可。给出实际有限不等式。取 $V\subseteq W$ 模 p 互异；设 $K\ge1$ 为整数，$|W+W|\le K|W|$。令 $T=\{t: K|W\cap tW|\ge|W|\}$。任意非负整数 n 有
\[
        (K^3)^{8^{4n+1}}|W|<|V|^2
        \quad\Longrightarrow\quad |T|^{\,2^n}\le p^r .                \tag{4}
\]
这正是 [ScalarPopular.lean](ScalarPopular.lean) 中的 **Erdos1107.Scalar.few**（V 用“非零差全是单位”表达）。由 (4)，若 $K=p^{o(1)}$，任取固定 n 条件最终均成立，故 (3)。

证明：(i) 称 $s$ 为 L-好，若 $|sW+W|\le L|W|$。$T$ 中元素均为 $K^3$-好：记 $B=W\cap sW$，用和式型 Ruzsa 三角不等式
\[
 |sW+W|\,|B|\le |sW+B|\,|B+W|\le |W+W|^2.
\]
最后一步用 $|sW+sW|\le|W+W|$，不需约消 s。

(ii) 将元素全为 L-好的集合 S 替换为
$G(S)=S\cup(S+S)\cup(S-S)\cup(SS)$，最后一项是逐元素乘积。$L\ge K$，新集全为 $L^8$-好。由 Ruzsa 覆盖，$sW\subset A_s+(W-W)$，$|A_s|\le L$。于是 $s\pm t$ 的像在至多 $L^2$ 个 $2W-2W$ 的平移内，而
\[
 stW\subset s A_t+(A_s-A_s)+(2W-2W).
\]
将 W 再加回，$|3W-2W|\le K^5|W|$，由 Plünnecke–Ruzsa 即得。参见 [ScalarCover.lean](ScalarCover.lean)。此处 $2W$ 指两重和，不是乘二。

(iii) 非零非单位 $d$ 有 $|dW+W|\ge |V|^2$：若 $dx+y=dx'+y'$，$x,x',y,y'\in V$，$y\ne y'$ 则非单位等于单位；故 $y=y'$，此后 $x\ne x'$ 将使 $d=0$。所以在 (4) 条件下前 $4n$ 步的每个集合，其**所有非零差**都是单位。

(iv) 若 S 的所有非零差均是单位，作差比集
\[
          D=\{0\}\cup\{(a-b)/(c-d):a,b,c,d\in S,\ c\ne d\}.
\]
这个集合不含 $p\bmod p^r$，但含 0。步长 1 遍历加法群，故有 $t\in D,\ t+1\notin D$。若 $|S|\ge2$ 可写 $t=(a-b)/(c-d)$，即使 $t=0$ 也行。则
\[
     (x,y)\longmapsto(c-d)x+(a-b+c-d)y
\]
在 $S^2$ 上单射，否则有 $t+1\in D$ 或两对相同。像在 $G^4(S)$，迭代 n 轮得到 (4)。$|S|\le1$ 时直接用单调。见 [UnitPivot.lean](UnitPivot.lean)、[ScalarIteration.lean](ScalarIteration.lean)。这里故意**不**在素域上做枢轴：环里一定缺少非零非单位这个方向。

## 3. 归纳的临界步

$r=1$ 由 Parseval 和 (1)。设 $r\ge2$，对 $r-1$ 已证，令 $U=\prod_{i<r}X_i,\ Y=X_r$。由归纳，对任意频谱阈值 $p^{-o(1)}$，在 $R_r$ 中
\[
          \#\{b:|\widehat U(b)|\ge p^{-o(1)}\}\le p^{1+o(1)}.          \tag{5}
\]
**说明：** 不能把 $R_{r-1}$ 上的谱直接提升到任意分子 b。正确理由是取趋于无穷的慢速整数 $l$ 使 $\rho^{2l}=p^{-o(1)}$。由归纳的谱结论，$\sum_{a\in R_{r-1}}|\widehat{U\bmod p^{r-1}}(a)|^{2l}=p^{o(1)}$（截在 $p^{-r/l}$）。这是 l 重和两份独立副本同余的概率乘 $p^{r-1}$。提升模数只能减少这个同余概率，故在 $R_r$ 上的同次矩至多 $p^{1+o(1)}$，足以给 (5)。另一面，对频率 $a$ 被 p 整除，$\widehat{UY}(a)$ 由固定 Y 及归纳控制：$Y$ 非单位的概率 $\le p^{-1/2+o(1)}$，在单位的情形取绝对值再平均。若有 $p^h$ 个这样的 a 达阈值，平均后有某个单位 y 使 $p^{h-o(1)}$ 个频率 $ya/p$ 在 $R_{r-1}$ 上达到阈值的一半，与归纳矛盾。

现反设有至少 $p^{h_1}$ 个单位频率 $a\in A$ 使 $|\widehat{UY}(a)|\ge\rho=p^{-o(1)}$，$h_1>0$ 固定。对每个 a 乘相位 $\omega_a$ 使之正实。令 a 在 A 上独立均匀，$B=aY$，则
\[
       \rho\le\mathbb E_U\left|\mathbb E_{a,Y}\omega_a e(UaY/p^r)\right|.
\]
固定正整数 j，以 Jensen 取 $2j$ 次方并展开，去掉相位，得
\[
      \rho^{2j}\le \mathbb E\,|\widehat U(B_1+\dots+B_j-B'_1-\dots-B'_j)|.
\]
其中都是 B 的独立副本。故此差以概率至少 $\rho^{2j}/2$ 落入 (5) 阈值 $\rho^{2j}/2$ 的集合中。每个给定差的概率至多为零差概率（Schwarz）。所以对任意固定 j，若 $\pi$ 是 B 的分布，
\[
                      \|\pi^{*j}\|_2^2\ge p^{-1-o(1)} .               \tag{6}
\]

由 [AJ §6](DensePivot.md) 的逆卷积提取，有 $W\subset R_r$，$|W|\le p^{1+o(1)}$，$|W+W|\le p^{o(1)}|W|$，且 $\Pr(B\in W)\ge p^{-o(1)}$。具体可使 j 在 (6) 中慢速趋于无穷，仍保次幂损失趋零；倍增序列中某一步的能量只下降 $p^{o(1)}$，二进裁剪、Schwarz 和一次稠密图提取得到 W，且可把和集的高密度通过冻结其余坐标退回 B。AJ §6 用的是差集界，其 §5 给相同的和集界。也可先用任意固定 $h'<r-1$ 取 $|W|\le p^{r-h'+o(1)}$，再让 $h'$ 慢速趋近 $r-1$。这一步不引用 (2) 本身。

令 $I_a(y)=1_W(ay)$，$\mathbb E_{a,Y}I_a(Y)\ge p^{-o(1)}$。先在 a 上平均后对 Y 作 Schwarz；可固定 $a_0\in A$，使至少 $|A|p^{-o(1)}$ 个 $a\in A$ 满足
$\mathbb E_Y I_{a_0}(Y) I_a(Y)\ge p^{-o(1)}$。据 (1)，各相交事件所涉及的 y 模 p 至少 $p^{1-o(1)}$ 种。故 $|\bar W|\ge p^{1-o(1)}$，且这些 a 的不同乘子 $a/a_0$ 令 $W\cap(a/a_0)W$ 含 $p^{1-o(1)}$ 个元素。这与 (3) 矛盾。归纳完成。

## 4. 固定参数、锋利性

若无条件 (2) 对某 $h>0$ 不成立，沿反例使 $\eta\to0$、$k\to\infty$、$p\to\infty$，在阈值 $p^{-r/k}$ 处切开，低谱总量 $\le p^{-r}$，高谱由已证为 $p^{o(1)}$。矛盾。先用 $h/2$ 得固定 k，再把 $\eta$ 缩至 $h/(4k)$ 以下。条件化事件概率 $\ge p^{-\eta}$ 时，两份 k 重和相等的概率至多放大 $p^{2k\eta}$，仍得 (2)。单位仿射变换由置换频率及相位不变。

* 只用 $r-1$ 个输入时取各自在 $[1,p]$ 均匀，任意固定 k 重和支撑至多 $kp^{r-1}$，(2) 左边至少 $p/k$。因此不能少一个输入。
* r 个输入全取短于 $p/\log p$ 的初段，$\widehat Z(1)\to1$，所以只要 (1) 有任意小次幂余量，不能把 (2) 换成所有单频均有幂节省。
* 补一个独立因子 J，若 $\max_b\Pr(\bar J=b)\le p^{-\delta}$，则无条件的 ZJ 在所有非零频率均有幂节省。取 $h<\delta/2$，由 (2) 对 $a\ne0$ 得 $\mathbb E_J|\widehat Z(aJ)|^{2k}\le p^{h-\delta}$（同一 aJ 必同余模 p 的 J）；再用 Hölder。**不**对任意删选后的单频作此主张。

前三节中，(4) 的定量组合论证包括 Ruzsa 覆盖及迭代已在 Lean 核验。其它暂为纸面推导，包括谱值、Jensen、逆卷积及参数提取。

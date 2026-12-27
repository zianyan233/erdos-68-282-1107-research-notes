# 直接检验任意靶的末项，不先取 n 的幂因子

接 Family 387。以下使用锁定的 [1.tex，主定理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L142-L162) 作为外部输入；不经过 CosetInput，不声称本地重放了外部证明。结论是原计数的双向转换，不是下界。

令 $r\ge2$ 固定，$N\ge n$，$H=N^\theta$，$\theta>0$ 固定。取 $p\le H,\ p\equiv1\bmod r$ 的素数。对正整数 t 令
\[
 c_p(t)=\frac{1}{\varphi(r)}\sum_{\substack{\chi\bmod p\\{\rm ord}\chi=r}}\chi(t),
 \quad c_p(t)=1\text{ 若 }p\mid t .
\]
它为实数。令 $C(t)$ 是上述 p 的算术平均，但若有 $\ell\mid r$ 的素数使 $r\nmid v_\ell(t)$，直接把 $C(t)$ 改为零。则对 **全部** $1\le t\le N$ 有
\[
 C(t)=1\quad(t\text{ 为 }r\text{ 次幂}),\qquad
 |C(t)|\ll_{r,\theta}H^{-1/2}\log^2(2N)\quad(\text{其余}).                  \tag{1}
\]

确实在 $K=\mathbb Q(\zeta_r)$ 取 $t^{1/r}$，若非幂且通过分歧处检查，则某 $\ell\nmid r$ 的素数上阶非 r 的倍数。K 在该处不分歧，所以 K 上仍非幂。扩张 $K(t^{1/r})/K$ 的特征 $\sigma\mapsto\sigma(t^{1/r})/t^{1/r}$ 非平凡，且所有与 r 互素次幂仍非平凡。相对判别式的范数至多 $(2rt)^{O_r(1)}$：可用 $X^r-t$ 的判别式控制其不可约因子的判别式与域判别式。对 $p\nmid rt$ 且在 K 完全分解，任取上方素点，把此特征在 Frobenius 上求值再平均互素次幂，得 $c_p(t)$；这是 $t^{(p-1)/r}$ 在剩余域中的提升的 Ramanujan 平均。K 中剩余次为一的好素点正是这些 p 的上方，各有 $\varphi(r)$ 个。由主定理取平凡表示得扩域的 Dedekind RH；再用 [Lagarias–Odlyzko–Serre 有效 Chebotarev，见定理 2.3](https://ngtriant.github.io/notes/chebotarev.pdf#page=4)。在扩张 $K(t^{1/r})/K$ 上，对每个共轭类的素理想计数误差为 $O_r(\sqrt H\log(2NH))$；非平凡特征的主项相消。次数至少二者及去掉 $p\mid rt$ 的代价均在此范围内。以固定等差列素数计数归一化给 (1)。

若省掉分歧检查，$r=8,t=16$ 就反例：$\sqrt2=\zeta_8+\zeta_8^{-1}$。这不是整数 8 次幂，却每个所测 p 都通过。

## 纯有限域数据到原义表示数

取整数 $b>1/\theta$，$D_r$ 为正整数中每个正素数阶在 $[r+1,2r-1]$ 的数（含 1）。置
\[
 V(0)=1,\qquad V(m)=\sum_{d\mid m,\ d\in D_r} C(m/d)^{2b}\quad (m>0).
\]
对任意 $0\le n\le N$，
\[
 0\le\sum_{\substack{x_1+\cdots+x_r\le n\\ x_i\ge0,\ {\rm Full}(r,x_i)}}
                V(n-x_1-\cdots-x_r)
                  -R_{r+1}^{(0)}(n)
       \ll_{r,\theta,b,\epsilon} N^{1-\theta b+\epsilon}.                   \tag{2}
\]
$R^{(0)}$ 数有序、准许零和重复；大于零与原 List 定义等价。正满重数唯一写成 $d u^r$，每个素数的阶模 r 余 j 时，$j>0$ 提走 $r+j$，$j=0$ 不提。故每个余量真正命中的路径恰一次或没有。其它每路径由 (1) 给出 $O(H^{-b}\log^{4b}N)$，核除数至多 $N^{o(1)}$。首 r 项组数 $O_r(N)$，因 $\sum_{d\in D_r}d^{-1/r}<\infty$。这证明 (2)。右端最终小于 $1/2$，因而左边的有限域和向下取整恰是原计数。

## 低阶矩直接截断的困难

把 $C(t)^{2b}$ 展开会有至多 $H^{2b}$ 的合模，而最坏误差要求 $\theta b>1$；不能把每个模数都当作小于根长 $N^{1/r}$。即使只要主项量级 $N^{1/r}$，用 (1) 的单项界仍要求 $\theta b>1-1/r$。又不能把素数配对的对角部分当成下界：展开的非对角项带符号。低阶时的对角量级本身可能来自非幂噪声。第 7 篇的变检验 Frobenius 估计要求固定算术数据，有限阶扭曲的统一版仍不能省掉这一合模问题。第 1 篇的正插值要有任意长的支撑区间，不可用来指定任意有限个素数的取值并保留全部零点条件。

[程序](kummer-filters.py) 直接用标准库，执行 python3 -B kummer-filters.py，见 [日志](kummer-filters.log)。$N=15000,H=1200$ 时 r 为 3、4、6、8，全量检验单余量精确命中，非幂最大绝对平均依次为 $56/188,48/190,47/188,48/176$；八阶不做分歧检查会把 16、4096 算进去。按实测泄漏取偶次 14、12、14、16，分别在素数靶等处与直接有序计数和移位并集比对。三阶素数 14983 有序数 348，2039 为零；二者修正均小于 $2\cdot10^{-6}$。这些计算不说明 (2) 左边的和对所有大 n 至少为一。


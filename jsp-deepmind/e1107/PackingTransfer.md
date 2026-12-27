# AM　按尾和装箱转移原 r+1 项的漏点

**研究证明稿；k 是另外加的项数，不是重写原命题。** 采用 [AA3](Return.md)、[AB](QuarticReturn.md)、[Z](PrimeRoot.md) 的原项数估计，k≥2 时另用 [AL](TangentPacking.md) 及其外部 (V) 输入。本节双计数的精确有限版本 [PackingTransfer.lean](PackingTransfer.lean) 已在原 Nat.Full 定义上核验。它不把任何解析或几何结论当作公理。

令 $r\ge3,\ P=X^{1/r}$，$\beta_3=10/7,\ \beta_4=29/17,\ \beta_r=2-1/(r+1)$（r≥5）。任意 $1\le k\le r-1$，令 $J=\{a+bj:1\le j\le Y\}\subset[X/2,X]$，b 正整数。如果只有一个点则可令 b=1。记 $B\subseteq J$ 为不能作至多 r+1+k 个 r-full 和的点。则
\[
              |B|\ll_\epsilon P^\epsilon(P^{r-k-2+\beta_r}
                                   + Y P^{-2+\beta_r}).              \tag{1}
\]
更强地，除这么多个点外，每个 n 在 k 个尾项均取纯幂、根与 b 互素时，有 $\gg_\epsilon P^{k-\epsilon}$ 个**不同尾和**能接上 r+1 项。r=3 可要求总共 r+1+k 个正立方。对照 [AK](CriticalTransfer.md)，后者在 k=r−1 给更强的全尺度上界；本节主要关注中间项数。例如每条长度 $X^{2/3}$ 的任意步长等差串上，五个正立方漏点数 $\ll X^{10/21+\epsilon}$。这不推出四个正立方逐个有解。

**证明。** 取每个尾根在固定正比例盒中，使尾和 $T(x)=\sum_{i=1}^k x_i^r\le X/4$。k≥2 时 [AL](TangentPacking.md) 给一个只依盒和 b 的根表 G，$|G|=P^{k-o(1)}$，使任意 m 有
\[
             \#\{x\in G:m+T(x)\in J\}
                   \ll_\epsilon P^\epsilon(1+Y/P^{r-k}) .              \tag{2}
\]
把 J 分成长度 $\lfloor P^{r-k-\eta}\rfloor$ 的各段即可，η 可任意小（正比例盒改变常数）。同一个尾和至多出现有界次。k=1 不需要 (V)：取所有与 b 互素的长根。若有一根 $x_0$ 可行，对任何其它 x 有 $|x-x_0|\ll bY/P^{r-1}$，且 $x\equiv u x_0\bmod b$，$u^r\equiv1\bmod b$。一个奇素数幂上单位群循环，2 幂至多两个循环因子，故这样的 u 只有 $O_\epsilon(P^\epsilon)$ 个，得到 (2)。

记 E 为 $[X/4,X]$ 上 r+1 项漏集，r=3 可直接用四正立方漏集；已有 $|E|\ll P^{r-2+\beta_r+\epsilon}$。若 n 真漏，对每个 $x\in G$ 必 $m=n-T(x)\in E$，不然只要将两个列表连接即可，允许同项。若 n 的可接尾指标至多 $|G|/2$，仍有至少 $|G|/2$ 个这类 x。因此 (2) 给出
\[
       \#\{n\in J:\text{可接指标}\le |G|/2\}\cdot |G|/2
                   \ll |E|P^\epsilon(1+Y/P^{r-k}) .
\]
即 (1)，且不同指标转为不同尾和至多损失有界倍。只使用了 r+1 项整体漏集大小，未假设其逐段分布。

**有限核边界。** Lean 的 double_count 证明给定有限尾表、目标表、余量表时，坏边数至多为余量表大小乘单余量最多邻居数；transfer 是对全部漏点套用，lift 是列表添加。并未在核内证明 (2)、$|E|$ 的解析界或正立方局部奇异级数。


# L/M. 不动 r 个纯幂，只对最后一项允许有限个系数

本篇的 L、L2、M 为 Lean 核检的**精确同余**定理。末尾解析推论仅为纸面。它和 B 不是同一量词：B 固定一个型允许多个扭曲位置，本篇固定 r 个纯幂和**仅一个**扭曲位置，但允许查表。

## 1. 命题
对固定 r≥3，有表 $b_i$，满足
\[
 \forall n\ge0\quad\exists i\quad\forall q\ge1,\ L\ge0\quad
 \exists x_1,\ldots,x_r,z>L:\quad
 \sum_{\nu=1}^r x_\nu^r+b_i^{r+1}z^r\equiv n\pmod q .
\]
真实（一般远大于 n）的左端满足原文 SumOfRPowerful。i 的选择在 q、L 之前。可以取：

* L：预先任意大的素数，表长 $r^2$。Design.lean，local_dictionary。
* L2：完全显式，不调用 Dirichlet 素数定理。$A=r-1,B=2r-1,C=3r-1$，
\[
 b_{ij}=A^{2r+1-i}B^i (B^2)^{r-j}(AC)^j,\qquad 0\le i,j<r.
\]
Dictionary.lean，explicit_dictionary。
* M：当 $r=2^e,e\ge2$，表长可减为 **3**，且 2 不可能，即使将 $b_i^{r+1}$ 放宽为任意自然数系数（不要求 r-full）。取 $d=(r-1)(2r-1)$，表为 d、d²、d³。ThreeTemplates.lean，three_templates 与 two_templates_fail。

所有定理在 Erdos1107.Template 名空间；LargeHits、body 的定义在 TemplateCore.lean。最后一项 $b_i^{r+1} z^r$ 是原文 r-full，允许它与其它纯幂相同。

## 2. 共用引理
称 b 良好，若其每个素因子 p 都满足 $r\nmid p-1$。在素域上，非零 r 次幂群阶为 H，核阶 d 整除 p−1 且不超过 r，$dH=p-1$。包括 0 的幂像有 H+1 个元素，非零系数倍亦然。Cauchy–Davenport 归纳保证 k 个单位系数之和像至少 $\min(p,kH+1)$。固定 $x_1=1$，当 $p\nmid b$ 还有 r 个可变位置；若 $p\mid b$，则 $d\le r-1$，其余 r−1 个已足。对所有 p 都有模 p 解。见 PrimeSkeleton.lean。

对 $p\nmid r$，只需改变第一根继续提升；对 $p\mid r$，若已有第一根为 1 的模 $r^3$ 解，仍能只改变第一根提升。统一规则：写 $r=hs$，$p\nmid s,\ p\mid M$，已有 $x^r+T\equiv n\pmod{h^2 M}$ 且 $p\nmid x$。取 $y=x+hMz$，模 $h^2 M p$ 下一项为 $h^2M\cdot s x^{r-1}z$，二次起各项消失，可解 z。初始分别取 $(h,M)=(1,p)$ 或 $(r,r)$。反复以 M 乘 p，再逐坐标 CRT 拼任意 q；根可加任意 q 的倍数。见 Raise.lean 与 TemplateCore.lean。

## 3. L、L2 的底层
在 $r^3$ 上要求
\[
 b+1\equiv r\lfloor n/r\rfloor\pmod{r^3}.
\]
这给 $b\equiv-1\bmod r$。取 z 为其逆，扭曲项即 b；纯根中取 $1+n\bmod r$ 个 1（指 $1+(n\bmod r)$），其余取 0，第一根为 1。L 对每个右端余类取任意大的素数 b，因 $r\ge3$，有 $r\nmid b-1$。L2 则逐位实现：基均 $\equiv-1\bmod r$。i 前进一步，用 B 替一个 A，增量模 $r^2$ 为 r。j 前进一步，用 AC 替一个 B²，$B^2-AC=r^2$，增量模 $r^3$ 为 $r^2$。故覆盖全部所需剩余类。三个因子都良好：若 $p\mid lr-1,\ 1\le l\le3$ 且 $p\equiv1\bmod r$，商 u 必 $1\le u<l$ 并有 $r\mid u+1$，只剩 r=3，l=3，u=2，迫使 p=4，矛盾。

## 4. M 的最优性
r 为二的幂时，奇数的 r 次幂模 4r 均为 1，偶数均为 0。$d\equiv1+r\bmod4r$，于是 $b_j^{r+1}\equiv1+jr$，$j=1,2,3$。取 n 模 4r 的代表 $1\le N\le4r$。若 N≤r，取 N 个纯根为 1，扭曲根取 0；若 $jr<N\le(j+1)r$，取扭曲根 1，再取 $N-jr-1$ 个纯根为 1。都留有奇单位项供 Dyadic.lean 的逐位提升。奇素数用第 2 节良好性。反之，任一系数 c 只能给 $[0,r]$ 或 $c+[0,r]$ 模 4r。三个余数 $r+1,2r+2,3r+3$ 均不属于前者，在回绕段也不可能，单个平移最多命中其一。故至少三个。

## 5. 全局推论及边界
把 L2 产生的良好型按所服务的 n 类使用。小素数处可以固定其它根到提升阈值的模类再提升，得固定正局部密度。大素数不除系数处与 B/C 相同，r=3 按 K 的估计取 $n^{-\epsilon}$ 下界亦足。于是依 G/I 所引用的纯幂 K*，几乎所有 n 可仅用 r 个正纯幂与一个指定短扭曲项；每个充分大的 n 可仅用 2r 个纯幂和一个扭曲项（加入的 r 个根在小素数阈值内先取 0）。这些解析推论**未**做完整 Lean 验证。

这里的局部定理没有任何无界外推。要解决原题仍需去掉逐点推论中多出的 r 个纯幂，或者另给足够的构造/反例。

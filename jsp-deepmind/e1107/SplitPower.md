# 有大立方部的商：原四个正三重数，固定幂增益

## 1　整式定理，完整 Lean 核验

以 $H,A,u$ 表正整数。令 p 是大于 5 的素数，$3\mid p-1,\ 5\nmid p-1$（例如 7、13、19）。若 $(Au,30p)=1$ 且
\[
        10^{770}p^{396}A^{91}u^{39}\le H^{25},\qquad
        H\le Au^2\quad\text{或}\quad 10^{70} A^5 H\le u^3,             \tag{1}
\]
则 $H^5 A u^3$ 是四个正 3-full 数之和，即满足原题 r=3 的项数和 Nat.Full。末行的“或”只管两个上限，第一条下限始终要满足。

更一般地可取正整数 R，要求每个 $q\mid A$ 都有 $q\mid R$ 或 $q\mid H$ 或 $q^3\mid A$（q 为素数）。此时只要
\[
\begin{split}
 (AuR,30)&=1,\quad (uR,p)=1,\\
 10^{770}p^{396}R^{66}A^{25}u^{39}&\le H^{25},\\
 H\le Au^2\qquad &\text{或}\qquad 10^{70}R^6 H\le A u^3 .              \tag{2}
\end{split}
\]
取 $R=A$ 即 (1)。例如 A 为 7，取 p=13，u 与 390 互素；A 为 2039，取 p=7，u 与 210 互素。这里 **A 自身可不满足原项数**，并未依赖 A 可表。相对 [FreeFifth](FreeFifth.md)、[RootCloud](RootCloud.md) 的一般商 $m=Au^3$、H 下限 $m^{3/5-o(1)}$，当 A 固定时，u 的下限指数（指 H 相对于 u 的指数）由 $9/5-o(1)$ 下降到 $39/25$，且只损失常数。这不是把一般 m 的上端推到了这一尺度。

## 2　分裂模恒等式

记 $W=243000000,\ 3W=30^6$。取 $d=p^a,\ a\ge0$ 使
\[
       Au^2\le H d^{11},\qquad 10^{70} R^6 H d^{36}\le Au^3.           \tag{3}
\]
若 $H>Au^2$，取 d=1；否则选择最小的使 $H d^{11}> Au^2$ 的 p 幂。于是 $H d^{11}\le p^{11}Au^2$，而
\[
 H^{25}(10^{70} R^6 H d^{36})^{11}
       =10^{770}R^{66}(H d^{11})^{36}\le H^{25}(Au^3)^{11}.
\]
(3) 的有限版本也可独立使用。

拟取 $D=dh,\ t=u-W\ell h^5$，故
\[
   u^3-t^3=W\ell h^5 T,\quad T=u^2+ut+t^2.
\]
这样 $h^5$ 方向无需研究立方根的分布。$d^5$ 方向让 t 落在 u 乘**非平凡三次单位根**上，反过来用五次幂自同构确定 h 的剩余类。这和先给整个 D、再找一个小立方根不同。

## 3　两个表格的顺序

先取 $\ell$ 满足
\[
\begin{split}
 1300000000 R H d^{11}\le A\ell u^2&\le1300010000 R H d^{11},\\
 A\ell u^2&\equiv980H d^6\bmod 720,\quad
 W\ell\equiv u\bmod R,\quad p\nmid\ell .
\end{split}
\]
模 720 及 R 的单位条件由 (2) 保证。区间按 $\ell$ 计长度至少 $10000R$，同一类中取相邻两数，至少一数不被 p 整除。

若 $d>1$，$(\mathbb Z/d^5)^\times$ 的阶被 3 整除且与 5 互素。取三阶元 $\omega$，则 $1-\omega$ 为单位：否则模 p 有 $\omega=1$，而 $\omega^2+\omega+1$ 为单位，乘以 $1-\omega$ 等于零给出矛盾。故 $\omega^2+\omega+1=0$。按
\[
       h^5\equiv u(1-\omega)/(W\ell)\pmod {d^5}
\]
唯一取 h 的单位类；$d=1$ 时该条件空。再取 $h\equiv1\bmod 720R$。周期为 $720Rd^5$，可使
\[
                 1000000 R d^5\le h\le1001000 R d^5.
\]
于是 $d^5\mid T$，且 $R\mid t$。由 (3)
\[
 100W\ell h^5\,(Au^2)
 \le (100 W\cdot1300010000\cdot1001000^5)R^6H d^{36}\le Au^3.
\]
特别 $99u\le100t$ 且 $t\le u$。

## 4　一次扫描落地

由于 $2160\mid W$，$T\equiv3u^2\bmod2160$，故以 $k=Hdh$ 有
\[
 A\ell T\equiv3 d^5(980 k)\pmod {2160d^5}.
\]
另一方面 $2.96 u^2\le T\le3u^2$ 及两个表格给
\[
              3804 d^5 k\le A\ell T\le4020 d^5 k .
\]
因此 $A\ell T=3d^5(980 k+720v)$，有整数 $2k/5\le v\le k/2$。代入
\[
 x=4v^2+2kv-k^2,\qquad y=9k^2+6kv-4v^2,\qquad z=4k^2-4kv-4v^2
\]
三者严格正，而 $5x^3+y^3+4z^3=k^5(980k+720v)$。故
\[
 H^5 A u^3=5\cdot30^6x^3+30^6 y^3+4\cdot30^6 z^3+H^5 A t^3.
\]
R 的覆盖条件正好补全末项的每个小重数素因子。

## 5　不用固定 u 的互素类（纸面推论）

对任意固定 $\epsilon>0$，$0\le\theta<1/10$，对充分大的**任意** u，若
\[
 (A,30)=1,\quad 1\le A\le u^\theta,\qquad
 A^{91/25}u^{39/25+\epsilon}\le H\le u^{3-8\theta-\epsilon},
\]
则仍有原四项。令 g 为 u 中 2、3、5 三个素数的全部幂因子之积。若 $g\ge u^{\theta+\epsilon/5}$，对 $N=A g^3$，[FreeFifth §1 的 rich_eventually](FreeFifth.md) 适用：$g^3\mid N$，根基至多 30，且 $\log_N g^3$ 有一致严格下界大于 $3/4$。将表示逐项乘 $H^5(u/g)^3$ 即可。否则用 $u'=u/g$，$10^{70}A^5H\le (u')^3$。用固定模 15 进程的素数定理，在 $(\log^2 u,2\log^2 u)$ 取 $p\equiv7\bmod15$ 且 $p\nmid Au'$，可行因为该窗合格素数多于 $O_\theta(\log u)$。下限也有幂余量，所以 (1) 对 $u'$ 适用，乘回 $g^3$。这里固定模素数定理也可由 [Harper 讲义所述 Siegel–Walfisz](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11) 得到。

## 6　核验与实测

[SplitUnit](SplitUnit.lean) 验三阶元、可逆五次、非平凡分枝；[SplitGrid](SplitGrid.lean) 验区间和 CRT；[SplitWindow](SplitWindow.lean) 验实窗、合模及整 v；[SplitAssemble](SplitAssemble.lean) 验正性、原义满数及 (3)；[SplitPower](SplitPower.lean) 的 split_power 和 split_original 是 (2)、(1)。上述 5 份逐个以本目录 lean-one.sh 编译，19 条公理报告只含标准公理的子集。§5 用外部的素数定理，未声称此推论在 Lean 里。

运行 `python3 -B split-power.py`，取[旧漏点](cubic-1e9.log)中与 30 互素的全部 13 个作 A，H、u 分别在接近 q 的八次方和五次方处按确定规则选取，故固定幂超过旧上端。[结果](split-power.log) 记录 n 的 60296–62497 位二进制长度及 n 连同四项的哈希。Python 实验与一般定理是独立检验。

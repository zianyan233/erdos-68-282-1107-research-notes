# AI　任意五次幂窗上的四个正三重数：无固定乘子版

**不使用外部解析猜想。** [FreeFifth.lean](FreeFifth.lean)、[FifthWindow.lean](FifthWindow.lean)、[FifthSmooth.lean](FifthSmooth.lean)、[FifthRich.lean](FifthRich.lean) 以及它们导入的本地文件包含从多项式恒等式、短筛、提升、实区间、整数尺度到最终量词的 Lean4 证明。命名空间 Erdos1107.Flex。3-full 即原文 Nat.Full 3；结论 PositiveFour n 比 SumOfRPowerful 3 n 强，四项均正，可重复。

## 1　结论

令 \(\omega(m)\) 为不同素因子数，
\(T(m)=[10(8\cdot 6^{\omega(m)}+1)]^{40}\)。

* **有限定理 arbitrary_fifth**：正整数 \(H,m\) 满足
\[
 H T(m)\le m,\qquad T(m)^{24}m^3\le H^5
 \quad\Longrightarrow\quad H^5 m \text{ 有四项表示}.
\]
若筛得更小的实际参数 \(j\)，可把 \(T(m)\) 换成 \([10(j+1)]^{40}\)（fixed_parameter）。
* **fifth_window / fifth_eventually**：对任意固定正整数 q，所有充分大 n 上，同时对全部 \(H^5\mid n\)，只须
\[
 n^{3q+1}\le H^{20q},\quad H^{6q}n\le n^q.
\]
即任意固定 \(\varepsilon>0\)，可用 \(n^{3/20+\varepsilon}\le H\le n^{1/6-\varepsilon}\)。特别地，H 可以是单个大素数；无需 H 为偶数、避开 3 或有稠密除数。相对 [AF](Quotients.md)，这去掉了 \((3600h)^5\mid n\) 与连续除数比条件，但在上、下端都损失小因子。
* **smooth_fifth / smooth_eventually**：对固定整数 \(q\ge8\)，改用 \(G^5\mid n,\ n^{6q+1}\le G^{40q}\)，且所有 \(p\mid G\) 满足 \(p^{40q}\le n\)。此式不设 G 的额外上限。
* **rich_fifth / rich_eventually**：同样固定 \(q\ge8\)，只要存在 \(g\mid n\)，\(n^{3q+1}\le g^{4q}\) 且 \(\operatorname{rad}(g)^{40q}\le n\) 即可。根基是所有不同素因子的乘积。特别地（high_power），可取 \(g=a^k\mid n\)，只需 \(a\le n^{1/(40q)}\) 和 \(g\ge n^{3/4+1/(4q)}\)。故固定 \(a\ge2,\varepsilon>0\)，全部充分大、含 \(a^k\ge n^{3/4+\varepsilon}\) 为因子的 n 均可表示。

这是**子族逐点**，不是几乎处处的证明，更没有覆盖全部大 n。比如足够大的素数根本不满足这些整除条件。不存在“先固定 H，得到所有大 m”的结论。

## 2　把三个立方压成一次式

以奇数 \(j\ge1\) 为可调参数，记
\[
\begin{aligned}
 b&=3j+1,\qquad S=6b(b+1)j(j+1)(2j+1),\\
 F&=81j^6+243j^5+315j^4+225j^3+93j^2+21j+2,\\
 x&=4v^2+2jkv-j^2 k^2,\\
 y&=(2j+1)^2 k^2+2(2j+1)kv-4v^2,\\
 z&=(j+1)^2 k^2-2(j+1)kv-4v^2 .
\end{aligned}
\]
直接展开有
\[
 (b+1)x^3+y^3+bz^3=k^5(F k+S v).
\]
其中 \(8\mid S,\ 2\mid z\)。令 \(l=\lfloor(\sqrt5-1)jk/4\rfloor\)，等价地用自然数二次不等式 \(4l^2+2jkl\le j^2 k^2\) 的最大解。若 \(1\le v-l\le k/10\)，则 \(x,y,z>0\)（正区间右端为 \((\sqrt5-1)(j+1)k/4\)，且 y 也为正）。参见 [Flex.lean](Flex.lean)、[FlexArc.lean](FlexArc.lean)。

## 3　选择 j 的两个约束

当 H 奇、m 偶时选 \(F H\equiv m\pmod8\)。这总能做到，因为 \(j\equiv1,3,5,7\bmod8\) 分别给 \(F\equiv4,6,0,2\bmod8\)。其余情形可任选一个奇类。还要让 \(b(b+1)\) 避开 m 的所有奇素因子。3 自动避开；每个 \(p\ge5\) 删两个类。对 s 个这样的素数，区间 \(1\le j\le L\) 中符合者与
\[
 \frac L8 \prod_{p}(1-2/p)
\]
之差的绝对值至多 \(3^s\)：用包含排除，每次展开有保留、删第一类、删第二类三种选择，然后用 CRT 逐项计数。取 \(L=8\cdot6^s\) 时，若 \(s>0\)，主项至少 \((18/5)^s>3^s\)，若 \(s=0\) 直接取奇代表。故可取 \(j\le 8\cdot6^{\omega(m)}\)。参见 [SmallSieve](SmallSieve.lean)、[SieveBound](SieveBound.lean)、[FlexSelect](FlexSelect.lean)。

令
\[
 g_0=\prod_{\ell\mid S,\,\ell\nmid 2m}\ell,\quad
 w=g_0^6,\quad B=wS .
\]
这里和下文涉及素数的乘积只取不同素数。于是 \(w\equiv1\bmod8\)，且 \(w(b+1)x^3,wy^3,wbz^3\) 皆 3-full：奇支撑由 w 吸收，b 的 2 由 z 吸收。另一个关键性质：如果奇素数 \(\ell\mid S\) 且 \(\ell\nmid b(b+1)\)，则 \(\ell\nmid F\)。原因是 F 模 \(3,j,j+1\) 均等于 2（作为整除恒等式），且 \(2j+1\mid64F+1\)。

## 4　第四项：同时跨过模数和实空隙

取 \(p\mid b+1\) 任一素因子，必有 \(p\ge5,p\nmid m,p\mid B\)。记 \(T\ge [10(j+1)]^{40}\)。此即界住 \(100,p,B,2w[F+S(j+1)]\) 的一个宽松上界。取 \(D=p^a\) 为 \(HTD^6\le m\) 的最大 p 幂，\(k=HD\)。由
\[
 HTD^6\le m < HT^7D^6,\qquad T^{24}m^3\le H^5
\]
得到
\[
 T^{14}D^{15}\le m,\qquad T^8m^2\le k^3 .
\]
令 \(M=BD^5,\ U=m-wD^5(Fk+S(l+1))\)，则 \(U\ge m/2\)。有
\[
 m\equiv U+wFHD^6\bmod B,\qquad p\nmid U .
\]
若奇素数 \(\ell\mid B,\ell\mid U\)，则必有 \(\ell\mid H\)：否则先由 \(\ell\nmid m\Rightarrow\ell\mid w\) 排除 \(\ell\nmid m\)，再用 j 的避让及上节知 \(\ell\nmid wFD\)，矛盾。若 \(2\mid U,2\nmid H\)，则 \(2\mid m\) 且 \(U\equiv m-FH\equiv0\bmod8\)。

取 \(1\le A\le B,\ A\equiv U\bmod B\)，令 \(Q\) 为 A 的素因子中不整除 B 者之积。求
\[
 At^3\equiv U\bmod M,\quad Q\mid t .
\]
第一式从模 B 的 \(t=1\) 每次提升一级 p：在模 \(L=Bp^i\) 处把 \(t\) 换成 \(t+Lh\)，导数 \(3At^2\) 在 p 处可逆，二次及更高余项均被 \(Lp\) 整除。再用 CRT 得模 \(MQ\) 的解。所有正解都给 \(H^5At^3\) 为 3-full：若素数来自 A，或由 Q、H 吸收，或为 2 且 \(8\mid A\)。

又 \(A(MQ)^3\le U\)，故可在这条进程取 \(At^3\le U\) 的最大正 t。记 \(r=(U-At^3)/M\)，则
\[
 r^3\le27A Q^3 U^2,\qquad 40^3\cdot27A Q^3 U^2\le k^3.
\]
第一式是 \(U< A(t+MQ)^3\) 的立方隙估计，第二式用 \(A,Q\le T\) 和上面的尺度。因 \(k\ge40\)，可取 \(v=l+1+r\) 落在第 2 节正区间中，得到精确和
\[
 H^5m=w(b+1)x^3+wy^3+wbz^3+H^5At^3 .
\]
详见 [FlexWeight](FlexWeight.lean)、[FlexLift](FlexLift.lean)、[FlexGap](FlexGap.lean)、[FlexScale](FlexScale.lean)、[FlexHeight](FlexHeight.lean)。

## 5　量词与派生

\(a^{\omega(m)}\le a^a m\)（小于 a 的素因子至多 a 个，其余以自身代替 a）。故对每个固定正整数 d，\(T(m)^d\le C_d m\)，其中 \(C_d=90^{40d}(6^{40d})^{6^{40d}}\)。取 \(n\ge C_{48q}\) 得 \(T(m)^{24q}\le n\)，两条指数窗立刻给第 1 节有限不等式。这里的常数非常大，不是实用试验阈值。

对 G，从满足 \(H^{40q}\le n^{6q+2}\) 的 G 的除数里取最大 H。若还小于下界 \(n^{(6q+1)/(40q)}\)，就能继续乘 \(G/H\) 的任一素因子，不超上界。所以 H 落在参数 2q 的指数窗中；上端换算用 \(q\ge8\)。

对 g，令 G 是 \(G^5\mid g\) 的最大正整数，\(z=g/G^5\)。由最大性每个素因子在 z 中的阶至多 4，故 \(z\mid\operatorname{rad}(g)^4\)。于是
\[
 n^{6q+2}\le g^{8q}=G^{40q}z^{8q}
 \le G^{40q}\operatorname{rad}(g)^{32q}\le G^{40q}n .
\]
且所有 \(p\mid G\) 有 \(p^{40q}\le n\)。适用上一段。

## 6　独立整数复核

运行 `python3 -B free-fifth.py`，见 [日志](free-fifth.log)。按 H、m 的 64 个模 8 组合及一例 \(H=2^{19937}-1\) 直接构造。脚本把 Q 改成 A 中与 B 互素的最大因子，仍然 \(Q\le A\)。用整除、整数平方根与立方根，不用浮点。另可给 H 和 m 两个命令行参数（可用 0x），输出十六进制证书及逐项校验摘要；拒绝不合所选充分阈值不代表无解。全称结论依靠证明而非这些实验。


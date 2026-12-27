# BE　允许只到第三、第四重的混合整除窗

以下都是 r=3、原文 Nat.Full、至多四项的**逐点子族**。不用 (K)、(V) 或三立方的密度猜想。§1 的第一条与 §2 的整个整数构造由 Lean 4.36 验证；§3、4 另用外部已知定理，分析部分未形式化。仍不适用于一般无大幂因子的整数。

## 1　便于使用的三种结论

给定 $\epsilon>0$。正整数 n 充分大，$K$ 为满足
\[
        K^3\mid n,\qquad K^6\le n^{1-\epsilon}
\]
的任意正整数。记
\[
 G=(n,K^5),\quad Q=K^5/G,\quad m=n/G,\quad P=\prod_{p\mid Q,\ p\equiv1\bmod3}p .
\]
有如下充分条件，各自足以使 n 为四个**正** 3-full 数之和：

1. $P=1$ 且 $G^4\ge n^{3+\epsilon}$。没有限制 $2,3$ 的次数。见 [MixedWindow.lean](MixedWindow.lean) 的 mixed_window_eventually。Lean 对任意固定 $q\ge1$ 写成 $\epsilon=1/q$ 的整数幂不等式，最终输出原文的 List 命题。所有充分大的 n 同时对所有满足条件的 K 成立。
2. 任意 P，$G^4\ge n^{3+\epsilon} P^2$。用 [Burgess 短特征和定理](https://campus.lakeforest.edu/trevino/BurgessTalk_INT.pdf#page=5)。
3. P 只有一个素因子（即单个素数），$G^4\ge n^{3+\epsilon}P^{5/(2e^{2/3})}$，此处分母中的 e 是自然对数的底，P 的指数约 1.284。另用 [Pollack 定理 1.2](https://www.pollack-math.net/hudson.pdf#page=2)。

**区别于只用五次幂**：取 $K=HR,\ n=H^5R^4m,\ (m,R)=1$，此时 $G=H^5R^4$，$Q=R$。第一条的窗在 $HR^2$ 与 $(H^5R^4)^{1/3}$ 之间，两端各留小幂。$H\ge R^{1+\delta}$ 即有幂宽（$\delta>0$ 固定）；直接剥除 $R^4$ 再用 [AI](FreeFifth.md) 于 $H^5m$，上界只有 $H^{5/3}$，要与这个新窗相交都得 $H\gtrsim R^3$。即使 R 为 1 mod 3 的素数，第 3 条仍给幂增益。例如 H、R 为两个相近于 $R^2$、R 的不同大素数，m 取相近于 $R^{4.1}$ 的第三个素数：这时 $K^6$ 指数为 18，n 指数 18.1，$G^4$ 的指数 56，$3\cdot18.1+1.284<56$，而 m 远超 $H^{5/3}$。存在这种变尺度子族可用基本的倍区间素数定理；R 不必限定在具体数列。取 $K=HRV$，还可容纳 $n=H^5R^4V^3m$ 且 $(m,RV)=1$，此时 $Q=RV^2$。

这些条件仍要求相当大的第五重成分。比如 $\gcd(n,K^5)\mid K^4$ 时有 $G^4\le K^{16}\le n^{8/3}$，不能达到第 1 条。**K³|n 是入口，不是单独充分条件。**

## 2　整数推导及形式证明

### 2.1　把因子区分开

更一般地给定 $G,m,K,Q>0$，$G$ 为 3-full，
\[
         K^5=GQ,\qquad (m,Q)=1,\qquad n=Gm.
\]
§1 取 gcd 恰好满足：$K^3\mid G\mid K^5$ 使每个 $p\mid G$ 都有 $p^3\mid G$，且 $Q\le G$。不要求 $G,Q$ 互素。

沿用 [AI §2–3](FreeFifth.md) 的 $b_j=3j+1,F,S,x,y,z$ 及 $w,B=wS$。按 $H_0=KQ$ 与 m 选 j：奇数，保证 $b_j(b_j+1)$ 避开 m 的奇素因子，$H_0$ 奇且 m 偶时还须 $m\equiv F H_0\bmod8$。有 $j\le8\cdot6^{\omega(m)}$。令
\[
 L_0=[10(8\cdot 6^{\omega(m)}+1)]^{40},\qquad
 T=6 L_0^2 6^{\omega(Q)}, \qquad B\le L_0 .
\]
这里 $\omega$ 是互异素因子数。$8,9\mid B$，后者因 $3\mid j(j+1)(2j+1)$。

**扭转条件**（twists，X 正整数）。对任何 $(A,Q)=(U,Q)=1$，存在正的 3-full 数 $C\le X$，使 $C\equiv1\bmod B$，且
\[
                  AC y^3\equiv U\bmod p                              \tag{1}
\]
对每个 $p\mid Q,\ p\nmid B$ 分别有解。X 为 1 时，$p\equiv2\bmod3$ 自动成立，3 已含在 B。这里的 B 是上述构造实际使用的模数；为便于调用，with_twists 对每个 $9\mid B\le L_0$ 的正 B 取同一 X。

**有限条件**：
\[
                 KQT\le m,\qquad T^{24}X^2m^3\le G .                 \tag{2}
\]
在扭转条件下，这足够构造正四项。[MixedFifth.lean](MixedFifth.lean) 中 mixed_fixed 允许更小的实际 T。

### 2.2　选实窗和种子

选任一素数 $p_0\mid b_j+1$，必有 $5\le p_0\le T$ 且 $p_0\nmid m,\ p_0\mid w$。取最大的 $D=p_0^a$ 使 $KQTD^6\le m$，故 $m<KQT^7D^6$。令 $k=KD$，$\ell=\lfloor(\sqrt5-1)jk/4\rfloor$。所需等式除掉 G 后为
\[
 m=AC t^3+Q wD^5(Fk+S v) .                                      \tag{3}
\]
相对 AI，**实参数的 K 未乘 Q**，而等差进程的步长额外乘 Q。定义
\[
         U=m-QwD^5(Fk+S(\ell+1)),\qquad M=B D^5 Q.
\]
有 $m/2\le U\le m,\ (U,Q)=1,\ p_0\nmid U$。又 $m\equiv U+wF(KQ)D^6\bmod B$。因此由 AI 的 shared，若素数 $p\mid (B,U)$，要么 $p\mid KQ$（因 $p\nmid Q$ 必有 $p^3\mid G$），要么 $p=2,\ 8\mid U$。

需小代表 $A\equiv U\bmod B$ 且 $(A,Q)=1$。取最小正代表 $a_0\le B$，写为 $a_0=3^h(3i+d)$，$d=1$ 或 2。对 $p\mid Q,\ p\nmid B$（均 ≥5），在 $j'\equiv i\bmod B$ 上筛去 $p\mid(3j'+1)(3j'+2)$ 两类。[MixedSieve.lean](MixedSieve.lean) 给 $0\le j'<B(6^{\omega(Q)}+1)$。故 $A=3^h(3j'+d)\le T$ 有所需性质，$p\mid(B,Q)$ 则由 $p\nmid U$ 自动排除。

取扭转 C，先从 $t=1\bmod B$ 出发，解
\[
                       ACt^3\equiv U\bmod M.
\]
先逐级提升 $D^5$（$p_0\mid B$）；再逐个加入 Q 的质因数，**计重数**。若 p 新出现，用 (1) 与 CRT；若已出现且不是 3，因为 $p\nmid U$，导数是单位，可以逐次提升。若 $p=3$，当前模数 $M'$ 是 9 的倍数，$t\mapsto t+(M'/3)z$ 在模 $3M'$ 下使 $ACt^3$ 增加 $M'ACt^2z$，高次项都被 $3M'$ 整除。因此即使 $Q,B,D$ 互相重叠也可提升。

令 R 为 A 的素因子中不整除 B 者之积，则 $R\le A\le T,\ (R,M)=1$。合并 $R\mid t$ 得模 MR 的一个类。这个类里的每个正 t 都令 $GACt^3$ 为原义 3-full。C 单独已满，A 在 B 上的素因子由上面的 shared 及 $8\mid B$ 处理，其余由 $R\mid t$ 处理。以上见 [MixedLift.lean](MixedLift.lean)。

### 2.3　相邻立方不跨窗

[MixedScale.lean](MixedScale.lean) 给
\[
        T^{14}X D^{15}Q^3\le m,\qquad T^8 X m^2\le k^3.
\]
第一式平方乘 $T m^3$，由 (2) 得至多 $GQ^6 T^5D^{30}=(KQTD^6)^5\le m^5$，第二式平方乘 $T^8$ 得至多 $Gm<K^6 T^7D^6$。因而
\[
            AC(MR)^3\le U,\qquad 40^3\cdot27 A C R^3 U^2\le k^3.
\]
取类里不超过 $(U/(AC))^{1/3}$ 的最大整数 t，必正，且 $U-ACt^3=Mr$，其中 $r\ge0$。与下一个立方比较得 $(Mr)^3\le 27 AC(MR)^3 U^2$，所以 $40r\le k$。此时 $k\ge40$，$v=\ell+1+r$ 满足 $1\le v-\ell\le k/10$。代回 (3) 乘以 G，
\[
       n=w(b_j+1)x^3+wy^3+wb_j z^3+GACt^3 ,
\]
均正且 3-full。这里 x、y、z 正是 AI 的二次式。

### 2.4　没有把有限条件偷换成最终量词

对固定正整数 q，充分大 n 上，$T^{24q}\le n$，由 $mQ\le n,\ T\le\mathrm{budget}(mQ)^4$ 及 AI 的 small_cost 得到。故
\[
               K^{6q}n\le n^q,\quad n^{3q+1} X^{2q}\le G^{4q}         \tag{4}
\]
蕴含 (2)：前式用 $G(KQ)=K^6$，后式用 $Gm=n$。[MixedWindow.lean](MixedWindow.lean) 给这个整数门槛及 $P=1$ 的无附加条件版。取 $q>1/\epsilon$ 即含 §1 第一条。$P>1$ 时的 (4) 仍须实际提供扭转，下面是两种提供方式。


## 3　一般余模的短扭转

以下 n 大，$B\le L_0=n^{o(1)}$，所有隐常数允许依固定小数 $\eta>0$。只须找到 $a$，
\[
  1\le a\le Y=\lfloor P^{1/4} n^\eta\rfloor,\qquad
  a\equiv1\bmod B,\qquad (a,Q)=1,
\]
并使 $p\mid P,\ p\nmid B$ 时 $a$ 在单位的立方商群中与 $U/A$ 同类。则 $C=a^4$ 可用，因为 $a^4/a$ 是立方；模其它 $p\mid Q,\ p\nmid B$ 时立方映射是双射。此有限归约由 [MixedTwist.lean](MixedTwist.lean) 的 split_window 证明。

令 $P_0=\prod_{p\mid P,p\nmid B}p$。模 $P_0$ 的单位按立方类分为 $3^{\omega(P_0)}=n^{o(1)}$ 类。用该商群的特征展开目标类。主特征给的计数（尚未除以类数）为
\[
   \frac{Y}{B}\prod_{p\mid Q,\,p\nmid B}(1-1/p)+O(2^{\omega(Q)})
                     \ \ge\ Y n^{-o(1)} .
\]
这里用普通容斥，乘积甚至可粗界为 $2^{-\omega(Q)}$。非主特征的非平凡分量给平方自由导子 $d\mid P_0,\ d>1$ 上的本原特征 $\chi$。把除 d、B 以外的 Q 素因子逐个容斥，每个项形如 $a=v j,\ j\equiv v^{-1}\bmod B$，其中 $(v,dB)=1$。由于 $(B,d)=1$，抽去常数特征值后是长度不超过 Y 的**连续**特征和。由 [Burgess 界，Treviño 讲义](https://campus.lakeforest.edu/trevino/BurgessTalk_INT.pdf#page=5)，任意固定整数 $r\ge2$ 与 $\delta>0$，每个这样的和至多
\[
      O_{r,\delta}\left(Y^{1-1/r}P^{(r+1)/(4r^2)+\delta}\right).
\]
除以 Y 后为 $O(n^{-\eta/r+1/(4r^2)+\delta})$，先取 $r>1/\eta$ 再取 $\delta<\eta/(4r)$ 有固定幂节省。因 $P\le Q\le n$，所有估计一致于 B、目标立方类和 Q。容斥项数和特征数均 $n^{o(1)}$，故所需 a 存在。这给 $X=Y^4\le P n^{4\eta}$。取 $8\eta+1/q<\epsilon$，(4) 即成立。这里、下节所用 $L_0=n^{o(1)}$ 均指一致的上界，并不要求它趋于无穷。

## 4　单个分裂素数

设 $P=p$ 为素数。若 $p\mid B$，可取 $C=1$。否则令 $\chi$ 为模 p 的三次本原特征，核恰是立方类。令 $\lambda=1/(4e^{2/3})$，以下证明存在
\[
       1\le x\le p^\lambda n^\eta,\qquad x\equiv1\bmod B,\quad (x,Q)=1,
                                  \quad \chi(x)\ne1.              \tag{5}
\]
于是 $C=1,x^4,x^5$ 的特征值各异，必有可用者，且三个 C 都是 3-full。这里不能只用“存在小非剩余”就假设同时满足模 B 和其他素数的条件。

* 每个模 B 单位类 y 都有正代表 $r_y\le n^{o(1)}$ 与 Q 互素；用 §3 首个容斥公式换起始类即可，例如只需搜到 $B\cdot 5^{\omega(Q)+1}$。若 $p<n^{\eta/3}$，固定一个 p 处非剩余以及 B 处的 1，用同样论证、步长 $Bp$，直接取得 (5)。
* 假设 $p\ge n^{\eta/3}$，却无 (5)。则 $\psi(y)=\chi(r_y)$ 是模 B 的特征。确实 $r_1,\ r_y r_{y^{-1}},\ r_y r_z r_{(yz)^{-1}}$ 都是 $n^{o(1)}$、与 Q 互素且等于 1 mod B，故均有特征值 1。这三式给单位、逆与乘法。
* 模 $pB$ 的特征 $\chi\overline\psi$ 阶恰为 3，因为 $p\nmid B$ 且 p 分量非平凡。用 [Pollack，Bounds for the first several prime character nonresidues，Theorem 1.2 及紧随说明](https://www.pollack-math.net/hudson.pdf#page=2)：对固定 $\delta>0$，有 $\kappa>0$，超过 $(pB)^\kappa$ 个不整除 $pB$ 的素数 $\ell\le(pB)^{\lambda+\delta}$ 使该特征不为 1。取 $\delta<\eta/2$。因 $p\ge n^{\eta/3}$，可删掉全部整除 Q 的 $O(\log n)$ 个素数。余下任取 $\ell$，令 $x=\ell r_{(\ell\bmod B)^{-1}}$，则 $\chi(x)=\chi(\ell)\overline{\psi(\ell)}\ne1$，且满足 (5)，矛盾。

故可取 $X=\lfloor p^{5\lambda}n^{5\eta}\rfloor$。选 $10\eta+1/q<\epsilon$ 得 (4)。这里用的是阶 3 版 $u_3=e^{2/3}$，不是二次非剩余的 $u_2=\sqrt e$。

## 5　实测、范围与反例检查

[搜索素数脚本](mixed-primes.py) 与 [结果](mixed-primes.log) 给出五个 Proth 形参数。重现只需在本目录运行 `python3 -B mixed-fifth.py >mixed-fifth.log`，脚本对每个 $p=u2^s+1$ 都验 $u$ 奇、$0<u<2^s$ 及 $b^{(p-1)/2}\equiv -1\bmod p$。这证明 p 为素数：任一素因子上的 b 的阶被 $2^s$ 整除，故该素因子超过 $\sqrt p$。以下三者不同：
* H 为 1571 比特素数；R 分别取 850 比特的 8 mod 9 素数或 851 比特的 7 mod 9 素数；
* m 取 3411 或 3410 比特素数；$V\in\{1,2,3,11,30,330\}$。
* $n=H^5R^4V^3 m$，$K=HRV,\ Q=RV^2$。因 m、H、R 互异且 V 无平方，n 唯一非平凡五次幂除数为 $H^5$。实测每个都有 $m>H^2,\ H^{20}<n^3$，连剥去 $R^4V^3$ 后也越过 AI 的窗（这些有限点不能直接用含“充分大”的判据正推或反推）。

[整数实测](mixed-fifth.log)：24/24 目标完成，14,661–14,690 比特，五个确实使用 $a>1$ 的四次扭转。首批仅 $V=1,30,330$ 时全部 $a=1$，未覆盖代码分支，故扩入另外三个 V。脚本用实际常数直接验证实窗和模数，不是声称满足 (2) 的保守常数。模 3、5 的重复提升、未在 B 中的 11，以及大分裂和非分裂素数均有经过。生成的 [MixedWitness.lean](MixedWitness.lean) 中 24 个 range 与 24 个 original 由内核直接证明，返回原文 SumOfRPowerful 3 n；Proth 素性由整数脚本单独核对，不是 Lean 表示证书的假设。上述 24 个点的表示不依赖 Burgess 或 Pollack。


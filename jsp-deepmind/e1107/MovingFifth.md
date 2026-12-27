# AO　扩大五次幂窗：移动模数、稠密的进程以及极短进程

**原四项；几乎处处，不是全解。** 与 [AI](FreeFifth.md) 使用同一整数恒等式及小筛。主结论不依赖弱 Bombieri–Lang 或 Vojta。另单列一个可选的条件加强。下面隐常数均可依固定参数，H、M 趋于无穷。令
\[
     H^{5/3}\le M\le H^2,\qquad D_0=(M/H)^{1/6},\qquad
     R=D_0\,M^{1/3}/D_0^5=(H^2/M)^{1/3}.
\]
在 $M\le m\le2M$ 中任取一条由 Y 个不同整数组成的等差串。记 E 是其中使 $H^5m$ 不能写作四个严格正的 3-full 数之和的 m 的集合。则：

1. 任意固定 $\epsilon>0$，有
\[
                    |E|\ll_\epsilon M^\epsilon (Y+D_0^{10})/R.       \tag{AO1}
\]
特别地对任意固定 $\kappa>0$，若 $M\le H^{2-\kappa},\ Y\ge D_0^{10}$，则有幂节省的例外。$D_0^{10}\le M^{5/6}$。即使对整个商区间，这也不是全局几乎处处定理的直接推论：目标只是一列间距 $H^5$ 的稀疏整数。
2. 若另外采用 [R6](Radical.md) 的截断 Vojta 根基间距输入，式 (AO1) 的 $D_0^{10}$ 可减为 $D_0^6=M/H$，不需要任何其它新几何结果。
3. **任意短进程**：给任意固定 $\theta>0$，存在 $\delta,\xi>0$，若
\[
            H^{5/3}\le M\le H^{5/3+\delta},\qquad Y\ge M^\theta ,
\]
则
\[
                         |E|\ll_\theta Y M^{-\xi}.                  \tag{AO2}
\]
第三条不使用第二条的外部输入。实质是取很多不同小素数的乘积，在两份逆立方相位相关中逐个移去模数。可以原题四项得到很短商进程上的密度一，但暂时不能保证长度 1。

与 AI 对照：AI 在充分小的商区间给**逐个** m，这里向上越过了 $H^{5/3}$；AO1 到接近 $H^2$ 的商，相当于 H 可到接近 $n^{1/7}$，$H^5$ 接近 $n^{5/7}$。没有把“例外个数小于全段”倒推成“不存在例外”。以下每个构造的第四项是 $H^5 A t^3$，前三项不要求被 H 整除。

## 1. 共同的代数准备

写 $T=M^{1/3}$。可取 $0<\omega<1/1000$ 任意小，记
\[
       D=D_0 M^{-\omega},\qquad M^{1/15}\le D_0\le M^{1/12}.
\]
每次只取 $D<d\le C_*D$，其中 $C_*$ 为固定常数。d 为无平方因子数，所有素因子均为 $\equiv2\bmod3$ 的奇素数，且大于 $M^{2\omega}$；在后文选参中保证有足够多这种 d。另要求 d 与给定进程原步长互素；后文若再乘以辅助的小因子也不影响。

采用 [AI §§2–4](FreeFifth.md) 的符号。对每个 m 有某个奇数 j 使 Align、Avoid 成立，且对 $b=3j+1,S,F,w,B=wS$，由 AI 的短筛及 $6^{\omega_{\rm prime}(m)}=M^{o(1)}$，统一有
\[
  1\le j,w,B,\ 2w[F+S(j+1)] \le M^\omega.
\]
这里 $\omega_{\rm prime}$ 计不同素因子，和选参 $\omega$ 不同。按 $j,B,m\bmod B$ 枚举，至多 $O(M^{3\omega})$ 张表。给定这些，$w=B/S$ 已知。每张表可先放宽到这一个 m 剩余类的全部目标，最后只对真实属于此表的 m 使用构造。把 $[M,2M]$ 分成 $O(M^{7\omega})$ 个长度 $\le M^{1-7\omega}$ 的小窗，在每张表、每个小窗中，放宽后的 m 仍是等差串，其步长与 d 互素。

固定一张表和小窗 $[m_-,m_+]$。令 $k=Hd$，$\ell$ 为 $4\ell^2+2jk\ell\le j^2k^2$ 的最大自然数，设
\[
 C_d=w d^5(F k+S(\ell+1)),\qquad L_d=B d^5\lfloor k/40\rfloor.
\]
选 $1\le A\le B$，$A\equiv m-wF H d^6\bmod B$，与 m 在此表中的具体值无关（可随 d 变）。令 Q 为 A 中不整除 B 的素因子的乘积，取
\[
                    t\equiv1\bmod B,\qquad Q\mid t .                \tag{2}
\]
这是一条公差 $B Q\le M^{2\omega}$ 的进程。关键命中条件只有
\[
       A t^3\equiv m\bmod d^5,\qquad
       m_+-C_d-L_d\le At^3\le m_- - C_d .                           \tag{3}
\]
这里 $B$ 与 d 互素。由 (2) 和 A 之定义，$m-At^3-C_d$ 是 $B d^5$ 的非负倍数，商 z 至多 $\lfloor k/40\rfloor$。取 $v=\ell+1+z$；$k\ge40$ 时 $10(v-\ell)\le k$，故落在正区。精确代回
\[
 H^5 m = w(b+1)x^3+w y^3+w b z_0^3+ H^5 A t^3
\]
其中 $x,y,z_0$ 为 AI §2 的三根。第四项中来自 A 的新奇素因子由 Q 或 H 吸收，若是 2 且不由 H 吸收则 $8\mid A$。这是 [FifthHit.lean](FifthHit.lean) 的 allowed_tail、two_moduli、moving_hit 已核验的内容。

有 $C_d+L_d\ll M^{1-5\omega}=o(M)$，$L_d\gg M^{1-6\omega}$。所以 (3) 的实区间对所有窗内 m 共同可用，按立方根换元，给一条正 t 区间长度 $\gg M^{1/3-7\omega}$（导数至多 $O(A^{1/3}M^{2/3})$）。结合 (2)，在 $t=t_0+B Q u$ 的整数下标 u 上可取一段 $I_d$，长度
\[
            L=\lfloor T M^{-10\omega}\rfloor,\qquad
            L < d^5,\qquad L/d^5\gg M^{-10\omega}T/D_0^5 .           \tag{4}
\]
因 $D_0^5\ge T$，前述截短总可做。故只需在这一进程中证明大多数 m 有至少一个 d 使
\[
            m\equiv A(t_0+B Q u)^3\bmod d^5,\qquad u\in I_d, 
                   \quad (m,d)=1 .                                  \tag{5}
\]
A 和 $BQ$ 是模 d 单位，立方在模 $d^5$ 的单位群上双射。$I_d$ 中使右端为单位的 u 数目为 $(1-o(1))L$，因 d 的素因子数有界且各大于 $M^{2\omega}$。


## 2. 例外大筛

先令 d 跑 $[D,2D]$ 内所有合格素数。有 $\gg D/\log M$ 个；步长 $\le M$ 时排除 $O(1)$ 个，单元素进程可用步长 1 代替。固定表窗，写 $m=m_0+b'n,\ 1\le n\le Y'$，$Y'\le Y$。令 $\Omega_d\subset\mathbb Z/d^5$ 为 (5) 命中的 n 剩余类，$|\Omega_d|\ge L/2$。只取实际属于该表窗且不能表示的下标集 $\mathcal E$，写 $Z=|\mathcal E|$、$K(\alpha)=\sum_{n\in\mathcal E}e(n\alpha)$，其中 $e(t)=\exp(2\pi i t)$。由避免 $\Omega_d$、柯西不等式及正交性，
\[
  \sum_{a=1}^{d^5-1}|K(a/d^5)|^2\ge
            Z^2\frac{|\Omega_d|}{d^5-|\Omega_d|}.
\]
这些非零分数跨素数也互异，在实圆上两两间距 $\ge(2D)^{-10}$；加性大筛给所有左边之和 $\ll(Y'+D^{10})Z$。所有右边之和 $\gg M^{-12\omega}R Z^2$。除去 Z 再累加表窗，得到
\[
                  |E|\ll M^{22\omega}(Y+D_0^{10})/R .
\]
取 $\omega<\epsilon/23$ 即 (AO1)。若使用 [R6 §2](Radical.md) 的 (V) 版本，仅对这里的**素数** d 用其间距引理：约分后分母 $v=d^a,\ 1\le a\le5$，在长度 $D^{-6-\omega}$ 的弧内有
$\operatorname{rad}(v)|v\alpha-u|\le 64D^{-\omega}$。故每弧仅 $O_\omega(1)$ 点，分组用大筛即可。于是 $D^{10}$ 改为 $D^{6+\omega}$；稍缩 $\omega$ 得加强版。

同样可保证有许多**不同尾项**。在整条放宽进程上把 $\mathbf 1_{\Omega_d}$ 各自减去均值，作离散傅里叶展开，所有非零系数平方和总计 $\le S_0:=\sum|\Omega_d|/d^5$。对这批频率用对偶大筛，平方和界为 $\ll(Y'+D^{10})S_0$。故实际命中数小于 $S_0/2$ 的下标有同阶例外界；条件版亦同。每个给定的 $At^3$ 对应 $d^5\mid m-At^3\in[1,2M]$，d 为大小至少 $M^{1/16}$ 的素数，至多 $O(1)$ 个。因而在 $M\le H^{2-\kappa}$ 时，可令不同第四项数 $\gg_\epsilon R M^{-\epsilon}$。

## 3. 极短进程上的单项和双项

不再用 (V)。假设 $0<\theta\le1$，取
\[
     J=\lceil100/\theta\rceil,\qquad W=D^{1/J},\qquad
     \tau=\frac1{1000 J\,4^J},\qquad
     0<\omega,\delta<\tau/200.
\]
取 J 个互不相交且长度各 $\asymp_J W$ 的实区间，置于 $(W,2W]$ 中；每区间各取一个素数 $p\equiv2\bmod3$，只排除整除原步长者，令 d 为乘积。记所有这些乘积为 $\mathcal D$。则
\[
  W\ge M^{1/(16J)},\quad d\le2^J D,\quad
  |\mathcal D|\gg_J D/(\log M)^J.
\]
这里及第 2 节只用了固定模 3 的素数定理。两次独立选择的 d 有共同素因子的比例 $\ll_J(\log M)/W$。以下只需处理 $Y'\ge M^{\theta/2}$ 的进程，短于它们者共至多 $O(M^{10\omega+\theta/2})$ 个下标。

记命中指示为 $f_d(n)$，$\lambda_d=L/d^5$，$\mathbb E$ 表示 $1\le n\le Y'$ 内平均。证明
\[
 \mathbb E f_d=\lambda_d+O_J(M^{-\tau}),\qquad
 \mathbb E f_d f_{d'}=\lambda_d\lambda_{d'}+O_J(M^{-\tau})
                    \quad((d,d')=1).                                \tag{6}
\]
在 $(m,d)=1$ 处，$f_d$ 是模 $d^5$ 上
\[
         y_d(n)=\left(\sqrt[3]{(m_0+b'n)/A}-t_0\right)(BQ)^{-1}
\]
属于区间 $I_d$ 的指示，立方根指唯一的单位根。对区间作离散傅里叶展开，以 $|h|\le d^5/2$ 代表频率，系数模 $\le\min(\lambda_d,1/(2|h|))$（非零 h）。常数项是 $\lambda_d$，总绝对值 $\ll\log M$，所有 $d\mid h,\ h\ne0$ 者总绝对值 $\ll d^{-1}\log M$。所以两式都可先删去后者。非单位的下标占比 $O_J(1/W+1/Y')$，在这些点可以任意用模 1 的相位延拓各个局部因子，误差即便乘上 $O((\log M)^2)$ 仍够小。

其余项中除全常数项外，选某个非零 h 以及 $p\mid d,\ p\nmid h$，必要时交换 d 和 $d'$。按 CRT，待估相位除常数外是至多 $2J$ 个函数的乘积，每个函数以对应的素数五次幂为周期、模长为一；其中 p 处的函数在单位处形如
\[
               e_{p^5}\!\left(c\sqrt[3]{a n+b_0}\right),
               \qquad p\nmid ac,\quad e_q(x)=e(x/q).               \tag{7}
\]
不同素数的延拓应各自局部作，不要延拓成一个非乘积函数。

## 4. 消去其它素数，再作一阶平移

令 $U=\lfloor W^{1/3}\rfloor$。对任意子区间 $I\subset[1,Y']$ 和上面的相位乘积 $g(n)$，若 $q=p_i^5$ 是一个非指定素数的周期，则 $U q\le Y'$。将 $g\mathbf 1_I$ 零延拓，平均它的 U 个平移 $uq,\ 1\le u\le U$ 后柯西展开，有
\[
 \left|Y'^{-1}\sum_I g(n)\right|^2\ll
   U^{-1}+\frac1U\sum_{1\le u<U}
       \left|Y'^{-1}\sum_{n\in I\cap(I-uq)}
                   g(n+uq)\overline{g(n)}\right| .                  \tag{8}
\]
因各因子模长一，模 q 的因子完全消掉。逐个消去其它素数，至多 $2J-1$ 步。随时保证已用平移量的所有子集和模 p 互异（起初只有 0）：下一步若发生碰撞则 $u q$ 模 p 属于先前子集和的差集，故至多 $O_J(1)$ 个坏 u，平凡估计并入 $O_J(U^{-1})$。各交集仍是区间。$U(2W)^5\ll_J M^{(5+1/3)/(12J)}\ll Y'$，平移量确实足够短。

最后只剩模 $p^5$ 的相位，除去至多 $O_J(1)$ 个模 p 的剩余类，为
\[
             e_{p^5}\left(c\sum_{i=1}^{s}
                   \epsilon_i\sqrt[3]{a n+b_i}\right),
       \quad \epsilon_i=\pm1,\quad s\le 2^{2J},\quad b_i\not\equiv b_j\bmod p
                         \ \ (i\ne j).
\]
每个 $a n+b_i$ 皆为单位。设其根 $u_i$，下标增加 $p^4 z$ 时相应根增加 $p^4 z a/(3u_i^2)\bmod p^5$。这是二次项全消的精确展开，结合唯一立方根即可；见 [FifthShift.lean](FifthShift.lean)。按 $n\bmod p^4$ 分组，组内大小 p 的和消失，除非
\[
                         \sum_i\epsilon_i/u_i^2=0\bmod p.             \tag{9}
\]

给出不需把根函数当成低次多项式的消去证明。在 $\overline{\mathbb F}_p[Y_1,\dots,Y_s]$ 中作
\[
       \mathcal N=\prod_{\zeta_i^3=1\ (1\le i\le s)}
                   \left(\sum_i\epsilon_i\zeta_i
                               \prod_{j\ne i}Y_j^2\right).
\]
逐个乘 $Y_i$ 以三次单位根只会置换因子（允许各因子有同一个三次单位根倍数，其积为 1），所以 $\mathcal N$ 是 $Y_1^3,\dots,Y_s^3$ 的多项式。代入 $Y_i^3=aX+b_i$ 得次数 $\le 2(s-1)3^{s-1}$ 的一元多项式；在 $X=-b_1/a$ 处每个因子都只剩第 1 项且非零。所以 (9) 的 n 模 p 只有 $O_J(1)$ 个。相应完全和 $\ll_J p^4$，包括前面删去的非单位；任意结尾区间按整周期及余段求和，除以 $Y'$ 后 $\ll_J W^{-1}+W^5/Y'$。

逆向使用 (8)，每条非平凡相位的平均 $\ll_J W^{-1/(3\cdot 2^{2J})}$，足以吸收两处对数损失，得 (6)。这里只需一个很小的正指数；$J$ 大时常数和阈值都很大，不能作实用数值界。

## 5. 从相关到命中

写 $Z(n)=|\mathcal D|^{-1}\sum_{d\in\mathcal D} f_d(n)$，$\lambda=|\mathcal D|^{-1}\sum_d\lambda_d$。对互素对用 (6)，其它对平凡估计，有
\[
                 \mathbb E|Z-\lambda|^2\ll_J M^{-\tau}+(\log M)/W.
\]
由 $M\le H^{5/3+\delta}$ 及 (4)，$T/D_0^5=H^{5/6}/M^{1/2}\ge M^{-\delta}$，故 $\lambda\ge M^{-11\omega-\delta}$（M 足够大）。命中数少于 $|\mathcal D|\lambda/2$ 的比例 $\ll_J M^{-\tau+22\omega+2\delta}$。把至多 $O(M^{10\omega})$ 张表窗与更短进程的平凡损失累加，(AO2) 成立，例如可取 $\xi=\tau/2$。同一尾项仍至多 $O_J(1)$ 次：$m-At^3\in[1,2M]$ 只有 $O_J(1)$ 个大于 W 的素因子。因此还保证 $\gg_J |\mathcal D|\lambda$ 个不同第四项。

**边界**：使用极短进程并不等于可以固定 m。若 $\theta$ 随 M 变小，上面固定的 J 和阈值即不再统一；$\theta=0$ 无从使用 (8)。即使将商窗推进到 $M=H^2$，$R=1$ 也已失去当前证明所用的平均命中数余量。原问题的无大五次幂因子整数更不在此法内。

## 6. 一个超过逐点窗的预置目标

运行 `python3 -B moving-fifth.py`，结果 [moving-fifth.log](moving-fifth.log)。事先固定 $H=720\cdot 2^{231}$，令 m 为不小于 $16\lfloor H^{5/3}\rfloor$ 且模 $B=720\cdot15^6$ 余 1 的最小正整数。此时 j=1、w=$15^6$、A=Q=1。令 $C=\lfloor(m/(wH(F+S)))^{1/6}\rfloor$（代码用取剩余类前的下界，C 同为 3389262），试 $[3C/4,C]$ 内合格素数，实窗保留给长度约 $10^{-5}m$ 的整段。28465 个素数给 2 个不同第四项，d 分别为 2614193、3212777；目标有 1608 个二进制位。两个表示及 $H^5<m^3,\ m<H^2$ 由 [FifthWitness.lean](FifthWitness.lean) 在原定义下逐项核验，不使用素性证书或任何解析估计。这里只证明了四项列表可以不同，非独立无序计数定理。脚本也作了 24960 次五次模数的取根平移核验。


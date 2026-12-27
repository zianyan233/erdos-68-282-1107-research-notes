# BD　每个目标的三叉立方根表：逐点越过五次幂窗

**原四项的无例外子族，不是全解。** 此稿不调用 (K)、(V)、弱 Bombieri–Lang、广义黎曼猜想或素数 k 元组假设。用经典 [Siegel–Walfisz 定理，Harper 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11)、[素数倒数和](https://www.math.ksu.edu/~cochrane/m706/m706s20/m706s20notes.pdf#page=111) 及下述证明。本文是研究推导，**不是**声称全部解析步骤已在 Lean 中形式化。

## 1　结论及尺度

对任意固定
\[
                         0<c<\tfrac25\log 3
\]
存在绝对常数 $C_0$，且对充分大的正整数 m（起点可依 c），每个正整数 H 满足
\[
        H(\log m)^{C_0}\le m,\qquad
        m^3\le H^5 \exp\!\left(c\,\frac{\log m}{\log\log m}\right)       \tag{1}
\]
时，$H^5m$ 都是**四个正的**原文 $\mathrm{Nat.Full}\ 3$ 数之和。H 可以是一个大素数，m 没有同余或素因数限制。加数可重复。令 $n=H^5m$，例如，只要 $H^5\mid n$ 且
\[
 n^{3/20}\exp\!\left(-a\,\frac{\log n}{\log\log n}\right)\le H
 \le n^{1/6}(\log n)^{-C_0},\qquad 0<a<\frac{\log 3}{200},             \tag{2}
\]
就对所有充分大 n 成立。特别地，固定任意整数底 $s\ge2$ 和 $0<b<(\log 3)/40$，有因数
\[
                   s^e\ge n^{3/4}\exp(-b\log n/\log\log n)             \tag{3}
\]
的充分大 n 都能做到。

这是 [AI](FreeFifth.md) 的实质加宽：在上端不仅去掉负的次幂损失，而且将 $m/H^{5/3}$ 放大到超过任意固定对数幂。与 [AO](MovingFifth.md) 不同，**不对 m 平均**。仍没达到 $m\le H^{5/3+\delta}$（固定 $\delta>0$）的逐点保证，更没有覆盖无五次幂大因子的整数。

以下用 $L=\log m,\ l=\log L$，所有对数为自然对数；字母 $e(x)$ 也用作 $\exp(2\pi i x)$。要点是让辅助尺度 $D=dh$，d 提供 J 个互异素数位，每位三份立方根；h 只须在一个大区间内可选。先证对几乎全部 h，根表归一化后**所有空档同时很短**。最后 h 的另一个立方根仅将整表平移，故不需要知道该根随 h 如何分布。

## 2　短区间均值：光滑模的逆五次相位

设 $\theta,\rho,\alpha>0$ 固定，$J\sim\theta L/l$；d 是 J 个不同素数 $p\asymp L$ 之积，故 $d=m^{\theta+o(1)}$。在 $d^5$ 上取任一整系数 U，假设有至少 $\alpha J$ 个 $p\mid d$ 满足 $p\nmid U$（称活位）。任意长度 Y 至少 $m^\rho$ 的整数区间 I，均有
\[
 \frac1Y\left|\sum_{\substack{h\in I\\(h,d)=1}}
                   e\!\left(\frac{U\overline h^{\,5}}{d^5}\right)\right|
                  \ll m^{-\kappa},\qquad \kappa>0.                    \tag{4}
\]
横线为相应模数下的逆元，幂节省只需依固定参数。U 可随全部数据变化。这是 q-van der Corput 的一例；为避免对文献版本的额外范围要求，给出证明。

取 $0<\lambda<\min(\alpha\theta/10,\rho/20)$。把活位中的若干个 $p^5$ 乘成 $q_0\in[m^\lambda,m^{2\lambda}]$，其余素数幂任意分成 $q_1,\dots,q_s\le m^{\rho/4}$，组数 s 有固定上界。可行是因为每个 $p^5=m^{o(1)}$ 且总乘积至多 m 的固定次幂。模数两两互素，CRT 将被加数（非单位处补零）分解为 $\prod f_i(h)$，$f_i$ 以 $q_i$ 为周期、绝对值至多 1，且 $f_0$ 在各 $p^5\mid q_0$ 上的相位分子仍是单位。

依次剥去 $q_1,\dots,q_s$。具体地令 $N=\lfloor m^{\rho/2}\rfloor$，取当前长至多 Y 的区间 I' 与剩下乘积 $f_i g$。把指标平移 $q_i u,\ 1\le u\le N$ 再平均，区间指示放入内和。因 $f_i(n+q_i u)=f_i(n)$，Schwarz 后
\[
 \left|Y^{-1}\sum_{n\in I'} f_i(n)g(n)\right|^2
 \le 2\,\mathbb E_{u,v\le N}
     \left|Y^{-1}\sum_{n\in I''} g(n+q_i(u-v))\overline{g(n)}\right|,     \tag{5}
\]
$I''$ 为两个平移区间之交。常数 2 来自 $Y+Nq_i\le 2Y$。其余周期因子的差仍各自有相同周期。迭代且逐层用 Jensen，原均值的 $2^s$ 次幂由常数乘以最后一层绝对均值的期望控制。末层只含 $f_0$，位移为 $z_\epsilon=\sum_{i=1}^s\epsilon_i q_i(u_i-v_i)$，$\epsilon\in\{0,1\}^s$，共轭符号交替，$u_i,v_i$ 独立均匀。截掉不完整周期误差 $\ll q_0/Y$。

在 $p^5\mid q_0$ 上若所有 $z_\epsilon\bmod p$ 互异，单位条件要求 $x+z_\epsilon\not\equiv0\bmod p$，剩下的有理相位为
\[
             U_p\sum_\epsilon\pm(x+z_\epsilon)^{-5},\qquad p\nmid U_p .
\]
模 p 的导数非零作为有理函数：任取一个极点清分母即可，$p>5$。坏 x 仅 $O_s(1)$ 个模 p 类；其余 x 在 $x\mapsto x+p^4a$ 下以一次非平凡加法特征相消。归一化完整和至多 $O_s(1)/p$。有碰撞的 p 用 1。对所有 $u_i,v_i$ 先改成模 $\operatorname{rad}(q_0)$ 均匀，**上界非负**，代价至多 $(1+\operatorname{rad}(q_0)/N)^{2s}\ll1$。每个 p 碰撞概率 $O_s(1/p)$，因为两位移之差至少有一个单位系数。CRT 独立，故完整均值绝对值的期望
\[
                   \ll_s\prod_{p\mid q_0}\frac{O_s(1)}{p}
                       =q_0^{-1/5+o(1)}.
\]
连同余段误差，这证明 (4)，也包含 s=0（只有 $z=0$）的情形。

## 3　三叉根表的最大空档

沿用 §二 的 d，另设每个 $p\mid d$ 满足 $p\equiv1\bmod3$。在模 $p^5$ 上固定任一单位 $u_p$ 以及一个模 p 非平凡的三次单位根 $\omega_p$，$\omega_p^2+\omega_p+1\equiv0\bmod p^5$。当 $(h,d)=1$，令 $\mu_h$ 为下列圆周表的均匀概率（各位独立）：
\[
 \left\{\ \sum_{p\mid d}\frac{u_p\overline h^{\,5}\omega_p^{a_p}}{p^5}\pmod1:
                                    a_p\in\{0,1,2\}\ \right\}.            \tag{6}
\]
固定 $0<\tau_0<1$ 和 $A_*>0$。在任意长度 $Y\ge m^\rho$ 的整数区间内，除至多
\[
                              O(Y3^{-A_*J})                           \tag{7}
\]
个与 d 互素的 h 外，**每一条**长 $3^{-\tau_0J}$ 的开弧都含有表中的点。常数可依全部固定参数。指数 $\tau_0$ 可任意接近 1；点数只有 $3^J$，故这种意义下不能取固定的 $\tau_0>1$。

### 3.1　有限频率高矩

取 $\tau_0<\tau<1,\ T=\lfloor3^{\tau J}\rfloor$。对任意复数 $|b_k|\le1$，$0<|k|\le T$，取
\[
       G_h=\sum_{0<|k|\le T} b_k \widehat{\mu_h}(k),\qquad
       \widehat{\mu_h}(k)=\int e(kx)d\mu_h(x).
\]
给定任意固定 $A>0$，可取一个固定的充分大偶数 K，使
\[
             Y^{-1}\sum_{h\in I,\,(h,d)=1}|G_h|^K\ll 3^{-AJ}.            \tag{8}
\]
展开 $G_h^{K/2}\overline{G_h}^{K/2}$，把后半个频率的负号吸入 k。每个向量 $\mathbf k$ 有 K 个**非零**坐标，模不超过 T。对每个 p 分别取一行由 K 次独立三选一组成的模式，行与行独立。令 $\omega$ 为复非实三次单位根，一行模式为 $v=(\omega^{a_1},\ldots,\omega^{a_K})$。看作在 $\mathbb Q(\omega)$ 上的向量，其对应相位模 $p^5$ 的分子为
$u_p\overline h^{\,5}\sum_i k_i\omega_p^{a_i}$。

固定 $\mathbf k$。若 $v\cdot\mathbf k\ne0$，该 Eisenstein 整数有非零整数范数 $\le (K T)^2$。当 $p$ 不除范数时，将 $\omega$ 代入 $\omega_p\bmod p$ 所得的和非零。对全部 $3^K$ 种模式取并，至多 $O_K(J/\log L)=o(J)$ 个所选 p 可能例外，**一致于频率向量**。只要某固定小比例以上的行不满足精确关系 $v\cdot\mathbf k=0$，合成相位即有正比例活位，(4) 给 $O(m^{-\kappa})$。所有频率至多 $(2T)^K=m^{o(1)}$，乘积概率总和是 1，这部分可忽略。

余下只需估计精确关系频率很高的情形。把频率向量按**全部满足精确关系的行组成的集合** X 分类，最多 $2^{3^K}$ 类，记某类中的频率表为 Y'。设 $a(0)=1,a(1)=0,a(2)=-1$，$b(0)=0,b(1)=1,b(2)=-1$，则 $\omega^i=a(i)+b(i)\omega$。精确关系等价于两投影的内积同时为零；只使用第一个也足以计数。由 $a$ 单射，$X$ 经逐位投影同样大。存在 $0\le u\le K$ 使
\[
   |Y'|\le (2T)^u,\qquad \rho_X=|X|/3^K\le\min(3^{-u},1/\sqrt{K+1}).       \tag{9}
\]
前两项可用互补维数直接得到。给兼容 [CloudRows.lean](CloudRows.lean) 的另一证法：更一般，只须两张表的任意差与任意差正交。看某一坐标，若 X 在这坐标取值不变，把 Y' 切到这坐标下的最大层（大小至少原来的 $1/(2T)$）并删去该坐标。若 X 有两个取值，用 X 的最大层（至少 $1/3$）；此时 Y' 删去该坐标仍单射，因只在该位的非零差与 X 的那对差不正交。两种操作都维持差的正交性。删光时每表至多一个元素，$u$ 即切 Y' 的次数。

第三项：固定 Y' 中任一向量，因各 $k_i\ne0$，$k_i a(0),k_i a(1),k_i a(2)$ 三者互异。每坐标独立均匀排除三值之一，再公平选剩余两值中的高或低，仍给均匀三叉行。固定排除后，总和为零时的高位集合是反链，故概率不超过 $2^{-K}\binom K{K/2}$：在随机排列的所有前缀中至多一个命中。写 $K=2n$，中央二项式递推与 $(2n+1)(2n+3)\le4(n+1)^2$ 给 $(2n+1)\binom{2n}n^2\le16^n$，得 (9)。这避免了原来按激活位数再做方差估计的损耗。

取 $u_0$ 大使 $(1-\tau)u_0>4A+4$，再取 K 大使 $1/\sqrt{K+1} <3^{-A-2-\tau u_0}$，K 偶数且 $K>u_0$。当 $u\ge u_0$，$3^{\tau u}\rho_X\le 3^{-(1-\tau)u}$；当 $u<u_0$ 用第二个界。故可选固定 $\gamma>0$ 充分小，使
\[
        3^{\tau u} \exp(\mathcal H(\gamma))\rho_X^{\,1-\gamma}
                         \le 3^{-A-1}
 \quad (0\le u\le K),\qquad
 \mathcal H(x)=-x\log x-(1-x)\log(1-x).
\]
至少 $(1-\gamma)J$ 行命中 X 的概率至多
$\exp(J\mathcal H(\gamma))\rho_X^{(1-\gamma)J}$，按至多 $\gamma J$ 个坏行的位置取并。乘上 $(2T)^u$ 再对有限多个行表求和即得 (8)。这里不能只逐频率估计后对每个 $\mathbf k$ 均付 $(2T)^K$，也不能只做二矩而直接声称最大间距接近平均间距。

### 3.2　从高矩到最大空档

令 $\delta=3^{-\tau_0 J}$，用至多 $O(1/\delta)$ 个间隔 $\le\delta/4$ 的网格中心。在每个中心放一支持于半径 $\delta/4$ 的非负光滑周期函数，由同一个紧支撑函数平移缩放，积分为 1。其 Fourier 系数模至多 1，且 $\ll_N(1+\delta |k|)^{-N}$。截到 T 的一致误差 $\ll_N\delta^{-1}(\delta T)^{1-N}=o(1)$，N 充分大且固定。若某开弧漏表，有一份测试函数对表积分为零，去掉常数项的截断和必至少 1/2（取模）。用 (8) 和 Markov，取 $A>A_*+\tau_0+1$ 足以对所有中心取并，得 (7)。这项结论允许在看到 h 后再指定目标小弧。


## 4　小参数 j 的初等筛

按 AI 取 $j\equiv j_0\bmod8$ 的奇正数。在 H 奇、m 偶时，令 $F(j_0)H\equiv m\bmod8$；其它情形任取奇类。要 $b=3j+1$ 使 $b(b+1)$ 避开 m 的所有奇素因子。3 自动，$p\ge5$ 删两个模 p 类。可做到
\[
                               j\ll L^{C_1}                          \tag{10}
\]
某个绝对常数 $C_1$。给出论证以免将 AI 的 $6^{\omega(m)}$ 误当对数幂。

在 $j=j_0+8t$ 的 t 上筛。$z=L^2$，将 $p\mid m,5\le p\le z$ 按 $z^{2^{-i-1}}<p\le z^{2^{-i}}$ 分块，$i\ge0$。非空块数至多 $O(1+\log\log z)$。各块 $S_i=\sum 2/p$ 一致有界（素数倒数和），$\prod(1-2/p)$ 一致正下界。设 $X_i$ 是本块实际碰到的坏类数。以偶数 $k_i=2(k_0+i)$，记
\[
 U_i=\sum_{j=0}^{k_i}(-1)^j\binom{X_i}{j},\quad
 B_i=\binom{X_i}{k_i+1},\quad I_i=\mathbf1_{X_i=0}.
\]
由交替二项式和 $0\le U_i-I_i\le B_i$。所以 $\prod I_i\ge\prod U_i-\sum_i B_i\prod_{j\ne i}U_j$。独立均匀剩余类模型下，每个 $\mathbb E U_i$ 至少为本块通过率，$\mathbb E B_i\le S_i^{k_i+1}/(k_i+1)!$，可取绝对 $k_0$ 使 $\sum_i \mathbb E B_i/\mathbb E U_i\le1/2$。右端期望因此 $\gg(\log z)^{-2}$。转回长度 Z 的连续整数区间：每个展开项按 CRT 给独立模型计数乘 Z，误差每个余类至多 1。涉及的无平方素数积不超 $z^C$，$C=\sum_i(k_i+1)2^{-i}<\infty$，每个积的类数不超积本身，全部误差 $\ll z^{2C}(1+\log\log z)$。取 $Z=\lceil z^{2C+2}\rceil$。较大 $p>z$ 至多 $O(L)$ 个，损失 $\ll L(Z/z+1)$，仍有解。这就证明 (10)。

沿用 [AI §2–4](FreeFifth.md) 的 $F,S$ 以及
\[
             w=\prod_{p\mid S,\,p\nmid 2m}p^6,\qquad B=wS.
\]
$w,B,F,S$ 都 $\le L^{O(1)}$。已知
\[
 w(b+1)x^3+wy^3+wbz^3=w k^5(Fk+S v),
\]
其中 $x=4v^2+2jkv-j^2k^2$，$y=(2j+1)^2k^2+2(2j+1)kv-4v^2$，$z=(j+1)^2k^2-2(j+1)kv-4v^2$。当
\[
           \ell_k+1\le v\le \ell_k+k/10,\qquad
           \ell_k=\lfloor (\sqrt5-1)jk/4\rfloor
\]
三项均严格正且为 3-full。b 的 2 由 z 偶吸收；其它权素数由 w 吸收。这些多项式与正区间均已有 AI 的 Lean 证明。

## 5　参数、局部和实处拼接

固定 $\theta<1/15,\ 0<\tau_0<1$ 使 $c/6<\theta\tau_0\log 3$。再取 $\epsilon_0>0$ 足够小，$6\theta<1-1/(5/3-\epsilon_0)$。若 $m\le H^{5/3-\epsilon_0}$，(10) 令 AI 的 $T=[10(j+1)]^{40}$ 只是对数幂，故取绝对 $C_0$ 大到保证 $HT\le m$，而 $T^{24}m^3\le H^5$ 自动，已由 AI 完成。以下假定 $m>H^{5/3-\epsilon_0}$。设置
\[
       W=10^5 w(F+S(j+2)),\qquad D_0=(m/(HW))^{1/6},
       \quad J=\lfloor\theta L/l\rfloor .
\]
$W\le L^{O(1)}$。将选 $D=dh\in[D_0,2D_0]$，且 $D\equiv-1\bmod B$。

### 5.1　先确定第四项的系数，再选 d

取 $1\le A_0\le B$ 代表 $m-w F H\bmod B$。取 Q 为 $A_0$ 的素因数中不整除 B 者之积。将取 $A=A_0 a^4$，$a\equiv1\bmod B$。若
\[
                        t\equiv1\bmod B,\qquad Q\mid t,             \tag{11}
\]
则 $H^5 A t^3$ 是 3-full。确实，若奇素数 $p\mid(A_0,B)$，则 $p\mid H$：否则 $p\nmid m$ 时 $p\mid w$，矛盾；$p\mid m$ 时由小筛得 $p\nmid b(b+1)$，因 $F$ 模 $3,j,j+1$ 为 2 且 $(2j+1)\mid64F+1$，知 $p\nmid wF$，仍矛盾。若 $2\mid A_0$ 且 $2\nmid H$，则 m 偶，已确保 $8\mid A_0$（$8\mid B,w\equiv1\bmod8$）。其余素数由 Q、$a^4$ 或 $t^3$ 吸收。

取 $p\in[100L,200L]$、$p\equiv1\bmod3$，排除 $p\mid mBA_0$。由固定模 3 的素数定理，原本 $(50+o(1))L/l$ 个，被排除至多 $(1+o(1))L/l$ 个。令 $a=1+Bj'$，在 $1\le j'\le L^2$ 平均。每个 p 上 $A_0 a^4$ 为单位且 $m/(A_0a^4)$ 是立方的 j' 比例至少 $1/4$：模 p 单位中四次幂在立方商群上诱导恒等，故完整周期恰有 $(p-1)/3$ 个合适的类。于是有一个 $a\le L^{O(1)}$ 使至少 J 个 p 合适。只留 J 个，令 d 为它们的积。$d=m^{\theta+o(1)}$，每个 p 上
\[
                    At^3\equiv m\bmod p^5
\]
恰有三份不同的单位根，因 $3At^2$ 是单位，逐级唯一提升。三根可写作 $r_p\omega_p^i,\ i=0,1,2$。

### 5.2　选 h

在 $[D_0/d,2D_0/d]$ 中选素数 $h\equiv-d^{-1}\bmod B$。因 $D_0/d\ge m^\rho$ 某固定 $\rho>0$，且 $B\le L^{O(1)}$，Siegel–Walfisz 给 $\gg (D_0/d)L^{-C_2}$ 个，某绝对 $C_2$（可让充分大起点依参数）。因 $3\mid B,d\equiv1\bmod3$，自动 $h\equiv2\bmod3$，且远大于 $d$ 的每个素因子、B、Q、A。删去 $h\mid m$ 的几个，余者 $At^3\equiv m\bmod h^5$ 有唯一单位根。下一段将用 (7) 删去 $O((D_0/d)3^{-J})$ 个 h，远少于可选数。**不要求在任一具体素数上预先证明分布。**

### 5.3　所有根的位置

同时满足 (11) 和 $At^3\equiv m\bmod D^5$ 给出 $3^J$ 类，模数
\[
                         Z=B Q D^5 .
\]
因 $B,Q,d,h$ 两两互素，CRT 将 $t/Z\bmod1$ 写成一个共同平移（来自 B、Q、$h^5$），加上 (6)，其中
\[
                  u_p=r_p\,\overline{B Q(d/p)^5}\pmod{p^5}.
\]
这个单位与 h 无关。故可按 (7) 选一个好 h，整表模 1 的所有空档均不大于 $3^{-\tau_0J}$，不论共同平移如何。

### 5.4　正窗口

令 $k=HD$。取两个实端点 $v_1=\ell_k+k/40,\ v_2=\ell_k+k/20$，令
\[
 U_i=m-wD^5(Fk+S v_i),\qquad
                I_t=((U_2/A)^{1/3},(U_1/A)^{1/3}).
\]
由 W、D 的选取，$m/2<U_2<U_1<m$，且 $U_1-U_2=BHD^6/40\gg m L^{-C_3}$。故 $|I_t|\gg m^{1/3}L^{-C_4}$。用 $Z\le L^{O(1)}(m/H)^{5/6}$ 得
\[
  \frac{|I_t|}{Z}\gg L^{-O(1)}(H^5/m^3)^{1/6}
             \ \ge\ L^{-O(1)}\exp(-c L/(6l))\ >\ 3^{-\tau_0J}.
\]
最后一步有固定的指数余量。于是有满足以上所有同余的实际正整数 $t\in I_t$。由 $D\equiv-1\bmod B$、$A\equiv A_0\bmod B$、(11) 和 $At^3\equiv m\bmod D^5$，
\[
                   v=\frac{m-At^3-w F H D^6}{B D^5}
\]
为整数，且在 $v_1,v_2$ 之间。将等式乘 $H^5$ 并用 §四 的三项恒等式得到所需正四项。该推导没有对 H 或 m 取平均。

### 5.5　阈值换算

(2) 给 $m=n/H^5\ge H(\log m)^{C_0}$。$H\ge n^{3/20}$ 时 $m^3\le H^5$；否则 $\log m\ge(\log n)/4$，且 $m^3/H^5=n^3/H^{20}\le\exp(20a\log n/\log\log n)$，可选 $80a<c<(2/5)\log3$。(3) 下取 $b/5<a<(\log3)/200$，从 s 的幂中取第一个跨过 (2) 下端的 H。它不超过下端乘 s，因 $5a>b$ 最终有 $H^5\mid s^e$，且上端有固定幂余量。证毕。


## 6　可复核实验与形式化范围

* [CloudHit.lean](CloudHit.lean) 中的 `cloud_hit` 接受扭转系数 $A_0 a^4$、(11)、模 $D^5$ 命中及整数窗上下界，返回原 Full 的四个正项。实窗 $v\in(\ell_k+k/40,\ell_k+k/20)$、$k\ge40$ 命中后的整数 v 满足该上下界。原 AI 中的正四项可直接推回允许重复的 List 目标。
* [root-cloud.py](root-cloud.py) 另造五个 $H=2^{6u}$ 的测试点，预先按 CRT 选择 m 以确保小素数的局部条件，用 $j=A_0=a=1$。这是**特意构造的测试**，不是对随机 m 的统计，不以测试点满足渐近证明中全部不等式为前提。各取 4 个 h，折半枚举三叉表并以二分对合计数。见 [root-cloud.log](root-cloud.log)：固定每位单选共 0/20 命中，枚举全表 15/20 个 h 有命中，5 个目标全部命中。
    
|J|$\lfloor m/H^{5/3}\rfloor$|n 比特数|各 h 命中数|交叉复算正四项数|
|--:|--:|--:|---|--:|
|12|1000|9530|1,0,0,2|2|
|14|10000|10814|2,6,2,4|4|
|16|100000|12177|9,16,15,9|4|
|18|10000000|13464|7,11,8,9|4|
|18|1000000000|13510|1,0,0,0|1|

* 复现：先 `python3 -B root-cloud.py >root-cloud.log`，再 `python3 -B root-audit.py >root-audit.log`。后者重跑首脚本并比对输出，逐个非空 h 取一个实际解，以另一套整数式重算，生成 [CloudWitness.lean](CloudWitness.lean)。其 5 个 band、15 个 hit、5 个 original 和共用 witness 走 Lean 内核；original 是 **SumOfRPowerful 3 n**，不依赖 Python 的判定正确性。不能从五个例子归纳出渐近定理，后者的解析证明见上。


**额外形式核验。** [CloudLocal.lean](CloudLocal.lean) 对任意有限位移集合证明逆五次幂的平方零平移公式，给清分母导数非零时的 6(s−1) 坏类界（此处 s 是不同极点数），并证末位线性项非零时的完整加法特征相消。[CloudRows.lean](CloudRows.lean)、[CloudSperner.lean](CloudSperner.lean)、[CloudNorm.lean](CloudNorm.lean) 分别证明 (9) 的互补计数、有向反链界、两者在精确三叉行上的应用，并核验范数为正、被例外素数整除及上界 $(KT)^2$。未形式化 (4) 的全程迭代、解析估计和主定理的渐近量词。


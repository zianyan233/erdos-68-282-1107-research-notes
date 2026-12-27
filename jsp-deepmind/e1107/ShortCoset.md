# BS　无界多个三次类的短代表与原四项

本稿只改进 [BE 的一般 P 版](MixedFifth.md)。取绝对常数
\[
                 \Delta=3^{-200}.
\]
它非常小，但不依赖于素因子个数、给定剩余类或 $\epsilon$。纸面论证使用经典 Burgess 和 Weil 界；没有假设 GRH、(K)、(V)。这是**大幂整除时的逐点子族**，既非原题的全解也非反例。

## 1　结论

对任意固定 $\epsilon>0$，正整数 n 充分大时，若存在 $K>0$，令
\[
 K^3\mid n,\quad K^6\le n^{1-\epsilon},\quad G=(n,K^5),\quad Q=K^5/G,\quad
 P=\prod_{p\mid Q,\ p\equiv1\ (3)}p,\qquad
 G^4\ge n^{3+\epsilon}P^{2-8\Delta},
\]
则 n 是四个正 3-full 数之和，重复可用。和 BE 之别是**一般 P 的指数第一次在本目录严格低于 2**；P 是单个素数时优先用 [BE §4](MixedFifth.md) 的更强界。若 $P=n^{o(1)}$，这个改进被任意固定 $\epsilon$ 吸收。没有证明对无大幂因子的一般 n 有任何同样的判据。

所用的独立引理如下。$A\ge1$ 固定，$P\to\infty,\ Q\le P^A$，$P$ 为 Q 上述分裂素因子之积，$B=P^{o(1)}$ 是任意正整数，允许与 Q 有公因子。令 $R=BQ$，
\[
  P_0=\prod_{p\mid P,\,p\nmid B}p,\qquad
  \mathcal H=(\mathbb Z/B)^\times\times
        \prod_{p\mid P_0}\mathbb F_p^\times/(\mathbb F_p^\times)^3,\quad
  H=|\mathcal H|,\quad d=\phi(R)/R .
\]
记 $[a]$ 为与 R 互素的正整数 a 的像。**任何** $g\in\mathcal H$ 都有
\[
             (a,R)=1,\quad [a]=g,\qquad 1\le a\le P^{1/4-\Delta}.       \tag{1}
\]
这里 $H=P^{o(1)}, d^{-1}=P^{o(1)}$，不能把 H 视为常数。下文所有 $o(1)$ 都对目标类一致。采用沿任意满足条件的序列证明的约定，故不需给 B 指定统一的增长函数。

从 (1) 到第一段：$Q\le n,\ B\le L_0=n^{o(1)}$（见 BE §2）。给定很小的固定 $\eta>0$，需要 $a\le P^{1/4-\Delta}n^\eta$，其模 B 分量为 1，其他分量等于规定单位 u 的类。$P\ge n^{\eta/2}$ 时用 (1)，否则由 CRT 和普通容斥在 $BP_0\cdot5^{\omega(R)+1}$ 内可取代表。于是 $C=a^4$ 满足 BE 的扭转，取整数 $q>0$ 使 $1/q+8\eta<\epsilon$，BE 式 (4) 与 [split_window](MixedTwist.lean) 即给原义四项。$K^3\mid n$ 仍是必要的**方法入口**，不主张这是原题可表示的必要条件。

## 2　光滑导子的短区间（列出所需强度）

外部输入：[Burgess 无立方因子模形式](https://campus.lakeforest.edu/trevino/BurgessCubefreeModuli.pdf#page=4)，[Weil 乘性特征和界 Theorem 1.5](https://math.ucr.edu/~mcc/paper/DubProc.pdf#page=2)。光滑模部分是经典的 Graham–Ringrose 型 q-差分（可比较 [MO 上的余类讨论](https://mathoverflow.net/questions/217612/primorial-puzzlement/217619)）；为精确定标，下面直接推导，不把一般四分之一以下的特征和估计当输入。

固定 $0<\beta<t<1$。对任意平方自由 $1<f\mid P_0$ 及其每个分量非平凡的三次特征 $\chi$，若满足二者之一：

* $f\le P^{4\beta}$；
* 每个 $p\mid f$ 都 $\le P^\beta$，

则任意 $N\ge P^t$ 个连续整数上 $|\sum\chi|\ll NP^{-c}$，$c=c(\beta,t)>0$。第一条直接取 Burgess 的整数参数足够大。第二条若 $f\le P^\beta$ 用整周期，否则写 $f=f_0\cdots f_j$，各块互素、$\le P^\beta$，$f_0\ge P^{\beta/2}$，$j\le 2/\beta+1$。先单列过 $P^{\beta/2}$ 的素数，其余按积首次达到 $P^{\beta/2}$ 成块，末尾可有一个小块。

逐个剥 $f_i$，$1\le i\le j$。若 $a(n)$ 周期 $f_i$，$|a|,|b|\le1$，对 $I$ 长 N 和 $J=\lfloor P^{(t-\beta)/2}\rfloor$ 有
\[
  \left|N^{-1}\sum_I a(n)b(n)\right|^2
   \ll f_iJ/N+1/J+
     \max_{1\le h<J}\left|N^{-1}\sum_I b(n+hf_i)\overline{b(n)}\right|.
\]
这是平移 $kf_i,\ 1\le k\le J$ 后平均，Cauchy 去掉 a，展开并将平移区间换回 I（误差合计 $O(f_iJ/N)$）。实际需保留**各 h 的平均**，可把 max 换成 $(2/J)\sum_{1\le h<J}$。每一步把当前 $f_i$ 的全部局部平移因子当作 a，余者当 b，即使 a 有零值也适用。由 Cauchy，最后只须证明对独立 $1\le h_i\le J$，末层归一化绝对值的平均为 $O(P^{-c'})$，$c'>0$。

末层只剩 $f_0$，换完整周期误差 $O(f_0/N)$。全和按 CRT 分裂，平移位置为 $\sum_{i\in S}h_i f_i$，$S\subseteq\{1,\ldots,j\}$。对模 p 位置两两不同的 $p\mid f_0$，Weil 给归一化上界 $2^j p^{-1/2}$：共轭以二次幂代替，互异根重数为 1 或 2，非三次幂。坏素数只用 1。为免“所有 p 同时无碰撞”的错误要求，令 $D$ 为坏素数积。对每个 $p\mid f_0$，选非空差向量中一个非零系数，因 $p\nmid f_i$ 得单次碰撞概率 $\le 1/p+1/J$。仅按单个素数估计不一定给固定幂节省，改用以下两分法：

* 若某对位置在整数上相同，概率 $\ll_j1/J$。
* 否则每个坏 p 可分配给至多 $4^j$ 种差之一。若 $D> P^{\beta/4}$，某种差的 gcd（与 $f_0$）超过 $P^{\beta/(4\cdot4^j)}$。对每个可能的 gcd 除数 $d'\mid f_0$，同一非零系数在 $d'$ 上仍可逆，概率 $\le1/d'+1/J$。故坏事件概率 $\le P^{-c''}$，因为 $\tau(f_0)=P^{o(1)}$。

余下的归一化全和 $\le (2^j)^{\omega(f_0)}(D/f_0)^{1/2}\le P^{-\beta/8+o(1)}$。这闭合了固定深度的差分。

## 3　正交、上界筛与三个尺度

用 $L=\log P$。选取 $\mathcal H$ 的投影 $\mathcal H'$，保留模 B 分量，删去 k 个三次分量，$H'=H/3^k$。若保留的素数满足 §2 的任一条件，任意 $s>\beta$ 时在 $Y\ge P^s$ 有
\[
 \#\{a\le Y:(a,R)=1,\ [a]'=h\}
       = dY/H'+O(YP^{-c}) .                                       \tag{2}
\]
主项来自模 B 的一个单位类及对 $p\mid Q,\ p\nmid B$ 的容斥，除以保留的三次类数，误差 $\le 2^{\omega(R)}$。任一非主项导子 $f$ 是保留的一部分素数之积。对 $p\mid Q,\ p\nmid Bf$ 容斥，$a=vj$，$(v,Bf)=1$，j 在模 B 的一个类中。$\chi(j)$ 抽去 $\chi(B)$ 后是连续特征和。取 $\beta<t<s$，长度 $\ge P^t$ 用 §2，更短者直接用 $P^t$；项数 $P^{o(1)}$ 可吸收。对任意 $(m,R)=1$，另限 $m\mid a$ 只需换成 $Y/m$ 和新目标类；若 $Y/m\ge P^s$ 误差为 $O((Y/m)P^{-c})$。

同一投影还给出对数素数权的上界：设 $\lambda>0,\ Y\ge P^{s+\lambda},\ Y\le P^{.251}$，则
\[
 \sum_{\substack{a\le Y\\(a,R)=1,\ [a]'=h}}\Lambda(a)
       \le \left(\frac{2\cdot .251}{\lambda}+o(1)\right)Y/H'.       \tag{3}
\]
给出筛的细节。$z=P^{\lambda/2}$，$\mathcal D=\{b\le z:(b,R)=1,\ \mu^2(b)=1\}$。令
\[
 W=\sum_{\mathcal D}1/\phi(b),\qquad
 y_b=\frac{\mu(b)}{\phi(b)W},\qquad
 \rho_b=b\sum_{j\in\mathcal D,\,b\mid j}\mu(j/b)y_j.
\]
则 $\rho_1=1$，$|\rho_b|\le b/\phi(b)=P^{o(1)}$，$\sum_{b\in\mathcal D,\,j\mid b}\rho_b/b=y_j$。平方权 $(\sum_{b\in\mathcal D,b\mid a}\rho_b)^2$ 覆盖 $>z$ 的素数。展开用 (2)，因 $[b,b']\le z^2$，总误差 $\ll YP^{-c+o(1)}$：每个 lcm 至多 $\tau(\mathrm{lcm})^2$ 组，倒数和 $O(L)$。主项系数
\[
  \sum_{b,b'}\frac{\rho_b\rho_{b'}}{[b,b']}
       =\sum_j \phi(j)y_j^2=1/W ,
\]
用 $(b,b')=\sum_{j\mid b,b'}\phi(j)$。又
\[
 W\ge\sum_{a\le z,(a,R)=1}1/a
       =d(\log z+o(L)).
\]
不等号由按 radical 归并并补全几何级数。等号对 $z=P^\theta$，任意固定 $\theta>0$ 成立：容斥展开调和和，误差 $O(\tau(R)/z)$（把超过 z 的除数也补上，利用 $\log v\le v$），主项为
$d(\log z+\gamma+\sum_{p\mid R}\log p/(p-1))$，括号中末和 $o(L)$，在 $p=\sqrt L$ 分开即可。遗漏的 $\le z$ 素数与高次素数幂的对数总权 $\ll(z+\sqrt Y)\log^2 Y=o(Y/H')$。乘 $\log Y\le.251L$ 即为 (3)。

对单个**全类** $h\in\mathcal H$，记整数计数和对数素数权为 $A_h(Y), F_h(Y)$。上界可删分量；$Y\le P^{.251}$ 时用下表，均指充分大 P。

|用途|Y 下限的 P 指数|删分量规则|$\beta$|$\lambda$|$A_h(Y)/(dY/H)$ 或 $F_h(Y)/(Y/H)$ 的上界|
|---|---:|---|---:|---:|---:|
|端点|.244|若有 $>P^{.2}$，删一个|.200|.042|$3+o(1)$、$36+o(1)$|
|内部较大因子|.120|删所有 $>P^{.115}$，至多 8 个|.115|.004|两者 $\le3^{13}$|
|内部较小因子|.006|删所有 $>P^{.0058}$，至多 172 个|.0058|.0001|两者 $\le3^{180}$|

首行删过一个后剩积 $\le P^{.8}$，否则全光滑。三行均有 $s>\beta$ 可选。尤其 $3\cdot.502/.042<36$，$3^8\cdot.502/.004<3^{13}$，$3^{172}\cdot.502/.0001<3^{180}$。**丢分量不丢互素条件**，否则小 d 不能消去。

## 4　反证：同一个目标类的因子不可能全都贴着最小值

记 $X=P^{.25+\Delta},\ Z=P^{.006},\ Y_0=P^{.25-\Delta}$。§3 (2) 不删分量，取 $\beta=.25$。用 $X$ 与 $X/L$ 两端夹住对数得
\[
 S=\sum_{m\le X,\ (m,R)=1,\ [m]=g}\log m
      =(.25+\Delta+o(1))XdL/H.                                    \tag{4}
\]
由 $\log m=\sum_{u\mid m}\Lambda(u)$，S 等于所有 $uv\le X$、$(uv,R)=1$、$[u][v]=g$ 的 $\Lambda(u)$ 总和。两个端点分别是

* $u\le Z$：对每个 u 计 $v\le X/u$，用首行整数上界和 $\sum_{u\le Z}\Lambda(u)/u=\log Z+O(1)$，贡献 $\le(.018+o(1))XdL/H$。这里经典初等 Mertens 式也可由 $\log(\lfloor Z\rfloor!)=\sum_{u\le Z}\Lambda(u)\lfloor Z/u\rfloor$ 和切比雪夫上界直接得到。
* $v\le Z$：换成对每个 v 计 u 的权，用首行素数幂界和上节的互素调和和，贡献 $\le(.216+o(1))XdL/H$。

现在反设 g 在 $Y_0$ 以下（含等号）为空。对每个 $h\in\mathcal H$，设 $m_h$ 是该类最小正代表，存在性用 CRT。**固定** $[u]=h$。将 u 换成 $m_h$ 后仍是 g，故 $m_hv>Y_0$，进而
\[
                  m_h\le u< m_h X/Y_0=m_h P^{2\Delta}.             \tag{5}
\]
这不是固定同余的粗总数上界，而把**各类各自的对数支撑长度**压成 $2\Delta L$。

中部 $u,v>Z$，按 $u\le P^{.120}$ 与 $u>P^{.120}$ 两段计。第一段用表中小因子界估 $F_h$，大因子界估 $A_{h^{-1}g}(X/u)$；第二段对调。对任一封闭子段 $[a,b]$，若 $F_h(t)\le C_u t/H$ 对 $a\le t\le b$，分部求和给
\[
 \sum_{a\le u\le b,\ (u,R)=1,\ [u]=h}\frac{\Lambda(u)}{u}
       \le (C_u/H)(1+\log(b/a)).
\]
用与 (5) 的交（可收紧到实际最小、最大 u）。每段乘 $C_v Xd/H$，再求和 H 个类，得中部贡献至多
\[
              2\cdot3^{193}\frac{Xd}{H}(1+2\Delta L).
\]
因 $.018+.216+4\cdot3^{-7}<.25$，与 (4) 矛盾。于是 (1) 成立。

## 5　防误用

* 这里没把最小非剩余定理当成最小**指定**类定理。证明不需预设固定秩，也不以 $o(1)$ 乘 $3^{\omega(P)}$。
* 只对 $X>P^{1/4}$ 下方的计数函数总量使用全模 Burgess。不主张任意短区间特征和突破四分之一次幂。端点与内部的粗上界是删去有限个大素数分量后得到的。
* 结果是存在**一个**短代表；替换 (5) 中某一因子并不保持原大小或素性，只保持全类及互素，这已足以矛盾。

## 6　形式化边界

下列是有限判据，**不是**声称已经在 Lean 中证明 Burgess、Weil 或一致渐近式。取 $T=P^{.120},U=P^{.244}$，$Z,X$ 同 §4。对给定 B、Q、M，[ShortWindow.wordBound](ShortWindow.lean) 逐项列出六个表格上界、两个倒数和上界、一个长区间下界，及 $Y\le M,\ 1+\log X-\log Y\le3L/3^{200}$。§§2–4 在 $Y=P^{.25-\Delta}$ 时给这些输入（P 充分大，特别 $L\ge3^{200}$）；自然数 M 可取 $\lceil Y\rceil$，§1 应用中因 $n^\eta$ 有余量。P 小的 CRT 分支直接给 BE 的 short_classes，无须 wordBound。

1. [ShortHarmonic](ShortHarmonic.lean) 最大元递推，证明只在实际支撑点有前缀上界就足以分部求和。
2. [ShortPairs](ShortPairs.lean)、[ShortMiddle](ShortMiddle.lean)、[ShortEdges](ShortEdges.lean) 在任意有限交换群上用同类替换压直径；对 Σ 按坐标及类分纤维，不假定两个因子独立。
3. [ShortCover](ShortCover.lean)、[ShortMass](ShortMass.lean)、[ShortConstants](ShortConstants.lean) 实现四区分割、$\Lambda$ 正约数重排及常数。所用端点为 $3.1,36.1$ 与 $.0061$，长区间下界 $.249$，仍有正间隔。
4. [ShortGroup](ShortGroup.lean) 选 $(\mathbb Z/B)^\times$ 与依赖下标的单位群立方商，导出实际同余根。[ShortWindow.original_of_bounds](ShortWindow.lean) 结论就是原定义 SumOfRPowerful 3 n，输入含明确 wordBound 与 BE 的幂窗；无上述输入时不生效。

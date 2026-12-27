# E2. 增长的不可压缩块：按比例的真正代价选核、二次偏置 Hecke 迹

以下为 [E](Quantitative.md) 的加强。只使用该文写明的经典输入（Hecke 特征、函数方程与 Hadamard 分解、四立方幂节省例外）；不用 H、DW 或最新几何算术输入。

**命题。** 仍记 $B=\log\log X$，$U=\lfloor B^\beta\rfloor$、$G=\lfloor B^\gamma\rfloor$，$\beta,\gamma\ge0$。E 的全部结论在
\[
 \frac53\beta+3\gamma<2
\]
下成立。特别可把关系高度、近似容差、块长同时取为 $\lfloor(\log\log X)^\delta\rfloor$，任意 $\delta<3/7$。只要求无小尾项、无重复、无小间距等（高度 1 的所有关系）时，块长及容差可取任意指数 $<2/3$。每个块的每个整数都已有四正立方表示，所以这**不是**原题的反例。以下给出与 E 不同的所有步骤。

## 1. 非精确比例降到幂节省噪声
设 $P=X^{1/3}$，块目标 n+j，$0\le j<G$。支持至少三的关系照 E §1，只损失 $O(X^{13/14+o(1)})$ 个起点。对恰有两非零系数、关系值 $0<|t|\le G$ 的情形，需计 $ux+vy=t$，$0<|u|,|v|\le U$，x,y 是 0..3X 中的 3-full 数。含零或同号时直接计 $B^{O(1)}$ 对。异号可换号写 $ux-vy=t$，$u,v>0$。

取 $Z=X^{1/20}$。若 $x=d z^3$ 或 $y=e w^3$ 的某核超过 Z，任选该项，另一项唯一，计 $O_\epsilon(P Z^{-1/12+\epsilon})$ 对。其余固定 $d,e\le Z$，则
\[
 \left|\frac zw-\sqrt[3]{\frac{ve}{ud}}\right|
 \le\frac{|t|}{(ud)^{1/3}(ve)^{2/3} w^3}\le G/w^3 .
\]
在 $W\le w<2W$ 且 $W>8G$ 时，不同分数间距至少 $1/(4W^2)$，故至多一个分数。既约后倍数的立方须整除 t，故每分数至多 $G^{1/3}$ 对。小 W 按 w 计。所有核对至多 $Z^2$，总数 $O(X^{1/3-c})$，有绝对 $c>0$。乘其余两项 $O(P^2)$ 及选择 $u,v,t,j$ 的 $B^{O(1)}$ 仍有幂节省。以后只需对付精确比例和单坐标过小。

## 2. 精确比例与核的联合截断
一项 ≤G（包括零）则 $n+s$ 为三项和，$s=j-x\in[-G,G]$。若恰有比例，除去已有零项时写
\[
 x=u k,\quad y=v k,\quad 1\le u,v\le U,\quad (u,v)=1 .
\]
对每个素数，总有 u,v 之一为单位，故 k 为 3-full。令 $R(u,v)$ 是 uv 中指数恰 1 或 2 的素数乘积，则 $R\mid k$，否则至少一项不丰满。因此两类坏事件都只需覆盖
\[
 n+s=m_0 d_1 z_1^3+d_2 z_2^3+d_3 z_3^3,\qquad R\mid d_1 z_1^3,\quad -G\le s\le G .
 \tag{a}
\]
其中 $m_0=u+v$，或另取孤立类型 $(m_0,R)=(1,1)$。不足三项单独按 $O(P^2 B^{O(1)})$ 计。$d_i\in\mathcal D$ 是 E 中的标准核。记 $D=d_1d_2d_3$，$R'=R/(R,d_1)$，则 $R'\mid z_1$。

按 $M\le m_0<2M$，$T\le R<2T$ 二进分块（M 非进程模数）。此块的类型数（允许重复）$\ll_\epsilon M^{2/3}T^{2/3+\epsilon}$。确实，u 可唯一分解为 3-full 部分乘 $a b^2$，ab 无平方因子；v 同理为 $a'b'^2$，$aba'b'=R$。固定四个小因子，两个丰满部分的选择数 $\ll M^{2/3}R^{-1/3}$，再用约数上界。

对 $A(\mathbf d)=3^{\omega(D)}\prod_{p\mid(d_1,d_2,d_3)}p$，任意固定 $\nu>1/4$，有
\[
 \sum_{\mathbf d}\frac{A(\mathbf d)D^{-\nu}}{R'}\ll_{\epsilon,\nu}R^{-1+\epsilon}.\tag{b}
\]
非 R 素数的欧拉因子如 E，R 素数中 $p\nmid d_1$ 时多 $p^{-1}$，$p\mid d_1$ 时总量 $O(p^{-4\nu}+p^{1-12\nu})$，合为 $O(1/p)$，相乘即得。

取 $4\beta+12\gamma<y<8-8\beta/3$，$Y=B^y$。把所有满足 $R^4D\le Y$ 的 $m_0D$ 按有理立方类去重，每类选其中一个数，构成表 $\mathcal K$，长 N。由上述类型数与核计数，
\[
 N\ll_\epsilon B^\epsilon U^{2/3}Y^{1/4}\ll B^{2-\delta}\quad(\delta>0).
\]
因为一块最多 $O_\epsilon(M^{2/3}T^{2/3+\epsilon}(Y/T^4)^{1/4+\epsilon})$ 项，且空块不算。另一方面，对任意足够小 $\epsilon>0$，被截掉的权
\[
 \sum_{\text{类型}}\ m_0^{-1/3}
 \sum_{R^4D>Y}\frac{A(\mathbf d)}{R'}D^{-1/3+\epsilon}
 \ll B^{O(\epsilon)} U^{1/3}Y^{-1/12}.\tag{c}
\]
在 (b) 中取 $\nu=1/4+2\epsilon$，用 $D^{-1/12+3\epsilon}\le (Y/R^4)^{-1/12+3\epsilon}$，每块 T 的净指数为 $O(\epsilon)$，再求和。$\epsilon$ 可调到使 (c) 乘 G 仍是 o(1)。不截断时总权为 $B^{O(1)}$。

## 3. 集中在大素数段的光滑相关
固定足够小的 $\tau>0$，稍后要求 $\tau<\delta/2$。取非负非零光滑函数 $\phi$ 支撑在 $(1/4,1/2)$，令 $w_p=(\log p)\phi((\log p)/B)/p$，$C_\phi=\int\phi$。以下只计 $p\equiv1\bmod3$，各和略去整除所含下标的素数。对 $\log(2k\ell b)\le 2 B^{1-\tau/2}$，用 E §2 实迹 $h_k$：
\[
 \sum_p w_p h_k,\quad \sum_p w_p h_k h_\ell h_b=O_A(B^{-A}),\qquad
 \sum_p w_p h_k h_\ell=C_\phi B\,\mathbf1_{k/\ell\in\mathbb Q^{\times3}}+O_A(B^{-A}).
 \tag{d}
\]
第一组中的两个和**各自**为快速衰减；另 $\sum_p w_p=C_\phi B/2+O_A(B^{-A})$。A 可任意大。

证明：(d) 用 E 的特征展开。三次乘积所有项的无穷型是原固定无穷型的 ±1 或 ±3 倍，均非零，故无主项；二次乘积如 E。所有涉及特征的导子对数 $O(B^{1-\tau/2})$，参与下标的素数均在支撑之外。以下给出足够的统一估计，不需广义黎曼假设。

对任一非主特征 $\xi$，$\xi^2$ 亦非主。设 $L_0=C B^{1-\tau/2}$ 足够覆盖导子对数。在 $s=1+c/L_0$ 处照 E (4) 和三角多项式，非平凡零点和 $\sum_\rho \Re(s-\rho)^{-1}=O(L_0)$，且 $|1-\rho|\ge c_0/L_0$，$c_0>0$ 绝对。于是 $\sum|s-\rho|^{-2}\ll L_0^2$。在 $|z-1|\le c_0/(2L_0)$，用 Hadamard 对数导数**差**、距离可比和 s 处绝对 Euler 界得 $|L'/L(z,\xi)|\ll L_0$。主特征取 Dedekind zeta，扣去 1 处极点后同理（域固定）。

把 $-L'/L(1+z,\xi)$ 乘 $B\int\phi(u)e^{Bzu}du$ 沿 $\Re z=1/B$ 逆 Mellin 积分得所求平滑素理想幂和。截去 $|\Im z|>c_0/(4L_0)$ 的尾，在原线上用绝对 Euler 界 $O(B)$ 和变换界 $O_J(B(1+B|z|)^{-J})$，为任意 B 负幂，因为 $B/L_0\gg B^{\tau/2}$。短段平移至 $\Re z=-c_0/(4L_0)$，横边同理（分部积分分母是复数 Bz），左边另有指数衰减。仅主特征贡献留数 $C_\phi B$。素理想高次幂及二次惯性素理想总误差指数小，按一阶分裂理想配对即得 (d)。

## 4. 二次非负偏置
设
\[
 V_p=\left(1-N^{-1/2}\sum_{\ell\in\mathcal K}h_\ell(p)\right)^2,\qquad 0\le V_p\ll N .
\]
由去重与 (d) 得 $\sum w_p V_p\ll B$。当 $\log(2k)\le B^{1-\tau/2}$ 时，
\[
 \sum_p w_p V_p h_k(p)
 =-2C_\phi B N^{-1/2}\mathbf1_{[k]\in[\mathcal K]}+O_A(B^{-A}).
\]
$V_p$ 的平方项在这里没有主项，故能把 E 中 $N^{-1}$ 的系数改成 $N^{-1/2}$。每个 p 以 $q_p=B^{-\tau}\sqrt p\,w_p V_p$ 的概率**分别**给每个平移 $s\in[-G,G]\cap\mathbb Z$（分类抽样，各 p 独立），不分派为余下的概率。因 $p>e^{B/4}$ 且 $G,N$ 对 B 至多多项式，合法。被分派给 s 时要求 $n\equiv-s\bmod p$。

令 $M_0$ 为所有被分派素数的积。对固定 (a) 和 k=$m_0D$，沿 E 中的局部计数，对 $p\nmid k$ 处期望乘积至多
\[
 \exp\left(B^{-\tau}\sum_{p\nmid k} w_p V_p h_k(p)+o(1)\right).
\]
交叉项误差 $O(G\sum q_p/p)$ 指数小，零靶 $1-1/p$ 的损失同样。表内者得到 $\ll\exp(-c B^{\delta/2-\tau})$，其余小 k 为 $O(1)$。对 $\log(2k)>B^{1-\tau/2}$，只用 $|h_k|\le2$ 和 V 的加权均值，得 $\exp(O(B^{1-\tau}))\ll_\epsilon D^\epsilon$，因 $m_0\le 2U$。$p\mid k$ 另乘 A，理由同 E，$p\nmid m_0$ 对全部被分派素数成立。由 (c) 及表内指数衰减，求和所有类型、核、平移后总损失 o(1)。

## 5. 盒计数核实
$M_0\le\exp(O(e^{B/2}))=\exp(O(\sqrt{\log X}))$。与指定的模 m 条件 CRT，m 固定。$D>X^{1/4}$ 按未加条件盒计数损失 $O(X^{1-1/48+o(1)})$（先取任意小固定幂损失亦足）。其它各边长至少 $X^{1/4-o(1)}$，远大于 $R'M_0$。因 $(M_0,R')=1$，额外整除条件只给 $1/R'$。将坏起点计数乘 $mM_0/X$ 后，每条 (a) 的代价至多
\[
 24m\, m_0^{-1/3}D^{-1/3}(R')^{-1}\prod_{p\mid M_0}\rho_p(n+s ; m_0d_1,d_2,d_3).
\]
每个三元组唯一确定 n，未用 m 条件只会多计。第 4 节已证总期望 o(1)，故存在合要求的选择。之前各幂节省噪声及四正立方漏点乘 $mM_0/X$ 和 $B^{O(1)}$ 后仍可忽略。故几乎整个该子进程的块均具所需性质。证毕。

**边界。** 这是纸面推导。最值得独立复查处为 (d) 的平滑轮廓和有理立方类的重数，以及 (c) 对 $R^4D$ 的截断。该结论不排除随 n 增长选择复杂四元组的方法；没有交换“每个大尺度中存在某块”和“每个 n”的量词。

# BJ　任意固定倍数的立方：几乎所有素数根都有原四项表示

## 1　结论

**研究证明稿，非全解。** 对每个固定的正整数 m，
\[
    \#\{p\le X:p\text{ 为素数},\
            \neg\,\mathrm{SumOfRPowerful}\ 3\ (m p^3)\}=o_m(\pi(X)).       \tag{1}
\]
当 $m\ge3$，设 $a=1$ 若 $m\equiv2\bmod3$，否则 $a=-1$，令 $b=m-a$。则 $b\ge4,\ 3\nmid b$。更强的是，(1) 中可要求固定型
\[
                m p^3=x^3+y^3+z^3+b^4 t^3,\qquad x,y,z,t>0            \tag{2}
\]
有整数解。四项均满足原文 Nat.Full 3；$m=1,2$ 分别用一、两项。这里**不需要 m 本身可表**。m 的任意固定有限张表可以同时成立。

因此，对任意固定 $\epsilon>0$，正整数根 H 的例外满足
\[
    \#\{1\le H\le X:\neg\,\mathrm{SumOfRPowerful}\ 3\ (mH^3)\}
                      \ll_{m,\epsilon} X(\log X)^{-1+\epsilon}.        \tag{3}
\]
同样可用 (2) 的固定型。若只需密度一，后文单张圆锥的素数正密度就够：只要 $p\mid H$ 且 $mp^3$ 可表，把各项乘 $(H/p)^3$ 即可。余者避开一张倒数和发散的素数表，有限 CRT 后取极限即可。这里不是令 m 随 H 任意变动的结论，尤其不能令 $H=1,\ m=n$ 推出原题。对比 [AI](FreeFifth.md)、[BE](MixedFifth.md) 的大五次因子，无需根的因数分解条件；对比 [AA](Return.md) 的一般例外界，稀疏序列 $mp^3$ 有独立的密度结论。

所用外部输入均为经典结果：二次域理想、射线类域、互反与范数相容性及 Kronecker–Weber，见 [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=168)；固定域、固定模、固定角频率的 Hecke 素理想定理，见 [Kai, Theorem 2.3.2](https://arxiv.org/pdf/2209.11816#page=9)（单域素元凸集版亦见 [Theorem 3.1.1](https://arxiv.org/pdf/2209.11816#page=10)）。仅在**固定有限**个型之间取极限；无需对变化的判别式使用一致误差项。不使用 (K)、(V)、GRH、素数多元组猜想或几乎处处四立方。证明的解析与类域论部分未在 Lean 内重证。

## 2　余圆锥及参数

选用一个含三条有理直线的截面：
\[
 x^3+y^3+z^3+bw^3=mH^3,\qquad S=x+y+z=mH-bw=aH+bT,\qquad T=H-w .
\]
令 $U=x+y,V=y+z,W=z+x$。因
\[
 S^3+bw^3-mH^3=bm T^2(3aH+(b-a)T),\quad
 S^3-x^3-y^3-z^3=3UVW ,
\]
作 $U=eK,\ T=fK$，约去一个 K，余下圆锥
\[
 3eV(2aH+(2bf-e)K-V)=bm f^2 K(3aH+(b-a)fK).                       \tag{4}
\]
这里 e,f 取正整数。经圆锥上 $V=K=0$ 的点，令 $V/K=s/r$；本篇 r 只是**参数**，原题的阶始终是 3。得到下述整系数齐二次式：
\[
\begin{split}
 H=Q(s,r)&=3e s^2-3e(2bf-e)sr+bm(b-a)f^3 r^2,\\
 C&=3a(2es-bm f^2r),\qquad K=r C,\quad V=s C,\\
 T&=f K,\quad S=aH+bT,\quad U=eK,\quad W=2S-U-V,\\
 x&=S-V,\quad y=S-W,\quad z=S-U,\quad w=H-T .
\end{split}                                                         \tag{5}
\]
代入即满足 (4) 和两个原等式，包括 $rC=0$ 的情形。目标是使 H 除去一个**固定因子** c 后等于素数，$x,y,z$ 均被 c 整除，$w$ 被 $bc$ 整除，且四者严格为正。因为 $bw^3/c^3=b^4(w/(bc))^3$。

记 $A=3e,\ B=-3e(2bf-e)$，则
\[
 \Delta=B^2-4A\,bm(b-a)f^3=-3 e F(e,f),\quad
 F(e,f)=4b(b^2-1) f^3-3 e(2bf-e)^2 .                              \tag{6}
\]
$e F$ 没有重因子。确实，$F(t,1)$ 的导数仅在 $2b,2b/3$ 消失，前者不是根，后者是根只可能 $b=3$，且 $F(0,1)F(1,0)\ne0$。这是后面二维平方自由筛所需的条件。

### 2.1　固定一个正实扇区

令 $\lambda=e/f$，先令 H=1。取 $U=\lambda T$，令 $V=W=S-U/2$。只要
\[
    3\lambda(a+bT-\lambda T/2)^2=bm T(3a+(b-a)T),\qquad
                 0<T<1,\quad a+bT>\lambda T                         \tag{7}
\]
就有 $x=y=U/2>0,z>0,w>0$。当 $a=1$，令 $\lambda\to0^+$，在 $T=0$ 处左边较大，在 $T=\lambda$ 处右边较大（$bm>1$），故有解。当 $a=-1$，令 $T_0=3/(b+1)<1$，有 $-1+bT_0>0$；在 $T_0$ 左边较大，在 $(T_0+1)/2$ 处小 $\lambda$ 使右边较大。两种情形固定一个足够小的 $\lambda>0$，使 $\Delta<0$。因 $T>0$，该点可由 (5) 的实方向 $s/r=f V/T$ 给出：$Q$ 正定，(4) 唯一确定 K/H。

由连续性，可取固定小开矩形 $\mathcal B$ 在正象限内，第二坐标在 $(1,2)$，使 $(e,f)\in L\mathcal B$ 时 $e,f\asymp_m L$，$-\Delta\asymp_m L^4$。以
\[
                \alpha=A s+\theta r,\quad
                \theta=(B+\sqrt\Delta)/2,\quad \Im\sqrt\Delta>0
\]
作复坐标，则 $|\alpha|^2=A Q(s,r)$。可缩小矩形，使有一个**共同**固定正长度的开弧 J，$\arg\alpha\in J$ 时 $x,y,z,w$ 都正。确实，在 $e/f$ 及 $(s/f,r)$ 的方向坐标中，$\alpha/f^2$ 是连续可逆实线性变换，(5) 的各二次式除去 $f^3$ 后只依这些归一化坐标。选 (7) 的一个严格正方向后留一点余量。

### 2.2　固定有限处与任意素数进程的相容性

取固定有限素数集 $\mathcal S$，含 $2,3$、$bm(b-a)$ 的素因子以及 $F$ 的判别式素因子，必要时再扩大常数个小素数。以下的固定模数只支撑在 $\mathcal S$。

首先在每个 $\ell\in\mathcal S$ 处取 $e=f=1$。此时 $\Delta=-3(4b(b-1)(b-2)-3)<0$，非零。

* 若 $\ell\nmid b$，取 $s=1,r=0$，则 $H=3,\ w=H$，三根也都是 $\pm H$。
* 若 $\ell\mid b$，取 $r=1$，解
\[
                 w=3s^2-3(2m-1)s+bm(b+2a)=0
\]
  于 $\mathbb Z_\ell$。模 $\ell$ 的 $s=2a-1$ 是简单单位根，因 $3\nmid b$，包括 $\ell=2$。此时 $H=K=3a(2s-bm)\ne0$；否则 s 为有理数 $bm/2$ 且 $Q(s,1)=0$，与正定矛盾。$V=sK$，故全部坐标除 H 后都是局部整数，且 $w/H=0$。

令 $c=\prod_{\ell\in\mathcal S}\ell^{v_\ell(H_\ell)}$，这里 $H_\ell$ 是各处上述非零局部值。现在给定各处任意目标单位 $h_\ell$。将 e、f 同乘局部单位 u，s 也乘 u；再将 $(s,r)$ 同乘单位 v。则 $H,x,y,z,w$ 全乘 $u^3 v^2$，$\Delta$ 乘 $u^4$。取 $u=h_\ell c/H_\ell,\ v=1/u$ 即得 $Q/c=h_\ell$，而 $x/c,y/c,z/c,w/(bc)$ 都整。特别地 $\Delta$ 在固定处的赋值完全固定。

可取充分深的固定模数 $q=\prod_{\ell\in\mathcal S}\ell^{N_\ell}$，$8\mid q$，令 $M=2q$。对每个 $(h,M)=1$，固定 e、f 的上述局部单位的充分深同余类，且使整数 e、f 处的 $\Delta$ 赋值不变。固定局部参数 $s_\ell,r_\ell$，在这些 e、f 上仍有
\[
                   Q(s_\ell,r_\ell)/c\equiv h\bmod M
\]
（按各处局部分量），所有坐标的整性仍成立。参数在充分小邻域中变动也保整性。这里可以**先**选 q 使下一节的角生成元同余足以保整性，**再**令 e、f 的固定同余深度更大；所需 q 一致于目标单位，因为变换只乘单位、分母 c 及 $\Delta$ 的固定处赋值不变。

## 3　逐型的有向素数事件

本节只取 $\Delta<0$ 的型，要求 $\Delta$ 在 $\mathcal S$ 外无平方因子，且外部无平方部 $D=\prod_{\ell\notin\mathcal S,\ \ell\mid\Delta}\ell>1$。记 $K_0=\mathbb Q(\sqrt\Delta)$（下文不同型时记为 $K_i$），$\mathcal O$ 为其整数环。外部素数在域判别式中恰以 D 出现一次。取分式理想 I，由下列局部格给出。

* $\ell\notin\mathcal S$：$I_\ell=A\mathbb Z_\ell+\theta\mathbb Z_\ell$。此处 $\mathbb Z_\ell[\theta]=\mathcal O_\ell$，因为阶指数的平方整除 $\Delta$。$\theta^2=B\theta-A\,bm(b-a) f^3$，故该格是理想，局部指数为 A 的 $\ell$ 部。
* $\ell\in\mathcal S$：$I_\ell=\alpha_\ell\mathcal O_\ell$，其中 $\alpha_\ell=A s_\ell+\theta r_\ell$。其范数为 A c 的 $\ell$ 部。

于是 $N I=A c$。取 $\alpha_0\in I$ 在 $\mathcal S$ 各处充分接近 $\alpha_\ell$，使 $\alpha_0\equiv\alpha_\ell\bmod MI_\ell$，且 $\mathfrak c=(\alpha_0)I^{-1}$ 范数满足 $N\mathfrak c\equiv h\bmod M$。这由 CRT 及 $Q(s_\ell,r_\ell)/c\equiv h$ 成立。$\mathfrak c$ 与 q 互素。选 $\alpha_0$ 不要求 $\alpha_0$ 的范数是素数。

若素理想 $\mathfrak p$ 与 $\mathfrak c$ 属于同一模 $q\mathcal O$ 的射线类，写 $\mathfrak p\mathfrak c^{-1}=(\gamma)$，$\gamma\equiv1\bmod q$（各局部单位处），令 $\alpha=\alpha_0\gamma$。则 $(\alpha)=I\mathfrak p$，$\alpha\in I$，且 $\alpha\equiv\alpha_\ell\bmod q I_\ell$。因 $8\mid q$，没有非平凡全局单位在此同余类中，故 $\gamma$ 唯一。写 $\alpha=A s+\theta r$，则 s、r 在所有处都是整数；在固定处足够接近初选参数，$x/c,y/c,z/c,w/(bc)$ 也整。这一步中的一致性可直接看逆矩阵：从标准整基到 $(A,\theta)$ 的局部行列式赋值为 $v_\ell(A)+v_\ell([\mathcal O:\mathbb Z[\theta]])$，有固定上界；$\alpha_\ell$ 整，扰动落在 $q\mathcal O_\ell$ 即可。因此 $\arg\alpha\in J$ 且 $N\mathfrak p=p$ 为有理素数时，
\[
                   H/c=Q(s,r)/c=N\mathfrak p=p
\]
且得到 (2)。

限制在固定进程素数 $p\equiv h\bmod M$，定义 $Z_i(p)$ 为第 i 型满足上述射线类及角条件的范数 p 的素理想个数。它取值 $0,1,2$。不把两个方向随意合成一个概率。以下用 $\mathbb E$ 表示**对这个进程中的素数**取相对极限平均；所有涉及单型、两型或固定有限和的极限均存在。

## 4　单型均值及两型的相关

写 $B_0=\mathbb Q(\zeta_M)$，$R_i$ 为 $K_i$ 模 q 的射线类域，$E_i=R_i B_0$。$R_i/\mathbb Q$ 正规，因为模为有理整数理想；$E_i/K_i$ 阿贝尔。$K_i$ 含一个 $\mathcal S$ 外分歧素数，故 $K_i\cap B_0=\mathbb Q$。写 $n_i=[E_i:B_0]$，$j=|J|/(2\pi)>0$。

### 4.1　均值

在 $K_i$ 的素理想中，指定射线类及在 $B_0$ 上的 Frobenius $h$，对应 $\operatorname{Gal}(E_i/K_i)$ 的一个元素。确实存在该元素，因为 $\mathfrak c$ 的 Artin 元给出相容见证。度数大于一的素理想可略去。对角变量的均匀分布见 §4.3。按素理想定理及有理素数进程的比例，
\[
         \mu_i:=\mathbb E Z_i=\frac{j\varphi(M)}{[E_i:K_i]}
                    =\frac{2j}{n_i}\gg_m\frac1{L^2\log L} .          \tag{8}
\]
最后的不等式因 $[E_i:B_0]\le2h(K_i) q^2$，且虚二次域类数 $\ll\sqrt{|\Delta|}\log(2|\Delta|)$。例如由 Minkowski 界每类有范数 $\ll\sqrt{|\Delta|}$ 的整理想，每个范数 d 的理想至多 $\tau(d)$ 个。所有 $L$ 只取大于 2 的二次幂。

### 4.2　不同域的交

若 $D_i\ne D_j$，则两虚二次域不同，且至少一方有另一方不分歧的外部素数。令 $F=E_i\cap E_j$。在这一素数处，独占方的惯性群阶二（射线模和 M 不含该素数），且投到该方虚二次域的非平凡自同构。它在 F 上必须平凡。故 $\operatorname{Gal}(F/\mathbb Q)$ 是该方阿贝尔指数二子群的像，**是阿贝尔群**。

其在 $\mathcal S$ 处的导子由 M 控制。具体地，在 $R_i/\mathbb Q$ 的任一一维角色对应的有理 Dirichlet 角色 $\chi$，限制到 $K_i$ 按范数拉回，在 $1+q\mathcal O_\ell$ 上平凡。代有理局部单位 $u\equiv1\bmod q$，得 $\chi_\ell(u^2)=1$。奇素处平方在此群上满射，2 处像为 $1+2q\mathbb Z_2$（$8\mid q$）。所以这些处的导子整除 M。由 $B_0/\mathbb Q$ 阿贝尔，$E_i$ 的最大阿贝尔子扩张就是 $R_i^{\rm ab}B_0$：限制到 $R_i$ 的交换子群像为全部交换子群，且在 $B_0$ 上平凡，故度数吻合。同一导子界仍有效。外部处只可能在 $D_i,D_j$ 公共素数分歧，惯性群阶至多二。由 Kronecker–Weber 或 Dirichlet 角色分解，
\[
                   [F:B_0]\le 2^{\omega((D_i,D_j))}.                \tag{9}
\]

在双二次域 $K_iK_j$ 中，一个完全分裂的有理素数上方的四个素理想，与两侧素理想方向的四种搭配逐一对应。共同有限条件在 $E_i E_j/(K_iK_j)$ 中指定至多一个元素（此扩张阿贝尔）；若不相容则为零。两角独立均匀，故
\[
  \mathbb E(Z_i Z_j)\le\frac{j_{\rm arc}^2\varphi(M)}
                                  {[E_i E_j:K_i K_j]}
          =\mu_i\mu_j[F:B_0]
          \le\mu_i\mu_j\,2^{\omega((D_i,D_j))},                     \tag{10}
\]
其中 $j_{\rm arc}=|J|/(2\pi)$，用此下标避免与型编号混淆。**没有**对同一个虚二次域断言 (10)。

### 4.3　角条件的核对

在 $K_i$ 的模 q 主射线子群上，$\mathfrak b=(\gamma),\ \gamma\equiv1\bmod q$，赋角色 $\gamma/|\gamma|$。单位唯一，因而是良定义的。把它扩张到所有与 q 互素的分式理想（有限商逐个开单位圆上的根），得固定角 Hecke 角色。在指定射线类上，它与 $\alpha/|\alpha|$ 只差固定因子。在 $K_i K_j$ 上分别沿到两域的相对范数拉回，两个复位可取使第一个域的嵌入相同、第二个域的嵌入互为共轭。两角角色的 Fourier 次数 $k,l$ 产生的无穷型角频率就是 $(k+l,k-l)$，除 $k=l=0$ 外非零，乘任何有限角色仍非范数型。由固定角色 Hecke 素理想定理和 Weyl 判别法，在任何相容有限条件内两角独立且各自均匀。单域同理。开弧端点是零测集。只在固定角频率取极限，再作普通三角多项式逼近，不需要变频率的一致界。

## 5　足量参数，且判别式交集平均足够小

固定 m 及进程类 h。$Y$ 为一个任意大的固定数，超过 $\mathcal S$ 中的素数。对所有充分大的二次幂 L，在 $L\mathcal B$ 取满足 §2.2 的固定同余条件的整数对 $(e,f)$。再要求：

1. $(e,f)=1$，$eF(e,f)$ 在 $\mathcal S$ 外无平方因子；
2. $D=\prod_{\ell\notin\mathcal S,\ \ell\mid\Delta}\ell$ 没有 $\le Y$ 的素因子；
3. $\sum_{\ell\mid D}1/\ell\le Y^{-1/3}$。

得到的表为 $\mathcal T_L$。存在常数 $C_m,c_m>0$，对任意充分大的固定 Y，再令 L 足够大，有
\[
                   |\mathcal T_L|\ge c_m L^2(\log Y)^{-C_m}.          \tag{11}
\]

**证明。** 在 $p\notin\mathcal S$ 上，$e F(e,f)\equiv0\bmod p$ 只有至多四条过原点的直线。先用 CRT 删去 $p\le Y$ 时所有这些线，保留比例 $\gg_m(\log Y)^{-C_m}$，由 Mertens 估计即可。对 $p>Y$，不互素者至多 $O_m(L^2/Y+L\log L)$。余下原始比上，p 不同时整除 e 和 F，且 $p^2\mid eF$ 要求 $e/f$ 在不超过四个模 $p^2$ 的根类里；若 $p\mid f$ 则无此情形。因各有限根是单根，这使用一次普通 Hensel 提升。对 $Y<p\le C L$，损失
\[
       \ll_m \sum_{Y<p\le C L}(L^2/p^2+L)
                 \ll_m L^2/Y+L^2/\log L .
\]
对更大 p，取 C 大于矩形的固定常数，则 $p^2$ 超过任两对的行列式绝对值。同一根类在正原始比中至多一对。且 $e\ll L,\ 0<F\ll_m L^3$，故 $p\ll_m L^{3/2}$，共丢 $O_m(L^{3/2})$ 对。最后，在整个盒子上以 $L^2$ 归一化的 $\sum_{p>Y,\ p\mid eF}1/p$ 总和为 $O_m(1/Y+(\log L)/L)$，这是将逐 p 的 $O_m(L^2/p+L)$ 乘 $1/p$，再求至 $p\ll_m L^4$。删去不满足第 3 条者的比例为 $O_m(Y^{-2/3}+o(1))$。这几项均不影响 (11)。

注意 $\Delta$ 在 $\mathcal S$ 的估值固定，故 $D\asymp_m L^4$，不同 D 对应不同域，相同 D 对应**相同判别式**。

### 5.1　不同域的平均损失

若 $L_1\le L_2=L$，则对每个 $i\in\mathcal T_{L_1}$，有
\[
  \frac1{|\mathcal T_L|}\sum_{j\in\mathcal T_L}
         \left(2^{\omega((D_i,D_j))}-1\right)\le \rho_m(Y),
                    \qquad\lim_{Y\to\infty}\rho_m(Y)=0.              \tag{12}
\]
令 L 的起始阈值足够大，允许依 Y。事实上，左侧可按 $1<d\mid D_i$ 展开成 $d\mid D_j$ 的比例之和。对 $d\le L$，按 f 固定后 e 属至多 $4^{\omega(d)}$ 个模 d 类。故 (11) 给出这些项的贡献至多
\[
     O_m\!\left((\log Y)^{C_m}
                 \left[\prod_{p\mid D_i}(1+4/p)-1\right]\right)
       \ll_m(\log Y)^{C_m}Y^{-1/3}.
\]
若 $d>L$，有 $p>\sqrt L$ 整除 d 时，单 p 的比例至多 $O_m((\log Y)^{C_m} L^{-1/2})$；否则逐个乘素因子可取到一个约数在 $[\sqrt L,L]$ 中，前一估计给 $O_m((\log Y)^{C_m} L^{-1/2+o(1)})$。$D_i\ll_m L^4$，所以全部 d 只有 $L^{o(1)}$ 个。由此得 (12)，并且可以取 $\rho_m(Y)\ll_m (\log Y)^{C_m}Y^{-1/3}$。

### 5.2　同域不必有独立性

固定一个判别式 $\Delta$，对任一充分大素数 p（避开这一有限组的参数、c 及判别式素数），有
\[
                      \sum_{i:\Delta_i=\Delta} Z_i(p)\ll_m 1.        \tag{13}
\]
和取在所考虑的任意**有限**张表中。若 $Z_i(p)>0$，则整二元型 $Q_i$ 表示 $c p$。设表示向量公因子为 g，则 $g^2\mid c$。本原表示 $n'=cp/g^2$ 可补为行列式 1 的整数换基矩阵，把型换成首系数为 $n'$ 的型。中间系数模 $2n'$ 的类确定其等价类，且满足 $B'^2\equiv\Delta\bmod4n'$。因模 p 只有至多两个根，剩余模数仅取决于 c，故等价类数 $O_m(1)$。

但每个等价类中 Q 的最小正值恰为 $3e$。若 $r\ne0$，配方得 $Q(s,r)\ge|\Delta|r^2/(12e)\gg_m L^3$，大于 $3e$；在 $r=0$ 可取到 $3e$。因而 e 固定，余下 $F(e,f)$ 的值固定，至多有三个 f。不同二次幂 L 的盒子按 $f\in(L,2L)$ 分开，无重复。每对乘上最多两个方向即得 (13)。这一步避开了对四次判别式值的单射性假设，也不用对同域的角作独立性假设。

## 6　加权二矩与结论

只考虑从某个 $L_0(m,Y)$ 起到 $2^N$ 为止的有限组二次幂 L。对第 i 型定义
\[
       w_i=(L^2\log L)^{-1},\quad
       R(p)=\sum_i w_i Z_i(p)/\mu_i,\qquad W_*=\sum_i w_i .
\]
由 (8)，所有 $w_i/\mu_i\ll_m1$。由 (11)，固定 Y 后 $W_*\to\infty$，因为 $\sum_{k\ge1}1/k$ 发散。先对固定 N 在 $p\equiv h\bmod M$ 取素数平均，
\[
 \mathbb E R=W_*,\qquad
 \mathbb E R^2\le O_m(W_*)+\big(1+2\rho_m(Y)\big)W_*^2.              \tag{14}
\]
同域项来自 (13)：每组的非负加权和有固定上界，其平方至多该上界乘自身。异域项来自 (10)，去掉 1 后的损失按 $L_1\le L_2$ 使用 (12)；每张表内 $w_i$ 完全相同，故不需要在判别式族上估计类数倒数的平均值。

所有不满足 (2) 的素数一定有 $R(p)=0$。由平方偏差，例外在此进程内的上相对密度至多 $O_m(1/W_*)+2\rho_m(Y)$。**依次**令 $N\to\infty$，$Y\to\infty$，得零。最后合并固定的所有单位类，得 (1)。

证 (3) 的一个初等收尾：设坏素数表为 $\mathcal P$，$A(X)$ 计全部素因子都在 $\mathcal P$ 的正整数 n 不超过 X（含 1）。由 (1) 及分部求和，
\[
  \sum_{p\le X,p\in\mathcal P}1/p=o_m(\log\log X),\qquad
  \sum_{n\le X,\ n\ \mathrm{被计入}}1/n
     \le \prod_{p\le X,p\in\mathcal P}(1-1/p)^{-1}
        =(\log X)^{o_m(1)}.
\]
对 $\sqrt X<n\le X$ 权以 $\log n$，展开 $\log n=\sum_{p^k\mid n}\log p$。先定 $n/p^k=d$，d 仍被计入，而 $\sum_{p^k\le X/d}\log p\ll X/d$。于是
$A(X)\ll\sqrt X+(X/\log X)(\log X)^{o_m(1)}$。任何有一个好素因子的 H 都已有表示，故得 (3)。

## 7　范围和反检验

* 该方法的表示都满足一个固定线性关系 $x+y+z+bw=mH$，这是对**立方根**的关系，消元后也会限制加数。它与 [BF](AlgebraicBlocks.md) 并不冲突：本篇的目标本身只是一条非常稀的序列。
* 固定 m 时，(2) 的四项甚至可都取与 $mp^3$ 同阶：缩小 §2.1 开弧与矩形后由紧性可保。对任意已经有限验证的 m 的漏点如 2039，结论也适用，不能据该漏点构造无穷多 $mH^3$ 漏点。
* 未给出 (1) 的一致有效速率。用 (14) 时，不能在素数极限前令型数随 p 快增。也没有证明对同一 m 只剩有限多个坏素数。若存在一个坏素数 p，不代表其任一次方仍坏。
* 证明不借助 m 的原表示；第一步的 $k=0$ 截点通常有负坐标，只用于构造局部和参数化。最终由正弧明确恢复正数。外部定理的使用以及本稿的新推理仍应独立复核。

## 8　可重放的实际素数见证

[ConicCore.lean](ConicCore.lean) 验证 (4)、(5) 的代数、两个符号和重新定标，[ConicLift.lean](ConicLift.lean) 验证约去 c、转回原 List 及根的任意倍数。[LucasCheck.lean](LucasCheck.lean) 以二进模幂证明 Lucas 判据的数值接口。[ConicExamples.lean](ConicExamples.lean) 的 all_gaps 对 [Finite.lean](Finite.lean) 的 45 个 m 一次给出各自的素数 $p>m$，以及每个 $p\mid H$ 时 $mH^3$ 的原命题；$H=0$ 单独用空列表。**这些是无条件 Lean 定理**，并不把 §§3–6 的解析、类域论输入作为 Lean 假设。

用下列命令重新生成证据（仅本目录）：
```sh
python3 -B conic-primes.py >conic-primes.log
python3 -B conic-audit.py >conic-audit.log
./lean-one.sh -o ConicExamples.olean ConicExamples.lean
```
最后一行需本地前置 import 已编译；也可直接用 ./replay.sh 全部重放。 [conic-cert.json](conic-cert.json) 保留参数值与每个 p−1 的完整分解递归树，快速筛不作证明。例如
\[
 2039\cdot17574294184830405859^3=
 2246380215466^3+1986262380533^3+17582916077798455822^3+
 2038^4\cdot8623302233654470^3 .
\]
数值实验只用 $e=f=1$，参数表发散和两型相关并不靠这些有限点来验证。

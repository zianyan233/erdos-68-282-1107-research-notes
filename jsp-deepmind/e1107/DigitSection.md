# 进位构造：不同幂次的任意次数三角截面

接 progress.md 中 07:17 的未完式。目标是对任意整数靶用自由数字直接造 $r+1$ 项；以下是该尝试的**排除定理，不是原题的反例**。没有用到任何假设版的数论估计。此处是纸面证明。

## 1　结论

固定 $r\ge3$，$s=r+1$，$e_1,\dots,e_s\ge r$。令 m 是各 $e_i$ 的公倍数，$D_i=m/e_i$。在复数上取多项式
\[
    X_i=X_i(B,d_1,\ldots,d_m),\qquad \deg X_i\le D_i,\qquad
    F=\sum_{i=1}^s X_i^{e_i}.
\]
次数是 B 和全部数字 d 合在一起的总次数。则不可能有
\[
                   \deg\partial_{d_j}F=m-j\qquad(1\le j\le m).       \tag{1}
\]
固定非零系数可吸入根，且全程不需整数性、非负性。任意有限个额外参数可先固定为一般值。若 m 不是公倍数但各项次数上界为 $\lfloor m/e_i\rfloor$，下文不作断言。

例如不可能有 $F=c B^m+\sum_{j=1}^m d_j B^{m-j}$。更一般，第 j 个数第一次影响的是总次 $m-j+1$，允许在其下所有次数非线性地混合进位。把另一齐次化变量设为 1，也排除了对应按 B 的低次到高次的齐次三角模型。本命题**不排除**一项本身是多个不同高幂的乘积、逐层分片或没有这种阶梯的算术算法。

## 2　变直线而保持二元靶

令 $B=t,\ d_j=a_j+b_jt$，用小写 $x_i(t), T(t)$ 表示代入后的 $X_i,F$，齐次化到 $\mathbb P^1$ 上次数 $D_i,m$。写 $S_j=H^0(\mathbb P^1,\mathcal O(j))$。一般 b 下，
\[
 h_j(t)=(\partial_{d_j}F)(t,a+bt)
\]
是 $S_{m-1}$ 的基：其次数恰 m−j，首项只依赖 b。T 的 m 次项只依赖 $b_1$，对它的导数不为零。依次看 $t^{m-j}$ 项，该项对 $a_j$ 的导数是以上非零首项，对所有 $a_l,\ l>j$ 的导数为零。因此对固定一般 b，任给低 m 个系数，均可逐个解出 a，且解是多项式。特别可令 T 为一般的无重根多项式。保持 T 固定时，固定 $b_1$ 的这个分支并自由变动 $b_2,\ldots,b_m$，得到有理族。

令 $V=\bigoplus_i\mathcal O(D_i)$，$g_i=e_i x_i^{e_i-1}$。由 $h_j=g\,\partial_{d_j}X$ 张满，无论在有限处还是无穷远 g 都不同时为零，且有正合列
\[
         0\longrightarrow E\longrightarrow V
          \xrightarrow{g}\mathcal O(m)\longrightarrow0,\qquad
         \det E=\mathcal O(\delta),\quad \delta=\sum D_i-m.             \tag{2}
\]
m 个列 $\partial_{d_j}X$ 在 $H^0(V(-1))$ 中常数线性无关，故 $\delta\ge0$。记 $h=\operatorname{rank}D_dX$ 为一般秩。投影到任何一组 h 个独立行，列在 $S_{D_i-1}$ 的直和中仍独立（一般直线保持一般秩），故所选行的 $D_i$ 和至少 m，特别 $h\ge r$。

保持 T 的切方向由
\[
       \sum h_j(t)(\dot a_j+t\dot b_j)=0
\]
给出，维数 m−1。在任何有限 $t_0$，映射 $\dot a+t_0\dot b$ 是到 $\ker h(t_0)$ 的同构：核中可约 $t-t_0$，再用基的独立性。故对应的变形 $v(t)=D_dX(\dot a+t\dot b)$ 是 E 的整体截面，在一般 t 张成
\[
                   U(t)=(\operatorname{im} D_dX)\cap\ker g,\qquad
                   \dim U(t)=h-1.                                    \tag{3}
\]

**满次数行列式检验。** 若固定 b 时 a 的 m 个方向在一个固定 m 维系数空间 W 内变化并张满它（即 $x$ 在某个 $x^0+W$ 内，且微分张满），而 $g:W\to S_{m-1}$ 始终可逆，则其行列式在 $x^0+W$ 上为非零常数。确实行列式拉回 a 是处处不消失的多项式，而映射支配此仿射空间。若 $\delta=0$，取 $W=H^0(V(-1))$，对固定 b 最高系数不动，检验适用。但在此仿射空间里可令所有 $x_i(0)=0$，使行列式为零。故以下只需处理 $\delta>0$。若某 $X_i$ 恒为零，可把这行换成非零常数，(1) 不变。

## 3　保持 T 的楔积限制

**引理。** 取有理族中任意 $r-1$ 个上述变形 $v_1,\ldots,v_{r-1}$。映射
\[
          w:E\longrightarrow\mathcal O(\delta),\quad
             z\longmapsto z\wedge v_1\wedge\cdots\wedge v_{r-1}
\]
必为一个 $V\to\mathcal O(\delta)$ 的限制。

证明如下。先说明所用的微分形式判据。令 C 为固定光滑射影曲线，X 为光滑射影簇，B' 为有理参数空间的稠密开集。给出 $B'\times C$ 到 X 的映射，或有限多值代数对应。对 $H^1(X,\Omega_X^{r-1})$ 的类，取光滑 $\bar\partial$ 闭代表 $\alpha$，拉回后与 C 上任意全纯 1 形式 $\eta$ 相乘，沿 C 积分，多值时求和。所得参数上的 $(r-1,0)$ 形式为零。事实上在 $\mathbb P^{\dim B'}\times C\times X$ 中取图的闭包，积分流乘 $\alpha\wedge\eta$ 后推到第一因子，得到 $\bar\partial$ 闭的 $(r-1,0)$ 流，故为全纯形式，必为零。这里用到 [Demailly, Complex Analytic and Differential Geometry, III.2，解析子集积分流的闭性](https://www-fourier.ujf-grenoble.fr/~demailly/source_files/analgeom/agbook.pdf#page=140)；$(p,0)$ 的系数是满足 Cauchy–Riemann 方程的分布，局部即光滑全纯函数。以下计算在分支外作，迹会有光滑表达式；图上分支集测度零，不另加分支项。此法只用参数空间有理，而**不**要求整个二元分解空间光滑、射影化为完全交或不可单有理。

取 $k=\mathrm{lcm}(e_i)$、$l=m/k,\ w_i=k/e_i,\ \delta'=\sum w_i-k$，则 $\delta=l\delta'$，$1\le\delta'\le k/r$。取固定光滑曲线
\[
 C:\ y^k=T,\qquad \pi:C\longrightarrow\mathbb P^1,\qquad
 y\text{ 是 }\pi^*\mathcal O(l)\text{ 的截面}.
\]
在 C 上多值地取 $z_i^{w_i}=x_i$，映到普通光滑 Fermat 超曲面
\[
 X:\ \sum_{i=1}^s z_i^k=Y^k\quad\text{于 }\mathbb P^s,\qquad Y=y .
\]
由于 $D_i=l w_i$，局部平凡化的改变只造成射影伸缩。由伴随公式 $K_X=\mathcal O_X(k-r-2)$，故 $\Omega_X^{r-1}=T_X\otimes K_X$。在法正合列张量 $K_X$ 后，取
\[
           G=Y^{k-1-\delta'}\prod_i z_i^{w_i-1}
                \in H^0(X,\mathcal O(2k-r-2))
\]
的连接类作 $\alpha$。

为核实分支与幂次，写 $f_i$ 为第 i 坐标向量，取光滑权
$\psi_i=|z_i|^{2k}/\sum_j|z_j|^{2k}$，和为 1，分母不为零。法映射的局部右逆用 $f_i/(k z_i^{k-1})$，加权后记作 $\widetilde S$。$G\bar\partial\widetilde S$ 在 Euler 商中给出上述类；因分子含 $|z_i|^{2k}$，在零处亦光滑。相应地在 (2) 用
\[
     S=\sum_i \frac{\psi_i f_i}{e_i x_i^{e_i-1}},\qquad
     \psi_i=\frac{|x_i|^{2e_i}}{\sum_j|x_j|^{2e_j}},
\]
作 $V(-m)$ 的光滑截面，$gS=1$。于是 $\bar\partial S$ 代表 (2) 张量 $\mathcal O(-m)$ 的连接类 $\partial(1)\in H^1(E(-m))$。

将 $\alpha$ 与参数的 $r-1$ 个切向量配对，保留沿 C 的 $(0,1)$ 部分。用 Euler 列和法列写伴随行列式，列为
\[
 (z,y),\quad(\widetilde S,0),\quad
       (\bar\partial_C\widetilde S,0),\quad(\dot z_1,0),\ldots,(\dot z_{r-1},0),
\]
再乘 G；这里 $\dot z_j$ 是整列变形。按 Y 行展开提取 y，其余各行从 x 到 z 都乘 $1/(w_i z_i^{w_i-1})$，包括右逆列及其反全纯微分列（$k=e_i w_i$）。故 G 中的乘积恰消去全部分支因子。每支相同，所得为非零常数倍
\[
                 y^{k-\delta'}\,\pi^* w(\bar\partial S).
\]
等式在分支外成立，右侧光滑；对全部 $\prod w_i$ 个选择取和也没有符号相消。上面的积分判据和曲线 Serre 对偶给出该类在 $H^1(C,\mathcal O_C)$ 为零。而
\[
        \pi_*\mathcal O_C=\bigoplus_{j=0}^{k-1}\mathcal O(-jl)
\]
中，$y^{k-\delta'}$ 对应 $\mathcal O(\delta-m)$ 这个直和项，故 $w(\partial(1))=0$。这恰是 (2) 对偶后张量 $\mathcal O(\delta)$ 使 w 延拓的阻碍（局部右逆之差配 w 即为连接余循环，整体符号无关）。引理证毕。

## 4　从延拓到矛盾

总有 $D_i\ge\delta$，等号当且仅当另 r 行全为 r 次幂。故 V 到 $\mathcal O(\delta)$ 的映射只能是某些行的**常数**线性组合。

若 $h=r+1$，在一般 t 变形张满 E。选 r 个变形 $v_j$，行列式 $\lambda\in H^0(\mathcal O(\delta))$ 非零；交替去掉一个的楔积延拓为常行 $c_i$，调符号后
\[
                        c_i v_j=\delta_{ij}\lambda .
\]
故这 r 行独立。取 $\lambda$ 的一个零点（$\delta>0$），在该处所有 $v_j$ 落在同一维空间，因 $r-1\ge2$，各楔积为零。于是全部 $c_i$ 都消去此处 E 的纤维，至多秩一，矛盾。

剩下 $h=r$。若有 $e_i>r$，由 §2 的独立行维数界，这一行的数字微分必须恒零（非零则可扩成独立行），其余 r 行都是 r 次。此时用 §2 的行列式检验，W 取这 r 行的全部低次系数，可指定其在 0 处同时为零，矛盾。因此只需处理全部 $e_i=r$，记 $D=m/r$。

在一般点 $(t,d)$，$U^\perp$ 是常向量空间对偶中的二维子空间。沿一般直线，由 (3) 选 $r-1$ 个一般点独立的变形。其楔积延拓为非零常行，故线上一般点的射影直线 $\mathbb P(U^\perp)$ 共点。任意两个一般点可用这样一条线连接，交线条件闭，故这族射影直线两两相交。若不全共点，必全在同一射影平面内（取三条不共点者即可）。

后一情形有固定非零向量 u 落在所有 U。于是 $\sum u_i X_i^{r-1}=0$。在一般点按数字方向将 X 微分为 u，逐次微分恒等式，终得 $\sum u_i^{r-1}X_i=0$，本身即给一个固定非零常行消去 U。因此两种情形均有固定非零 c 消去 U。$D_d(cX)$ 与 $D_dF$ 成比例；沿一般直线 $h_m$ 是非零常数，比例为多项式，而 $\deg h_1=m-1>D-1$，故比例为零。所以 $cX$ 完全不依赖数字。

最后在 §2 检验中取 $W=(\ker c)\otimes S_{D-1}$，维数 m，所有列张满。可自由指定 $x(0)$ 满足 $c x(0)=c X(0)$。取 $q_i^{r-1}=c_i$ 且 $c q\ne0$（非零坐标上可独立换根，$r\ge3$），令 $x(0)$ 为 q 的适当倍数，允许取零。此时 $g(0)$ 消去 $\ker c$，检验行列式为零，矛盾。证毕。

## 5　与整数问题的距离

这不是关于所有算术数字算法的结论。尤其一项 $A^r B^{r+1}$ 的两个非恒因子并不能并为这里的 $X_i^{e_i}$；用 C 上的变化分支强取一个 r 次根会给楔积附加特征，直接求迹消失。另一个实质范围是固定靶时能通过有理参数控制所有数字变形。任意的取整、同余分支或仅在离散点有等式时没有此条件。


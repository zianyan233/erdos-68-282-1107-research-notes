# AH. 共同移动素因子与曲线条带：将每段的长度推到根间距以下

**状态：原项数的研究证明稿；不是逐点全解。** 唯一新近的外部数学输入是 [Davidson–Wooley v2, Thm 1.2](https://hexagonmath.org/pdf/2612.01182v2#page=1) 的
\[
 \int_0^1\left|\sum_{1\le y\le Q}e(\beta y^r)\right|^{2r}d\beta
       \ll_{r,\epsilon}Q^{r+\epsilon}.\tag{K}
\]
该预印本依赖新的几何工作，本目录未核验其证明。本文以 (K) 为输入，**不用** [AG](SixFull.md) 的 (W)，也不用截断 Vojta 或 H1。e(v)=exp(2πiv)。对照 [Brüdern–Wooley, *Additive representation in short intervals I*, §1](https://www.math.purdue.edu/~twooley/publ/2004arsi1.pdf#page=2) 的短区间问题口径；未主张文献优先权。

## 1. 结论

固定整数 r≥3。可取以下不追求最优的常数：
\[
 t=\frac1{1000r},\quad \rho=\frac{t}{1000r},\quad
 \sigma=\frac{\rho}{100r\,2^r},\qquad\delta=\sigma/2.
\]
任意充分大整数 N，令 \(P=N^{1/r},\ D=P^\sigma,\ Q=P/D,\ Y=\lfloor P^{r-1-\delta}\rfloor\)。除去
\[
                      O_{r,\epsilon}(P^{r-1-\sigma+\epsilon}) \tag{AH}
\]
个例外，每个 N<n≤N+Y 都有 \(\gg P D^{1-r}/\log P\) 个不同有序表示
\[
 n=A x^r+\sum_{i=1}^r c_i(d y_i)^r,\qquad
 x\asymp P,\quad y_i\asymp Q,\quad d\asymp D\text{ 为素数}. \tag{1}
\]
A 和各 c_i 为固定有限表中的正 r-full 数。r=3 全取 1，所以给**四个正立方**。每个数都按原题 r+1 项计；例外界严格小于区间长度的一个固定幂。扩到更长区间可分段。这里 Y 比相邻长根的幂差小一个固定幂，突破的是本目录 [R7](Progressions.md) 对步长 1 的阈值。增益很小，不能令 Y=1。

机制：后三个（一般为 r 个）根用**同一个** d。分母 d≠l 时两份提取算子的交叉二矩等于一个在曲线薄条上的傅里叶和。近有理峰的连续主项必须精确扣除；只用条带格点总数不够。为控制所有不规则区间子集，先在频率上分块，再沿条带的切向作多次短平移。

## 2. 固定型、主弧

取 [B/C](FixedForms.md) 的 r+1 项型，留一个纯幂系数作 A，其余为 c_i。该型至少有一个纯幂。r 奇时 A=1。r 偶时还允许 A=ℓ^{r+1}，其中 ℓ 是足够大的固定素数：在所有固定坏素数（含 r 和各 c_i 的素因子）及所有足够小的素数 p 的提升模数 Q_p 上取 ℓ≡1。可由等差数列素数定理取。故 A 改变后仍有统一局部下界：这些 p 处用原始解和提升；p=ℓ 时，另外 r 项在模 ℓ 给出 \(\ell^{r-1}+O_r(\ell^{r/2})\) 个解，存在非奇异解；其他大 p 同 [C] 的 r≥4 绝对收敛论证。选 d∈[D,(1+κ)D]，κ>0 充分小依 r 及固定型；要求 d≡−1 mod r，r 偶时另取 \((\ell/d)=-1\)。可先固定 d mod 4（与 −1 mod r 相容）再用二次互反律及 CRT 固定 d mod ℓ，故素数集合 𝒟 大小 ≍D/log D。r 奇时单位上的 r 次幂为置换，r 偶时幂像为平方，ℓ^{r+1} 非平方。

以固定非负光滑正半轴紧支撑权 w,v_i 定义
\[
 f(\alpha)=\sum_x w(x/P)e(Ax^r\alpha),\quad
 h_i(\beta)=\sum_y v_i(y/Q)e(c_i y^r\beta),\quad H=\prod_i h_i.
\]
取 \(A(x/P)^r\) 在 [1/4,1/2] 内，w 在约 1/3 附近等于 1。v_i 选到其余 r 项能在等分点附近由实根一致命中，故实密度 \(\mathcal J_d(n)\gg1\) 对 n∈[N,N+Y] 和所有 d 一致（在根尺度 P,Q 下规范化）。选 κ 小到下文曲线在 w 支撑附近有固定的正值范围。记
\[
 T(a/q;c)=q^{-1}\sum_{y\bmod q}e(ac y^r/q),\qquad
 \mathcal A(q,n)=\sum_{a\bmod q}^*e(-na/q)T(a/q;A)\prod_iT(a/q;c_i).
\]
用 [G §1](GeneralMean.md) 的固定型结论，
\(\sum_q q^u|\mathcal A(q,n)|\ll_{\epsilon} n^\epsilon\) 对任一 0<u<1/r，且 \(\sum_q\mathcal A(q,n)\gg1\)。

置 \(\tau=5r\rho,\ V=P^\tau\)。在 β 圆去掉真主弧
\(\mathfrak M=\bigcup_{q\le V}\bigcup_a^*\{|\beta-a/q|\le V/Q^r\}\)
得辅弧 \(\mathfrak m\)。对固定 n,A,d 的加权计数作 β 变元，得
\[
 \int H(\beta)\,d^{-r}\sum_{j<d^r}
 f((\beta+j)/d^r)e(-n(\beta+j)/d^r)\,d\beta.
\]
j 从 0 起。若 d|n 暂不计这个 d，稍后处理。主弧 Poisson 只留下零频，误差任意幂小：完整模数至多 d^r V，实相位尺度 O(V)，根长至少常数倍 Q。当 d∤q 时，其模 q 系数恰为
\[
                  d^{-r}\nu_{A,d}(n)\,\mathcal A(q,n),\qquad
 \nu_{A,d}(n)=\#\{x\bmod d^r:Ax^r\equiv n\bmod d^r\}.
 \tag{2}
\]
若 d∤q，用 CRT 或先按 j 正交，限制 x 于指定 ν 个模 d^r 类，余下模 q 中把 x 换为 dx，再把分子按单位置换（等价地，局部模 q 的 n 改 n/d^r、所有根同时缩 d^{-1}，完整系数不变）。若 d|q，在 d 处，和的系数 \(T((a+jq)/(qd^r);A)\) 与 j 无关：抽去 d|x 后剩 d^{-1} 倍模 \(d^{v_d(q)}\) 的和，其他局部同样不变。于是 j 和为零。右边在 d|q 时不一定为零（特别 r 偶、v_d(q)=1 时），故 **(2) 只在 d∤q 时原样使用；d|q 的实际系数一律用 0**。补齐 d|q 的误差在加权绝对尾内，为 \(O_\epsilon(d^{-u}n^\epsilon)\) 倍主项尺度。于是主弧贡献为
\[
 \frac{P\nu_{A,d}(n)}{d^r}
 \left(\mathcal J_d(n)\sum_q\mathcal A(q,n)
       +O_\epsilon((V^{-u}+D^{-u})n^\epsilon)\right)+O(P^{-100}).
\]
实积分尾因权离开 0 快速衰减。对每个 d∤n 至少有一个 A 的 ν 非零，其余 ν=0 的 d,A 直接由按 j 正交得全 β 恒为 0。舍去 d|n 不能在任意权二矩中随意逐 n 改变频率和；改为先**删除**所有 n 满足某 d^r|n，代价 \(O(Y D^{1-r}+D)\)，比 (AH) 小。剩余 d|n 而 d^r∤n 时 ν=0。每个 n 仅有 O_r(1) 个 d|n（常数可依 σ）。所以每个未删 n 的主弧总贡献
\[
                          \gg P D^{1-r}/\log P.             \tag{3}
\]
一个有序加数列表的计重 O_r(1)：A 有界种，各根由加数决定，任一长根仅有 O_r(1) 个 D 尺度不同素因子。若只要求不带互异保证的有序根列表，也同样。

## 3. 待证的二矩

取在第 2 节删除的位置为 0、其余任意的 \(b_j\in\mathbb C\)，1≤j≤Y；设 \(Z=\sum|b_j|^2,\ K(\alpha)=\sum b_j e(-j\alpha),\
 B(\alpha)=e(-N\alpha)f(\alpha)K(\alpha)\)。对每个 A 单独令
\[
 G_d(\beta)=d^{-r}\sum_{j<d^r} B((\beta+j)/d^r).
\]
主张
\[
           \int_{\mathfrak m}|\sum_{d\in\mathcal D}G_d|^2
                    \ll P D^{1-r} Z.                       \tag{4}
\]
对角项：G_d 的第 m 个傅里叶系数（取负号）等于
\(\sum_x w(x/P)b_{Ax^r+d^r m-N}\)，越界为 0。因 Y=o(P^{r−1})，每个 m 至多一个 x。故
\(\int |G_d|^2\ll\sum_j|b_j|^2(P/d^r+1)\)
在 ν 有界时成立。**这里 b 必须在第 2 节已删 n 上为 0**（若 d^r|n，则 ν 可达 \(d^{r-1}\)）。本文 (4) 取此限制，以下交叉项估计则对任意 b 成立。

若 d≠l，因两素数互素，β 的 d^r、l^r 两个独立提升在 α 的 \(d^r l^r\) 个提升中恰好逐一出现。故
\[
 \int_{\mathfrak m}G_d\overline {G_l}
 =\int_{d^r l^r\alpha\in\mathfrak m}
           B(l^r\alpha)\overline {B(d^r\alpha)}\,d\alpha .
\]
将证明此交叉项
\[
                   \ll Z P^{1-\rho/(4\cdot 2^{r-1})}.     \tag{5}
\]
因 \(\rho/(4\cdot2^{r-1})>(r+1)\sigma\)，对角、交叉合计得 (4)。

以 b 为未删但计数小于 (3) 一半的集合指标，Z 为其大小。由 (K) 和 Hölder（对各固定系数作整数倍变元；权用完整正矩展开控制），\(\int|H|^2\ll_\epsilon Q^{r+\epsilon}\)。Schwarz 加 (4) 给
\[
 Z P D^{1-r}/\log P\ll_\epsilon Q^{r/2+\epsilon}(P D^{1-r}Z)^{1/2}
 \quad\Longrightarrow\quad Z\ll_\epsilon P^{r-1+\epsilon}/D .
\]
故只剩 (5)。

## 4. 分块和连续项抵消

记 \(L=\lceil D^rY\rceil\)。用光滑紧支撑的单位分拆在 \(\alpha_j=j/L\) 周围按尺度 1/L 分块，先做未扣主弧的全圆积分。每块对两个 K 的乘积取出因子 \(C_{j,l} C_{j,d}\)，其中 \(C_{j,l}\) 控制 \(K(l^r(\alpha_j+v/L))\) 在固定 v 盒内至任意预定有限阶的导数。可取
\[
                           \sum_{j<L} C_{j,l}^2\ll L Z .    \tag{6}
\]
确实，局部 Sobolev 用每阶与下一阶在稍大盒上的平方积分；合并时覆盖有界，导数因子 \(l^r Y/L=O(1)\)，用 Parseval 即得。于是单块等于 \(L^{-1} C_{j,l} C_{j,d}\) 乘
\[
 S_j=\sum_{x,u} w(x/P)w(u/P)\Phi_j(T(x,u)/L)e(\alpha_j T(x,u)),
\qquad T=l^r(Ax^r-N)-d^r(Au^r-N),                         \tag{7}
\]
这里 \(\Phi_j\) 为规范化平滑块的傅里叶变换，所需有限多个 Schwartz 半范数一致有界（(6) 的导数阶可任意大固定）。

定义小中心为 \(d^r l^r\alpha_*\) 是 β 真主弧的有理中心的所有 α_*。其既约分母 ≤\(d^r l^r V\le P^{6r\rho}\)。设 \(\mu=.04t\)。若 \(\|\alpha_j-\alpha_*\|\le P^\mu/L\) 则为特殊块；该中心唯一，且真主弧的该张提升只遇其特殊块。特殊块将 (7) 的实连续版本
\[
 \mathcal C_j=\langle e(\alpha_* T)\rangle_{\bmod q}
    \iint w(x/P)w(u/P)\Phi_j(T/L)e((\alpha_j-\alpha_*)T)\,dx\,du
\]
减去，其中 q 是中心既约分母，尖括号为 x,u 模 q 平均。如此减去的**总量**与 (5) 所需扣除的主弧精确到 \(O(P^{-50}Z)\)：将 \(\Phi_j\) 换回块积分，连续相位在
\(D^r P^r|\alpha-\alpha_*|\gg V\)
时快速衰减（真主弧提升的半宽为 \(V/(Q^r d^r l^r)\asymp V/(D^rP^r)\)）；在该提升内 x,u 的两普通和均可对模 q Poisson 至任意精度，因 \(q(1+V)\ll P^{1-c}\)。截断只取在同中心的弧内，那里对应分拆相加为 1。所有误差的取阶足以覆盖有限幂个中心和块，K 由 \(|K|\le\sqrt{YZ}\) 控制。

据 (6)，为证 (5) 只需一致证明
\[
             |S_j-\mathbf1_{\rm 特殊}\mathcal C_j|
                  \ll P^{1-\rho/(4\cdot2^{r-1})}.         \tag{8}
\]


## 5. 曲线、切向平移和 Poisson

写 \(b=(l/d)^r,\ c=(1-b)/A\)，则 \(T(x,g(x))=0\)，其中
\[
 g(x)=P\,G(x/P),\qquad G(z)=(bz^r+c)^{1/r}.
\]
支撑上 z,G(z) 介于正固定常数间，\(G'=b(z/G)^{r-1}\asymp1\)，
\(G''=(r-1)bc z^{r-2}G^{1-2r}\)，
\(D^{-1}\ll |c|\ll1\)。所以 \(|g''|\asymp |c|/P\)，更高导数为 \(O_j(P^{1-j})\)。由 (7) 的光滑权，可截为 \(|u-g(x)|\le 1\)（固定光滑截断），损失 \(O(P^{-100})\)：因为 \(|T/L|\asymp P^\delta |u-g(x)|\)。实连续版本同样。这一步让平移后的支撑始终可控。

以下 H₀ 为短位移长度，取 \(P^t\) 或 \(P^\rho\) 的整数部。将 x 范围分段，每段长 \(U=P/H_0\)（末段允许更短），段首 x₀。对每个段的和按需消 k 次多项式次数。每次平均位移用
\[
  (j,\lfloor j g'(x_0)\rfloor),\qquad 1\le j\le H_0 .
\]
所有移位支撑之并只有 O(U) 个格点：沿曲线横向偏移 \(O(1+H_0 U/P+H_0^2/P)=O(1)\)。平均后用 Schwarz，展开两份平移，每次得到差 \((h_i,k_i)\)；若 \(|h_i|\le H_0 P^{-\rho/2}\) 就平凡估计，比例 \(O(P^{-\rho/2})\)。因此令 S 为段和，S' 为存留的一次差分和，就有
\[
          (|S|/U)^2\ll P^{-\rho/2}+\max |S'|/U.            \tag{9}
\]
差分后各权包含未移位原权和各子集平移的原权（必要时取共轭），还有若干 x 区间条件的交，支撑结论不变，故可反复使用。存留位移对所有段内 x 有
\[
       |h_i|\ge H_0 P^{-\rho/2},\qquad k_i=h_i g'(x)+O(1).
                                                               \tag{10}
\]

差分 k 次的相位仍分离为 x、u 两个多项式。若 \(\alpha_j=a/q+\theta\)，先把有理部分按 x,u 模 q 分开，再对 u 作 Poisson；另有高频情形直接 q=1。设实相位写为 F(x)+J(u)（包括常数），则谐波 \(\nu=m/q\) 在 x 上的相位及其振幅为
\[
 \begin{split}
   \Psi_\nu(x)&=F(x)+J(g(x))-\nu g(x),\\
   W_\nu(x)&=\int W(x,g(x)+v)
                   e(J(g(x)+v)-J(g(x))-\nu v)\,dv .
 \end{split}                                                 \tag{11}
\]
在每一对剩余类上有因子 1/q，另有模一常数；整数 x 在一个模 q 的进程内。W 为差分后的光滑权，x 的区间交限制另留在外面。在 \(|v|\le1\) 上
\[
 |\partial_v^j W(x,g(x)+v)|\ll_j P^{j\delta},\qquad
 |(d/dx)W(x,g(x)+v)|\ll P^\delta/U.                         \tag{12}
\]
后式是**沿曲线**微分：对一个平移 (h,k')，在导数中用
\(l^r x^{r-1}=d^r g(x)^{r-1}g'(x)\)
消去原项，剩 \(O(D^r P^{r-2}H_0/L)=O(P^\delta/U)\)。这里 h,k' 是至多 r−1 个位移之和。平滑截断的同类导数亦满足 (12)。

令 \(\lambda=.02t\)。下文 \(|J^{(j)}(g+v)|\ll1\) 对 j≥2 成立。除特殊块另述外，仅留 \(|\nu-J'(g(x))|\le P^\lambda\)，其余按 v 分部积分，由 \(\lambda>\delta\) 得任意幂小的总误差。可直接按每个 ν 取相应 x 区间（J' 单调或常数）。振幅在区间上上界 O(1)，总变差 \(O(P^\lambda)\)：(12) 给 \(O(P^\delta)\)，在 (11) 里先减 J(g) 后微分，另一项由 \(J''(g)g'\) 的积分控制。在非线性情形 \(J''(g+v)\ll |J''(g)|\)，而 \(J'(g)\) 在所留区间变动至多 \(2P^\lambda\)。线性情形该项为零。

若在区间 I 上 \(|\Psi_\nu''|\asymp M_0>0\)，则沿模 q 的 x 进程分部求和及经典二阶导数估计给出
\[
 \ll P^\lambda\big(|I|\sqrt{M_0}+(q\sqrt{M_0})^{-1}+1\big),       \tag{13}
\]
之内还未计 Poisson 的 1/q。实际以下 q²M₀=o(1)。

## 6. 三类频率

### 6.1 特殊块

取第 4 节的 \(\alpha_*=a/q\)，k=0，H₀=1（U=P），此时 \(|\theta|D^r P^{r-1}\ll P^{\mu+\delta}\)。可直接把 \(e(\theta T)\) 并入权，再对模 q 的 u 用 Poisson。v 导数的第 j 阶此时 \(O_j(P^{j(\mu+2\delta)})\)，段上的总变差 \(O(P^{\mu+2\delta})\)（用 (12) 时对 θT 额外至多 \(P^\mu\)）。故只需 \(|\nu|\le P^{.05t}\)。非零谐波的曲率为 \(|\nu g''|\gg 1/(qDP)\)，用 (13) 时以 \(P^{.05t}\) 代 \(P^\lambda\)，连同 \(O(q P^{.05t})\) 个谐波和所有剩余类仍为 \(O(P^{.7})\)。零次谐波把 x 在每一类上换成积分，按总变差误差合计 \(O(qP^{.05t})\)，主项正是 \(\mathcal C_j\)。此处不把零谐波用作误差；若如此做将得不到 (8)。

### 6.2 高弧

对非特殊块，若不存在
\[
         q\le P^{3r\rho},\qquad \|\alpha_j-a/q\|\le P^{-1/4},  \tag{14}
\]
取 \(H_0=\lfloor P^\rho\rfloor\)，直接作 k=r−1 次差分。所得 J 为一次，斜率（至符号）为
\[
                    A d^r r!\,\alpha_j\prod_{i=1}^{r-1} k_i .
\]
由 (10)，乘在 \(\alpha_j\) 上的是非零整数，绝对值 ≤\(P^{3r\rho}\)。故斜率到整数的距离 ≥\(P^{-1/4}\)；否则得到 (14)。在 (11)–(13) 取 q=1，每个留下的谐波曲率为
\[
        |J'-\nu||g''|\gg P^{-5/4}/D,\qquad
                       \ll P^{-1+\lambda}.
\]
其量级在每段可比于固定数。谐波数 \(O(P^\lambda)\)，(13) 合计 \(O(P^{.7})\)。相对 U 足有余量。由 (9) 逆推 k 次并合段，给出 (8)。

### 6.3 中低弧

若有 (14)，取既约 a/q，\(\theta=\alpha_j-a/q\)。因 q≤V，这个 a/q 一定是小中心。非特殊块意味着
\[
            P^{\mu+\delta}\ll B_0=|\theta|D^r P^{r-1}
                                \le P^{r-1-1/4+r\sigma}.
\]
取 \(H_0=\lfloor P^t\rfloor\)，k 为最小非负整数使
\[
                   B_0 P^{-(1-t)k}\le P^{1-t/2}.
\]
由 \(rt=1/1000\)，k≤r−2。若 k≥1，则左边也 >\(P^{t/2}\)。作 k 次差分后，用前述 \(\theta\) 作为实相位系数，令
\[
      s=r-k\ge2,\qquad M=B_0\prod_{i=1}^k(|h_i|/P).
\]
则 \(M\ll P^{1-t/2}\)，k≥1 时 \(M\gg P^{t/2-r\rho}\)，k=0 时 \(M=B_0\)。在支撑上 \(|J'|\asymp M\)，\(|J''|\asymp M/P\)，更高各阶为 \(O_j(M/P^{j-1})\)；这是多项式差分首项与其余项相差相对 \(O_r(H_0/P)\) 的直接结果，F 同样。

**共振曲率。** 考虑 (11) 中 \(|J'(g)-\nu|\le P^\lambda\) 的区间 I_ν。此时
\[
   \Psi_\nu''=F''+J''(g)g'^2+(J'(g)-\nu)g'',\qquad
               |\Psi_\nu''|\asymp |c| M/P .                 \tag{15}
\]
证明：主二项中负的比值为
\[
 -\frac{J''(g)g'^2}{F''}
 =\frac{d^r}{l^r}
    \left(\frac{g}{x}\right)^{s-2}g'^{k+2}
       +O_r(P^{-t+\rho/2}+H_0/P)
 =\left(\frac{b(x/P)^r}{G(x/P)^r}\right)^{k+1}
       +O_r(P^{-t+\rho/2}+H_0/P).
\]
这用了 (10)，k=0 时无位移误差。主量与 1 之差的绝对值 ≍\(|c|\gg D^{-1}\)，故误差严格小于它；最后一项至多 \(O(P^\lambda |c|/P)=o(|c|M/P)\)，得 (15)。这也是必须分 d=l 与否的原因。

每段上谐波数 \(\ll q(P^\lambda+M/H_0)\)，由逐 x 叠加有
\(\sum_\nu |I_\nu|\ll q P^\lambda U\)。将 (13) 乘上 q（共 q² 对类，Poisson 因子 1/q），利用 (15)，再除以 U，得总界
\[
 \ll q^2 P^\lambda \left(P^\lambda\sqrt{M/P}
       +\sqrt{DM/P}+ H_0 P^\lambda\sqrt{D/(PM)}\right)
 \ll P^{-t/8}.
\]
确实 \(q^2\le P^{6r\rho}=P^{.006t}\)，前两项的 \(\sqrt{M/P}\) 至多 \(P^{-t/4}\)，末项有 P^{-1/2}。由 (9) 逆推并合段，(8) 再次成立。三种情形给出 (5)，从而 (AH)。

## 7. 局限与反向检验

1. 用 Y=P^{r−1−δ}，不能直接无限缩小：二矩 (4) 的对角已经使例外项尺度为 P^{r−1}/D。增大 d 则 (5) 须省过 \(D^{r+1}\)，上述相位方法远未达到任意大 D。另有在一个给定 n 处 \(d^r\mid n-Ax^r\) 的平均可用数约 \(P/D^{r-1}\)，不能随意扩大 D。
2. 若 A 选择随 d 变化而又在交叉项里混合多个 A，则曲线常数和曲率比需重证。本稿只把每个 A 的交叉项单独处理，最后用有限次三角。
3. 这是桌面纸面推导。不能把 (K) 或本文的二阶导数及完整和分析记作 Lean 核验；[MovingDivisor.lean](MovingDivisor.lean) 已核验列表还原、同商判据、张号 CRT 求和及 (15) 的主曲率比值与不退化的代数引理；不含任何解析估计。


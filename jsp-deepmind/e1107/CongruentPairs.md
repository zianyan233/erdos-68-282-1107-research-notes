# BA1　带逐对同余的错位临界矩

**纸面定理，条件依赖见 §1。** 关键应用见 [BA2](WeightedReturn.md)。本稿只以非零错位为目标，不将零位移的配对项漏掉。r 固定，$r\ge3$，$0<c<C$。存在 $\kappa_0>0$，对充分大的素数 p，$q=p^r\le P^{\kappa_0}$，及**每个非零整数** t，均有
\[
 \#\left\{ (x_i,y_i)_{1\le i\le r}\in[cP,CP]^{2r}\cap\mathbb Z^{2r}:
 \begin{aligned}
 &\sum_{i=1}^r(x_i^r-y_i^r)=t,\\
 &p\nmid x_i y_i,\quad x_i^r\equiv y_i^r\bmod q\quad(1\le i\le r)
 \end{aligned}\right\}
 \ll_{r,c,C,\epsilon} P^{r+\epsilon}/q^{r-1}.                 \tag{BA}
\]
p 的充分大只要求 p 不整除 r；可以改取 $p>r$。t 本身无需本原。若 $q\nmid t$ 左边为零。零位移不能照抄，例如 $x_i=y_i$。本质增益为 r 个受限差里有 r−1 个独立约束。分层中的 $\kappa_0$ 取小常数，不给数值。

## 1　文献输入与统一的真闭子集估计

1. 使用 [AL §2](TangentPacking.md) 中的截断 Vojta 不等式 (V) 在有理点的版本，特别是式 (5) 的对数切范数、解消、行列式过滤规则。原来源为 [Vojta’s conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026)。使用 [Barreto–Price 2612.02325v1 (BP)，Corollary 1.4](https://hexagonmath.org/pdf/2612.02325v1#page=3) 在此假设下的整点计数。用共同超平面为纤维幂抵消高度的方案参考其 §4–5；这里采样素数比盒子大，直接用 [AL §5](TangentPacking.md) 的 Gram 方法。
2. 使用 [Davidson–Wooley, Fujita invariants of subvarieties of hypersurfaces, Theorem 1.2](https://hexagonmath.org/pdf/2612.02186v2#page=2)（下称 DW-F）及 [Han–Li，On Fujita’s conjecture for pseudo-effective thresholds, Theorem 1.4](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2020/0027/0002/MRL-2020-0027-0002-a003.pdf#page=3) 的 ACC。未在本目录重证以上论文，尤其不将近期预印本的正确性当作已经核验的事实。BA 是这些输入下的推导。

记 $X_t=\{\sum(x_i^r-y_i^r)=t\}$。因 t 非零，射影闭包加 $-t z^r$ 后为 $\mathbb P^{2r}$ 中光滑几何整的 r 次超曲面。对其任一正维真子簇 Y（仿射开集非空），在解消 R 上令 H 为拉回的超面类，D 为 $z=0$ 拉回的**约化**支撑，取简正规交叉。DW-F 中 $d=r,\ n=2r$，给 $K_R+rH$ 伪有效。$D\ge b(z=0)^*$，其中 b 是该次解消上某个正数（取最大重数的倒数）。因此 $K_R+D+(r-b)H$ 伪有效，$a_{\log}(Y)<r$。

**统一严格性不可略。** $b$ 可能依 Y。Han–Li 适用于 $(R,D)$，系数集取 $\{1\}$，H 是 big nef Cartier，维数只有有限种。因此这些对数阈值不能严格递增趋于 r，存在只依 r 的 $0<\delta<1$ 使全部 $a_{\log}^+\le r-\delta$；零维阈值取 0。由 BP 推论 1.4，对任意固定 B、任何次数不超过 B 的真闭子集 $Z\subsetneq X_t$（随 t,p,P 任意移动）有
\[
     \#\{z\in Z(\mathbb Z):\|z\|_\infty\le CP\}\ll_{B,r,C,\epsilon}
                          P^{r-\delta+\epsilon}.                     \tag{1}
\]
只用到在有理数上定义的闭子集；这个常数不依赖其系数高度。特别地不能先依赖 (V) 选好例外集次数，再无理由假设先前已取的素数尺度足够小。

## 2　先证本原版

证明公因子为 1 时允许 $q\le P^{\kappa_1}$，取 $(r-1)\kappa_1<\delta/4$。若对某个 $\epsilon>0$ 失败，则取一列反例，解集大小 $N>P^{r+\epsilon}/q^{r-1}$。可取 $\epsilon<1/8$。沿子列令 $\log_P q\to v\in[0,\kappa_1]$。记 $s=r-(r-1)v$；故 $s>2$，最终 $N\ge P^{s+3\epsilon/4}$。由 (1)，任意固定有界次的真闭子集都至多占 $O_B(P^{-\delta/2})$ 的解。删掉所有有 $x_i^r=y_i^r$ 的解并继续记 N 为余下数，此后可把 $3\epsilon/4$ 放宽为 $2\epsilon/3$。

### 2.1　共同取样

取辅助素数 $\ell\asymp P^{s+\epsilon/4}$。它远大于 p 和整个盒边长，不同解的模 $\ell$ 化互异。对任意先固定的次数 B，可找模 $\ell$ 仿射超平面包含的一批解，横截每个所含解，且这批解的 B 次以下单项式向量张成 $X_t$ 的全部相应求值空间（特征零）。

细证：记基向量为 $v_z$，投影到独立坐标取方阵 $G=\sum_z v_zv_z^T$。若有 $v_z^TG^{-1}v_z>P^{-s-\epsilon/2}$ 删除该项并重算；秩不变时行列式乘以 $1-v_z^TG^{-1}v_z$，秩降时重取投影。每个阶段初始行列式为多项式高度的正整数，故共删 $O_B(P^{s+\epsilon/2}\log P)=o(N)$，由 (1) 剩余张成不变。令 $u_z=G^{-1/2}v_z$。随机超平面 $a\cdot z+b=0\bmod\ell$，包括零系数样本。两个不同点入射两两独立；因此
\[
 \mathbb E\left\|\ell\sum_{\text{入射}}u_z u_z^T-I\right\|_F^2
      =(\ell-1)\sum\|u_z\|^4=O_B(\ell P^{-s-\epsilon/2})=o(1).
\]
矩阵可逆即得张成。固定一点梯度非零模 $\ell$，横截失败且入射要求 a 属于一维直线再固定 b，概率 $\ell^{-2r}$；对整个盒取并仍为 $o(1)$。取样步骤成立。参看 [HashFrame.lean](HashFrame.lean) 等有限二矩核验。

### 2.2　使用 (V) 的固定空间

t 沿子列固定，或沿子列两两不同；前者用一个底点，后者用 $t\ne0$ 的直线。取 m 个 $X_t$ 的同底乘积，外加**一套共用**的自由超平面整系数 $(a,b)$。各纤维几何整且光滑，总空间在这个开集上光滑且几何整。对数函数表包括每行坐标、$x_i^r-y_i^r$、超平面值 $a\cdot(x,y)+b$ 以及底和超平面参数的非零坐标。按 [AL §2](TangentPacking.md) 方法在固定解消上用 (V)，S 只取 p 和 $\ell$，加无穷处使用对数范数。m 先固定，后取高度误差系数，再定 (V) 的真闭例外、解消开集以及需要避开的零极。

这些真闭集可同时避开：取一个在相应好开集外消失的非零多项式；底上排除有限个坏 t（固定底点版从头取这个纤维）。选 B 大过此式的各行和各参数次数，再用 §2.1。满足横截的行集按单项式张成，任意 m 重直积仍对逐行次数足够插值；各系数取同一模 $\ell$ 类的 B+1 个正整数提升，均为 $O_B(\ell)$。故可选这些行及系数使所要求的多项式非零。**不是**要求选取后壳体上的所有整数点都在 (V) 开集。点及其解消上充足高度都是 $O_m(\log P)$，因解消和逆映射固定；B 影响的是加法常数，选 (V) 误差系数以前高度的对数倍率已可固定。

### 2.3　逐行切格计算

投影到底和超平面参数，核分解成 m 个互不约束的行切空间。参数商的行列式贡献下界为 $-C_r\log P-O_m(1)$，$C_r$ 独立于 m：有限处导数是整的至固定因子，实处每个坐标导数受其绝对值控制，$|t|\ll P^r,\ |a|,|b|\ll_B\ell$。用了共同参数而非逐行不同的超平面。对核的一行，记 $z=(x_i,y_i)_i$，
\[
 A=(x_i^{r-1},-y_i^{r-1})_i,\quad
 T_z=\{u:A\cdot u=0\},\quad \Lambda=T_z\cap\mathbb Z^{2r}.
\]
A 本原，$\Lambda$ 的欧氏余体积为 $\|A\|\asymp P^{r-1}$（补一个与 A 配为 1 的整向量）。实处行导数大小 $\ll_m P$，故用格基作最高外积，实行列式范数下界为 $\gg_m P^{r-1}/P^{2r-1}=P^{-r}$。有限处坐标导数均在整格，除了模型固定常数。p 处因对数微分有
\[
               x_i^{r-1}\dot x_i-y_i^{r-1}\dot y_i=0\bmod p^r .
\]
对所有 p-adic 整切向量，该 r 元组的像恰为和为 0 的整超平面（各 x 都是单位；取 $\dot y_i=0$，再解 $\dot x_i$）。故附加指标为 $p^{r(r-1)}=q^{r-1}$，没有多算一份冗余条件。固定坏模型素处损失固定因子。$\ell$ 处对数微分给 $a\cdot\dot z=0\bmod\ell$，横截性给指标 $\ell$。不同素处在同一行列式上相乘。于是所有行合计有
\[
 m\log(P^{-r}q^{r-1}\ell)-C_r\log P-O_m(1)
      \ \le\ \log p+\log\ell+\epsilon'\,O_m(\log P)+O_m(1).
\]
左端第一项为 $(m\epsilon/4+o(1))\log P$。先选 m 足够大、再令 $\epsilon'$ 足够小即矛盾。本原版成立。

## 3　去本原及量词

取 $\kappa_0=\kappa_1/2$。公因子 g 与 p 互素；$g\le P^{1/2}$ 时，除去 g 后是本原问题，尺度 $P/g$，$q\le(P/g)^{\kappa_1}$，若 $g^r\nmid t$ 本就没有点。对 g 求和收敛。$g>P^{1/2}$ 时，用 (1) 及 BP 对 $X_{t/g^r}$ 本身的 $O((1+P/g)^{r+\epsilon})$ 界：光滑射影闭包的典范类 $-(r+1)H$、无穷远光滑一重，故对数阈值 r。求和得 $O(P^{(r+1+\epsilon)/2})$，在给定 $\kappa_0$ 范围足够。亦可改用 (K) 和正交性。结果对每个非零 t 一致，不是 t 平均；不提供 t=0 的同样界。

## 4　变体

任意固定长度列表的非零固定权系数对各个差加权时可照证，要求 p 避开系数，并把 A、t 及最初的 gcd 步骤按加权方程理解（A 的公因子至多固定常数）。BA2 只需要 (BA) 原版和把同一普通长和的固定系数从 t 提出。还可用固定个数不同的好素数幂，把 p 处指标相乘；只需乘积模数 $\le P^{\kappa_0}$。这里不使用素因子数可变的版本。


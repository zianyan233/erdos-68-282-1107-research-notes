# AT　任意稀疏整数表在几乎所有素数幂上的短弧反集中

**研究证明稿，使用截断 Vojta 输入 (V)。** 目标是去掉 [R4](Spectrum.md) 大谱引理的附加条件。这里先解决**任意单个短弧和有界秩广义进程**，尚未从短弧推出高秩情形所需的傅里叶能量。下面的稀疏表可直接取为原项数漏点、临界 2r 项漏点或给定的尾项；不需要知道表的生成规律。

## 1. 结论

给定常数 $C\ge\theta>0$、整数 $r\ge1$、$0<\kappa<\theta/(4r)$ 及 $\zeta>0$。存在 $\sigma>0$ 使得，$P$ 充分大，任意
\[
                   A\subset[-P^C,P^C]\cap\mathbb Z,\qquad |A|\ge P^\theta ,
\]
除至多 $O(P^{\kappa-\sigma})$ 个 $p\in[P^\kappa,2P^\kappa]$ 的素数外，**同时对所有** $l\not\equiv0\bmod p^r,\ v\in\mathbb R$，有
\[
       \#\{x\in A:\|l x/p^r-v\|\le P^{-\zeta}\}
                              \le |A|P^{-\sigma}.                  \tag{AT}
\]
$\|-\|$ 是到最近整数的距离。$l$ 可以是 p 的倍数。只要剩余表大小仍超过固定次幂，亦可先重新任意选表再用；不是一批素数对所有表同时有效。常数 4 并未优化。

一个直接推论：给定固定 $s,\eta>0$（s 取正整数），同一例外量级外，A 的模 $p^r$ 像在任一形如
\[
          a+\sum_{j=1}^s b_j[0,L_j)_{\mathbb Z}\pmod {p^r},
       \qquad L_j\ge1,\quad \prod L_j\le p^{r-\eta}                 \tag{1}
\]
的表内至多有 $|A|P^{-\sigma}$ 个**原元素**，计重。无需要求表为真进程。因为把 $m=0,\ldots,p^r-1$ 对应的 $(mb_j/p^r\bmod1)_j$ 按各坐标 $\lceil p^{\eta/(2s)}L_j\rceil$ 份分盒，盒数小于 $p^r$。相减取非零 l，得 $\|lb_j/p^r\|\le p^{-\eta/(2s)}/L_j$，故 (1) 压入某个短弧，取 $\zeta<\kappa\eta/(2s)$ 即可。

## 2. 输入与换格引理

采用 [AL §2](TangentPacking.md) 的有理点 (V) 及对数切范数规则，另用 [Barreto–Price 引理 4.1](https://hexagonmath.org/pdf/2612.02325v1#page=10)（BP）的超平面抽样。与 [Davidson–Wooley 引理 4.5](https://hexagonmath.org/pdf/2612.02184v2#page=24) 的单频根基间距不同，这里一组有界高度频率的组合系数也可以变化。第 3 节的近关系选基、几何数论及稠密交集步骤不需 (V)。

**换格引理。** 固定整数 $k\ge1,r\ge1$，固定 $\gamma,\tau,\kappa>0$，满足
\[
                    \tau-k\gamma-r\kappa>0 .                       \tag{2}
\]
记 $H=P^\gamma,\ Q=P^\tau$。取 $|\alpha_i|\le1$ 的有理数 $\alpha_i$，分子分母均 $\le P^{C_0}$（绝对值），$\alpha$ 可依 P。除 $O(P^{\kappa-c})$ 个素数 $p\in[P^\kappa,2P^\kappa]$ 外，对此格
\[
 \Lambda_p=\mathbb Z^k\oplus p^{-r}\mathbb Z,\qquad
 N(h,t)=\max\{\lvert h\rvert_\infty/H,\ Q|\alpha\cdot h-t|\},
\]
任一 $N(h,t)\le1$ 的格点的最后坐标**必为整数**。这里 $c>0$ 依固定参数，不随 $\alpha$ 改变。即使格中有许多整点近关系，也只须判别哪些素数能贡献非整的末坐标。

### 2.1 首隙和末轴

若不存在这种节省，则沿一列有 $P^{\kappa-o(1)}$ 个坏素数。记 $d_0=k+1$，取 $\xi>0$ 使
$d_0(d_0+1)\xi<\tau-k\gamma-r\kappa$。
格的逐次极小值 $\lambda_1,\ldots,\lambda_{d_0}$ 满足
\[
 \lambda_1\le1,\qquad \prod\lambda_i\asymp_{k} Q H^{-k}p^{-r}.
\]
这是 Minkowski 第二定理。故有首个 $s<d_0$ 满足
$\lambda_s\le P^{(s-1)\xi}$ 而 $\lambda_{s+1}>P^\xi\lambda_s$。记 $V_p$ 为相应短向量的有理张成，包含给定坏向量，沿子列固定 s。为确保包含：若某个早隙两端都小于 1，就**不要选它**。具体取最后的 $\lambda_j\le1$，从 j 起找首个比值超过 $P^\xi$ 的隙；若没有，所有极小值都 $\le P^{(d_0-1)\xi}$，矛盾。所需 $\lambda_s$ 上界成立。

$V_p$ 不含最后的坐标轴。否则，取 s 个独立短行，前 k 列秩为 $s-1$，取其中独立 $s-1$ 列，加末列 t 成非零子式。该子式绝对值 $\ge p^{-r}$；但把 t 换为 $t-\alpha\cdot h$ 不改行列式，给上界
\[
             s!\,H^{s-1}P^{s(s-1)\xi}/Q < p^{-r}.
\]
矛盾。于是有非零的纯 h 子式。所有 Plücker 坐标高度至多 $P^{O(1)}$，因行的最后一列分母整除 $p^r$，其余列整且大小有幂界。取本原整数 Plücker 向量。选坏向量、乘其末坐标的既约分母，得到 $V_p\cap\mathbb Z^{k+1}$ 中一个模 p 为末轴非零向量的元素。故所有纯 h 的本原子式被 p 整除（本原外积即饱和格基外积）。每个给定 V 最多对应 $O(1)$ 个 p：取其任一非零纯 h 子式即可。只保留互不相同的 V，仍有 $P^{\kappa-o(1)}$ 个。**不把 p 本身添为独立的行坐标。**

### 2.2 有利的切格

$V=V_p$ 的 Grassmann 切空间为 $\mathrm{Hom}(V,\mathbb Q^{k+1}/V)$。在实处用 N 及相应商范数的算子范数，有限处用
\[
     \mathcal L_p=\mathrm{Hom}\left(V\cap\Lambda_p,\,
                                      \Lambda_p/(V\cap\Lambda_p)\right)
\]
的局部化作单位球。该整格的首极小值 $\gg P^\xi$。事实上，非零态射必在某个 s 个独立最短向量之一上非零，此向量范数至多 $\lambda_s$。非零商格向量的范数至少 $\lambda_{s+1}-s\lambda_s$：从一整代表出发，对最佳实平移在上述 s 个向量的基底下逐个取最近整数。故下界成立。

取 Grassmann 的各 Plücker 图。在 (V) 的函数表中列入：

* 所有普通图的矩阵元素（子式比）；
* 在实线性换元 $(h,t)\mapsto(h,t-\alpha\cdot h)$ 后的各图元素；
* 第 2.3 节的超平面函数、非恒零底参数等。

一切式子都在固定通用空间上，$\alpha$ 作为共用有理参数；恒零的坐标不取对数，导数恒为零。作行导数时固定全部共用参数。对数切单位球在实处投影有界于刚才的算子球：换元后再作固定对角缩放 $(h,t')\mapsto(h/H,Q t')$，在该度量下取最大绝对值子式的图，矩阵元素大小 $\le1$。对数导数在常数缩放下不变，故这些元素的一阶导数皆有界。最大图中基底与坐标范数等价，给出所需算子范数界。在素数 p 处，取 $(h,t)\mapsto(h,p^r t)$ 后的当地最大图，同理由普通图元素的对数导数得到 $\mathcal L_p\otimes\mathbb Z_p$ 控制：这是因为该对角变换正把 $\Lambda_p$ 送到标准格；每一图元素只乘一个 p 幂。p 仅是取点后**外部比较单位球**时出现的，不需在固定簇上发明一个 p 函数。其它有限处普通导数已足够，由到 Grassmann 的正则映射在解消上拉回。固定坏模型处只损失一致常数。

### 2.3 超平面补偿每行的 $\log p$

从所有如此坏序列和仍有 $P^{\kappa-o(1)}$ 个点的子列中，取包含点集的最小维数、次数一致有界的可移动几何整簇 $W_P$（在固定 Plücker 仿射图内）。维数 d 至少 1，因点互异。于是任何固定次数的真闭子集只容幂少的点。可取 \(W_P\) 在 ℚ 上定义，否则与共轭的交降维。用 [AL §§5–6](TangentPacking.md) 的透射参数做法，或 BP §3 的 Grassmann 族构造：给定足够大固定次数的全部方程是该点集的求值矩阵核，故参数的对数高度 $O(\log P)$。同时纳入 $\alpha$，取最小维数固定有理底 T，沿子列避免每个固定真闭底集。各参数可以整分子分母列入，参数个数和高度幂与行数 m 无关。缩小开集，使纤维几何整、工作图相对光滑且到 Grassmann 的映射是浸入。更具体地，固定维度与次数后，次数不超过次数界的方程在集合意义上切出簇；若使用有重数的模型先取约化并缩至光滑图。也可如 AL 取一组固定超越投影及各个代数坐标的分离方程，避免相对不光滑图。

取很大的固定 m，考察这个族 m 行同底的乘积，再添一个共用仿射超平面的系数向量，在光滑紧化和对数解消上用 (V)。把第一投影取到底与超平面参数，核分解为各行的 W 切空间。按 [AL §2](TangentPacking.md) 式 (5)，只要求在无穷处、m 个各行素数 p 和**一个**辅助素数 q 取对数切范数，其余有限处取普通切范数。底和超平面参数层的行列式贡献 $\ge-C_1\log P-O_m(1)$，$C_1$ 与 m 无关（取整数坐标，实处由对数控制，有限处整）。对正维 d 的行，由第 2.2 节、在 $\mathcal L_p$ 与行切空间相交的有理子格上作 Minkowski 估计，每行至少贡献 $d\xi\log P-O_m(1)$。

另外令 $\max(0,\kappa-\xi/3)<\lambda<\mu<\kappa$。按 BP 引理 4.1 对不同的 V（有理点，**射影版**）选
\[
                  P^\lambda\le q\le P^\mu
\]
及一个模 q 的超平面，每个留下的 V 在模 q 良图内，该面通过且横截。所留 V 在特征零张成提前指定任意固定次数的单项式空间。这一步允许点高度至 $P^L$：把 BP 的尺度改为 $P^L$，相应指数均除以 L，证明只需样本数指数严格大于素数区间上端指数。BP 的引理与工作图允许的删去集不含当前簇整分支。固定真闭消失式来自 (V) 例外、光滑图、分母及各所需坏集；因参数在 T 中一般，它们不会占据所选整个纤维积。先固定式子的次数，再取 q。超平面系数在各剩余类取足够多个正整数提升（大小 $O_m(q)$），逐行及各参数插值，保证 m 行落在所需开集。横截性只在 q 处要求，特征零反而要避开超平面。

在每行，令 L 为相应超平面在 Plücker 归一图的函数。由 $d\log L$ 有 $\dot L\equiv0\bmod q$。横截性保证在该行光滑切格上的指标为 q；因 $q\ne p$，这里 $\mathcal L_p$ 是普通整格，所选图在 q 良约化。故下界再增加 $m\log q$。可先取切空间与 $\mathcal L_p$ 的饱和格基，有限处 q 所得的局部体积因子直接与实处行列式相乘，无需重新计算更大子格的实极小值。最终 (V) 给
\[
           m(d\xi+\lambda)\log P-C_1\log P
                   \le m\kappa\log P+\log q+o_\epsilon(\log P)
                          +O_m(1).                                    \tag{3}
\]
右边小误差意为：m 固定后可令 $\epsilon$ 足够小，使高度误差至多 $\log P$，不需要随 P 选择 $\epsilon$。素数集合的每个 p 仅付一次，m 个至多 $m\kappa\log P+O_m(1)$。先取 m 大，再令 P 趋于无穷即矛盾。换格引理证毕。

## 3. 取独立基并迫出换格

反设 (AT) 对任何 $\sigma>0$ 均不能成立。沿一列有 $P^{\kappa-o(1)}$ 个不同素数，分别选 $\alpha_p=l_p/p^r\bmod1$ 的 $[0,1)$ 代表及中心 $v_p$，使邻居
\[
          A_p=\{x\in A:\|\alpha_p x-v_p\|\le P^{-\zeta}\}
\]
占比 $P^{-o(1)}$。置
\[
 0<\gamma<\min(\zeta/2,\theta/100,\kappa/2),\quad
 \tau=C+\gamma,\quad H=P^\gamma,\quad Q=P^\tau,\quad
 K=\lceil 2\tau/\gamma\rceil .
\]
预先选正整数 m₀ 使 $m_0\theta/2>K\kappa+1$。在 A 独立抽 $m_0$ 次，取全部含这些点的素数，期望 $P^{\kappa-o(1)}$。对最多 K 个素数组成的任一小组，若它们的交少于 $P^{\theta/2}$，则同被保留的概率至多 $P^{-m_0\theta/2}$，所有此等坏小组的期望总数 $o(1)$。减去每个坏组中的一个点，仍能留下 $P^{\kappa-o(1)}$ 个素数，且每个最多 K 个的组都有至少 $P^{\theta/2}$ 个共同邻居。

在所剩频率中贪心取最大独立表 $\alpha_{p_1},\ldots,\alpha_{p_k}$，独立定义为
\[
 0\ne h\in\mathbb Z^k,\quad |h|_\infty\le H
       \quad\Longrightarrow\quad \|h\cdot\alpha\|> Q^{-1}.
\]
单个必独立，因 $H<p$，非整数分母至多 $p^r<Q$。任取表中 $k'\le K$ 个。频率 $h\cdot\alpha$（$0\le h_j\le\lfloor H\rfloor$）间距 $>1/Q$。系数取 $e(-h\cdot v)$。在每一个共同邻居 x 上，所有相位距整数至多 $K H P^{-\zeta}=o(1)$。有 $M=(1+\lfloor H\rfloor)^{k'}$ 个和项，故对偶加性大筛给
\[
        P^{\theta/2}M^2\ll (P^C+Q)M,\qquad
                   k'\gamma\le \tau-\theta/2+o(1).
\]
因此 $k<K$，且 $k\gamma+r\kappa<\tau$，有固定余量。沿子列固定 k。独立基频率的高度至多 $(2P^\kappa)^r$，符合换格引理。

对每个未选素数 p，非独立给
\[
 |h|_\infty,|h_0|\le H,\quad h_0\ne0,\quad
                 |\alpha\cdot h-(a-h_0\alpha_p)|\le Q^{-1}
\]
其中 $a\in\mathbb Z$。$p>|h_0|$，故 $t=a-h_0\alpha_p$ 非整且 $p^rt\in\mathbb Z$，恰与第 2 节的结论矛盾。

## 4. 限制

(AT) 与 [AJ](TailExpansion.md) 的有限环乘积扩张是两回事。若假设的反例可推出某个素数层上正幂比例的元素被有界秩小体积进程覆盖，则 (AT) 已能排除。一般小倍增或有许多中等大小的傅里叶系数并未自动给这种定秩覆盖，宽度常数的弧也不是这里的负幂宽度。故没有据此声称 [R4](Spectrum.md) 的任意表版成立，更未声称临界 2r 项或原 r+1 项逐个有解。

### 形式化内核

[SlabPrime.lean](SlabPrime.lean) 给出第 2.1 节可免用饱和格外积的等价写法。固定 V 不含末轴，取任一非零纯子式 b，Cramer 公式给 V 上 $bt$ 是 h 的一个整线性形式（用整数基）；代入 $t=a-h_0l/p^r$，得 $p^r c=b(ap^r-h_0l)$。只要 $0<|h_0|<p$、$p^r\nmid l$，即使 p 整除 l，也有 $p\mid b$。不同素数 $p\ge L$ 的数目 t' 满足 $L^{t'}\le |b|$。三个公理报告均通过；不含几何与大筛。

# K. 两两互素、无纯幂、根与核同时无平方因子

## 0. 目标与定量表述
固定 $r\ge3$。为避免把固定模板同全体 r-full 混淆，专记 $S_m(n)$ 为满足
\[
 n=\sum_{i=1}^m b_i^{r+1}a_i^r,\quad a_i\ge1,\ b_i\ge2,\quad
 \mu^2\Big(\prod_{i=1}^m a_i b_i\Big)=1
\]
的有序表示数。每一项严格大于 1，是正 r-full、不是完全 r 次幂；各项两两互素，所以也互异。各素因子的指数只可能恰为 r 或 r+1。分解唯一，见 H 与 Kernel.lean。

**结论 K**：m=r+1 时，除 $O(X^{1-\delta})$ 个 n≤X 外均有此表示；m=2r+1 时，所有充分大的 n 均有此表示。$\delta>0$ 可依赖 r。两条存在性结论甚至只用有限个固定的素数向量 b，所以可让每项恰有一个指数 r+1 的素因子，且这些素数可任意预先指定下界。证明只需 G 所用外部输入 Davidson–Wooley 纯幂 K*。

**附加强式**：若还采用 [H](FullCritical.md) 的全核临界矩推导，整个 $S_m(n)$ 满足下列渐近。记 $P=X^{1/r}$，$C_m=\Gamma(1+1/r)^m/\Gamma(m/r)$。有显式定义的 $\mathfrak T_m(n)\gg_{r,\epsilon}n^{-\epsilon}$，对某 $\eta=\eta_r>0$，
\[
\begin{split}
 m=r+1:&\quad \sum_{1\le n\le X}
 |S_m(n)-C_m n^{1/r}\mathfrak T_m(n)|^2\ll P^{r+2-\eta},\\
 m=2r+1:&\quad S_m(n)=C_m n^{(r+1)/r}\mathfrak T_m(n)+O(n^{(r+1-\eta)/r}).
\end{split}
\]
只考虑任意有限组固定 b 模板时也有相应渐近（级数也只对这些 b 求和），不需 H；正下界需含第 3 节模板。全篇的逐点式用了 **2r+1**，原题 r+1 的逐点下界没有从中推出。

## 1. 展开及可收敛的双尾
令 $s=r+1$，b 取所有 $b_i\ge2$、$B=\prod b_i$ 无平方因子的向量。固定 b 时，其余条件为
\[
 (a_i,B)=1\ \text{对每个 i},\qquad p^2\nmid\prod a_i\quad(p\nmid B).
\]
每个 $p\mid B$ 独立按 $1-\mathbf1_{p\mid a_i}$ 展开。对每个 $p\nmid B$，禁止事件是 $p^2\mid a_i$ 或某 $p\mid a_i,a_j$（$i\ne j$）的并，按这些基本事件的补集作有限容斥。非空选择在该 p 给每个 i 一个要求 $p^{e_i}\mid a_i$，$0\le e_i\le2$，$\sum e_i\ge2$，局部总绝对系数至多常数 $C_m'$。设 d 为所有被非空选择的 $p\nmid B$ 之积，$L_i$ 合并各 p 要求，权为 $\omega$（带符号，包含容斥重数），$c_i=b_i^s L_i^r$，$H_0=B^{-s/r}/\prod L_i$。空选择权 1。

沿用 G 记号但向量长 m。对 $n\ge1$ 定义
\[
 \mathfrak T_m(n)=\sum_{\mathbf b,\mathrm{choices}}\omega H_0\sum_{q\ge1} A_{\mathbf c}(q,n).
\]
对足够小固定 $h>0$（例如 $1/(10r)$），有
\[
 \sum_{\mathbf b,\mathrm{choices}}|\omega|H_0(Bd)^h\sum_q q^h |A_{\mathbf c}(q,n)|\ll_\epsilon n^\epsilon .\tag{1}
\]
证明：固定各 b，按素数幂作一致主控（不能先验地将 b 平均后的级数乘法分解）。给定 p，写 $\beta_i=v_p(b_i)$，最多有一个 1。$q$ 的 p 阶为 ν。如下均计入权及局部选择，先看 $p\nmid r$：
- ν=0 除去平凡选择后仅 $O(p^{-s/r+h}+p^{-2+h})$。
- ν=1 无任何强制时，G §1 的特征展开给 $O(p^{(1-m)/2+h}+p^{1-m/2+h}\mathbf1_{p\mid n})$。若 $p\mid d$，每个强制 $e_i>0$ 用 $p^{-e_i}$ 替代 $O(p^{-1/2})$，总指数至少多 1，连 u 和及两个 h 在内为 $O(p^{-m/2+2h})$。若 $p\mid B$，一个位置用 $p^{-s/r}$，其余至多 $O(p^{-1/2})$，总为 $O(p^{1-(m-1)/2-s/r+2h})$。
- ν≥2 时每位置
\[
 p^{-\beta_i s/r-e_i}|T(p^\nu,u c_i)|\ll_r
 p^{-\beta_i s/r-e_i-(\nu-\beta_i s-r e_i)_+/r}\le p^{-\nu/r}.
\]
u 的依赖仅经模 p，故除非 $p^{\nu-1}\mid n$ 否则为零。合得 $O(p^{-\nu(m/r-1-h)+h}\mathbf1_{p\mid n})$。
- 有限 $p\mid r$ 用 G 的素数幂估计，不用 n 的整除亦收敛。

得到的积 $\ll C\prod_{p\mid n}(1+C p^{-\rho})$，$\rho>0$，按大素数得 (1)。这里放宽了 $b_i\ge2$ 来估上界，不影响原定义。

## 2. 正的局部解释
固定 b，内层关于选择和 q 的和等于 $B^{-s/r}$ 乘各素数筛后局部密度之积。确实，在 p 处，$L_i$ 的单位部分可在完整余类和中换元除去，这一步只对 **L** 作替换，不对 $b_i^s$ 的单位部分作同样假设。对第 ν 层部分和用正交，变量 $a_i=p^{e_i}t_i$，模 $p^\nu$ 的换元像重数恰抵消 $\prod p^{-e_i}$（$\nu\ge2$），再合并有限容斥。因此极限为
\[
 \lim_{\nu\to\infty}p^{-\nu(m-1)}\#\{\mathbf a\bmod p^\nu:\ \sum b_i^s a_i^r\equiv n,\ p^2\nmid B\prod a_i\}.
\]
各固定 b 贡献非负，乘积和换序由 (1) 保证。

## 3. 统一正模板
预先取足够大常数 $p_0(r,m)$ 覆盖所有 $p\mid r$ 和用户希望避开的有限素数。对每个 $p\le p_0$，令 $\lambda=v_p(r)$，$Q_p=p^{2\lambda+2}$。指定单位 $v_i$ 模 $Q_p$，令 $a_i\equiv u_i/v_i$，$b_i\equiv v_i$。对奇 p 取 $u_i=1$，选择 $\sum v_i=n\bmod Q_p$：固定前 m−2 个为 1，余数为两个单位之和（模 p 至多避开两个类，再提升）。p=2 时若 $m\equiv n\bmod2$，全取 $u_i=1$；否则最后一个取 2。任定其余 $v_i=1$ 后，调第一个奇数 $v_1$ 使 $\sum v_i u_i^r=n\bmod Q_p$。于是至多一根被 p 整除且不被 p² 整除。按 CRT 和 Dirichlet 素数定理取相异素数 $b_i>p_0$。全部给定余类仅需有限多组模板，不随 n 增长。固定其它根于相应模 $Q_p$ 类，剩下单位根按 B 的提升法逐位提升，得到每个小 p 的固定正密度下界。

对于一个模板内的 $p=b_i$，取所有根为单位。其余 $m-1\ge3$ 项在 $\mathbb F_p^\times$ 的加性计数由 Gauss 和得 $(p-1)^{m-1}/p+O_r(p^{(m-1)/2})>0$（$p_0$ 足够大），可提升。有限模板内这些下界的最小值仍正。

大素数 $p\nmid B$，总解数除 $p^{m-1}$ 后为
$1+O_r(p^{(1-m)/2}+p^{1-m/2}\mathbf1_{p\mid n})$，由 G 中 ν=1。先丢弃模 p 两根同为 0 的解，每对至多 $r p^{m-3}$ 个。只一根为零时另有一单位位置可提升，若要排除该零根模 $p^2$ 仍为零，只损失这类解的 $1/p$；其总占比 $O_r(1/p)$。故筛后下界
\[
 1-C_r(p^{-2}+p^{(1-m)/2}+p^{1-m/2}\mathbf1_{p\mid n}).
\]
取 $p_0$ 足够大使每个 ≥1/2。乘起来除 $m=4$ 有 $p\mid n$ 的 $1/p$ 损失外均有统一正下界；这一例亦 $\gg_\epsilon n^{-\epsilon}$。因此只靠这些固定模板已经给出所需下界。

## 4. 实际计数的截断尾
记误差所用范数为 m=r+1 时在 $1\le n\le X$ 的 $\ell^2$，m=2r+1 时为同一区间的上确界，分别记基准 $J=P^{(r+2)/2}$ 或 $J=P^{r+1}$。记 $Y=P^b$，b 是小正数。截断保留 $B,d\le Y$。每个具体元组的所有容斥绝对权总和至多 $P^\epsilon$ 乘常数，因为参与素数均整除 $\prod a_i b_i\le X^m$，每个素数的总绝对权有界。可先对具体元组取非负上界，再计算这些上界的范数。

以下临界矩界对任意所用的单项集合 A 成立：
\[
 \left\|\sum_{x\in A} e(x\alpha)\right\|_{2r}\ll P^\epsilon |A|^{1/2}.
\]
全核用 H2。固定有限 b 向量时实际需要的只是 $a$ 被 t 整除、$b_i$ 固定、$a\le P/b_i^{s/r}$ 的单项集合；将 a 换成 $t z$，周期性和纯幂 K* 直接给出。

若 $B>Y$，有一项 $b_i>Y^{1/m}$，这一坐标的集合大小 $\ll P\sum_{l>Y^{1/m}}l^{-s/r}\ll P Y^{-1/(mr)}$。其余坐标项数均 $\ll P$。用小集合指数和的平凡上界，其余 m−1 个用 Hölder 临界矩（m=r+1 时先用 Bessel，乘积的平方积分），得上述范数 $\ll JP^\epsilon Y^{-1/(mr)}$。固定有限模板时此尾最终为空。

若 $d>Y$，则 $d^2\mid\prod a_i$。每个 $p\mid d$ 只选一个成立的基本事件，得到 $t_i\mid a_i$，$\prod t_i=d^2$。对给定 d 选择数 $\ll d^\epsilon$，且 $d\le P^m$。去掉其余限制，单项集合大小
\[
 \le\sum_{b_i\ \rm squarefree}\frac{P}{t_i b_i^{s/r}}\ll P/t_i .
\]
同一项由 $b_i,a_i$ 唯一确定（只须 $b_i$ 无平方因子）。选 $t_i$ 最大的位置用平凡界，其余如前。得到
\[
 \ll JP^\epsilon (\prod_i t_i)^{-1/2}(\max_i t_i)^{-1/2}
 \le JP^\epsilon d^{-1-1/m}.
\]
无论只看有限模板还是看全核，求和后此尾 $\ll JP^{O(\epsilon)} Y^{-1/m+\epsilon}$。对 m=2r+1，正是比临界数多出的一项给出这个**可和**的尾。

## 5. 截断内的圆法
取 $Q=P^{1/4}$，用 G 的公共主弧。每个保留型 $c_i=b_i^s L_i^r\le Y^{4r+1}$，因为 $L_i\le Bd^2$。计入容斥绝对重数后总型数 $\ll Y^{2+\epsilon}$（给定 B 的分配数和给定 d 的模式数均为约数型上界）。对各型分余类求积的逐系数误差 $\ll P^{m-r-1}Q^3$。乘型数并换范数，至多 $\ll J P^{-1/4}Y^{2+\epsilon}$。积分与 q 尾、奇异系列 $B>Y$ 或 $d>Y$ 的尾，用 (1) 正好花费 $\ll J P^\epsilon(Q^{-h}+Y^{-h})$。
 
次弧上每个长和 $\ll P^{1+\epsilon}(Q/c_i)^{-\sigma}$，$\sigma=2^{1-r}$。用一个上确界，剩下的 m−1 项同第 4 节，合并 $\ll J P^\epsilon Y^{2+\epsilon}(Q/Y^{4r+1})^{-\sigma}$。例如取 $b=\sigma/(100(r+1))$，再取充分小 ε，全部都有固定幂节省。故强式成立。对有限组模板完全相同，且只用纯幂 K*。取 $X/2\le n\le X$，由第 3 节下界及均方切比雪夫得 m=r+1 的例外界；取 X=n 得 m=2r+1 的逐点结论。无需把阈值外推至有限检验段。

## 6. 依赖范围
本文是纸面证明。K 的有限模板结论的唯一新近输入为 [Davidson–Wooley v2，定理 1.2](https://hexagonmath.org/pdf/2612.01182v2#page=1)；原始筛法和圆法步骤见上。全体模板渐近才需 H。所有结论都是为 #1107 作的逼近：若只看 m=r+1，不允许把均方例外率当作空集；若只看 m=2r+1，不允许将这些互素项凭空合并成 r+1 项。

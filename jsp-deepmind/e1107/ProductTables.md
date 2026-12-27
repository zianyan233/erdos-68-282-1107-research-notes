# AV-T　预置的乘积尾表，或含一个完整乘积项的任意数组

**研究证明稿。** 依赖 [AV](ProductSpectrum.md) 的有限谱引理及 [T](Tubes.md) → [R4](Spectrum.md) → [R5](HostileTail.md) 现有推导。后者使用 [Davidson–Wooley v2](https://hexagonmath.org/pdf/2612.01182v2#page=1) 纯幂临界矩与几何输入；不使用外部 (V)。此处是**原 r+1 项的几乎处处**结论，以及**临界 2r 项的稀疏右端**结论。与 [AJ](TailExpansion.md) 不同：没有要求任一输入表小倍增，也没有要求先把同一张表做许多次相加或取共同平移。

## 1　结论

取固定 $r\ge3,\theta>0,C\ge1,d\ge1$。有 $\sigma,\omega>0$，使以下结论对充分大的 X 一致成立。任给 r 张**可以不同**的表
\[
    A_i\subset [-X^C,X^C]\cap\mathbb Z,\qquad |A_i|\ge X^\theta .
\]
给整系数多项式 $H_i$，次数 1 至 d，系数绝对值至多 $X^C$；给整数 $1\le |b|\le X^C$。对元组 $\mathbf t\in\prod A_i$，允许数组
\[
  B(\mathbf t)=b\prod_{i=1}^r H_i(t_i)+
             \sum_{J\subsetneq[1,r]}F_J((t_i)_{i\in J}),                   \tag{AV1}
\]
其中**每一个** $F_J$ 可以是任意整值函数，只要求它至少缺一个坐标。可有常数。令 $\mathcal B$ 为整张笛卡尔表的任意子集，$|\mathcal B|\ge X^{-\sigma}\prod |A_i|$。

* **原项数。** 若 $0\le B\le X/4$ 在 $\mathcal B$ 上成立，除 $O(X^{1-\omega})$ 个 $n\in[X/2,X]$ 外，都有
\[
              n=\sum_{j=1}^r c_j x_j^r + B(\mathbf t),
       \qquad x_j\asymp X^{1/r},\quad \mathbf t\in\mathcal B,               \tag{AV2}
\]
   其中 $\mathbf c$ 是 [R5 §1](HostileTail.md) 的正 r-full 有限菜单。若所有保留的 $B$ 为 r-full，就用到了原来的至多 r+1 项。允许的数组须在待表示的单个 n 之前固定。
* **乘积尾根。** 例如取 $B=(t_1\cdots t_r)^r$，各 $t_i>0$。则保留 $\gg_{\zeta}|\mathcal B|X^{-\zeta}$ 个不同尾根，任意固定 $\zeta>0$。r=3 时是
\[
              n=x^3+y^3+16z^3+(t_1t_2t_3)^3 .
\]
   三张不同表的每张可以极稀疏而且没有任何加法结构。也可取 $B=b\prod H_i(t_i)$ 只要为 r-full 且正，仍有同量级的不同尾值。若只用三个纯立方作长项，可分别在模 9 的各类 n 上，要求完整表中符合 $n-B\not\equiv4,5\bmod9$ 的保留组仍达到阈值。
* **临界右端。** 对满足 $X/2\le B(\mathbf t)\le X$ 的全部元组，除 $O(X^{-\sigma}\prod|A_i|)$ 个外，$B(\mathbf t)$ 可以写成 [R4 §1](Spectrum.md) 的 **2r** 个长项，r=3 可为六正立方。例外在元组上计，允许多对一，不要求 $B$ 自己是 r-full。比如固定 $N\asymp X$，允许右端 $N-\prod H_i(t_i)$。此项不声称 2r 可以改为 r+1。

## 2　检查 R4 的整数能量条件

在完整笛卡尔表各坐标独立均匀抽样，记像概率 $\nu$，在保留元组上均匀抽样记为 $\pi$。有
\[
                \max_m\nu(m)\ll_{d,r} X^{-\theta/2^r}.                  \tag{AV3}
\]
确实，在每个坐标取两份独立样本，用 Schwarz 逐个坐标加倍得到
\[
 \Pr(B=m)^{2^r}\le
   \Pr(B(\mathbf t^{\epsilon})=m\text{ 对所有 }\epsilon\in\{0,1\}^r).
\]
每步先对其余变量取均值的平方，再挪到均值内。所有顶点取同值，沿方盒交替求和，所有真子集项都消失。故 $b\prod_i(H_i(t_i)-H_i(t_i'))=0$，概率至多 $\sum_i d/|A_i|$，证明 (AV3)。无需给未保留点或 $F_J$ 加高度限制。

取 $P=X^{1/r}$，$D=X^\kappa$，
\[
               0<\kappa<\min(1/(3r),\theta/(2^{r+2}r)).
\]
对任何固定 k，$D^r\|\pi^{*k}\|_2^2\le D^r X^\sigma \max_m\nu(m)$，缩小 $\sigma$ 即有幂节省。r=4 再按尾值 mod 16 取最大组，或 r=3 纯立方版取允许组，只要最终仍有固定倍数的规定比例，同样成立。

## 3　检查素数幂能量条件

固定 R4 所需的 $h_0>0$，先用 $0<h<h_0/(2r\kappa)$ 向 [AV §1](ProductSpectrum.md) 取 $\eta,k_0$；可以把 $\eta$ 缩小至 <1/4。对随机 $t_i$ 及同分布独立 $t_i'$，
\[
   \sum_{p\asymp D\text{ 素数}}\Pr(t_i\equiv t_i'\bmod p)
       \ll D/|A_i|+1 .
\]
因为每个非零差只有 $O_{C,\kappa}(1)$ 个此尺度的素因子。因此除 $O(D^{1-\eta/2})$ 个素数，且略去整除 b 或任意一个 $H_i$ 首项系数的固定多个素数，所有投影的碰撞量 $\le p^{-1+\eta/2}$。经 $H_i$ 至多放大 d 倍，再经独立差不增。故 $X_i=H_i(t_i)-H_i(t_i')$ 或单个 $H_i(t_i)$ 模 $p^r$ 满足 (1)。

记 $\widehat\nu_p(a)=\mathbb E e(aB/p^r)$。仍逐个坐标 Schwarz 加倍，每一次用该坐标两份样本的相位差，最终
\[
                |\widehat\nu_p(a)|^{2^r}
                       \le\mathbb E\, e(ab\prod X_i/p^r)
\]
（取差版本，右边必为实非负）。于是 $k=2^r k_0$ 时，$\sum_{a\bmod p^r}|\widehat\nu_p(a)|^{2k}\le p^h$。注意此处是**先在完整积上差分**，不是在删过的表上做独立差。现在两份 k 重和同余的概率至多放大常数乘 $X^{2k\sigma}$，故
\[
          \sum_{a\bmod p^r}|\widehat\pi_p(a)|^{2k}
                   \ll X^{2k\sigma}p^h\le P^{h_0}
\]
只要最后选择足够小的 $\sigma>0$。这验证 [R4 (3)](Spectrum.md) 的全部条件。

## 4　接回主弧

对 (AV2)，R4 (4) 给辅弧平方节省，主弧和重复度照 [R5 §§3–5](HostileTail.md)。尤其坏余量**可能为负**的有限前缀已用大筛二矩压住，此步对任意尾值概率成立。至少有 $\gg_\zeta|\mathcal B|X^{-\zeta}$ 个不同元组可用；对于正乘积模板，固定非零 B 的重数至多 $O_\epsilon(X^\epsilon)$，因因式分解数至多约数函数固定次幂，且各 $H_i$ 的单值原像至多 d，允许符号。一般真子集项时不据此断言同量级的不同尾值。对临界右端，若恰取所有漏点元组作 $\mathcal B$ 而达到阈值，按两组 [R4 §§2–4](Spectrum.md) 的长根施 (4)，辅弧加权绝对值为 $o(P^r)$；主弧逐个 $\gg P^r$，而每元组全圆系数均零，矛盾。

**未证边界。** (AV1) 的完全混合差必须存在。把 $F_J$ 全取 0 也不能将右侧退成一个任意位置表；任意表没有 r 个相互独立的坐标。不能将“任意先选表、再删幂少比例”改作“对给定 n 后验选尾”。此结果本身不覆盖任何一个给定的大素数。

## 5　另一种传递：把很小的完整乘积放入大表的差集

可以只要求大表含一个很小的完整乘积，而不要求总表是一张乘积表。此处针对 **2r 项的右端** 或原项数的尾值。设 $S\subset[-X^C,X^C]$，$|S-S|\le X^\sigma |S|$，某固定 M 个数的平衡和差集 $MS-MS$ 含
\[
           a+b A_1\cdots A_r,\qquad 0<|b|\le X^C,\quad |A_i|\ge X^\theta     \tag{AV4}
\]
（表同第 1 节）。只须小量 $\sigma$ 再依 M 取小。则 $S$ 的任意保留子集 $S'$（至少 $X^{-\sigma}|S|$ 个元素）的均匀权满足 R4 (3)。

事实上，固定其余非零因子可知 $|S|\gg X^{\theta-2M\sigma}$：$|MS-MS|\le X^{2M\sigma}|S|$。对正常素数 p，用 AV 的固定 k 次同余碰撞界，Cauchy 给出 $k(a+b A_1\cdots A_r)\bmod p^r$ 有至少 $p^{r-h}$ 个不同值，$h>0$ 可以先任意固定。每个值取 $kMS-kMS$ 中一个代表，再加上 S 在模 $p^r$ 的任一同余纤维 L，结果互异，故
\[
  p^{r-h}|L|\le |(kM+1)S-kMS|\le X^{(2kM+1)\sigma}|S|.
\]
于是保留后最大剩余类质量至多 $X^{(2kM+2)\sigma}p^{-r+h}$。先选 h、k，再定 $\sigma$，所以 (3) **甚至可用一次**；$D,\kappa$ 照前面取即可。此处最后的 k 与 (3) 的一重卷积不可混同。由此在 $S\subset[X/2,X]$ 时，S 中不能用 2r 正长项表示的数少于 $X^{-\sigma}|S|$；在 $S'\subset[0,X/4]$ 时可作原项数的预置尾表（若要符合原题，尾值仍须 r-full）。不应推断一张很多 r-full 数的表会有小倍增。

**无一条长坐标的例子。** 取 m 趋于无穷、$L\ge m^{2r}$、$B_0\ge2L$ 整数，$L^m\ge X^\theta$ 且 $B_0^m\le X^C$。可有 $m\asymp\sqrt{\log X}$ 与 $L=X^{o(1)}$。任意平移的
\[
                 \left\{\sum_{j=0}^{m-1}u_j B_0^j:0\le u_j<L\right\}
\]
满足上述性质。倍增至多 $2^m=X^{o(1)}$。取 $A_i$ 都由 $\lfloor m/r\rfloor$ 位构成，字母表 $0\le u<\lfloor L^{1/(2r)}\rfloor$；则其积由多项式相乘给出，每一位至多 $m^{r-1}L^{1/2}<L$，没有进位，最高次数小于 m。每表仍有 $\ge X^{\theta/(4r^2)}$ 个数。故即使每一位仅有次幂以下长度，这种数位表及任意固定非零多项式高度的整体整数倍和平移，在规定目标范围内仍得到 2r 项的幂省例外。这是**右端**的高秩例子，不是 [AJ](TailExpansion.md) 的根经 r 次幂后的例子。对任意高秩表，尚未找到 (AV4) 这种嵌入。

**本地 Lean 对接**：[ArrayMixed.lean](ArrayMixed.lean) 在任意交换环证明：对互异坐标组成的任意列表，任意数量的缺坐标函数在完全差分后全部消失，仅剩各单变量函数的差的乘积。结合 [ScalarPopular.lean](ScalarPopular.lean) 的引理，不等于本页其它部分也已形式化。

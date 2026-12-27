# AQ　移动多项式取 r-full 值的代价

**研究推导，采用外部 (V)，并非原问题的解。** 目的在于检验以参数化恒等式构造四项时，能否把“每项的多项式本身已显含高次幂”改为“有很多合格参数”。这里允许各系数随着盒长移动，但只长到盒长的某个固定幂。H≥2；所有次数和幂次上界均先固定。

相关性核对：[Pasten](https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf#page=1) 讨论连续参数上的统一性问题，[Fidanza 的等差串结果](https://hexagonmath.org/2612.02989v1) 对本原正等差串有更精确的最大值结论；本文不把一次的本原特例当新现象。采用 [AL §2](TangentPacking.md) 中的截断 Vojta 不等式 (V) 与切丛记账，未本地重演其来源。下文的实用点是**可以移动、非本原、有多重因子，且所取整点子集可以极稀**。

## 1. 精确口径

给定 $e\ge2,\ d\ge1,\ C>0$。令 $U\in\mathbb Z[t]$ 为本原、无平方因子、次数恰 d、多项式高度 $\le H^C$ 的多项式。S 为任意一组有限素数，$\prod_{p\in S}p\le H^C$。计 $|t|\le H$ 的整数，满足
\[
    U(t)\ne0,\qquad
      p\notin S,\ p\mid U(t)\ \Longrightarrow\ p^e\mid U(t).
\]
则一致有
\[
    \#t\ll_{\epsilon,C,d,e}
       \begin{cases} H^{1/e+\epsilon}&d=1,\\
                      H^\epsilon&d\ge2 .
       \end{cases}                                                    \tag{AQ}
\]

给非零 $F\in\mathbb Z[t]$，次数有固定上界，高度 $\le H^C$，要 $|F(t)|$ 为原文 r-full（0 也可）：把 $F$ 中**重数小于 r 的所有不同非常数既约因子**各取一次，作本原积 U。若 $\deg U\ge2$，仅 $O(H^\epsilon)$ 次；若 $\deg U=1$ 且唯一低重因子的重数为 j，仅 $O(H^{1/\lceil r/j\rceil+\epsilon})$ 次。若 $\deg U=0$ 不作限制。理由：忽略有界个根，S 包含内容、各因子判别式和两两结式的素因子，取 $e=\min_{j<r}\lceil r/j\rceil$，即可用 (AQ)。固定次数下因子高度、各非零行列式及其乘积均为 $H^{O(1)}$，例如由复根界和首项系数整除性可得。

## 2. 去掉 S 上的幂

将 U 的判别式素因子也放入 S，酌增 C。按
\[
    q=\prod_{p\in S}p^{v_p(U(t))}\le H^{C_1},\qquad
                       V\le |U(t)|<2V
\]
分类，V 跑二进尺度。q 只有 $O_\epsilon(H^\epsilon)$ 种：任意固定 $\sigma>0$ 时由 Rankin，个数 $\le H^{C_1\sigma}\prod_{p\in S}(1-p^{-\sigma})^{-1}$，乘积对数为 $O_\sigma(|S|)=o(\log H)$（由阶乘界）。$\sigma$ 可任意小。

$p^a\Vert q$ 时，$p^a\mid U(t)$ 的所有整数 t 落入至多 d 个模 $p^{\lceil a/d\rceil}$ 的类。否则选 d+1 个不同类代表，Lagrange 插值中每个分母的 p 阶都 $\le d(\lceil a/d\rceil-1)<a$，迫使 U 所有系数被 p 整除。等价的逐次除以一次式的有限证明已在 [FullSlices.lean](FullSlices.lean) 中对任意 d 核验：取 $b=\lceil a/d\rceil-1$，原假设蕴含 $p^{db+1}\mid U(t)$。于是可用 $\le d^{|S|}=H^{o(1)}$ 个类覆盖，公差
\[
             D=\prod_{p^a\Vert q}p^{\lceil a/d\rceil}\ge q^{1/d}.
\]
另一方面 $|U(t)|<2V$ 只须至多 d 段长 $O_d(V^{1/d})$ 的实区间来盖：与一个复根的距离至多 $(2V)^{1/d}$。每段与一个类中，取整点 $c$ 在首个下标前一格，写
\[
 t=c+D u,\quad 1\le u\le L,\qquad
 G(u)=U(c+Du)/q,\qquad Z=V/q\ge 1/2,\quad
 L\ll_d \min(H,Z^{1/d}).
\]
可以用实际段长加 1 后取整，常数吸收 1。$\lvert c\rvert$ 和 G 的公共分母及整数分子系数均 $\le H^{C_2}$。在所计点，
\[
    Z\le |G(u)|<2Z,\qquad G(u)\in\mathbb Z,\qquad
    \operatorname{rad}(|G(u)|)\le(2Z)^{1/e},\qquad
    p\mid G(u)\Rightarrow |G'(u)|_p=1.                              \tag{1}
\]
最后一项用 $p\notin S$、$p\nmid Dq$ 和判别式。这里 G 未必整系数；并不要求每个中间 u 上它都取整数。

## 3. 带一条公共同余的切格

证明统一界：对任何次数至多 d 的有理 G，公共分母与整数分子高度 $\le H^{C_2}$，$1\le L\le H^{C_2}$，$1/2\le Z\le H^{C_2}$，若有 N 个不同的 $1\le u\le L$ 满足 (1)，则
\[
                    N\ll_\epsilon H^\epsilon(1+L Z^{1/e-1}).           \tag{2}
\]
只须排除有固定 $\epsilon>0$ 和 $H\to\infty$ 使 $N>H^\epsilon(1+LZ^{1/e-1})$。令 $0<\rho<\epsilon/4$，取素数 $p\asymp NH^{-\rho}$，不整除 G 的公共分母且对至少 N/2 个样本有 $p\nmid G(u)$。因每个样本值与公共分母在该区间各至多 $O(1)$ 个素因子，而可选素数趋于无穷，故可行。鸽巢选 $b\in[0,p)$，则其中 $\gg H^\rho$ 个样本 $u\equiv b\bmod p$。删除 $u=b$ 至多少一个。

将 G 的系数（用整数分子和分母）和 b 作为固定数目参数 $\mathbf a$，都为 $O(H^{C_3})$ 的整数。沿子列取包含这些参数的最小维数固定 ℚ 闭簇 T；可取光滑几何整的稠密开片，子列任何固定真闭集只含有限项，不然再缩小。取任意先固定的 m，在 $T\times\mathbb A^m$ 上使用 [AL §2](TangentPacking.md) 式 (5)。函数包括各行
\[
                        u_i,\quad u_i-b,\quad G(u_i),
\]
以及不恒零的参数坐标。选用的素数集为 $\{p\}\cup\{l:l\mid\prod_i G(u_i)\}$。函数均非零。能取 m 个同余样本避开定理例外集合和所有所需坏集：图上一非零多项式有某个 u 系数在当前底点非零，固定次数逐变量插值即可，甚至可取各 u 不同。m 无需小于底的维数。

现在用 AL 的下界规则，先投影到底，核为各行的 $du_i$。底的普通有限处投影落在整数格，实处坐标大小 $\ll H^{C_3}$（参数为 0 的特殊真闭集先删或参数恒零）；故底贡献 $\ge -C_4\log H-O_m(1)$，$C_4$ 与 m 无关。每个核坐标在普通有限处整，实处由 $d\log u_i$ 有 $|du_i|\ll L$。在 $l\mid G(u_i)$ 处由 $d\log G(u_i)$ 和 (1) 强制 $du_i$ 含 $l^{v_l(G(u_i))}$，在 p 处由 $d\log(u_i-b)$ 强制含 p。与公共分母有交的其它素数处只用 $du_i$ 整；固定坏模型的常数累入 $O_m(1)$。故垂直行列式对数范数下界是
\[
                       m\log(p Z/L)-O_m(1).
\]
上界只付 $\log p+\tfrac me\log(2Z)+\eta\log H+O_{m,\eta}(1)$；各行分子可能有共同素数，只会使上界更小。先取 m 使 $(C_4+C_3+2)/m<\epsilon/4$，再用足够小的 (V) 误差使 $\eta<1$。得
\[
                  p\ll_m H^{\epsilon/4} L Z^{1/e-1},
\]
与 $p\asymp N H^{-\rho}$ 矛盾。取底、分母及仿射模型时固定数目的参数与高度幂都不依赖 m，解消后的常数和 (V) 误差系数可以依赖 m。此点是把许多行的共同代价摊薄的必要条件。

代入第 2 节的 L，若 $d\ge2$，$1/d+1/e-1\le0$。若 $d=1$，$\min(H,Z)Z^{1/e-1}\le H^{1/e}$。先给分类与 (2) 分配小误差再重命名，得 (AQ)。注意即便 $d=e=2$ 也能处理；不作公共同余时这里恰好没有幂余量。

## 4. 多变量直线切片和列表中的联合结论

若 $F\in\mathbb Z[y_1,\ldots,y_s]$ 次数及高度指数有界、非零，可在 $[-H,H]^s$ 中取一个有界整数方向，分成 $O(H^{s-1})$ 条线，限制后的各非常数因子次数不降，且除 $O(H^{s-2})$ 条线外它们仍互素、无重根。具体先选 $(1,a_2,\ldots,a_s)$ 使所有最高部分非零，用有界格点插值；换 $y_1=t,\ y_j=b_j+a_jt$。关于 $\mathbf b$ 的判别式和结式是固定次数非零多项式：在 $\mathbb Q(\mathbf b)[t]$ 用 Gauss 引理，首项常数。全程只需整系数多项式高度为 $H^{O(1)}$；多元因子的此界也可由把各变量代为 $t^{(D+1)^i}$ 的 Kronecker 代换和一元因子界得到。$s=1$ 直接用上一节。于是含任一低重因子时，合格点最多 $O(H^{s-1+1/e+\epsilon})$，若低重因子无平方积总次数至少 2，界为 $O(H^{s-1+\epsilon})$。

还可对**有限个** $F_i$ 合并：在所有 $F_i$ 中只要有一处出现重数 $1,\ldots,r-1$ 就把那个因子计一次，按所有出现过的低重数取最小 e。同样的 S 和切线证明完全适用，因为每个好素数只支持唯一的不可约因子。取绝对值时允许 0 的例外是固定次数零集，至多 $O(H^{s-1})$；恒零的项直接跳过。若求的是合格点上所有 $F_i\ge0$，界不会变坏。

**对原题的直接用处**：r=3 时若有 $\gg H^{s-1/2+\eta}$ 个参数（η 固定正数）令给定四项全是非负 3-full，则除了恒定项之外，四个多项式在 ℚ 上每个不可约因子的重数都至少 3。若只多于 $H^{s-1+\eta}$，至多容许**一个公共名单里的低重一次因子**，非每项各自任意一个。接 [QuadraticBarrier.md](QuadraticBarrier.md) 后可排除三元二次型方案。未假定全部 3-full 四项表示都能这样参数化。

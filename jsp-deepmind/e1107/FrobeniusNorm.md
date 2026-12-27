# BM　半阶素数幂可以任意有限同时化，且允许指定 Frobenius

## 1　精确结论

给定任意有限表 $\mathcal L$，每行是 $(r,m)$，其中 $r\ge2,\ m\ge1$，记 $k_r=\lceil r/2\rceil$。给定任一有限 Galois 扩张 $E/\mathbb Q$ 及任一元素 $\sigma\in\operatorname{Gal}(E/\mathbb Q)$。存在有限 Galois 扩张 $E'\supset E$ 及 $\sigma'$ 延拓 $\sigma$，使得在 $E'$ 上 Frobenius 属于 $[\sigma']$ 的**每一个充分大素数** p，都使表中各行有
\[
              m p^{k_r}=\sum_{i=1}^{r+1}c_{r,m,i}\,u_{r,m,i,p}^{\,2k_r},
       \qquad u_{r,m,i,p}\in\mathbb Z_{>0}.
\]
每行各 $c_{r,m,i}$ 是固定的正 r-full 整数。于是有正自然相对密度的素数 p 同时成功；可在任一指定的有理素数 Frobenius 类内找这样的子类。特别是所有 $1\le m\le B,\ 2\le r\le R$ 同时成功，其中 B,R 任意预先固定。

这不是为全部 m 或全部 p 找一个固定公式。所示的是有限层的可细化性，不是通过对可数个开稠密集取交得到某个素数，更不推出各行对几乎所有素数成立。

## 2　单行的射线类化

只须给定 $E,\sigma$ 加一行。由 [Kronecker–Weber](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=23) 取 M 使 $E^{\rm ab}\subset\mathbb Q(\zeta_M)$，这里 $E^{\rm ab}$ 是 E 内最大的绝对阿贝尔子扩张。取 $h\in(\mathbb Z/M)^\times$ 使 $\zeta_M\mapsto\zeta_M^h$ 在 $E^{\rm ab}$ 上给出 $\sigma$。按 [BL](EvenPowerNorm.md) §§2–7 做这一行，补两项无代价的限制：

* 在 BL §5.1 令 P 为在 E 中不分歧的**奇**素数；可把全部 E 分歧素数加入 $\mathcal S$。
* 令 n 为奇数且 $n\equiv1\bmod\varphi(M)$。因此 $v_P(t)=-n$ 为奇数，$P$ 在 $K=\mathbb Q(\sqrt{-t})$ 中分歧。

沿用 BL 的 $H=C N\alpha$、分式理想 I 和局部生成元同余 $\alpha\equiv\alpha_0\bmod q I$，其中 $\alpha_0\in I$ 非零，$N I=1/C$。取 q 为充分深的**有理整数**，覆盖全部施加条件的处（包括 $p\mid M$），保证此类中 $H\equiv h\bmod M$。设 $\mathfrak a=(\alpha_0)I^{-1}$，这是与 q 互素的整理想。令 R 为 K 的模 $q\mathcal O_K$ 射线类域，$\tau\in\operatorname{Gal}(R/K)$ 为 $\mathfrak a$ 的 Artin 元，取算术 Frobenius 约定。R 对 $\mathbb Q$ 正规，因为模稳定，主射线子群亦稳定（[类域论](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=168)）。

若有理素数 p 在 R 上的 Frobenius 为 $[\tau]$，可选 R 中 p 上方素理想使其 Frobenius 恰为 $\tau$。其下方的 K 上素理想 $\mathfrak p$ 具有范数 p，且 $\mathfrak p\sim_q\mathfrak a$，故
\[
         \mathfrak p=(\alpha)I^{-1},\qquad
         \alpha=\gamma\alpha_0\in I,\quad \gamma\equiv1\bmod q .
\]
所以 $\alpha$ 满足全部局部条件，$H=p$，所得各项均合格。正性只须去掉有限例外：任一固定线性式为零给出一条有理直线；其与坐标格的交是循环群，故非零点的 H 值都是某个固定正有理数乘整数平方，其中至多有一个不同的素数。因而本加强版既不要求扇区分布，也不要求多个域的角联合均匀。

## 3　交域与拼接

设 $F=E\cap R$。P 在 F 中不分歧，在 K 中分歧，故 $K\not\subset F$。因 $[K:\mathbb Q]=2$，$K\cap F=\mathbb Q$。又 $F/\mathbb Q$ 正规，故
\[
    \operatorname{Gal}(R/K)\twoheadrightarrow
    \operatorname{Gal}(FK/K)\simeq\operatorname{Gal}(F/\mathbb Q).
\]
所以 F 阿贝尔，$F\subset E^{\rm ab}$。这里**没有**要求 P 在 $R/K$ 中不分歧。

$\tau|_F$ 与 $\sigma|_F$ 一致。理由之一是 [Chebotarev 定理 3.23](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=173) 保证 R 上有任意大素数的 Frobenius 为 $[\tau]$，上段已证明每个这样的充分大素数 $\equiv h\bmod M$；F 阿贝尔，限制后不再有共轭的歧义。也可直接按范数限制 Artin 元。于是由有限 Galois 合成的纤维积性质，有 $\sigma'\in\operatorname{Gal}(ER/\mathbb Q)$ 同时延拓 $\sigma$ 与 $\tau$。令 $E'=ER$ 即可。重复有限次，最后再用 Chebotarev：所得有理素数自然相对密度为 $|[\sigma']|/[E':\mathbb Q]>0$（在全部素数中计）。

## 4　边界

* 不同 m 的有理方向、判别式、向量同余都可以不同。若坚持共用一个 H，在 2 处两点碰撞方案会受不同 $v_2(m)$ 的平方类约束；拼接证明不需要这个较强的输入。
* 固定表中若 $r$ 为偶数，则 $2k_r=r$，任意正整数 $H_0$ 给 $mp^{k_r}H_0^r$ 同样原项数；奇数时也可乘 $H_0^r$ 保持 r-full，但未必还保持每项同样的高次幂形状。把 $H_0^r$ 换成任一正 r-full 数同样有效。
* 当 $r\ge3$ 时 $k_r\ge2$。该结论与“所有充分大的 n”仍有本质距离，尤其 n 是素数或一般无平方因子数的情况。

# 移动的三次多项式模：对不限制 2、3、5 的商给固定幂增益

## 1　结论

令 $m=A u^3$，A,u 为任意正整数，**不加互素条件**。以下每种情形均有
\[
               \mathrm{SumOfRPowerful}\ 3\ (H^5m),                     \tag{1}
\]
且可取四个正项。

* m 充分大，$A\le m^{1/250}$，
  \[
                m^{5999/10000}\le H\le m^{6001/10000}.              \tag{2}
  \]
* 对任意固定 $0<\epsilon<1/15$，有 $\delta=\delta(\epsilon)>0$，当 m 充分大，$A\le m^{1/15-\epsilon}$，$m^{3/5-\delta}\le H\le m^{3/5+\delta}$。

两条的 H 上端均可接 [FreeFifth](FreeFifth.md) 延到 $m^{1-\eta}$（任意固定正 $\eta$），因为那里的损失只是 $m^{o(1)}$。在 [RootCloud](RootCloud.md) 中，H 的下端指数为 $3/5-o(1)$，那里对一般商都成立。这里越过的是一个**固定正量**，代价是商 m 需有大立方因子。对 A 与 30 互素的很小系数，[SplitPower](SplitPower.md) 的增益更大。本页对 $A=5,6,12,15,21,85,\ldots$ 也不例外。

下面是纸面证明。只需初等短筛及经典的 [Heath-Brown 高阶导数估计，定理 1](https://arxiv.org/pdf/1601.04493#page=3)，无需几何猜想。Lean 覆盖代数和有限命中归约，未核内化指数和估计。

## 2　先定 B 和尾系数 C

沿用 [FreeFifth §§2–4](FreeFifth.md)。用短筛选奇 $j\le8\cdot6^{\omega(m)}=m^{o(1)}$，令
\[
\begin{split}
 b&=3j+1,\qquad S=6b(b+1)j(j+1)(2j+1),\\
 F&=81j^6+243j^5+315j^4+225j^3+93j^2+21j+2,\\
 w&=\prod_{p\mid S,\ p\nmid 2m}p^6,\quad B=w S.
\end{split}
\]
要求奇 $p\mid m$ 时 $p\nmid b(b+1)$；H 奇 m 偶时 $FH\equiv m\bmod8$。小筛上界为初等容斥，$\omega(m)=o(\log m)$ 由不同素数的乘积至少为 $\omega(m)!$。

取 $1\le C\le B$ 使 $C\equiv m-w F H\bmod B$，令 $Q=\prod_{p\mid C,p\nmid B}p$，$L=BQ$。取 $s\equiv1\bmod B,\ s\equiv0\bmod Q$。只要 $D\equiv-1\bmod B$ 且 $t\equiv s\bmod L$，就有 $C t^3+w F H D^6\equiv m\bmod B$，$H^5 C t^3$ 是 3-full。确实，$p\mid(C,B)$ 且 p 奇则必 $p\mid H$：若 $p\nmid m$ 则它进入了 w，矛盾；否则 $p\nmid b(b+1)$，且 $p\mid S$ 时 $F$ 不被 p 整除。p 为 2 情形由 $8\mid S,\ w\equiv1\bmod8$ 及上面的对齐解决。未要求 $C$ 本身是 3-full。所有 $w,F,S,B,C,Q,L$ 均至多 $m^{o(1)}$。

## 3　根无需再反解

置 $M=243L,\ K=A C^2$，取正整数 x，令
\[
 z=Mx,\quad D=K z^3-1,\quad
 P(D)=243-162D+135D^2-120D^3+110D^4,\qquad
 V=\frac{A C z^2}{243}P(D).
\]
则 $D\equiv -1\bmod M$，V 是 L 的整数倍。$P(D)/243$ 是 $(1+D)^{-2/3}$ 的四阶截断，故
\[
        (1+D)^2P(D)^3\equiv243^3\bmod D^5,\qquad
        C V^3\equiv A\bmod D^5.                                    \tag{3}
\]
第二式用 $C(A C z^2)^3=A(1+D)^2$ 及 $(243,D)=1$。取
\[
                       t\equiv uV-sD^5\bmod L D^5 .                 \tag{4}
\]
于是 $t\equiv s\bmod L,\ C t^3\equiv m\bmod D^5$。对任意这样 t，
\[
                   v=\frac{m-Ct^3-w FH D^6}{B D^5}                  \tag{5}
\]
为整数。令 $k=H D,\ \alpha=(\sqrt5-1)j/4$。只需让
\[
                (\alpha+1/50)k<v<(\alpha+1/25)k                     \tag{6}
\]
就能由三根扫描加上 $H^5Ct^3$ 完成正四项。尤其当 k 足够大，(6) 蕴含 $\lfloor\alpha k\rfloor+1\le v\le\lfloor\alpha k\rfloor+1+\lfloor k/20\rfloor$，吻合 [PolynomialHit](PolynomialHit.lean) 的有限接口。

## 4　公用小弧及光滑相位

设 $W=2w(F+S(j+2))$，
\[
       D_0=(m/(HW))^{1/6},\qquad X=(D_0/K)^{1/3}/M .
\]
本节设 $D_0,X$ 均在 m 的固定正幂以上。对 $x/X$ 接近 1，$D=D_0(x/X)^3-1$。用 $a_1=\alpha+1/50,\ a_2=\alpha+1/25$，
\[
     U_i(x)=\frac{(m-w H D^6(F+S a_i))^{1/3}}{C^{1/3} L D^5}.
\]
在 $1\le x/X\le1.001$ 两个被开立方数均介于 $m/3$ 和 m 之间，因 $a_i<j+2$，且 $(1.001)^{18}/2<2/3$。令 $Y=m^{1/3}/(C^{1/3}L D_0^5)$。均值定理给
\[
      U_1-U_2\gg \frac{S}{F+S(j+2)}Y,\qquad
           |X U_i'(x)|\ll Y.
\]
故有 $\tau\gg S/(F+S(j+2)),\ 0<\tau\le .001$，使 $X\le x\le(1+\tau)X$ 时所有 $(U_2,U_1)$ 有公共开子区间，长度 $\gg m^{1/3-o(1)} D_0^{-5}$。将该区间模一投影，截取长度不超过 $1/4$ 的弧。只要有整数 x 使
\[
             \Phi(x)-s/L\pmod1,\qquad
             \Phi(x)=uV/(LD^5)=u A C z^2 P(D)/(M D^5)                 \tag{7}
\]
命中此弧，就能加上某整数，得到 $t/(L D^5)\in(U_2,U_1)$。由 (4) 确为整数 t 且严格正，(5) 给 (6)。

强调这里不只是逐点渐近。令 $q=x/X,\ \rho=D_0^{-1}$，则
\[
 \Phi(x)=T \frac{q^2}{q^3-\rho}
 \left(110-\frac{120\rho}{q^3-\rho}+\frac{135\rho^2}{(q^3-\rho)^2}
 -\frac{162\rho^3}{(q^3-\rho)^3}+\frac{243\rho^4}{(q^3-\rho)^4}\right),
 \qquad T=\frac{u}{M C(MX)} .
\]
括号连前因子除 T 在上述 q 区间按每个固定阶导数一致趋于 $110/q$，因有理分母一致远离零。因此对任一预先给定的整数 $k_0\ge3$，$|\Phi^{(k_0)}|\asymp_{k_0}T X^{-k_0}$ 同号。

## 5　指数检验

记 $\gamma=\log_m D_0,\ a=\log_m A$。由定义
\[
 \log_m X=(\gamma-a)/3+o(1),\qquad
 \log_m T=(1-\gamma)/3+o(1).                                      \tag{8}
\]
对连续的 $N\asymp\tau X$ 个整数 x，整数 $1\le k\le m^{.000085}$，用 [Heath-Brown 定理 1](https://arxiv.org/pdf/1601.04493#page=3)（相位可变号），取 $k_0=16,\ \lambda\asymp kT X^{-16}$，得
\[
 \frac1N\left|\sum_x e(k\Phi(x))\right|
 \ll_\eta N^\eta\left(\lambda^{1/240}+N^{-1/240}
                         +(N^{16}\lambda)^{-2/3840}\right).         \tag{9}
\]
这里 $e(x)=\exp(2\pi i x)$。(2) 中 $0.06665+o(1)\le\gamma\le0.066684+o(1)$，
$\log_m N>.02087$、$.31109<\log_m T<.31113$。因此 $\lambda\le m^{.000085+.31113-16(.02087)}<m^{-.0227}$，$\log_m(N^{16}\lambda)>.311$。三个节省均严格大于 .000086（$\eta$ 充分小，因为 $.02087/240>.0000869$），故 (9) 至多 $O(m^{-.000086})$。目标弧长度至少 $m^{-1/12000-o(1)}$。可在弧中放积分为 1 的光滑凸起，用固定光滑函数伸缩；系数均 $\le1$，无穷阶分部积分使 $|k|>m^{.000085}$ 的绝对尾为 $o(1)$。余下非常数项平均至多 $O(m^{.000085-.000086})$；常数项为 1，故确有命中。

第二种情形同样：先要求 $\delta<\epsilon$，则 $\log_m X\ge\epsilon/4$（m 大），同时 T 指数在固定正区间。先定 $k_0$ 足够大，使 $m^{.01}T X^{-k_0}<m^{-.1}$。应用同一估计，三个项均省某固定幂 $2\kappa>0$，可令 $\kappa<.01$。再缩小 $\delta$ 到 $5\delta/6<\kappa$，对弧长 $m^{-5\delta/6-o(1)}$ 用频率截断 $m^\kappa$ 即可。所有选择都是先固定参数再让 m 趋于无穷。

## 6　边界

[PolynomialRoot](PolynomialRoot.lean) 精确展开 (3)，并证明 (4) 的两个根条件；用 $y=D-1$ 使 P 和整除余项都写成非负系数多项式。[PolynomialHit](PolynomialHit.lean) 将区间命中连到原义正四项。两份共五条公理输出，没有额外公理。不是完整核验 (9) 或整篇解析推导。

若 A 与 m 同阶，则 K 可能远大于 $D_0$，连第一个正 x 都没有。即使有根，缺少 $X\gg m^\eta$ 时也不能用 (9)。另外 H 本身需为大五次幂因子的根，故仍未处理一般整数，更未处理所有充分大的素数。

## 7　独立重建实证

用 [polynomial-hit.py](polynomial-hit.py) 的 replay 参数可重建[全表](polynomial-hit.log)。以全部 45 个已知三次漏点作 A，先定 C 为 8 或 16，按 CRT 取 u 及 H 使局部条件成立、$H$ 接近 $m^{3/5}/2$，再在连续 x 上直接算 (4)。最远偏移 200081。首次对 85 给的 1350 比特参数不足以容纳搜索窗，实际改为 2000；日志每行标明各自参数，不把首次被断言停止当作数学失败。例子用的是刻意安排的局部类，不代替 §5 的均匀性证明。

[poly-proof.py](poly-proof.py) 只读取命中下标，不重复搜索；以 $D-1$ 的另一展开重建四项，逐个校验哈希，将每项折成 $a^3 b^4 c^5$。生成的 [PolynomialExamples](PolynomialExamples.lean) 经 Lean 内核判断大整数精确等式，给出 all_gaps：
对表中每一个 A，既验证 $\neg R_3(A)$，又验证存在正整数 H,u 使
\[
       31H^5<(Au^3)^3<33H^5,\qquad R_3(H^5 A u^3).
\]
这里的实际有限比值在 32 附近。无限族的固定幂增益来自 §5，不来自这 45 个样本。

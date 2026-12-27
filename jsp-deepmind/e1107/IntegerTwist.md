# 全整数迭代产生六次提升的两个权

本证明配合 [AllSix](AllSix.md) 的 (1) 和 §2–3，取代了原来的椭圆曲线论证。既不用实点稠密性和无穷阶判据，也不用局部域。重点是允许 $k<0$，这样只需一步指定同余，不必指定实处的大小。

## 目标

若 $m\ge9$ 或 $m=4,6,8$，则存在正整数 $r,s,D$，满足
$$
   r+s=m D^2,\qquad r\ne s,\qquad
   \gcd(D,2mrs)=1,\qquad \mathrm{Full}(3,r),\quad\mathrm{Full}(3,s).  \tag{A}
$$
于是取 $k=-r/s$ 时，$A=r/D^2,\ -B=s/D^2$，分母外所有素数都属 AllSix 的 I 类。分母内 $v_p(k-1)=2v_p(D)$，均为 II 类。**这不是给 m 自身一个整数表示**：分母 $D^2$ 需要逐素数处理。

实处也无需挑 r/s：对每个 $k<0,\ k\ne-1$，在 $b=k$ 有
$$
 a=1+k,\quad q=e=0,\quad G=-k^2,\qquad
 \frac{d}{db}(ae-q^2)=2k(1+k)\ne0 .
$$
轻移 b 使 $ae-q^2>0$，仍有 $aG\ne0$。故 L 与 a 同号。对 $x=H/T$ 取绝对值充分大且异号于 a，则 $x^2+x+b,x^2+kx+k(b+1-k)$ 都正，$k(ax+q)^3$ 和 $k(Lx+G)$ 也都正。在固定 x 处这是对 b 的开条件。

## 递推

取偶 m 时 $Q=1$，奇 m 时 $Q=8$，令 $h=m-Q$，正奇数。以下 $Q$ 不是接触恒等式中的 q。设
$$
 \eta=Q-h,\quad\gamma=m^2+4hQ,\qquad
 \sigma=\begin{cases}1&m\text{ 奇},\\4&4\mid m,\\8&m\equiv2\pmod4.\end{cases}
$$
从 $(X,Y,Z)=(1,1,1)$ 起迭代
$$
\begin{aligned}
 \sigma X'&=\gamma XY+2m\eta Z,\\
 \sigma Y'&=\eta^2Y^2-4hmX^2,\\
 \sigma^2 Z'&=(\eta^2Y^2+4hmX^2)\gamma Z
                    +4h\eta XY(\eta^2X^2+4QmY^2).
\end{aligned}                                                        \tag{B}
$$
三项都是整系数式，且始终为奇数。逐项将 $(\gamma,2m\eta,\eta^2,4hm,4h\eta,4Qm)$ 除以 $\sigma$ 后记 $(a,b,d,t,w,r_0)$。奇 m 时 $a,d$ 奇、$b,t,w$ 偶。$m=4l$ 时分别为
$$
  (4l^2+4l-1,\ 4l(1-2l),\ (1-2l)^2,\ 4l(4l-1),\ (4l-1)(2-4l),\ 4l);
$$
$m=4l+2$ 时分别为
$$
  (2l^2+4l+1,\ -l(4l+2),\ 2l^2,\ (2l+1)(4l+1),\ -2l(4l+1),\ 2l+1).
$$
由此可验。迭代保持
$$
                     hX^4+QY^4=mZ^2.                               \tag{C}
$$
检验法：置 $W=hX^4+QY^4,\ g=2\eta,\ R=(\eta^2Y^2+4hmX^2)\gamma$，将 (B) 代入，$\sigma^4$ 乘新等式右减左等于 $(mZ^2-W)$ 乘
$$
             R^2-hg^4 m^2(mZ^2+W)-4h\gamma XYg^3m^2 Z
                              -6h\gamma^2 X^2Y^2g^2m .
$$
这是直接的多项式恒等式。

## 两类同余

若奇素数 $p\mid h$，$Q\not\equiv0$。有 $\sigma Y'\equiv Q^2Y^2$，所以 Y 不会变为零。模 p 写 $x=X/Y,\ z=Z/Y^2$，由 (B) 得 $(x',z')=(x+2z,z)$。因此第 j 步 $(x,z)=(2j+1,1)$。

若奇素数 $p\mid m$，则 $h=-Q\ne0\bmod p$，$\sigma Y'\equiv4Q^2Y^2$。这时
$$
            (x',z')=(-x,-z-2x^3),\qquad
            (x_j,z_j)=((-1)^j,(-1)^j(2j+1)).
$$
故取 $j=(h-1)/2$ 时，所有 $p\mid h$ 都整除 X 但不整除 YZ；$p\mid m$ 时都不整除 XYZ，包括前面另验的 2。这些论证只需逐个素数，不依赖 h 平方自由。需要时也可在模 h 上算第一段同余。

## 约成互素式

设 $g=\gcd(|X|,|Y|)$，则 $g^4\mid mZ^2$，而 $(g,m)=1$，故 $g^2\mid Z$。取
$$
        U=|X|/g,\qquad V=|Y|/g,\qquad D=|Z|/g^2,\qquad
        r=hU^4,\quad s=Q V^4 .
$$
均正，$(U,V)=1$。每个 $p\mid h$ 仍然整除 U，所以 r 三重；s 当然三重。D 与 $2hm$ 互素；若 D 的素因子整除 U 或 V，约分后的 (C) 迫使它也整除另一个，矛盾。奇 m 的 r 奇 s 偶；偶 m 时 $h>1$，$p\mid h$ 不整除 s。得到 (A)。

## 与小系数和主窗的接合

$m=1,3,5,7$ 可用 AllSix §4，$m=2$ 直接由
$$
      2H^6=1^3+1^3+(H^2-H-1)^3+(H^2+H-1)^3
$$
对 $H\ge2$ 处理。若需要 AllSix §2 的表示数和比例同时成立，$m=2$ 将两个 1 换为 $t^6,t^6$，两个根换成 $H^2\pm Ht-t^2$，让 $H/5<t<H/4$。于是主定理无额外外部输入。只有把统一界推进到 $H\asymp m^{3/2}\exp(-\lambda\log m/\log\log m)$ 还要用到 BD 的解析结果。

递推的等式、系数与模素数部分分别见 [QuarticStep](QuarticStep.lean)、[QuarticChoice](QuarticChoice.lean)、[QuarticTrack](QuarticTrack.lean)。

## (A) 的小值与完整的无局部域拼接

实际形式化中，$1\le m\le8$ 也全部走 (A)。以下每行给 $r,s,D$，有意不要求最小：

|m|r|s|D|
|---|---:|---:|---:|
|1|1|8|3|
|2|707281|7189057|1987|
|3|256|1331|23|
|4|243|14641|61|
|5|8|2197|21|
|6|24389|390625|263|
|7|97336|2924207|657|
|8|8|64|3|

[QuarticRaw](QuarticRaw.lean)、[QuarticPrimitive](QuarticPrimitive.lean) 由 (B) 取到 (A)。[ContactPair](ContactPair.lean) 由上述八行和一般构造，对每个正 m 交换权使 $r<s$。从而 $-1<k=-r/s<0$。令 $n=D^2$，以下所有剩余都在 $\mathbb Z/n$ 取。有理数的剩余只对存在与 n 互素分母的情形定义，见 [ContactReduction](ContactReduction.lean)。$k\equiv1$。

[ContactPivot](ContactPivot.lean)：选 w 在 11、223 处取 2，在 n 的其它素数处取 1。令 $b_0=-w^2-w$。沿用 [AllSix](AllSix.md) 的 $a,q,e,f,L,G$。令 $a_0=a(1,b_0)$，$J_0=(L(1,b_0)w+G(1,b_0))a_0^2$（先清分母再算）。$w=1,2$ 时，$(a_0,J_0)$ 分别为 $(-16,2453),(-40,193525)$；故 w、$a_0,J_0$ 均为单位。第三项的线性根无需是单位，所以此处 13 不必例外。
[ContactSign](ContactSign.lean)：在 k 左侧任取充分近且模 n 为 $b_0$ 的 b；例如 $b=k-d/(1+jn)$，其中 d 正且 $d\equiv1-b_0$。则 $-1<b<k$，$a,L>0,\ q,G<0$。只要 $0<2Z\le H$，$T=-Z$，$X,Y,aH-qZ$ 均正。

令
$$
 C=-mk/a^2,\qquad P=-mkL,\qquad Q=mkG ,
$$
三者均正。由 [ContactLocal](ContactLocal.lean)，$C,wP-Q$ 均为模 n 单位。若 $wZ=-H\bmod n$ 则 $X,Y\equiv0\bmod n$。
[ContactClear](ContactClear.lean) 取 $C=c/d$，$cd$ 与 n 互素，令 $E=cd^2$，则 $B=CE^3=c^4 d^5$ 为三重数。

由 [ContactScale](ContactScale.lean)，取 N 与 n 互素，清尽
$$
              k,\ b,\ k(b+1-k),\ a/E,\ q/E,\ P,\ Q
$$
的分母，并使 $F=PN^5,\ M=QN^6$ 满足 $M\ge4N$，每个 $p\mid M,\ p\nmid n$ 均有 $p^3\mid F,M$。清分母后只须把 N 再乘 M 在 n 外的素因子的乘积及一个足够大的 $1\bmod n$ 正数。取 $wNU=-1\bmod n$，于是
$$
            w(F+MU)=N^5(wP-Q)\bmod n ,
$$
故 $F+MU$ 与 n 互素，$\gcd(F+MU,M^2n)$ 三重。

[ContactTail](ContactTail.lean) 由 [LastLinear.pick](LastLinear.lean) 取
$$
 (F+1)H\le W\le (F+2)H,\quad W=(F+MU)H\bmod M^2n,
 \quad S=(W-FH)/M .
$$
有 $S>0,\ S\equiv UH\bmod Mn$，所以 $p\mid M^2 n,H$ 蕴含 $p\mid S$，尾项 $S^5W$ 三重。此处足够 $H\ge27(M^2 n)^7(F+2)^2$。置 $Z=NS$，则 $2Z\le H$ 且 $wZ=-H\bmod n$，全部条件接上。

[ContactRealize](ContactRealize.lean) 将 (1) 的正四项识别为
$$
     rD^4(X/n)^3,\quad sD^4(Y/n)^3,\quad
     B\,[Z(aH-qZ)/E]^3,\quad S^5W .
$$
所有括号内均为正整数。至此没有借用 EC 或解析结果。[AllSix.lean](AllSix.lean) 的 positive_sixth、all_sixth 分别给正四项和原始列表形式，已用指定 Lean 4.36.0 环境以 -j1 检查，公理只有标准三项。


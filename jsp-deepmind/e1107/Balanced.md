# AY　纯四立方的公首项二次扫描：最优步长与大公因子

**是构造的边界，不是原题的障碍。** 下文的“扫描”专指整系数二次多项式 $X_i(t)$，首项分别为 $g,-g,g,-g$（正整数 g 可以任意大），有
\[
                  \sum_{i=1}^4 X_i(t)^3=n+Lt .
\]
若只给出 6 个不同 t 处相等也足够：六次项自动消失，差次数至多 5。考虑 4 根在 $t_0-R,t_0,t_0+R$ 同时非负的情形，$R\ge1$ 为整数。故适用于至少 3 个连续整数的非负段（半长向下取整）。令 S 为 4 根之和。

* S 为正常数，$gR^2\le S$；任何非负点的目标 $m$ 满足 $S^3/16\le m\le S^3$。
* 非零步长必有 $S^9\le g(64L)^6$，故 $|L|\ge S^{4/3} R^{1/3}/64\ge m^{4/9}R^{1/3}/64$。两个尺度可以**同时取到阶**，见 §3。
* 更强，令 $D=\gcd(S,n,L)$。则 $S^3\mid 65536 g D^3$，从而
\[
          65536^{-1/3} S^{2/3} R^{2/3}\le D\le S,\qquad
          D\mid n+Lt \quad(t\in\mathbb Z).
\]
特别地，在任意非负点，**大于 $256^3$ 的素数不可能出现**，即便步长任意大也不行。这里用的是非负窗口消去 g；不能只看到整除就假设 g 固定或互素。

## 1　Hadamard 化简

令 $S=X_1+X_2+X_3+X_4$，其余 3 个坐标为符号行 $++--,+--+,+-+-$，分别记为 $A+at,B+bt,C+ct+4gt^2$。有
\[
 F(S,A,B,C):=S^3+3S(A^2+B^2+C^2)+6ABC=16\sum X_i^3
\]
（右边取同一 t 的坐标）。五次项强迫 S 无线性项，非负段上必 $S>0$，且对任一首项为 g 的根取中心二阶差分得 $2gR^2\le2S$。对剩余次数比较系数，令 $J=SC+2AB$，等价条件为
\[
 2gS+ab=0,\quad cS+2(aB+bA)=0,\quad
 4gJ+S(a^2+b^2)=0,\quad16L=6S(aA+bB)+3cJ .
\]
取 $e=2(bA-aB)/S$，则
\[
 e^2=c^2-4(a^2+b^2)-16gC,\quad
 8gA=a(c-e),\quad8gB=b(c+e),\quad64gL=3Se(b^2-a^2).
\]
这首先证明 e 为整数。由 $g\mid a(c-e), b(c+e)$，乘另一因子得 $g\mid4a(a^2+b^2),4b(a^2+b^2)$。又 $g\mid ab$，故 $g\mid4a^3,4b^3$，特别地 $g\mid4(a+b)^3$。当 $L\ne0$ 时 $a+b,e\ne0$，所以
\[
    g^2\le16(a+b)^6,\quad (a-b)^2=(a+b)^2+8gS\ge gS,\quad (3e)^6\ge16 .
\]
代入得 $(64gL)^6\ge g^5 S^9$，即步长界。

## 2　整段公因子

由线性条件 $4aB=-S(c+e),4bA=S(e-c)$，令 $y=2aC-A(c+e),z=2bC+B(e-c)$，则 $2aJ=Sy,2bJ=Sz$。连续两次消元：
\[
   8gJ^2=-S^2(ay+bz),\qquad 16gJ^3=-S^3(y^2+z^2).
\]
对 $U=S^2+3(A^2+B^2)$，展开 $16g(SU+3CJ)^3$，可知所有项都是 $S^3$ 的倍数。平移 t 重做即
$S^3\mid16g[16(n+Lt)]^3$。只用 $t=0,1$，并对两个结果和 $65536gS^3$ 取 gcd 即得所述条件。素数 $m>256^3$ 时 $S<m$（非负整根且和与立方和相等只能全是 0、1），故 $D=1$ 强迫 $S\le256$，矛盾。

## 3　两尺度都尖锐的四正立方串

对任意 $q\ge1,u\ge0$，令 $T=12(u+3)$，扫 $t=3(u+3)+j$，$0\le j\le u$。取
\[
\begin{array}{ll}
 U=2q+2q^3t^2-(2+4q^2)t,& V=2q^3T^2+4qT-U,\\
 d=T+2qt-2,& E=2q^3Tt+2qt-T(1+2q^2)-2.
\end{array}
\]
四根为 $U\pm d,V\pm E$，均严格正：代入 $q=1+x,u=j+v$ 后四个多项式均为正的常数加非负项。四立方和是
\[
 T(q^2T+2)\left[
 q(16q^6T^4+64q^4T^3+112q^2T^2+12T^2+48T)
       +48(q^2T+1)t\right].
\]
故 $S\asymp q^3T^2$、$m\asymp q^9T^6$、$L\asymp q^4T^3$，首项绝对值 $g=2q^3$。当 $u\ge2$，$R\asymp T$，所以恰有 $|L|\asymp m^{4/9}R^{1/3}$，q 与 T 无相对大小限制。整段显式因子 $T(q^2T+2)\asymp S^{2/3}R^{2/3}$；不要求所有参数都没有额外因子。

## 4　形式化范围

Lean 4.36、单线程、原 Full：
* [BalancedProgress](BalancedProgress.lean) 已验 §3 恒等式、全段严格正与原列表表示。
* [BalancedShape](BalancedShape.lean)、[BalancedNecessary](BalancedNecessary.lean)、[BalancedBound](BalancedBound.lean) 已验 §1 恒等式、系数充要、e 的整性及所需整除、两步长界。
* [BalancedContent](BalancedContent.lean) 已验 §2 的整除对所有 t 同时成立；[BalancedPrime](BalancedPrime.lean) 已验从原四根恒等式到条件及直接素数截断（用 $g\le S$ 作输入）。取 gcd、长段选中心的叙述和渐近比较为纸面部分。
* 对整值而非整系数的二次根可先将所有根乘 2 再用上述不等式（因子只改绝对常数）；非纯立方扭曲、不同绝对首项、或直接逐点选取的四项不受此定理限制。


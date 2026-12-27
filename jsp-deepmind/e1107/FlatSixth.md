# 五次幂窗上端与常和六次曲线

写 $R_3(n)$ 表示本题原文的至多四个 $\mathrm{Nat.Full}\ 3$ 之和（允许重复）。下列表示实际四项均正。**仍需大的幂因子，不是全解。**

## 1　端点

正整数 $H,m,q$。若 H 奇且 $m\equiv6H\bmod8$，要求 $q\equiv3\bmod4$ 并且对每个 $p\mid q$，$p\mid m$ 时有 $p\mid H$ 或 $p^3\mid m$。其余情形无条件，取 $q=1$ 即可。则

$$
       10^{123}q^3 H\le m,\qquad
       10^{581}q^{12}m^2\le H^3
       \quad\Longrightarrow\quad R_3(H^5m).                         \tag{1}
$$

见 [FlatWindow.lean](FlatWindow.lean) 的 flat_window。门槛粗糙，优点是不依赖任意筛参数。由 [FlatSixth.lean](FlatSixth.lean)，**所有充分大的 m，同时对所有 $H\ge10^{581}m^6$，均有 $R_3(mH^6)$**。具体用了 $q\le25\cdot6^{\omega(m)}$，来自 [AI 的短筛](SieveBound.lean)：选 $j\equiv2\bmod8$，令 $q=3j+1$ 避开 m 的所有素因子，适用于以 mH 作商时的 (1)。由 [FifthWindow.lean](FifthWindow.lean) 的 omega_bound，$q^6\ll m$，遂有 $10^{123}q^3\le m$ 及 $q^{12}\le m^4$（充分大 m）。

另外在纸面上用 [BD 所引的素数定理](RootCloud.md) 的固定模 4 情形。记 $b=\prod_{p\nmid H,\ 0<v_p(m)<3}p$，可取 $q\ll\log(2b)$：到 Y 的 $3\bmod4$ 素数的对数和 $\sim Y/2$，故不能都整除 b。用 $b\mid m/\gcd(m,H)$ 或 $b\mid m$ 都可放宽。结合 BD，任意固定 $0<c<(2/5)\log3$，充分大 m 时只要
$$
       m^3\le H^5\exp(c\log m/\log\log m),\qquad
       m\ge C H\begin{cases}
          \log^3(2b)& H\text{ 奇且 }m\equiv6H\bmod8,\\
          1&\text{其余},
       \end{cases}                                                \tag{2}
$$
就得到 $R_3(H^5m)$。证明：$m\ge H^{4/3}$ 时自动满足 BD 的另一端 $m\ge H\log^{C_0}m$，否则 $H^3>m^{9/4}$ 足以用 (1)，C 取足够大即可。特别地，(1) 取商 mH 得所有充分大 m 在 $H\ge C' m^2\log^{12}(2m)$ 时均成立；而 $m\not\equiv6\bmod8$ 时可去掉这个对数。解析拼接不在 Lean 声明中。

## 2　两张固定表

给 $J,B$，$A=3J+2B,\ C=3J+B$。令
$$
 X=U^2+JHU-J^2H^2,\quad
 Y=(2J+B)^2H^2+(2J+B)HU-U^2,\quad
 Z=(J+B)^2H^2-(J+B)HU-U^2.
$$
若 N 为 ABC 的奇部，$(A X^3+B Y^3+C Z^3)/N=H^5(fH+gU)$，其中
$$
 f=(-A J^6+B(2J+B)^6+C(J+B)^6)/N,\qquad g=3ABCJ(J+B)(2J+B)/N .
$$
取 $U=uH+Rv$，$v\in\mathbb Z$，$F=f+gu,\ S=gR$。下表每行在 $LH\le T\le(L+1)H$、$T\equiv FH\bmod S$ 时保证 $H^5 T$ 是三个正 3-full 之和：

|J,B|N|u,R|F,S|L|
|---|---:|---|---|---:|
|53517,250|3237145231375|750415604, 2140261310|1390087679875874650678802, 3964245792455552435037360|210345591743828864978|
|39,4|15125|436, 1210|821362084, 1996703280|143143036|

首行 $(A,B,C)=(11^5,2\cdot5^3,401^2)$，次行 $(5^3,4,11^2)$。在 5 处令其余两个二次式同时被 5 整除；11、401 处将另两式的简单共根升到模 $11^3$（次行为 $11^2$）、$401^2$；在 2 处使 U 为偶。直接验证：第一行 X,Y,Z 分别恒可除以 804005,428052262,6655，提出后立方的系数分别为 25856961601,6057148396803856,14641。第二行可除以 121,1210,5，系数为 14641,468512,1。均已 3-full。严格正性将二次式在 $T-LH,(L+1)H-T$ 两个非负参数上展开，端点系数正而混合系数非负。见 [生成器](flat-tables.py)、[整数数据](flat-tables.log)；[FlatBase](FlatBase.lean) 和 [FlatShape](FlatShape.lean) 独立检查，既不信任选形扫描也不信任生成器。

两行分别有 $F\equiv2,4\bmod8$，$8\mid S$，$\gcd(F,S)=2,4$。若 $H$ 奇、$m\equiv2H$ 或 $6H\bmod8$，用首行，分别取 $d=1,q$；若 $H$ 奇、$m\equiv4\bmod8$，用次行且 $d=1$。余下用次行且 $d=2$。置
$$
              W=d^3\Big(\prod_{p\mid S,\ p\nmid2m}p\Big)^4,\quad M=WS .
$$
[FlatClear](FlatClear.lean) 证明：若 $p\mid M,\ m\equiv WFH\bmod p$，则 $p\mid H$ 或 $p^3\mid M,\ m\equiv WFH\bmod p^3$。在 2 处这是选 d 的目的。奇 p 若不除 W，就整除 S 且整除 m，但 F 是单位，故必须整除 H。若整除 W 且整除 m，就整除 d，用 q 的条件。

[FlatTail](FlatTail.lean)：取 $1\le A_0\le M$ 代表 $m-WFH\bmod M$，$Q=\prod_{p\mid A_0,\ p\nmid M}p$。令 $t\equiv1\bmod M,\ t\equiv0\bmod Q$，则 $H^5A_0t^3$ 自动为 3-full。取该类里最大的正 t 使 $A_0t^3\le V=m-WLH$。因 $A_0(MQ)^3\le M^7$，$V\ge M^7$ 时存在。与下一项比较（[cubic_gap](FlexGap.lean)）：
$$
        (V-A_0t^3)^3\le27A_0(MQ)^3V^2\le27M^7m^2 .
$$
若末式 $\le(WH)^3$，就有 $T=(m-A_0t^3)/W$ 落在表内，三项各乘 W 再加第四项。由 $S\le10^{25}, L\le10^{21}, W\le(10^{25})^4(2q)^3$，(1) 保障 $2W(L+1)H\le m$ 及 $27M^7m^2\le(WH)^3$，进而 $27M^7\le m$。无循环选择。

## 3　低系数的第一批真漏点

另取 $J=B=1$，**这里不除 N**。$U=2H+10v,\ T=1700H+3600v$，取 $313H\le T\le314H$ 的负支；X,Y,Z 分别提出 5,1,2 后权为 625,1,32。令 $M=54000$，截距可换成 $F=1700+3600k$。在 $H^5m$ 中，需 $m\ge313H+M^7,\ H^3\ge27M^7m^2$，另需对 $(p,D)=(2,8),(3,9),(5,25)$ 均有
$$
     p\nmid H,\quad m\equiv1700H\bmod p\quad\Longrightarrow\quad
                   m\equiv1700H\bmod D .
$$
3,5 处分别选 $kH\equiv\lfloor(m+H)/9\rfloor\bmod3$ 和 $kH\equiv3H- m/25\bmod5$（后者需要时 $25\mid m$），即足以达到 $p^3$。取商 mH 得 [FlatCheap](FlatCheap.lean) 的 sixth_cheap 与 lifted_gaps：系数 $m\ge314$ 且 $m\equiv1700\bmod p\Rightarrow m\equiv1700\bmod D$ 时，每个 $H\ge27\cdot54000^7m^2$ 都有 $R_3(mH^6)$。包括自身真漏的 $327,444,975,1167,1821$。

## 4　不到 313 的系数也可以

取非零有理 d、整数 a,b，允许负号，置
$$
 k=m-da^3,\quad P=(db^3-k)/2,\qquad
 R=\frac{da^2b-k-2PT^2}{k+dab^2}.
$$
分母非零时
$$
 d(a-bR)^3+k(1+R)^3+P(R+T)^3+P(R-T)^3=m.                        \tag{3}
$$
展开后非常数部分为 $3R(k-da^2 b+(k+dab^2)R+2PT^2)$。寻找四个带权项全正的实区间，再对系数、分母涉及的素数逐级找 T 类，使各项的赋值为 0 或至少三。选择一个同余类 $T=U+M v/H$，乘回 $H^6$，每项提取整系数二次式的公因数后，要求剩余正系数能写成 $x^3y^4z^5$。搜索不是证明：最终表不再包含有理分母。

具体 [TinySix.lean](TinySix.lean) 验证以下 33 个系数，均有 $\neg R_3(m)$，且**每个 $H\ge2^{32}$** 都有 $R_3(mH^6)$：

> 6, 7, 13, 15, 22, 31, 38, 39, 46, 47, 58, 77, 79, 85, 101, 103, 111, 175, 196, 212, 228, 247, 327, 444, 458, 490, 606, 662, 860, 1167, 1470, 1967, 2039.

[SixRow](SixRow.lean)、[SixCheck](SixCheck.lean)：每组四行用相同 $D,l$，在 $lH\le Dv\le(l+1)H$ 取 $v=\lfloor(l+1)H/D\rfloor$（$H\ge D$）。每个二次式写成 $A H^2+B Hv+C v^2$，由两端值及混合系数判正；分别逐项比较六次齐次式全部七个系数。 `decide +kernel` 只验证有限数据，不引入额外公理。最小例 m=6 的 D=16，l=21；四个根的 $(A,B,C)$ 为 $(-5,8,-3),(11,-16,6),(-13,26,-12),(-29,38,-12)$；权 $128,32,1,1$。

重建参数：python3 -B even-six.py 60 15 0，第二次取 20 24 1 和第一次的未命中表，输出分别为 even-six.log 和 even-six-rat.log；python3 -B signed-six.py 19 生成 signed-six.log；python3 -B tiny-rows.py 验证整数换元并约小周期，python3 -B tiny-lean.py 生成 TinySix.lean。33 张与 §3 合并得到 35 个不同系数。没有从有限枚举外推出所有 m。

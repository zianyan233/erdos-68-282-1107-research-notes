# 两个四次根和两个带公共乘子的立方

## 结果（都是原四个正项、逐点于 H）

写 $R(n)=\mathrm{SumOfRPowerful}\ 3\ n$。有

* $\neg R(5)$，然而 $H>77423\cdot944^7$ 时 $R(5H^4)$。这是本线第一个把真正三次漏点提到**每一个**充分大四次幂的例子。无任何模条件；包括素数 H。见 [QuarticFive.lean](QuarticFive.lean) 的 gap_lifts。
* 更一般的显式一族：a,b 为互素的正 3-full 数，奇偶不同，$3\nmid ab$，$3b<a<(3+2\sqrt3)b$。取 $m=a^2-3b^2$，则
$$
     H>1152\cdot22\cdot16^7 m^{29}\quad\Rightarrow\quad R(mH^4).
$$
见 [HeadUniform.lean](HeadUniform.lean)。此处**不要求** m 自身不可表示，也不把本来可表示的 m 作为新漏点。证明将给出 $\gg_m H^{1/3}$ 个不同的四元组，四项均可取 $\gg_m H^4$（表示数部分为纸面结论）。

两种方案都能越过[单首项的局部边界](RotatedBarrier.md)。例如 5 本身，及第二款 $a=8^3,b=5^3$ 得到的 $m=215269=61\cdot3529$，它们都恰有一次出现的素数 $p\equiv 5\bmod8$。在第二款取 $a=x^3,b=y^3$，$y\equiv5$、$x\equiv8$ 模 $6\cdot61^2$ 且 $x/y=8/5$ 附近，可迫使 $61\parallel m$。例如 $x=8+8k\cdot6\cdot61^2,\ y=5+5k\cdot6\cdot61^2$ **不能用**（不互素），而 $x=8+8k\cdot6\cdot61^2,\ y=5+(5k+1)\cdot6\cdot61^2$ 可再要求 $k\equiv0\bmod 6\cdot61^2$：有 $8y-5x=8\cdot6\cdot61^2$，x,y 不同奇偶且 y 与 3、61 互素，故两者互素。未涵盖一般 m，尤其未涵盖一般大素数靶 n。

## 发现方式：不预定权的高低，先让节点有理

若 $c_i,x_i,t$ 满足
$$
 \sum c_i f(x_i)= \frac{2+t}{4} f'(1)+\frac{2-t}{4}f'(-1)
       \qquad(\deg f\le4),                                             \tag{1}
$$
取 $f(z)=(X+zT)^4$，就有三个四次幂和两个带 T 的立方之间的恒等式。三节点中恰一个权异号，取它为目标，记其下标为 0，置 $H=X+x_0T$。其余两个四次项必为正权。若 $0<t<2$，取 T 与 $c_0$ 同号且相对 H 充分小；如果 $t>2$ 且 $c_0>0$，取 $-1<X/T<1$ 并避开根，此时两个立方项也正。导数节点选择为 -1,1 只是平移缩放。

令 $F(z)=\prod_i(z-x_i)=z^3+A z^2+Bz+C$。右侧对 $1,z,z^2,z^3,z^4$ 的值是 $0,1,t,3,2t$。由 $F,zF$ 必须消失，得到
$$
           B=-At-3,\qquad C=t+A(t^2-3).
$$
反之取 $c_i=(x_i+t+A)/F'(x_i)$，由二次插值及除法即得 (1)。先指定一个根 x，若 $x^2-tx+t^2-3\ne0$，则
$$
 A=\frac{3x-x^3-t}{x^2-tx+t^2-3}.
$$
除去 $z-x$ 剩余二次式的判别式乘 $(x^2-tx+t^2-3)^2$，为
$$
       (4-t^2)\{3(x^2-3)^2-2tx(x^2-3)+t^2(3x^2-8)\}.                \tag{2}
$$
因此能先筛平方再定权，并不等于按四次头权的分母截断。

复现：在此目录依次执行
~~~sh
TMPDIR="$PWD" cc -std=c11 -O3 -fno-modules -Wall -Wextra mixed4.c -o mixed4
./mixed4 90 95 > mixed4.tsv
python3 -B mixed4.py mixed4.tsv
~~~
[mixed4.log](mixed4.log) 先找到 $(t,x)=(59/33,2/3)$，其余两个根是 $31/24,-19/9$，以 $31/24$ 为目标。有限搜索只负责发现，下面的正证明不靠程序排除其它参数的正确性。

## 5 的最短验算

选 $H=77423w+944v$，其中 $v,w>0$，w 在 944 以外三重。可行的理由是 $77423$ 与 944 互素，由 [QuadResidue](QuadResidue.lean) 的 split_target。展开得
$$
\begin{aligned}
  5H^4={}&3^5(118v+31w)^4+7^3\,59^5\,2^4(v+67w)^4\\
       &+5^6\,7^3 w(354v+26553w)^3+5^3\,7^4 w(354v+9543w)^3 .
\end{aligned}
$$
凡素数整除 944 都整除 354，因此 w 在模数中的素因子在两个括号里同时出现。四项均三重，严格正。$5<8$ 给原始否定。这也可直接从 (1) 取 $T=8\cdot2835w$ 得到。

## 连续有理参数：令 A=0

取 $D=a^2+3b^2,\ Y=6ab-m,\ V=6ab+m$。此时节点
$$
       x_0=2m/D,\quad x_1=Y/D,\quad x_2=-V/D
$$
和为零，两两积之和为 $-3$；首节点在 1 与 $\sqrt3$ 之间。取 $t=3x_0-x_0^3$ 即合 (1)，$0<t<2$。置
$$
 r=a-3b,\quad l=a+3b,\quad p=a+b,\quad q=a-b,\quad R=rlpq.
$$
以下 r,p 只是两个参数，**不是**原题中的阶或素数。取 $T=D z$，$H=3lq z+4ab u$，则 $H-3rp z=4ab(u+3z)$。取
$$
 K=9D R^2,\qquad z=Kw.
$$
代入 (1) 整理或直接展开（[TwoHeads.lean](TwoHeads.lean)）：
$$
\begin{aligned}
mH^4={}&2ab\,Y(lq)^3(u+3z)^4+2ab\,V(rp)^3 u^4\\
       &+3^6 a(rl)^3(pq)^5 w(lz+2bu)^3
        +3^3 b(pq)^3(rl)^5 w(2au+3qz)^3.                           \tag{3}
\end{aligned}
$$

取 $0\le j<YV$ 使 $V\mid j,\ Y\mid j+3$。用
$$
             W=4ab YV,\quad S=3lq+4abj .
$$
有 $(KS,W)=1$。具体地，$(6ab,m)=1$，故 $(6ab,YV)=1$ 且 $(Y,V)=1$。又
$$
 R+YV=32(ab)^2,\qquad D^2=R+16(ab)^2,\qquad D^2+YV=48(ab)^2.
$$
所以 R,D 都与 W 互素，9 也与 W 互素。S 模 $4ab$ 等于 $3lq$，模 V 等于 $3lq$，模 Y 等于 $3rp$，均为单位。[HeadUnits.lean](HeadUnits.lean) 只用了整数互素运算。

取
$$
      H=KS w+W i,\quad w,i>0,\qquad u=jz+YV i .
$$
w 在 W 以外三重；只需 $H>KS W^7$。于是 $V\mid u,\ Y\mid u+3z$，(3) 两头满。若素数 h 同时整除 w,W，则 $h\mid z$。若 $h\mid YV$，则 $h\mid u$；若 $h\mid2$，则两尾根自动整除；若 $h\mid a$，则第一尾权已满，第二尾根有 h；$h\mid b$ 对称。故四个正项全部合格。**无须再多加一个模数深度**。[HeadRows](HeadRows.lean)、[HeadLift](HeadLift.lean)。

由 $Y\le2m,V\le4m,2ab\le m$ 得 $D\le2m,R\le8m^2$，从而 $K\le1152m^5,W\le16m^3,S\le22m^3$，给出统一指数。

两款计数均如下。合写 $H=B w+W i$，W,B 固定正且互素，先取 $0<w_0\le W^7$ 模外三重满足 $B w_0\equiv H\bmod W$，再取 $w=w_0 h^3,\ h\equiv1\bmod W$ 使 $H/4<Bw<H/2$。这样的正整数 h 有 $\gg_{B,W} H^{1/3}$ 个，w 与 i 都在正的固定比例区间内。各项由显式式子和正性给下界，不同参数对应不同四元组：第二款由第二项先还原 u，H 式还原 z；第一款由第二项还原 $v+67w$ 再解 H。

## 形式化边界

[QuarticFive](QuarticFive.lean)、[TwoHeads](TwoHeads.lean)、[HeadUnits](HeadUnits.lean)、[HeadRows](HeadRows.lean)、[HeadLift](HeadLift.lean)、[HeadUniform](HeadUniform.lean) 在指定 4.36.0、-j1 下各自编译通过。核内证明用最终整数恒等式和清剩余引理，公理仅标准三项的子集；节点搜索与表示数量未作形式化。

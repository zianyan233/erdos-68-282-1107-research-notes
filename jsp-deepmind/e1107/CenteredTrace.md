# 整数靶 n 的非零频率投影

仍是原项数，$r\ge3$ 固定，$s=r+1$。这是接 Family 387 的另一条归约。**不含所需下界**。与 [前一项](KummerFilter.md) 相比，素数只取与 n 同阶，不用相乘，不留任何一个零频率，最后只剩射影截面的一个带符号和。以下所有取整结论均说 n 充分大，不声称给出了有效起点。

## 1　完全显式的目标

置 $P=n^{1/r}$，$A$ 为 $[0,n]$ 的全部 r-full 数（含 0），$L=|A|\asymp_r P$。$R_j(n)$ 是 A 中 j 元有序组和为 n 的个数；$R_s(n)>0$ 与原 List 命题等价，重数不需修正。设 $\mathcal D$ 为 1 以及不超过 n 且非零素数赋值都在 $[r+1,2r-1]$ 的数。令
\[
 I_d=\{u\ge1:du^r\le n\},\quad I_1\text{ 还添 }0,\quad L_d=|I_d|.
\]
这些表无重给出 A：素数赋值模 r 余 j>0 才提出 $r+j$。特别 $\sum L_d=L$，且对于 $0<c<1/r-1/(r+1)$，
\[
             \sum_{d>U} L_d\ll_r P U^{-c}\quad(U\ge1)
\]
（固定 c；由 $\sum_d d^{-1/r+c}<\infty$）。

平均符号 $\langle\cdot\rangle$ 取 $(sn,2sn]$ 内所有 $p\equiv1\bmod r$ 的素数，$\bar p=\langle p\rangle$。$e_p(z)=\exp(2\pi i z/p)$，$W_d(b)=\sum_{u\in I_d} e_p(bu)$。定义射影空间 $\mathbb P^s_{\mathbb F_p}$ 中的截面
\[
 Y_{\mathbf d,\mathbf b,v}:\qquad
 \sum_{i=1}^s d_i z_i^r=nw^r,\qquad \sum_{i=1}^s b_i z_i=vw,
\quad
 \Theta_p(\mathbf d,\mathbf b,v)=
  \frac{\#Y_{\mathbf d,\mathbf b,v}(\mathbb F_p)-(1+p+\cdots+p^{s-2})}{p}.
\]
这里只取**每个** $b_i\ne0$。不作光滑假设。消去一个坐标后，仿射锥为 s 个变量的 r 次方程，零点数模 p 为 0（展开 $1-F^{p-1}$，每项总次小于 $s(p-1)$）；故 $\Theta_p$ 是整数。三阶就是三次曲面的点数偏差。记
\[
 Z_p=p^{2-s}\sum_{\mathbf d\in\mathcal D^s}
                 \ \sum_{\mathbf b\in(\mathbb F_p^\times)^s}
          \Big(\prod_{i=1}^s W_{d_i}(b_i)\Big)
             \sum_{v\bmod p}e_p(-v)\Theta_p(\mathbf d,\mathbf b,v).
\]

**归约。** 采用 [1.tex 第 142–162 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L142-L162) 的 RH、[H1](FullCritical.md) 及其外部输入 U（这些均非本地全量重演）则
\[
                   \boxed{\quad L^s+\langle Z_p\rangle
                           =\bar p\,R_s(n)+o_r(n).\quad}                    \tag{1}
\]
因此原题逐点等价于对每个 r≥3 以及所有充分大 n 有
\[
                        \langle Z_p\rangle >-L^s+\bar p/2.              \tag{2}
\]
甚至 (1) 除 $\bar p$ 后取最近整就恢复完整计数。**仅用 RH、无需 H1** 时，(2) 仍然是充分条件，且允许右端误差有更小的量级，见 §3。不能把 Z 按绝对值估成小量当作现成结果；例如强局部偏差也进入 Z。

## 2　为什么这里只有全非零频率

在 $\mathbb F_p$ 的加法群上用不归一卷积，记
\[
 \rho_d(y)=\#\{z\bmod p: dz^r=y\},\qquad
 b_p(y)=p^{-1}\sum_{d\in\mathcal D} L_d\rho_d(y),\qquad C_p=1_A-b_p.
\]
将每个根表都减去自身均值，得到
\[
                  Z_p=p\, C_p^{*s}(n).                                  \tag{3}
\]
实际，$1_{I_d}(z)-L_d/p=p^{-1}\sum_{b\ne0} W_d(b)e_p(-bz)$。推到 $dz^r$ 后相乘，剩余仿射点按 $\sum b_i z_i=v$ 分开。射影补进的 $w=0$ 点数与 v 无关，和被扣掉的标准项一样，在 v 上消失。因 $p>sn$，$1_A^{*j}(n)=R_j(n)$ 对 $1\le j\le s$ 均严格成立。

设 $M_{j,p}=p(1_A^{*(s-j)}* b_p^{*j})(n)$，零次卷积为原点质量。展开 (3) 得
\[
             p R_s(n)=Z_p+\sum_{j=1}^{s}(-1)^{j+1}\binom{s}{j}M_{j,p}.     \tag{4}
\]
对 $j\ge3$，固定已取的 s−j 个数和 j 个 d。j 个剩余变量的方程 $\sum d_i z_i^r=t\bmod p$ 解数为 $p^{j-1}+O_r(p^{j/2})$，因每个非零加性频率的单和是至多 r−1 个非平凡 Gauss 和。$j=2,t\ne0$ 误差还可取 $O_r(\sqrt p)$：展开后在加性频率上再作一次 Gauss 和，乘积特征平凡时该和为 −1。参看 [Conrad 的有限域 Gauss、Jacobi 和](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf)。故 $M_{j,p}=L^s+O_r(L^s/\sqrt p)$，惟 $j=2,t=0$ 另论。此时解数为 $1+(p-1)\rho_d(-e)$，其中 d、e 为两系数。剩余量 t 为零模 p 就是整数零，若 $R_s(n)=0$ 则不可能。

## 3　奇异项与一次投影的算术

令 $K=\mathbb Q(\zeta_r)$。对有理数 a 设
\[
       h(a)=r/[K(\sqrt[r]a):K]\quad(a\ne0),\qquad h(0)=1 .
\]
当 $|t|\le rn,\ d\le n$ 时，一致有
\[
             \langle\rho_d(t)\rangle=h(t/d)+O_r(n^{-1/2}\log^2(2n)).
\]
因 $p\equiv1\bmod r$ 时非零的 t/d 在模 p 取 r 个根或零个根；前者等价于在循环扩张 $K(\sqrt[r]{t/d})/K$ 的次数一素点完全分裂。扩张次数有界，以整数 $t d^{r-1}$ 代替被开方数，不改扩张，其多项式判别式给出对数判别式 $O_r(\log(2n))$。按 [有效 Chebotarev 定理 2.3](https://ngtriant.github.io/notes/chebotarev.pdf#page=4) 和上述 RH，次数一的素点计数在所取素数区间的分裂比例误差是所写量级；次数更高的素点可直接去掉。零时恰为 1。

置
\[
 B_1=\sum_{\mathbf a\in A^r}\sum_{d\in\mathcal D}L_d
              (h((n-\sum a_i)/d)-1),\qquad
 B_2=R_{s-2}(n)\sum_{d,e\in\mathcal D} L_d L_e(h(-e/d)-1).
\]
二者非负，(4) 给
\[
 \bar p R_s(n)=\langle Z_p\rangle+ L^s+s B_1-\binom{s}2 B_2+
           O_r(L^s n^{-1/2}\log^2(2n)).                              \tag{5}
\]
误差为 $o(n)$。若 n 漏表则 $B_2=0$，$B_1\ge0$，故取任何固定 $0<\eta<1/2-1/r$，仅 RH 下对充分大 n 已有
\[
            \langle Z_p\rangle>-L^s+n^{1-\eta}\quad\Longrightarrow\quad R_s(n)>0.
\]
这里留 $B_1$ 的符号而不把全部非整数幂的 Kummer 度数当成 r。

$B_2=o(n)$ 是初等的：$R_{r-1}(n)=o(P^{r-2})$，从末两项即可见。固定头 r−3 项，最后两项其中一核大于 U 时至多 $O(P U^{-c})$ 种；各核固定时 $d x^r+e y^r=m$ 在第一象限严格凹，长 $O(P)$，有 $O(P^{2/3}+1)$ 个整点。按 x 递增，连续点的差向量无重复，长度 ≤T 者至多 $O(T^2)$ 个，更长者至多 $O(P/T)$ 个，取 $T=P^{1/3}$。先 n 后 U 趋于无穷即可。

## 4　一次投影的假幂总量（用 H1）

$h(t/d)>1$ 时 $t\ne0$，某素数 $\ell\mid r$ 满足 $t/d\in K^{\times\ell}$。这由循环群作用在 r 次根上即得。故在所有 $q\nmid r$ 的有理素数处 $\ell\mid v_q(t)-v_q(d)$。特别
\[
                      |t|=D v^\ell ,
\]
其中 D 在 $q\nmid r$ 处取 d 的赋值模 $\ell$ 最小非负代表，在 $q\mid r$ 处取 $0,\ldots,\ell-1$ 之一。每个 d 只有 $O_r(1)$ 个 D，且 $D\le C_r n$。不对 r 的分歧素数漏作处理。

**断言**：固定 $\ell\mid r$ 素数，正整数 $D\le C_r n$ 任取，则
\[
   \#\{\mathbf a\in A^r:0<|n-a_1-\cdots-a_r|=D v^\ell,\ v\in\mathbb Z_{>0}\}
                           =o_r(P^{r-1})                               \tag{6}
\]
一致成立。于是 $B_1=o_r(P^r)$，完成 (1)。

采用 H1 对全部正项、系数 1 的固定齐次异常式，乘上各坐标的积后记作 B。在 $B(\mathbf a)\ne0$ 的部分，逐 v 用 H1 得 $O_\epsilon(n^{1/\ell+\epsilon})$。因 $1/\ell<1-1/r$，有严格余量。

在 $B=0$ 上，有任何核 $d_i>U$ 的点数为 $O(P^{r-1} U^{-c})$：先固定此项，因这一项非零且 B 齐次，代入后仍是非零多项式；另 r−1 个位置用有限格上的次数界 $O_B(L^{r-2})$。所以只须处理**固定**一组小核 $\mathbf d$。写 $a_i=d_i u_i^r$，
\[
   V(\mathbf u)=B(d_1u_1^r,\ldots,d_ru_r^r),\quad F(\mathbf u)=\sum d_i u_i^r .
\]
V 仍为非零齐次式。分成有限个几何不可约因子。非有理定义者的整点还满足另一共轭因子，仅 $O(P^{r-2})$ 个；在 F 恒零的分支上非负解至多原点。余下每个固定的几何整有理超曲面 Y 与 $F=0$ 的交维数至多 r−2。次数、维数给出的格点界可取线性投影后用结式得出。

对充分大素数 $q\equiv1\bmod\ell$，$q\nmid nrD$，Y 在模 q 下仍几何整，[Lang–Weil](https://pro.univ-lille.fr/fileadmin/user_upload/pages_pros/pierre_debes/A66-BDN6LangWeil.pdf) 给
$\#Y(\mathbb F_q)=q^{r-1}+O_Y(q^{r-3/2})$。其中 F 为零的点 $O_{Y,\mathbf d}(q^{r-2})$。在其余的每一条射线上，从任一点 u 出发，允许的 $\lambda\in\mathbb F_q^\times$ 满足
\[
                n-\lambda^r F(\mathbf u)=\pm D v^\ell .
\]
两个符号要**分别计数**，在整个 CRT 后才相加。对单个固定符号，允许比例至多 $1/\ell+O_r(q^{-1/2})$。对非平凡 $\ell$ 阶特征 $\chi$，$\sum_{\lambda\ne0}\chi(n-\lambda^r A_0)=O_r(\sqrt q)$：按 $\lambda^r$ 分组，展开单位群上阶整除 r 的至多 r 个特征，因 $A_0 n\ne0$，分别是 Jacobi 和。剩余量为零的 $\lambda$ 另加至多 r 个。沿射线加总，给出满足条件的剩余类数至多 $(3/4)q^{r-1}$。

取任意固定 k，在 $[(\log n)^3,2(\log n)^3]$ 选 k 个这样的不同素数。由固定进程素数定理，避开 $nrD$ 的 $O_r(\log n)$ 个素因子及有限坏素数后有余。积 M 是 $n^{o(1)}$。这里要用到**每个剩余类中仍有一个方程**：固定模 M 的向量，换元 $\mathbf u=\mathbf a+M\mathbf z$，Y 的方程仍非零，故每类上至多 $O_Y((1+P/M)^{r-1})$ 个整点，不是 r 次方。CRT 后上界为 $O_Y((3/4)^k P^{r-1})$，常数与 k 无关。先让 n 再让 k 趋于无穷，最后放开 U，证明 (6)。

## 5　可重演检查与实际缺口

- python3 -B projective-check.py：[枚举](projective-check.py)小 p 的全部仿射点、无穷远点和全非零频率截面，累积 $\zeta_p$ 的整系数多项式，消去 $1+\cdots+\zeta_p^{p-1}$ 后核对 (3)。[日志](projective-check.log) 中两组 9072 个三次截面及 5120 个四次截面逐项检查了整除。
- python3 -B centered-traces.py：[程序](centered-traces.py) 独立构造 $U=p C_p$，平移到非负后用大整数位块卷积；$\sum U=0$，平移常数 m 后第 s 卷积只须扣去 $m^s p^{s-1}$。整系数运算到最后输出时才转实数。默认 [各取至多 12 个素数](centered-traces.log)，不可用作全平均。重做 [完整区间抽查](centered-all.log)：
  
      python3 -B - <<'PY'
      import runpy
      check=runpy.run_path('centered-traces.py')['check']
      for n,r in [(101,4),(251,5),(487,3),(991,3),(2039,3),(2053,3)]:check(n,r,0)
      PY

  三阶 n=2039 的 433 个素数给 $\langle Z_p\rangle/L^4=-0.9990647$，代入 (1) 左端除 $\bar p$ 为 0.041002，直接计数 0。n=2053 的 435 个素数给 171.383424，直接计数 172。五阶 n=251 直接计数为 0，投影却有 1.981101。说明不能把充分大归约的取整当作无门槛恒等式。
- 尚未证明 (2)。例如只保留有限组核与 r=3 的好截面，逐点数误差小并不能直接推出有利符号；$b_i$ 每个可有约 $p/P$ 个频率使 $|W_{d_i}|$ 与本身长度相当，v 还有 p 个位置。只对**固定**截面看素数上的 Frobenius 迹均值，或把 (4) 的低阶项估得更准，都没有处理这项联合平均。

# R7. 原 r+1 项在每条短等差串上的表示；另有尾根互素要求

**研究证明稿。** 外部输入同 [T](Tubes.md)：采用 Davidson–Wooley v2 的纯幂估计 (K) 与其引理 4.1 的推论 (I1)。不需要 [R6](Radical.md) 另用的 (V)，也不用 [H](FullCritical.md) 的多核推广。这里的结论是原项数的**局部密度一**，而非全称逐点下界。

## 定理与参数
r≥3、ε₀>0 固定，P=X^{1/r}。任意整数 a、q≥1（a 可平移至首点前），任意 Y 满足
\[
      P^{r-1+\varepsilon_0}\le Y,\qquad
      a+qj\in[X/2,X]\quad(1\le j\le Y).
\]
则存在 δ>0，仅依 r,ε₀，使除 O(Y P^{-δ}) 个 j 外，
\[
      a+qj=\sum_{i=1}^r c_i x_i^r+t^r,
      \qquad x_i,t\asymp P,\qquad (t,2q)=1 .\tag{R7}
\]
长根系数 c_i 是预定的正 r-full 数，r=4 时只须在两个固定型中按右端模 16 选一个。r=3 时**四个均为正立方**。有 ≫_ζ P^{1−ζ} 个有序表示（任意固定 ζ>0）。所以最大连续漏块为 O_ε(X^{1−1/r+ε})，这里更重要的是每段中漏点有统一的比例节省，还包括不连续的等差串、尾根互素与长根条件；对仅求有一个近点，贪心另有更好的短距界。

Y 取整数即可。qY≤X（X 大时），q≤P^{1−ε₀}。以下 ε 可任意缩小，所有隐常数可依预先固定的参数。

## 1. 系数与真主弧

r=3 时 c_i=1。每个 p 都能先选一单位尾根 t，使长三立方在 n−t³ 上有原始解：p=3 按 [Triple.lean](Triple.lean) 取 t=±1 中合适的一个，不会同时让 n−1、n+1 落在 4,5 mod 9；p≠3 无限制。r=4 时按 [QuarticPair.lean](QuarticPair.lean) 选择 c=(1,1,3⁵,b⁵)，b=5 或 11，选择只依 n−1 mod 16，各 p 取 t=1。其证明及单位根见 [QuarticCore](QuarticCore.lean)、[QuarticOdd](QuarticOdd.lean)，2 处直接核到模 32。r≥5 取 [R5 §1](HostileTail.md) 的固定型，也可令 t=1。分别处理有限多类，计算均方时可将每类放宽到全段。

r 个长根取 [T](Tubes.md) 的 𝓕=F f₂…f_r（含首根固定分解），尾根取
\[
                   g(\alpha)=\sum_{(t,2q)=1} w(t/P)e(t^r\alpha)
\]
其中 w 固定非负光滑紧支撑于正半轴。选择所有权，使各项在 n/(r+1) 附近均能在固定比例小邻域里变化。实奇异积分 ≍P。真主弧为分母 l≤U=P^τ、|β|≤U/X。可先固定足够小的管宽指数 γ<ε₀/4 及管模数上界 P^{2r+2}，按 T 选各参数，最后 τ 足够小，5τ<1。

记 Q=rad(2q)，ρ=φ(Q)/Q≫_ε P^{-ε}。尾根用容斥并逐同余类用一阶求和公式：
\[
 g(u/l+\beta)=\rho V(\beta)T_Q(l,u)+O_\epsilon(P^\epsilon U^2),\qquad
 T_Q(l,u)=\rho^{-1}\sum_{d|Q}\frac{\mu(d)}d T_1(l,ud^r).
\]
这里 V=∫w(t/P)e(βt^r)dt，T₁ 为完整和的均值；每个 d 的求和误差 ≪l(1+X|β|)，只用到 Q 的除数界。T_Q 也等于模 l 均匀取尾根、条件为和 (Q,l) 互素时的完整均值（模 lQ 直接容斥）。所以 CRT 成立。对 p∤r，若 p|Q，单位和在 p 处为 O_r(p^{-1/2})，p^j 在 j≥2 时为零；p∤Q 时照常。有限坏素数逐层递降（单位和在 j≥2v_p(r)+2 时也为零）。由此 [P §4](Mellin.md) 的完整系数估计一致有效：
\[
 \sum_l l^h|A_Q(l,n)|\ll_\epsilon n^\epsilon,
                 \quad\mathfrak S_Q(n)=\sum_l A_Q(l,n)\gg_\epsilon n^{-\epsilon}
\]
对某 h>0。具体说，素数层单位和的乘法特征展开仍仅有限项，各系数 O(p^{-1/2})；常数项至多 O(1/p)。对分子用 Gauss 和，给 |A_Q(p,n)|≪p^{-r/2}+p^{−(r−1)/2}1_{p|n}。高次幂处若尾根限制为单位，和消失，若无限制则与 P 文相同。大 p 下界据此（高层递降只在 p|n 处有贡献），小 p 用开始的单位尾根类和长项原始解；乘积根的辅助因子先取单位。有限坏 p 的下界不依 Q，因为各 p 只有两种限制。将 g 及长根的 Poisson 主项代入，求和误差共 O(P^{5τ+ε})，补全实积分和级数误差 O(P^{1+ε}U^{-h})。真主弧的每个允许系数下界因而为 ≫_ζ P^{1−ζ}（ζ 任意小）。

## 2. 辅弧二次型

记 A=𝟙_{辅弧}𝓕，dλ=P^{-r}|A(α)|²dα，为 T 的质量。取偶非负光滑紧支撑函数 W，W≥1 于 [−1,1] 且实 Fourier 变换非负；可用光滑非负实函数与其翻转的卷积并放大。令
\[
             D_Y(s)=\sum_{j\in\mathbb Z} W(j/Y)e(js)\ge0
\]
（Poisson）。令 E(m)=∫A(α)g(α)e(−mα)dα。按 j 展开再对称 Schwarz：
\[
 \begin{aligned}
 \sum_{1\le j\le Y}|E(a+qj)|^2
 &\le\iint|A(\alpha)g(\alpha)A(\beta)g(\beta)|D_Y(q(\alpha-\beta))\,d\alpha d\beta\\
 &\le P^r\int B(\alpha)d\lambda(\alpha),\qquad
 B(\alpha)=\int|g(\beta)|^2D_Y(q(\alpha-\beta))\,d\beta .
 \end{aligned}\tag{1}
\]
第二行配对为 |A(α)g(β)| 与 |A(β)g(α)|，不能同点配对。展开内层得到
\[
 B(\alpha)=\sum_{\substack{x^r\equiv y^r\pmod q\\(xy,2q)=1}}
       w(x/P)w(y/P)e((x^r-y^r)\alpha)
           W\big((x^r-y^r)/(qY)\big).\tag{2}
\]

## 3. 先局部分块，再分离权

R=qY/P^{r−1}，V=R/q≥P^{ε₀}。由正半轴支撑和 W 的紧支撑，(2) 只含 |x−y|≤C R 的项。把根区间分成长度 R 的块，有 O(P/R) 块，每个只与 O(1) 个块相配。在各块内再按 2q 划分单位剩余类。每一 x 类只对应 O_ε(P^ε) 个 y 类：单位群的 r 次根核在每个奇素数幂至多 r，在二次幂至多 2r，最后由 q 提到 2q 至多再乘 2。若不限制单位，这里会有奇异纤维。

对每对可能块、每对可能类，以 Fourier 反演
\[
 W((x^r-y^r)/(qY))=\int_\mathbb R\widehat W(u)e(u(x^r-y^r)/(qY))du.
\]
**只对整个可能块对**这样替换，块内不再另设 |x−y| 截断。分离出长度 O(V) 的两个根进程和，均形如
\[
             H(\xi)=\sum_{t\in I,\ t\equiv b\ (2q)}
                        w(t/P)e(t^r\xi),\qquad \xi=\alpha+u/(qY).
\]
对所有实平移 v 一致有
\[
                   \int |H(\alpha+v)|^2d\lambda(\alpha)
                            \ll V^2 P^{-\eta'}.\tag{3}
\]
事实上对进程参数，多项式首项是 (2q)^r(α+v)。对任意小 ν>0，除非存在 1≤l≤P^ν 使
\[
              \|l(2q)^r(\alpha+v)\|\le P^\nu/V^r,
\]
进程和由 Dirichlet 逼近及 Weyl 省一个固定幂。权由分部求和处理；短于 VP^{-ν/(2r)} 的前缀直接平凡估计，其余同用分母在 P^ν 到 V^r P^{-ν} 间的逼近。例外管按 (T) 每个 λ 质量 ≪P^{-η}，因幂宽足够小、管模数 ≤P^{2r+2} 且允许任意中心。最后 ν<min(η/4,ε₀/4)，全圆 λ≪P^ε，得到 (3)。

由 Schwarz、∫|Ŵ|<∞ 及块对和类对数，
\[
          \int B\,d\lambda\ll_\epsilon(P/R)q P^\epsilon V^2 P^{-\eta'}
                      =YP^{2-r-\eta'+\epsilon}.
\]
所以 (1) 右端 ≪YP^{2−η'+ε}。与 §1 逐点主弧比较，取 ζ≪η'，得 (R7)。因子权重数为 P^{o(1)}，保留主项一半即可得到有序表示下界。

## 4. 复核边界

* 关键尺度是 Y/P^{r−1}，与 q 无关。不要求 qY≍X，也不默认进程填满整个二进区间。
* 对角 x=y 的量级 P，对 Y≪P^{r−1} 时单独这一步不再给足够节省；不能把进程长度的下界删去。
* 不能从此推出任一固定整数可表示，也不能把模 q 两根相差一个 r 次单位根当作它们相等。

# G. 全 r 的真实整数例外集、全项平均渐近与逐点 2r+1 上界

**状态**：证明稿，依赖文末外部纯幂均值输入，不是原题全解。这里 r≥3 固定。所说 2r+1 只是一条上界，非把原题的 r+1 改成 2r+1。r=2 不在本稿讨论范围。

取 s=r+1，P=X^{1/r}，σ=2^{1−r}，a=1/4，b=aσ/(σ+1/(2s))，δ=b/(rs)。记 R_s(n) 为所有有序 s 元正 r-full 表示数，允许重复。则
1. [固定型 B](FixedForms.md) 仅用 s 项，在 [1,X] 漏掉至多 O_{r,ε}(X^{1−2aσ/r+ε}) 个 n。因而**原题**的例外也满足此界。
2. 在 B 后再加 r 个纯 r 次幂，对每个充分大的 n 都可取正变量表示。因此每个充分大的 n 都是至多 **2r+1** 个 r-full 之和，包括 r 是二的幂的情形。
3. 对全体表示（非仅固定型），有 𝔖(n)≥c_r>0 且
\[
 \sum_{1\le n\le X}\left| R_s(n)-\Gamma(1+1/r)^r n^{1/r}\mathfrak S(n)\right|\ll_{r,\epsilon} P^{r+1-\delta+\epsilon}.\tag{G}
\]
允许零的有序 s 元组对总误差只多 O_r(P^r)。这是平均绝对误差的幂节省；不能从此推出逐个 n 有解。

## 1. 多核奇异级数的控制
正 r-full 数唯一写为 d x^r，x≥1，
\[
 d\in\mathcal D=\left\{ \prod_{j=1}^{r-1} b_j^{r+j}: b_j\ge1,\ \prod b_j\ \text{无平方因子}\right\}.
\]
逐素数取指数模 r，余 j>0 时先扣除 r+j 即证。因子 x 可与 d 有公因子。对 t>1/(r+1)，Σ_{d∈𝒟}d^{-t}<∞。e(z)=exp(2πiz)，令
\[
 T(q,u)=q^{-1}\sum_{x\bmod q}e(ux^r/q),\quad
 A_{\bf d}(q,n)=\sum_{u\bmod q}^{*}e(-un/q)\prod_{i=1}^s T(q,u d_i),\quad D=\prod_i d_i.
\]
星号表示既约类，q=1 时取唯一类。定义
\[
 J_{t,h}(n)=\sum_{\mathbf d\in\mathcal D^s}D^{-t}\sum_{q\ge1}q^h |A_{\bf d}(q,n)|,\qquad
 \mathfrak S(n)=\sum_{\mathbf d\in\mathcal D^s}D^{-1/r}\sum_{q\ge1} A_{\bf d}(q,n).
\]
若 1/(r+1)<t≤1/r、0≤h<st−1，则对 n≥1
\[
 J_{t,h}(n)\ll_{r,t,h,\epsilon}n^\epsilon,\qquad
 \sum_{n\le X} J_{t,h}(n)^k\ll_{r,t,h,k}X\quad(k\ge1\text{ 固定}).
\]
**证明**。先固定 d，用 CRT 得 A 对 q 乘法；取独立于各 p-单位部分的上界后，再对 d 的各 p-阶求和。没有假定核平均后的 T 可乘。
* p∤r，ν=1 时，若 p∤d_i，T(p,ud_i) 是至多 r−1 项非平凡乘法特征之线性组合，每系数模 p^{-1/2}；p|d_i 时为常数 1。展开后 u 的内和为 Gauss 和、−1、0 或 p−1，绝对值 ≤√p+p·1_{p|n}。在 p 处 d_i 阶为 e∈{0,r+1,…,2r−1}，e>0 的总权 O_r(p^{-st})。计入 p^h，ν=1 的上界为 O_r(p^{-r/2+h}+p^{-(r−1)/2+h}1_{p|n})。
* p∤r，ν≥2。对单位系数，单位 x 部分按 x→x+p^{ν−1} 分组为零，非单位部分给 p^{-1}T(p^{max(ν−r,0)},ud_i)。故 |T|≪_r p^{-ν/r}，且对单位 u 只依赖 u mod p。含 p^e 的系数先去掉该因子，相应模数降到 p^{max(ν−e,0)}。u 和于是除非 p^{ν−1}|n 为零，且每坐标加权花费
\[
 \sum_e p^{-et}p^{-\max(\nu-e,0)/r}\ll_r p^{-\nu t}.
\]
故 ν≥2 共 O_{r,t,h}(p^{-2(st−1−h)}1_{p|n})。
* p|r 有限多个，令 λ=v_p(r)。当 ν>max(r,2λ+2) 时单位部分同样由平移 p^{ν−λ−1} 消去，以后递降。故单位系数仍有 O_r(p^{-ν/r})，小 ν 吸收到常数，不用 n 整除条件也收敛。
* ν=0 的因子为 1+O_r(p^{-st})。相乘给 J≪C∏_{p|n}(1+C p^{-η})，其中 η>0，因 r/2−h>1。大素数逐个用 p^ε 控制得第一界；k 次幂展开成平方自由除数和并平均，用 ∏_p(1+O(p^{-1−η})) 得第二界。

对固定 d，∑_q A_{\bf d}(q,n) 非负：它是各 p 的极限局部密度之积，前 ν 阶局部和等于模 p^ν 解数除以 p^{ν(s−1)}，由加性正交直接得。若 B 的系数 c_i=d_i z_i^r，按 x_i→z_i x_i 把 B 的解送到 d 型，每个像至多 ∏z_i 个原像。由 C 的统一下界，d 型的归一化解数对所有模数有统一正下界。让模数逐一纳入所有素数幂，即得 𝔖(n)≥c_r>0。对固定 c 也有 Σ_q q^h|A_c(q,n)|≪_{c,h,ε}n^ε，h<1/r，有限个 c_i 的坏素数单独处理即可。

## 2. 公共弧与固定系数
对 Q=P^a，取模一圆上互不相交的弧 q≤Q、(u,q)=1、|qα−u|≤Q/P^r，补集记 𝔪。令
\[
 f_d(\alpha)=\sum_{1\le x\le P_d}e(\alpha d x^r),\qquad P_d=P d^{-1/r},\qquad V(\beta)=\int_0^P e(\beta x^r)\,dx.
\]
区分 f 的下标指系数而非长度。主弧上 β=α−u/q，逐余类用积分逼近，误差由总变差给出：
\[
 f_d(\alpha)=d^{-1/r}T(q,ud)V(\beta)+O(q(1+|\beta|P^r))=d^{-1/r}T(q,ud)V(\beta)+O(Q).
\]
有 |V(β)|≪_r P(1+P^r|β|)^{-1/r}（一次分部积分）。弧测度总和 O(Q²/P^r)。故固定 m≥s 个正系数的主弧替换总误差 O_m(P^{m−1−r}Q³)。当 m=s，延长 β 至全线和 q 至无穷，对该型误差至多
\[
 C_r P D^{-1/r}Q^{-h}\sum_{q\ge1}q^h |A_{\bf d}(q,n)|,\qquad h=1/(2r).
\]
这里 β 尾为 O(P(q/Q)^{1/r})，先对 u 求和再估。全线积分为 Γ(1+1/r)^m n^{m/r−1}/Γ(m/r)（0<n≤P^r，代 t=x^r，用卷积与 Dirichlet 积分；被积函数绝对可积）。若 m=2r+1 且系数固定，由上述素数幂估计及 CRT，|T(q,ud)|≪_{r,d,ε}q^{-1/r+ε}，故 ∑q^h|A(q,n)|≪_{r,\mathbf d}1，可同样延长。B 增添 r 项后，固定新增变量任意余类再套 C，仍有一致下界。

在 𝔪 上，d≤Q，用 Dirichlet 逼近 dα，分母 v≤⌈P^r/Q⌉ 且 |v dα−w|≤Q/P^r；既约后必 v>Q/d，否则 α 属主弧。Weyl 不等式给
\[
 \sup_{\mathfrak m}|f_d|\ll_{r,\epsilon}P_d^{1+\epsilon}(Q/d)^{-\sigma}.
\]
因 v/P_d^r≪d/Q，1/P_d≪d/Q，此界一致。纯幂 K* 加周期性给 ∫|f_d|^{2r}≪_{r,ε}P_d^{r+ε}。于是
* 固定 m=2r+1 型，次弧取一因子上确界，其余 2r 个由 Hölder，积分 O(P^{r+1−aσ+ε})。对 X/2≤n≤X，主项 ≫ P^{r+1}。逐点得第 2 条。
* 对 B 的 m=s 型，次弧系数误差的平方和由 Bessel 与 Hölder，取两个上确界，得 O(P^{r+2−2aσ+ε})。同区间的主弧有 ≥cP 正下界，故仅 O(P^{r−2aσ+ε}) 个例外；二进相加得第 1 条。

## 3. 全部系数的平均误差
取 Y=P^b，保留 **D≤Y**（不是逐项截断）。D>Y 的实际表示对 n≤X 的总贡献 ≤P^s∑_{D>Y}D^{-1/r}≪P^sY^{-1/(rs)+ε}，奇异级数尾同理用 J_{1/s+ε,0} 的均值。保留项数 ≪Y^{1/s+ε}。主弧替换总误差 ≪P^r Q³ Y^{1/s+ε}；延长总误差 ≪P^{s}Q^{-h}（第 1 节）。
 
在次弧，单一 d 的 2s 次积分 ≪ P_d^{r+2+ε}P^{-2(a−b)σ}。Hölder 给每个乘积的 L² 范数
\[
 \left\|\prod_i f_{d_i}\right\|_{L^2(\mathfrak m)}
 \ll P^{(r+2)/2-(a-b)\sigma+\epsilon} D^{-(r+2)/(2rs)} .
\]
相加，Bessel 后乘 √X 得所求 L¹ 误差至多
\[
 P^{s-(a-b)\sigma+\epsilon}Y^{(r-2)/(2rs)+\epsilon}.
\]
选择 b 正使 (a−b)σ−b(r−2)/(2rs)=b/(rs)=δ；且 3a+b/s+δ<1，ah>δ。得 (G)。这里隐常数依赖 r、ε，因外部输入无效，不能与实验区间拼接为无例外结论。

## 文献依赖及边界
核心输入是 [Davidson–Wooley，《Bombieri–Lang, Hypothesis K*, and Waring’s problem》v2，定理 1.2](https://hexagonmath.org/pdf/2612.01182v2#page=1)：k≥3 的纯幂 2k 次矩 ≪_{k,d} P^{k+2/d}，取任意大固定 d。该版引用 2026 年 12 月新公开的 [Vojta 与强 Bombieri–Lang 稿件](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/README.md) 的定理 C（[外部核验信息](https://math.mit.edu/~drew/vojta/)）；本专线未复演，以上结论明确以该纯幂均值为外部输入。并未用每个 n 的 k 个 k 次幂表示数 ≪ n^ε 这一错误命题。对 r 非二的幂，纯幂 2r+1 已见同文推论；**此处的增量是给 r 为二的幂时也达到同一 r-full 界、全部 r 的 s 元固定型和完整核级数的平均式**，未断言未被其他人做过。

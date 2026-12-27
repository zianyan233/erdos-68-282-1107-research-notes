# AA. 立方峰的合模返回与四项例外：超过 5/6 的一条路线

**研究证明稿，未解决 1107。** 这里 r=3。核心的峰返回估计 (§§1–4) 不用几何输入。均方应用 (§§5–6) 用 [Davidson–Wooley v2, Theorem 1.2](https://hexagonmath.org/pdf/2612.01182v2#page=1) 的纯幂六次矩 (K)，该外部预印本采用弱 Bombieri–Lang，本地未重放外部大证明。不声称优先权。补注：完整三次和的估计参见 [Heath-Brown, *Bounds for the cubic Weyl sum*, §2](https://www.mathnet.ru/links/a07f05b8612195bbbc9b4d50035d5980/znsl3821.pdf#page=5)，这里给出所需的较弱版论证。

## 1. 记号和命题

\(e(t)=\exp(2\pi i t)\)，\(\|\cdot\|\) 为到整数距离。给充分大的实数 P，置
\[
  D=P^{1/7},\qquad H=P/D^3=D^4,\qquad Q=P/D=D^6,\quad
  \mathcal D=\{p\in(D,2D]:p\text{ 素且 }p\equiv2\bmod 3\}.
\]
取固定非负光滑权 \(w\in C_c^\infty((0,\infty))\)。写
\[
 f(\alpha)=\sum_x w(x/P)e(\alpha x^3),\quad
 \mathcal R(\alpha)=\min_{q\in\mathbb N_{>0}}(q+P^3\|q\alpha\|).
\]
设 \(a=29/20\)，\(B_V=\{\alpha\in\mathbb T:|f(\alpha)|\ge V,\ \mathcal R(\alpha)\ge P^a\}\)。

**AA1（返回）**：\(V\ge P^{3/4-1/84}\) 时，
\[
 M_V(\beta)=\sum_{p\in\mathcal D}\sum_{0\le j<p^3}
       {\bf1}_{B_V}((\beta+j)/p^3)
 \ll_\epsilon V^{-2} P^{3/2+\epsilon}D^{1/2} \quad(\beta\in\mathbb T).
 \tag{1}
\]
例如 \(V=P^{3/4}\) 时只需 \(D^{1/2}P^\epsilon\)，不是 D 或更大。和式计入同分母不同张的重数。

**AA2（应用）**：\(X=P^3\)，除至多
\[
                   O_\epsilon(X^{52/63+\epsilon})\tag{2}
\]
个 \(X/2\le n\le X\) 外，均有 \(\gg P/\log P\) 个不同的有序正根表示
\[
 n=x_1^3+x_2^3+x_3^3+(py)^3,\quad x_i\asymp P,\quad
 p\in\mathcal D,\quad y\asymp Q .
\]
按二进段加和，原 3-full 四项的例外也不超过这个量；\(52/63=5/6-1/126\)。这个指数改进只对照本目录 [I](Mini.md)，不表示四立方已逐点解决。

## 2. 排除非极深辅弧；逆三次和

对任意 \(q\ge1,(b,q)=1\)，记
\[
 S(q,b,k)=\sum_{x\bmod q}e((b x^3+kx)/q),\qquad T(q,b)=S(q,b,0)/q .
\]
有
\[
 |T(q,b)|\ll_\epsilon q^{-1/3+\epsilon},\qquad
 |S(q,b,k)|\ll_\epsilon q^{1/2+\epsilon}(q,k)^{1/2} .\tag{3}
\]
第一式见 [G](GeneralMean.md) 的素幂分组。第二式由 CRT 只证 \(q=p^m\)，允许绝对常数；\(m=1\) 用素域 Weil 界（2、3 直接估）。\(m=2s\) 时写 \(x=u+p^sv\)，\(0\le u<p^s\)；v 和除非 \(3bu^2+k\equiv0\bmod p^s\) 为零。二次同余根数 \(\ll(p^s,k)^{1/2}\)（按阶剥离公因子，3 特殊时先除 3；单位平方根最多 4 个）。若 \(m=2s+1\ge3\)，v 先按模 p 分组，仍需同样的同余，每个 u 至多 \(p^s\) 乘一个二次 Gauss 和。对 2、3 直接用 p；其余 p 在 \(p\nmid u\) 时用 \(\sqrt p\)。若 \(p\mid u\)，则必须 \(p^{s+1}\mid 3bu^2+k\)，此种 u 模 \(p^s\) 的数目 \(\ll(p^{s+1},k)^{1/2}/p\)，因它的 p 个提升均为根；每项至多 \(p^{s+1}\)，仍够。乘法的常数吸入 \(q^\epsilon\)。

若 \(\alpha=b/q+\theta\)，记 \(L=1+P^3|\theta|\)。Poisson 求和得
\[
 |f(\alpha)|\ll_{\epsilon,A}Pq^{-1/3+\epsilon}L^{-A}+
                         P^\epsilon(qL)^{1/2} \qquad(qL\le 2P^{3/2}).\tag{4}
\]
零次项因 w 离开 0 可任意次分部积分。非零次为
\(Pq^{-1} S(q,b,k)\int w(t)e(\theta P^3 t^3-kPt/q)dt\) 求和。积分为 \(O(L^{-1/2})\)（二阶导数法，L 有界时直接估）；当 \(|k|P/q\ge C_wL\) 时为 \(O_A((|k|P/q)^{-A})\)。用
\(\sum_{1\le |k|\le K}(q,k)^{1/2}\ll_\epsilon K q^\epsilon\)
及二进求和，得 (4)，也覆盖 \(qL/P<1\) 的情况。

特别，当 \(\mathcal R(\alpha)>P^{99/100}\) 时，有
\[
 |f(\alpha)|\ll P^{3/4+\epsilon},\qquad
 |f(\alpha)|\ge P^{3/4-1/84}\ \Longrightarrow\
 \mathcal R(\alpha)\ge P^a .\tag{5}
\]
事实上若 \(\mathcal R\le P^a\)，对取到最小值的既约分数用 (4)，上界为
\(O_\epsilon(P^\epsilon(P^{1-0.99/3}+P^{29/40}))\)，严格低于阈值。在 \(\mathcal R>P^a\) 时由 Dirichlet 取 \(q\le P^2\)、\(\|q\alpha\|\le O(P^{-2})\)，必 \(q>P\)，由经典 Weyl 得第一界。

另需任意固定 \(W\in C_c^\infty(\mathbb R)\)，不要求避开 0。设
\(S_H(\xi)=\sum_{l}W(l/H)e(\xi l^3)\)。对 \(1\le Y\le D=H^{1/4}\)，
\[
 |S_H(\xi)|>P^\epsilon H/Y
 \ \Longrightarrow\ \exists q\ge1:\quad
                   q+H^3\|q\xi\|\ll Y^3 .\tag{6}
\]
证明时可减小 ε。由 Dirichlet 取 \(q\le P^\epsilon H^3/Y^4\)、\(\|q\xi\|\ll P^{-\epsilon}Y^4/H^3\)，约分。若 \(q>P^{-\epsilon}Y^4\)，三次 Weyl 界 \(H^{1+o(1)}(1/q+1/H+q/H^3)^{1/4}\) 已矛盾。故 \(q+H^3\|q\xi\|\ll P^{-\epsilon} H\)，短尺度 Poisson 只有零频率及任意幂小的误差。零频率用 (3) 第一式与三阶导数法（含 0），上界 \(\ll_\epsilon H P^{\epsilon/2}(q+H^3\|q\xi\|)^{-1/3}\)，得 (6)。

## 3. 两个二次矩

若 \(M_V(\beta)>0\)，则有一个 \(p_0\in\mathcal D\) 和 \(\alpha_0\in B_V\) 使 \(\beta=p_0^3\alpha_0\bmod 1\)。以下固定这样的 β；于是对一切 \(t\ne0\) 整数，
\[
          (2D)^3 |t|+P^3\|t\beta\|\ \ge\ P^a .\tag{7}
\]

**二次和矩。** 对固定常数 C，任意实数 u，
\[
 \sum_{1\le l\le CH}
    \left|\sum_{|z|\le CP}e(3\beta l z^2/4+uz)\right|^2
                  \ll_\epsilon HP^{1+\epsilon} .\tag{8}
\]
展开 z 的差 h 后只需在对角 \(O(HP)\) 外估
\(\sum_{1\le l\ll H,\,1\le h\ll P}\min(P,\|3\beta l h/2\|^{-1})\)。
对 \(3\beta/2\) 作 Dirichlet，既约分母 \(q\le HP\)，误差 \(\|3q\beta/2\|\ll1/(HP)\)。由 (7) 取 \(t=3q\)，第二项至多 \(O(P^2/H)=O(P^{10/7})=o(P^a)\)，故 \(q\gg P^a/D^3\gg P\)。按 lh 合并用除数界，分长度 q 的小块用间距，至多
\(\ll P^\epsilon(1+HP/q)(P+q)\ll HP^{1+\epsilon}\)。
也可用 \(3\beta\) 代替 \(3\beta/2\)，只损常数。

**六次相位矩。** 令 \(|b_m|\le1\) 为 \(D<m\le2D\) 中任意复权。则
\[
 \sum_{1\le l\le CH}
    \left|\sum_{D<m\le2D}b_m e(\beta m^6 l^3/4)\right|^2
      \ll_\epsilon HD P^\epsilon .\tag{9}
\]
把 l 扩为带非负光滑权 \(W(l/H)\) 的全体整数，在 [0,C] 上 W≥1。展开后对角至多 \(O(HD)\)。余项取 \(k=m^6-m'^6\ne0\)，用 (6) 数高值。每个高于 \(P^\epsilon H/Y\) 的点给
\[
      0<|t|=|kq|\ll D^6Y^3,\qquad
            \|t\beta\|\ll Y^3/H^3 .
\]
已吸收 4。每个非零 t 仅来自 \(O_\epsilon(P^\epsilon)\) 对 \((m,m')\)，因为 \(k\mid t,\ m-m'\mid k\)，定差后严格单调。

格 \((t,t\beta-j),\ t,j\in\mathbb Z\) 在上述边长矩形内的点数
\[
 \ll 1+D^6 Y^6/H^3 + D^9 Y^3/P^a \ll DY .\tag{10}
\]
确实，若有两个独立格点，按两边缩放到固定盒，格点数为面积的常数倍以内（用连续极小值；或把盒内格点三角剖分，每个非退化三角形面积至少原格行列式的一半）。若所有点共线，按 (7) 数原始向量的倍数，因
\(D^3 D^6Y^3+P^3Y^3/H^3=2D^9Y^3\)
即得末项。竖直线只有原点。最后一界用 \(Y\le D,\ H=D^4,\ P^a=D^{10.15}\)。
先取 \(Y=D\) 删去全部低值，再对余下按 Y 的二次幂分层，(10) 乘 \(O(P^\epsilon H/Y)\)，得到 (9)，任意小幂可重选。

## 4. 合模时保留的相位

在 \((\beta+j)/p^3\) 处，f 中 \(p\mid x\) 的部分为
\(\sum_y w(py/P)e(\beta y^3)\)。对 β 取分母 \(q\le Q^2,\ \|q\beta\|\ll Q^{-2}\)，由 (7) 有 \(q\gg P^a/D^3>Q\)（因 \(P^3 Q^{-2}=P^{9/7}\)）。于是这一部分 \(\ll_\epsilon Q^{3/4}P^\epsilon=o(V)\)，在所有张上相同。
计 \(M_V\) 时只须数单位部分模 ≥V/2 的张。平方后对 j 正交，因 \(p\equiv2\bmod3\) 时单位上的立方为模 \(p^3\) 的双射，故
\[
 \frac14 V^2 M_V(\beta)
 \le \sum_{D<m\le2D}m^3
   \sum_{x\equiv y\bmod m^3}
     w(x/P)w(y/P)e(\beta(x^3-y^3)/m^3). \tag{11}
\]
两次放宽的理由：每个余类的内和为绝对值平方，故可加回非单位的**相同余类**，再加上素数以外的 m。没有断言非单位上立方单射。

对角为 \(O(D^4P)=O(D^{1/2}P^{3/2})\)。非对角用共轭只须计正差，令 \(x-y=m^3l,\ z=x+y\)，则
\[
 z\equiv m^3l\bmod2,\qquad
 \frac{x^3-y^3}{m^3}=\frac{3lz^2+m^6l^3}{4}.\tag{12}
\]
这是关键：二次和不随 m 变，但必须保留另一个相位。权
\[
    (m/D)^3 w((z/P+(m/D)^3l/H)/2)
               w((z/P-(m/D)^3l/H)/2)
\]
在 \(|z|\le CP,\ 1\le l\le CH,\ 1<m/D\le2\) 上可作有界 \(\ell^1\) 成本的三元分离（扩大盒后光滑截断、周期化、绝对收敛 Fourier 级数）。奇偶条件分成有限个 z、m、l 的奇偶组合；z 的奇偶限制可由线性相位吸收。对每个分离项先对 l 用 Schwarz，再用 (8)、(9)，非对角总计
\[
 \ll_\epsilon D^3 (HP)^{1/2}(HD)^{1/2} P^\epsilon
 =P^{3/2+\epsilon}D^{1/2}.
\]
当 \(M_V=0\) 无事可证。合并即得 (1)。


## 5. 传递到长根

取另一固定光滑非负正半轴内权 v，支撑紧，写
\[
 h(\beta)=\sum_y v(y/Q)e(\beta y^3),\qquad
 F(\alpha)=(\log D)\sum_{p\in\mathcal D} h(p^3\alpha).
\]
\(\int|h|^6\ll_\epsilon Q^3 P^\epsilon\)，
\(\int(|F|^6+|f|^6)\ll_\epsilon P^{3+\epsilon}\)，均由 (K)，因每个 \(t=py\) 至多 \(O(1)\) 种素因子选择。用 Jensen 和换元（此处不损失 p 的所有 \(p^3\) 张），
\[
 \begin{aligned}
 \int_{B_V}|F|^6
 &\ll_\epsilon P^\epsilon D^{5-3}\int M_V(\beta)|h(\beta)|^6\,d\beta\\
 &\ll_\epsilon P^\epsilon D^{5/2} V^{-2}P^{3/2} Q^3
 = P^{9/2+\epsilon}V^{-2}D^{-1/2}.\tag{13}
 \end{aligned}
\]
取 \(\mathfrak m=\{\mathcal R>P^{99/100}\}\)。在 \(|f|<P^{3/4-1/84}\) 处提出 \(|f|^2\)，Hölder 余下 \(|f|^4|F|^2\)；否则按 (5) 分入 \(B_V\cap\{V\le|f|<2V\}\)。单档用 (13) 得
\[
 \int_{\mathrm{档}}|f|^6 |F|^2
 \ll V^2 \left(\int|f|^6\right)^{2/3}
          \left(\int_{B_V}|F|^6\right)^{1/3}
 \ll_\epsilon P^{7/2+\epsilon}V^{4/3}D^{-1/6}.
\]
\(V\ll_\epsilon P^{3/4+\epsilon}\)。两个范围最终都给
\[
                 \int_{\mathfrak m}|f^3F|^2
             \ll_\epsilon P^{9/2-1/42+\epsilon}=P^{94/21+\epsilon}.\tag{14}
\]

## 6. 主弧：不能忽略 \(p\mid q\)

令 \(U=P^{4/5}\)，\(\mathfrak M=\{\mathcal R\le U\}\)。普通和在 \(\mathcal R\le P^{99/100}\) 上都可用 [I §2](Mini.md) 的 Poisson 展开，误差任意幂小。在 \(U<\mathcal R\le P^{99/100}\) 上，F 仅用 \(O(P)\)；f 的主项 \(\ll_A P\,|T(q,b)|(1+P^3|\theta|)^{-A}\)。以 \(L=1+P^3|\theta|\) 写 \(qL>U\)，再用 I 式 (3) 的
\(\sum_q q^{1+s}\max_{(b,q)=1}|T(q,b)|^6<\infty\)（\(s<2/3\)），得
\[
 \int_{U<\mathcal R\le P^{99/100}} |f^3 F|^2
     \ll_s P^5 U^{-s}\qquad(0<s<2/3).
\]
取 \(s=33/50\) 即 \(5-4s/5=4.472<94/21\)。

在 \(\mathfrak M\) 固定 p，对 h 的根作 Poisson：\(U=o(Q)\) 有幂余量，\(p^3Q^3\asymp P^3\)，故同样仅须零频率（使用原模数 q，允许 \(p\mid q\)）。对应的完整系数为
\[
 A_p(q,n)=\sum_{b\bmod q}^{*}e(-nb/q)T(q,b)^3T(q,p^3b).
\]
有一致界
\[
 \sum_{q\ge1} q^t |A_p(q,n)|\ll_{t,\epsilon} p^{3t} n^\epsilon,
                   \quad 0<t<1/3,\qquad
 \sum_{q\ge1} A_p(q,n)\gg1. \tag{15}
\]
第一式在非 p 处按 [G §1](GeneralMean.md) 的纯立方固定系数和乘法性。p 处 \(p>3\)，\(|T(p^\nu,b)|\le p^{-\nu/3}\) 对 \(\nu\ge1\) 成立，因 \(\nu=1\) 为零，\(\nu=2,3\) 为 \(p^{-1}\)，其后每三阶递降。于是
\(|A_p(p^\nu,n)|\le p^{-\max(\nu-3,0)/3}\)，加权和 \(\ll_t p^{3t}\)。第二式在非 p 处用 [C](FixedForms.md) 的纯四立方统一下界；在 p 处模 p 恰有 \(p^3\) 组解（给定后三个根即唯一确定第一个），至多 p 组前三根全 0，其余均非奇异可逐次提升，故局部密度至少 \(1-p^{-2}\)。

实积分置 \(\lambda=p/D\)，\(b_0=n/P^3\)，
\[
 J_\lambda(b_0)=\int_\mathbb R e(-b_0 t)
   \left(\int w(u)e(tu^3)du\right)^3
   \left(\int v(z)e(t\lambda^3 z^3)dz\right)dt .
\]
可以统一选 w、v 使该值 \(\gg1\) 对 \(1/2\le b_0\le1,1\le\lambda\le2\) 成立。例如使 \(w(u)=1\) 当 \(1/16\le u^3\le1/2\)，\(v(z)=1\) 当 \(1/128\le z^3\le1/2\)，各自稍放宽支撑。变为四个加数的实密度卷积，在等分点附近下界一致为正。
Poisson 主项中补齐 q 和 t 的误差由 (15) 给出（缺失区域 \(q(1+|t|)>U\)，积分任意快衰减），最终
\[
 \int_{\mathfrak M} f^3 F e(-n\alpha)d\alpha
 =(\log D)\sum_{p\in\mathcal D} Q
 \left(J_{p/D}(n/P^3)\sum_{q\ge1} A_p(q,n)+
     O_{t,\epsilon}\!\left(n^\epsilon(p^3/U)^t\right)\right)+O(P^{-10})
 \gg P ,
\]
因为 \(p^3\ll P^{3/7}\)，固定 t 后取 ε 小，用固定模 3 的素数定理。Bessel 加 (14)，只有 \(O_\epsilon(P^{94/21-2+\epsilon})=O_\epsilon(X^{52/63+\epsilon})\) 个 n 能使全圆系数小于固定小倍 P。每个有序四根计重 \(O(\log P)\)，得到 (2)。

**边界**：这是固定四立方型的受限根加权均方，不是整个三次充分数列的改进均方。返回估计有助于峰值与其乘法抽取的相关，并没有给单个 \(\alpha\) 上 \(|f(\alpha)|\ll P^{3/4-\delta}\)，更没有给每个 n 正下界。


## 7. AA3：只留一个普通根，指数进一步到 \(17/21\)

同样的输入，\(X=P^3\)。除至多
\[
                         \boxed{O_\epsilon(X^{17/21+\epsilon})}\tag{16}
\]
个 \(X/2\le n\le X\) 外，存在 \(\gg P/(\log P)^3\) 个不同有序正根表示
\[
             n=x^3+(p_1 y_1)^3+(p_2y_2)^3+(p_3y_3)^3,\qquad
 x\asymp P,\quad y_i\asymp Q,\quad p_i\in\mathcal D_i ,
\]
其中 \(\mathcal D_i\) 分别按 \(p/D\) 属于 (1,2] 内三个两两不交固定正长度区间取 \(\mathcal D\) 的子集。原 3-full 问题的二进分段例外计数也满足 (16)。

**证明。** 令 \(\delta>0\) 任意小。把上文的 \(P^{99/100}\) 改成 \(U=P^{6/7-\delta}\)，峰值阈值改成 \(V_0=P^{5/7+\delta}\)，a 改成 \(10/7+\delta\)。仅引入小于 δ 充分多的 ε 于中间步骤。若 \(\mathcal R>U\) 且 \(\mathcal R\le P^a\)，(4) 给
\[
 |f|\ll P^\epsilon(P U^{-1/3}+P^{a/2})<V_0 .
\]
因此超过 \(V_0\) 必在 \(\mathcal R>P^a\)。(7)–(12) 仍成立：\(P^a>P^{10/7}\) 有幂余量，\(P^a>D^{10}\)，且 \(Q^{3/4}<V_0\) 有幂余量。第 5 节 (13) 对 \(V\ge V_0\) 与各 \(F_i=(\log D)\sum_{p\in\mathcal D_i} h(p^3\alpha)\) 均成立。由此在 \(\mathcal R>U\) 中，低峰部分直接用 \(\int |F_1F_2F_3|^2\ll P^{3+\epsilon}\)。高峰每档的代价则为
\[
              O\!\left(V^2 \prod_{i=1}^3
              \left(\int_{B_V}|F_i|^6\right)^{1/3}\right)
        \ll_\epsilon P^{9/2+\epsilon}D^{-1/2}=P^{31/7+\epsilon}.
\]
全部辅弧 \(\int |f F_1 F_2 F_3|^2\ll_{\delta,\epsilon}P^{31/7+2\delta+\epsilon}\)。

在 \(\mathcal R\le U\) 全部四个和均可直接 Poisson。对固定三元组的完整系数 \(A_{\bf p}\) 由 (15) 前的 \(T(q,b)^3T(q,p^3 b)\) 换成 \(T(q,b)\prod_i T(q,p_i^3 b)\)。三个 \(p_i\) 不同，故在每个 \(p_i\) 处另外两个 \(p_j\) 被根变量吸收，(15) 的局部正下界仍有效，非特殊处仍为纯四立方局部因子。且在 \(p=p_i\) 处若 \(p\nmid n\)，所有 \(\nu\ge1\) 的 \(A_{\bf p}(p^\nu,n)\) 均为零：\(\nu=1\) 是 \(T(p,b)=0\)；\(\nu\ge2\) 用该素数处 T 的递降，它们均与单位 b 无关，剩下 Ramanujan 和为零。因此
\[
 \sum_q q^t |A_{\bf p}(q,n)|\ll_{t,\epsilon} n^\epsilon
                         \prod_{i:p_i\mid n} p_i^{3t},\quad 0<t<1/3.
\]
由于 n 至多含 \(\log(P^3)/\log D=21\) 个这样的不同素数，三元组均匀平均后上界为 \(O_{t,\epsilon}(n^\epsilon)\)，因 \(D^{3t}\log D/D=o(1)\)。所以补齐误差平均仍为 \(O_{t,\epsilon}(U^{-t}n^\epsilon)=o(1)\) 乘主项尺度。四个实密度如第 6 节在等分点统一为正，故主弧一致 \(\gg(\log D)^3 Q^3 P^{-2}\prod_i|\mathcal D_i|\asymp P\)。Bessel 得 \(O(P^{17/7+2\delta+\epsilon})\)，重选小参数即 (16)。

[ReturnKernel.lean](ReturnKernel.lean) 已核对 (11) 的单位立方单射、有限 Fourier 正交（复权）与计数放宽，以及 (12) 的整数相位。**没有**把解析不等式或外部 (K) 作为 Lean 公理。


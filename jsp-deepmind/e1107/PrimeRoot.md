# Z. 原 r+1 项的显式例外指数：一个带大质因子的根

**纸面推导，采用 (V) 路线，不是逐点解。** 与 [I](Mini.md) 比较，本页在 r≥5 时改进该页给出的显式全长指数，并有不同的可选根限制。关键间距已经出现在文献中，下面明示引用，不把间距本身算作新结论。

## Z1 结论与输入

固定 r≥3，令 \(P=X^{1/r}\)，
\[
 a=\frac r{r+1},\quad M=P^a,\quad Q=P/M=P^{1/(r+1)},\qquad Q^r=M .
\]
取 [B/C](FixedForms.md) 可局部表示一切目标的固定型 \(c_1,\ldots,c_{r+1}\)。对每个 \(\epsilon>0\)，除至多
\[
 \boxed{O_\epsilon(X^{1-1/(r(r+1))+\epsilon})}\tag{Z1}
\]
个 \(X/2\le n\le X\) 外，均有
\[
 n=\sum_{i=1}^r c_i x_i^r+c_{r+1}(p y)^r,\quad
 x_i\asymp P,\quad M<p\le2M\text{ 为素数},\quad y\asymp Q .
\]
保留 \(\gg P/\log P\) 个有序解；r=3 时可纯立方，但**不加质因子要求**时此页的显式例外指数比 I 弱。r≥5 时 I 中的 \(2^{2-r}\) 小于 \(1/(r+1)\)，故对原命题取两者较大者，得总例外数
\[
 O_\epsilon\big(X^{1-\max(2^{2-r},1/(r+1))/r+\epsilon}\big).
\]
二进分段时质因子条件按各段各自的 P 理解。没有声称最优性。

输入为 [Davidson–Wooley, *Bombieri–Lang and small fractional parts of αnᵏ* v2, Thm 2.4、§3 (3.1) 紧前](https://hexagonmath.org/pdf/2612.02184v2#page=16) 的质数幂间距推论，依赖截断 Vojta (V)。此前 [R6](Radical.md) 用的是同题名 v1 的另一条间距。另用 [Davidson–Wooley 临界矩 (K)](https://hexagonmath.org/pdf/2612.01182v2#page=1)，以及 [I](Mini.md) 的完整和估计。新预印本未在本地重放。

## 1. 点态削减

记 \(\mathcal R(\alpha)=\min_{q\ge1}(q+P^r\|q\alpha\|)\)。令 \(\eta>0\) 任意小而固定。上述间距推论说，若
\[
 \min_{q\ge1}(q+M^{r+1+\eta}\|q\xi\|)\ge M ,
\]
则任意长 \(\asymp M^{-1-\eta}\) 小弧中，\(\{p^r\xi\}\)（\(M<p\le2M\) 素数，按 p 计重）至多 \(O_\epsilon(M^\epsilon)\) 个。核对：文献将 \(v=p^r\) 代入窄条定理，根基 \(p\le 2M\)，条宽乘根基 \(\ll M^{-\eta}\)。一条非竖线若含两个这样的不同素数，其最低项斜率 \(b/l\) 使 \(p^r\bmod l\) 落在固定单位类，\(l\ll M^r\)。根分 \(O(M^\epsilon)\) 类、每类按实漂移至多 \(O(1+M/(l+M^{r+1+\eta}|l\xi-b|))\) 个；竖线至多一个。

取 \(c=c_{r+1}\)，若 \(\mathcal R(\alpha)\ge c M\)，则间距条件对 \(\xi=c\alpha\) 成立，因为 \(M^{r+1}=P^r\)。取固定光滑非负紧支撑权 w（支撑在正半轴内部），
\[
 g(\alpha)=\log M\sum_{M<p\le 2M}^{\rm prime} f_Q(p^r c\alpha),\qquad
 f_Q(\xi)=\sum_{y\ge1} w(y/Q)e(y^r\xi).
\]
按间距将采样点着 \(O(M^\epsilon)\) 种颜色，组内间距 \(\gg M^{-1-\eta}\)（等长箱内按序号和隔箱染色即可）。普通加性大筛或 Bernstein 采样不等式给
\[
 \sum_{p\sim M}|f_Q(p^r c\alpha)|^2
 \ll M^\epsilon(M^{1+\eta}+Q^r)Q .
\]
因此 \(\eta\) 可先取得充分小，Schwarz 后
\[
 \boxed{\mathcal R(\alpha)\ge cM\ \Longrightarrow\
       |g(\alpha)|\ll_\epsilon P^{1+\epsilon}Q^{-1/2}.}\tag{2}
\]
外层取素数不需要素数的等差分布，任意子集的上界也相同。

## 2. 全长例外

其余 r 个长根取 [I](Mini.md) 的普通光滑和 \(f_i\)，按 \(n/(r+1)\) 等分点附近安排支撑，w 可宽取，使每个 \(1\le p/M\le2\) 都有统一正实密度。全圆 \(\int|\prod f_i|^2\ll P^{r+\epsilon}\) 由 (K) 和 Hölder。故 (2) 区域的平方误差至多 \(P^{r+2+\epsilon}/Q\)。

取任意小 \(\xi_0>0\)，\(U=Q^{1-\xi_0}\)。余下落在 \(q\le cM,\ |q\alpha-b|\le cM/P^r\) 内，写 \(\alpha=b/q+\beta,\ (b,q)=1\)，扩大到这些互不交的弧。普通和可全作 Poisson，误差 \(O_A(P^{-A})\)，主项 \(\ll_A P D_i(q)(1+P^r|\beta|)^{-A}\)，其中 D 是 I 中的归一完整和上界。先看 \(U<q\le cM\)：按所有分子平均，
\[
 \frac1q\sum_{b\bmod q}|g(b/q+\beta)|^2\ll_\epsilon P^{2+\epsilon}q^{-1/r}.\tag{3}
\]
因为合并 \(t=py\) 后各根权 \(\ll P^\epsilon\)，展开正交仅须计 \(x^r\equiv y^r\bmod l\)，\(l=q/(q,c)\)。写 \(x=dx', y=dy',\ (x',y')=1\)，则相对于 \(l'=l/(l,d^r)\)，两者均单位且 \(x'\equiv \zeta y'\) 属于至多 \(O(q^\epsilon)\) 个单位根类。总数
\[
 \ll P^\epsilon\sum_{d\ll P}\left(\frac{P^2}{d^2}\min(1,d^r/l)+\frac Pd\right)
 \ll P^{2+\epsilon}q^{-1/r},
\]
调整任意小量吸收对数。由 [I (3)](Mini.md) 的 \(\sum q^{1+h}D_i(q)^{2r}<\infty\)（\(h<1-1/r\)），Hölder 和实积分得此层总平方
\[
 \ll P^{r+2+\epsilon}\sum_{q>U}q^{1-1/r}\prod_{i=1}^r D_i(q)^2
 \ll P^{r+2+\epsilon}U^{-1+\epsilon} .
\]
仅乘 g 的平凡上界会在这里损失 \(U^{1/r}\)。\(q\le U\) 但 \(|q\beta|>U/P^r\) 时，不能只依赖实衰减，因为 q 可能接近 U。此时仍用 (3)，由普通根的实衰减多乘 \((1+U/q)^{-A}\)，得同样的总平方界。

在 \(q\le U,\ |q\beta|\le U/P^r\) 上，固定 p 对 y 作 Poisson，因为 \(q+P^r|q\beta|\le 2U\ll Q^{1-\xi_0}\)。p 是模 q 单位，完整和中可吸收，因而第 r+1 个完整因子与普通型完全相同。实积分对 \(p/M\in[1,2]\) 一致快速衰减。补齐 q、β 按 [I §5](Mini.md) 与 [G](GeneralMean.md)：完整系数有 \(\sum q^{h'}|A_{\bf c}(q,n)|\ll_\epsilon P^\epsilon\)（某固定 \(h'>0\)），故总误差 \(o(P)\)。主项为共同奇异级数乘各 p 的正实积分加权和，\(\gg P\)，因为 \(Q\log M\#\{p\sim M\}\asymp P\)。Bessel 与前述平方界给 (Z1)，可先缩小 \(\xi_0,\eta\)；\(p>y\) 在大 P 下还使末根分解唯一，从权和还原表示数只损失 \(O(\log P)\)。

## 3. 较弱而不依赖 (V) 的比对

同样的应用可取 \(M=P^{r/(2r-1)}, Q=P/M\)。只需将第 1 节的间距换为“同一 \(Q^{-r}\) 弧中的有序**对数总和** \(\ll M^{1+\epsilon}\)”；即把圆分成 \(\asymp Q^r\) 个等长箱，记箱中个数为 \(n_j\)，求 \(\sum n_j^2\)。按 Dirichlet 找互素 \(b,q\)，\(q\le M^r,\ |q c\alpha-b|\ll M^{-r}\)。

* \(q\le Q^r\)：同箱的 \(bp^r\bmod q\) 至多常数种，素数 p 除去 \(O_r(1)\) 个整除 q 者属于 \(O(M^\epsilon)\) 个单位根类；若 \(q\ge M\) 即可。若 \(q<M\)，每个固定的 \(bp^r\bmod q\) 在实漂移 \( (c\alpha-b/q)p^r\) 中至多常数个整圈，故每类数为 \(O(1+M/(P^r|q c\alpha-b|))\)，当 \(\mathcal R(\alpha)\ge2cM\) 时仍足够。
* \(Q^r<q\le M^r\)：不同素数幂差 h 至多 \(O(M^\epsilon)\) 对，因 \(p-p'\mid h\) 且固定差时严格单调。同箱强制 \(\|bh/q\|\ll Q^{-r}+q^{-1}\)。计 \(|h|\ll M^r\)，共 \(\ll(1+M^r/q)(1+q/Q^r)\ll M^r/Q^r=M\) 种。

令每个非空箱取 \(|f_Q|\) 最大值处为代表。用 Hölder 配 \(\sum n_j^{2r/(2r-1)}\ll M^{1+\epsilon}\) 和 \(\sum_j\sup |f_Q|^{2r}\ll Q^r\int |f_Q|^{2r}\ll Q^{2r+\epsilon}\)（采样 \(f_Q^r\)，用 (K)），得到 \(|g|\ll P^{1+\epsilon}M^{-1/(2r)}\)。第 2 节改取 \(U=M^{(1-\xi_0)/r}<\min(M,Q)\)，得总例外
\[
                    O_\epsilon(X^{1-1/(r(2r-1))+\epsilon}).
\]
这类成对间距和 \(K^*\) 组合另见 [DW v2 §4](https://hexagonmath.org/pdf/2612.02184v2#page=19)，不主张此技巧的优先权。强弱两个版本都没排除单个 n 反复漏掉。


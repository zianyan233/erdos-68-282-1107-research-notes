# AE：一横次、任意纵次的整系数辅助式

设 S=∑_{n≥2}1/(n!−1)，使用 Bins.md §1 中 T=1，s=R 的真实分箱。仍以 A_i=i!，m=⌊√s/log s⌋，W_m=∏_{i=2}^m(A_i−1)，H_m=∑_{i=2}^m 1/(A_i−1)，
 f_t=∑_{i>m, k≥1, exp((t−1)s)<A_i^k≤exp(ts)} A_i^{-k}，F(z)=∑ f_t z^t，r=F(1)=S−H_m，
 u=f₁，v=f₂，r_j=∑_{t≥j} f_t，U=D u∈ℤ，κ=1+log 2，δ=1−log 2。
D 用上述 M 里的清分母底，log D=(κ+o(1))s。以下纵次 b≥1 可随 s 增大，要求 b log(1/u)=o(s)，即 b=o(√s)。记 ‖·‖ 为系数绝对值和，|·|_∞ 为最大系数绝对值，下标为系数序号。所有 o(s) 对所述高度盒内的辅助式一致。

## 1. 一个短整式的逆向约束

取非零 P(z,w)=D A(w)+z C(w)，A,C∈ℤ[w]，次数≤b，|C|_∞≤U exp(αs)，α≥0；不必先限制 A 的高度。设 E=‖P(z,F(z))‖。
* 对 0≤α<δ，**E≥exp(−δs−o(s))**。
* 若 0≤α<δ/2，θ>α，且 E≤exp(−θs)，则必有某 λ∈ℚ 和非零 B∈ℤ[w]，
  P(z,w)=(D w−z(U+λw)) B(w)。   (AE1)
* 若 S 有理，允许 0≤α<δ，θ>0，结论相同且 λ 必须是 y*=D−U/r。因此 P(1,r)=0。这种情况下有 b=1 的整式能实现 E=exp(−δs+o(s))（任意固定 α>0）。对真实 S，不能据此反过来断定最佳指数达不到 δ。

证明。由 Stirling 和首箱第一项 log(1/u)∼√s/2，v≥exp(−s−O(log s))（k=1 的第二箱第一项），r_j≤exp(−(j−1)s+O_j(log s)) 对固定 j≥2。置
 y=D v/u， G=F/z−u， R=D G−y F， ρ=D v²/u−D f₃。
于是 R₀=R₁=0，R₂=−ρ，ρ∼D v²/u=exp(−δs+o(s))>0，‖R+ρz²‖≤exp(−(1+δ)s+o(s))。且
 y−y*=D(v r₂−u r₃)/(u r)∼D v²/u²=exp(−δs+o(s))>0。

可设 E<1，于是 A₀=0；写 A=wB，J=C+UB，V=J+y wB。关键分解：
 P(z,F)/z=C(F)+(U+D G) B(F)=V(F)+R B(F)。   (AE2)
任意实系数 T 次数≤b，有 ‖T(F)−T(uz)‖≤b(b+1) r₂ |T|_∞，由逐幂差分和 r≤1。因此 ‖T(F)‖≥(1−o(1))u^b |T|_∞。先用 AE2 中间式，(U−D r₂)‖B(F)‖≤E+(b+1)|C|_∞，故 |B|_∞≤exp(αs+o(s))；再用末式得
 |V|_∞≤exp(o(s))(E+exp(−δs+o(s))|B|_∞)。   (AE3)

要证第一条可限 E≤exp(−δs)；其余两条本已给定正指数。此时 V 所有系数都小于 1，B=0 将推出整数 C=0，故 B≠0。令 d=deg B，每个 i>d+1 的 V_i 是整数，因而为 0。看 AE2 在 d+2 次的系数，V(uz) 没有该项，−ρ z² B(uz) 贡献 −ρ B_d u^d，其余总量
 ≤b(b+1)r₂(|V|_∞+ρ|B|_∞)+(b+1)‖R+ρ z²‖ |B|_∞
 ≤exp(−(1+δ−α)s+o(s))。
因 |B_d|≥1，这就得到第一条。

对第二条，置 L=wB。所有 J_i L_j−J_j L_i=V_i L_j−V_j L_i 均为绝对值<1 的整数（θ>α，δ>2α），故 J=−λL，得到 AE1。第三条中，qS∈ℤ、q>0 时 r 的分子分母都≤q W_m=exp(o(s))（充分大 s 使 r<1），y* 的分母也如此。故 J+y*L 的系数或为 0 或绝对值≥exp(−o(s))；由 AE3 和 |y−y*| 估计全为 0。反向将 D w−z(U+y*w) 乘以 y* 分母，AE2 给出相应上界。证毕。

此处 E 是逐系数绝对和，不是标量小数部分；P 的横次限制不可抹去。本结论没有区分 S 的有理与无理。

## 2. 反例攻击：α<δ/2 的比例结论一般不可扩大

保持清分母、各层对数大小和 ρ 的主项，但不要求来自阶乘。令 q∼exp(δs/2)，M 为 q 的倍数且 M∼exp((log 2)s)，L∼exp(√s/2)（取正整数）。置
 Δ=1+q²⌊M²/L²⌋，U=(qM+1)²−Δ，D=LU，u=1/L，y=M+1/q。
于是 q²|U，Δ∼(qM)²/L²，log D=(κ+o(1))s。设
 f₁=u，f₂=v=u y/D，f₃=UΔ/(q² D³)，f_t=U M^{t−1}/D^t (t≥4)。
所有 f_t>0，D^t f_t∈ℤ，各固定 t 的 log f_t=−(t−1)s+o(s)，v≥exp(−s−O(√s))。这里 v 的窄窗下界比 §1 弱，可再把 M 取成 ∼exp((log 2)s)/L²，使 v∼exp(−s) 且其余等价估计不变；下文选此改法。ρ=u²/q² 精确成立且 u f₃/v²→0。
令 B=q+w，J=−(qM+1)w−Mw²，A=wB，C=J−UB，则 |C|_∞=(1+o(1))U q，V=w²/q。AE2 变为
 P/z=F²/q+R(q+F)。
z² 系数为 u²/q−ρ q=0，z³ 系数为 −ρ u+O(exp(−(1+δ/2)s+o(s)))，其余项除 −ρu z³ 外总绝对量同样小（把 F²−u²z²、F−uz、R+ρz² 单独估）。故 E∼u³/q²，精度指数是 δ。可是 J₁·B₁−J₂·B₀=−1，**不存在** AE1。这是高度指数 δ/2+o(1) 的反例；绝不能据此推断真实阶乘分箱也有此反例。若换 q∼c exp(δs/2) 且 0<c<1，同样反驳放宽到 α=δ/2 的一般命题。

## 3. 机证和复核范围

VertNorm 至 VertEdge，12 个模块，Lean 4.36 -j1，28 条 #print axioms。对任意实形式幂级数设 mass N 为前 N+1 系数绝对和，ht b 为纵次 0 到 b 的系数绝对和，μ=u^b−b·mass N(F−uz)。Lean 中 B 在 b 处填零，c 表示 C 的系数，g=D G，obj=P/z，V、R（rem）同上。VertBounds.Bbound、Vbound 给出
 (|U|−mass N(g)) μ ht B ≤ mass N(obj)+ht C，
 μ ht V ≤ mass N(obj)+mass N(R) ht B。
这里第一式使用 mass N(g)≤|U|，两式都用 N≥b，mass N(F)≤1，0≤u≤1。VertGap.gap 在 N≥b+1、ht V<1 时给出显式下界；不需完整支撑的最高次数，任意 B_i≠0 且 B_{i+1}=0 的位置即可。rigid 在 (1+2 ht B)(mass N(obj)+mass N(R) ht B)<μ 时给出因子及任意形式代入恒等式。VertBins.read 把窗口提升到实际阶乘幂分箱，VertOriginal.actual 以题设原式若有理为条件，把有效门槛下的全部辅助多项式接到原题真尾上的零值。W 使用多乘 m! 的实现。VertEdge.edgeDet、edgeV、edgeCancel 检验反例行列式、形式代入及二阶精确消失。渐近估计仍为纸证；各个辅助式在有限窗的结论不以本题无理性为额外公理。
vertical.py 使用真实分箱 280 个有限窗，其中 176 个 ht V<1，另 24 个手构临界反例全部核对；小窗的 μ、ρ 不保证正。log 见 vertical.log。不可由有限窗数值断言实尾总量。

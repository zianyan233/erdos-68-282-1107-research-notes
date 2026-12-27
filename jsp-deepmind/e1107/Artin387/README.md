# #1107，r=3：用陪集素数消去混合幂条件中的 P 损失

2026-12-27。**外部解析输入 + Lean 下游条件定理，不是原题全解。** 保留不依赖 GRH 的旧证明。

## 适用范围

沿用 [MixedFifth](../MixedFifth.md) 和 [ShortCoset](../ShortCoset.md)。固定 ε>0。正整数 n 充分大时，若有正整数 K 满足

    K³ | n,    K⁶ ≤ n^(1−ε),    G⁴ ≥ n^(3+ε),    G=gcd(n,K⁵),

则在下述外部输入下有原定义 SumOfRPowerful 3 n（至多四项）。无须限制 Q=K⁵/G 的素因子。旧一般式右边还有 P^(2−8·3^(-200))，P 为 Q 中 ≡1 mod 3 的不同素数之积。只比较这个充分条件，不声称其他方法未覆盖相同整数。

严格差别：令 R 趋向无穷且为 1 mod 3 的素数，取 H、m 分别是 [R²,2R²]、[R^(9/2),2R^(9/2)] 内的素数。令 K=HR，n=H⁵R⁴m。则 G=H⁵R⁴，Q=P=R。以 R 为底，K⁶、n、G⁴ 的渐近指数为 18、18.5、56。取 q=100，18+0.185<18.5，(3+0.02)·18.5=55.87<56，而 3·18.5+1=56.5>56。因此同一 K 不能过带 P 一次或更重代价的旧判据，能过新判据。这并非反例。

## 解析输入到 CosetInput（纸面）

1. [OpenAI math PR 11](https://github.com/openai/math/pull/11) 的[第一篇主定理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L142-L162) 作为外部输入，在有理数域取经圆分扩张的有限像一维表示，给出本原 Dirichlet L 函数所需的 GRH（平凡表示给 ζ，非本原情形仅差有限 Euler 因子，不引入开临界带内的零）。不需 BSD、秩计算或正插值本身。第一篇亦说明这个推论不是该稿首创。
2. [Lamzouri–Li–Soundararajan, Thm 1.4, p.3](https://arxiv.org/pdf/1309.3595#page=3)：GRH 下，对 M≥20000、模 M 单位群中指数 h>1 的子群的任一陪集，有素数代表 a ≪ h²(1+log M)²，常数绝对。只用粗界，固定上限分支可吸收。
3. 1≤b,Q≤n 且 9|b。设 M=lcm(b,Q)，J 为满足 p|Q、p≡1 mod 3、p∤b 的素数。将模 M 单位群映至模 b 单位群与各模 p 单位群/立方子群的直积。由于 J 完全不与 b 重叠，CRT 给出满射：在 b 上指定单位，在 J 每个素数上选指定立方类的单位代表，其他未涉及素数取 1，再提升到相应素数幂。无需 gcd(b,Q)=1。核的指数为 h=φ(b)·3^|J|，故 1<h≤b·3^ω(Q)。
4. 对每个与 Q 互素的 u，取像为 (1,[u],…,[u]) 的陪集。代表 a 满足 a≡1 mod b、gcd(a,Q)=1，且每个 p∈J 存在 v 使 av³≡u mod p。M<20000 时取最小正剩余（这里不要求素数）。因 M≤n²，可统一取 w=⌈C(1+log n)²⌉ 使 a≤(b·3^ω(Q))²w，固定 q 时最终 w^(16q)≤n。这正是下游所需的 CosetInput。

## Lean 已核验部分与边界

[ArtinWindow.lean](ArtinWindow.lean) 导入已有 [MixedTwist.lean](../MixedTwist.lean)。对 m=n/G，有 mQ≤n。T=budget(mQ) 同时控制所需 b 与 3^ω(Q)。L=T⁴w 满足 L^(8q)≤n，故 split_window 的原代价 n^(3q+1)L^(8q) 至多为 n^(3q+2)。固定正整数 q，得到假设 CosetInput q 下的逐点结论；取 2/q≤ε 即得开头版本。

./check.sh 使用本机现有 Lean 4.36.0 和已编译依赖。python3 -B check_cosets.py 验证 52 对模数、6952 个单位目标，含共享素因子、素数幂和 Q=1。测试不证明解析界；三公理输出也不意味着输入已获证明。未全量重编 OpenAI 仓库，未形式化 Artin→GRH→LLS 与上述 CRT 的输入链。

若 n 无立方因子则 K=1，判据无用。即使 G≤K⁴，G⁴≤K¹⁶≤n^(8/3) 也不够。因此不要继续微调该指数；只有能跨越大幂因子限制时才值得升级为主攻。

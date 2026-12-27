# Erdős #1107 / JSP-000918　研究索引

**状态：未解决。** 只研究本题。目录外只读：原题 `../screen/1107.lean`、`../screen/e1107.html`，原 Full 的源码/olean 在 `../pilot/FormalConjecturesForMathlib/Data/Nat/`。本目录 [Local.lean](Local.lean) 按原定义：
```lean
def SumOfRPowerful (r n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ r + 1 ∧ (∀ x ∈ s, Nat.Full r x) ∧ s.sum = n
def OriginalGoal : Prop := ∀ r ≥ 2, ∀ᶠ n in atTop, SumOfRPowerful r n
```
可重复；0、1 合法。固定 r 后才让 n 趋于无穷。r=2 文献已知。以下文件未用非原文的 Full 代替 Lean 目标，未声明目标已通过。带编号项为研究路线而非原题编号。按时间的实做、纠错与边界见 [progress.md](progress.md)，下列按逻辑关系排序。

## 一、离固定 r 的原项数最近的纸面结果

|入口|可交接结论|缺口|
|---|---|---|
|[TripleFlow](TripleFlow.md) → [FlowSeed](FlowSeed.lean)、[FlowRules](FlowRules.lean)|**所有 r≥7**，全部正 m，H>Kᵣm^{3r} 时有 Rᵣ(mH^{r+1})。连续三根的椭圆曲线运动，正权求积表的有理稠密性。|六根种子和一般阶清分母接口核验；实几何、椭圆曲线及存在性归纳仍是纸面。须有大幂因子。|
|[TwoHeads](TwoHeads.md) → [QuarticFive.lean](QuarticFive.lean)、[HeadUniform.lean](HeadUniform.lean)|r=3，原漏点 5 的每个充分大四次幂倍数均有四个正项；另有一族可变 m，含单头局部不通系数。已 Lean。|未覆盖所有 m。|
|[SharedHead](SharedHead.md) → [SharedWindow.lean](SharedWindow.lean)、[Shared7](Shared7.lean)、[Shared8](Shared8.lean)、[Shared9](Shared9.lean)、[Shared10](Shared10.lean)|r=7..10，任意正 m 和 H>Kᵣm^{3r} 上 Rᵣ(mH^{r+1})，全体参数的 Lean 证明。|须有大幂因子；[SharedLimit](SharedLimit.lean) 核验 r=3..6 同首根方案的不可能性。|
|[RootMoments](RootMoments.md)|r=3，除 ≤X exp(−c(loglog X)²) 个 H≤X，对所有 3≤m≤(log X)^η 同时成立 R₃(mH³)，至少 (log X)^{1/2−ε} 组有序正解；素数根也成立。|纸面研究证明，变域 Hecke 与 Stark 等外部输入未形式化。仍非逐点。|
|[AllSix](AllSix.md) → [IntegerTwist](IntegerTwist.md) → [AllSix.lean](AllSix.lean)、[UniformSix.lean](UniformSix.lean)|r=3，每个正整数 m、每个充分大 H，mH⁶ 有四个正三重数表示；统一门槛 C m⁶ 完整 Lean。结合 [FlatSixth](FlatSixth.md) 和 BD 把门槛推进至略低于 m^{3/2}。|降指数的解析段未形式化；需大幂因子。|
|[Quadrature](Quadrature.md) → [ActiveNodes](ActiveNodes.md) → [DeepMoments](DeepMoments.md)|固定 r≥4，任意 m 与 30 互素或满足小素局部条件，每个足够大的 H 上 mH^{r+1} 有原 r+1 个正项。若干整类 r 对所有 m 成立。|[RotatedBarrier](RotatedBarrier.md) 给 r=3 的单首项局限，非一般反例。|
|[SplitPower](SplitPower.md)、[PolynomialRoot](PolynomialRoot.md)|r=3，H⁵Au³，固定小 A 时突破一般五次窗 H≥u^{9/5−o(1)}；有互素条件时可至 39/25。|前一版全 Lean；后一版不限 2、3、5，指数和未形式化。|
|[MovingTangent](MovingTangent.md) 与 [RayCurves](RayCurves.md)|固定 m 时几乎所有素数 p 上 mp³ 的同一四项型逼近任意比例；m 原本不可表时，正密度 p 的任何表示避开预给有限条归一化曲线。|有理切点方法非逐点，曲线限制不排除曲面。|
|[Descent](Descent.md)|素数 p>3、9n<p³ 时，根和 p、立方和 n 的四项可表示性与把根和乘 pᵏ、靶乘 p³ᵏ 完全等价。|存在等价已 Lean，放大后仍需有起点，合数根和的放宽有反例。|
|[AffineLanes](AffineLanes.md)|每条 x 进程中有子进程使任意给定有限表 m(x³+b x+a)、b,m 正，同时逐点正四项；一般 r 的严格正矩表同理。|未覆盖每个 x；有限局部转全局及一族显式 13 点整块已 Lean。|
|[BL EvenPowerNorm](EvenPowerNorm.md) → [BM FrobeniusNorm](FrobeniusNorm.md)|有限任取 (r,m) 表，可在有理素数任意 Frobenius 类中再取一个正密度子类，各行 $mp^{⌈r/2⌉}$ 同时为 r+1 个正 r-full 之和。|每行用不同的正定二元二次型；正密度不是全部。还依赖类域论与 Chebotarev。|
|[BJ PrimeDenominator](PrimeDenominator.md)|任意固定 m≥3，几乎所有素数 p 有 $mp³=x³+y³+z³+b⁴ t³$ 四正项，b=m±1 固定。整数 H 的 $mH³$ 例外 $\ll X/(\log X)^{1-\epsilon}$。覆盖本身不可表示的 m。|用了固定域 Hecke 素理想定理、类域论，非逐点，不可让 m 任意随 p 变。|
|[BE MixedFifth](MixedFifth.md) → [BS ShortCoset](ShortCoset.md)|r=3 逐点：K³∣n，G=gcd(n,K⁵) 足够大，K⁶≤n^{1−ε}；余模 K⁵/G 的 1 mod 3 素因子之积 P=1 时只要 G⁴≥n^{3+ε}；任意 P 右侧另乘 P^{2−8·3⁻²⁰⁰}，单素数可乘 P^{1.284}。|P=1 完整 Lean；任意秩新判据的有限部分连回原文，Burgess、Weil、Pollack 等解析部分未形式化。仍需大幂因子。|
|[BD RootCloud](RootCloud.md)|r=3 逐点：对每个固定 0<c<(2/5)log 3，H(log m)^C≤m 且 m³≤H⁵ exp(c log m/loglog m)，则 H⁵m 是四个正 3-full 之和。允许 m/H^{5/3} 超过任意固定对数幂。|仍需大五次幂因子；借助 SW 与新证光滑模根表高矩。只有代数环节与数值例证已由 Lean 检查，非完整形式化。|
|[BB LayerExpansion](LayerExpansion.md)|所有 k=1,…,r−1，任意漏集 E 与大小至少 P^{r−k+θ} 的任意固定秩广义进程 B 相加必须幂增长；每个该进程上 r+k 项几乎处处。k=r−1 时 B 完全任意，得五立方任意两表命中率。|依赖 BA，广义进程版另需 AN。单点漏集不矛盾。|
|[BA1 CongruentPairs](CongruentPairs.md) → [BA2 WeightedReturn](WeightedReturn.md)|任意先给至少 X^θ 个不同尾值，θ>0 可任意小，均在原 r+1 项几乎处处（尾值限 [0,X/4] 且 r-full）。另得 2r 项例外 ≪X^ε，r=3 可为六个正立方。|新增依赖 (V)、BP、DW-F 及 Han–Li ACC。前者不能先指定单个 n；后者不是有限例外，且项数多。|
|[AO MovingFifth](MovingFifth.md)|在 H^{5/3}≤M≤H² 及 M≤m≤2M 上，任意 Y 项等差串中 H⁵m 不能写成四个正 3-full 的个数 ≪M^ε(Y+(M/H)^{5/3})/(H²/M)^{1/3}。刚过下端时任意 Y≥M^θ 也可幂省。|主版不用 (V)，仍非逐点。含 [1608 比特实测](moving-fifth.log)。|
|[AV ProductSpectrum](ProductSpectrum.md) → [ProductTables](ProductTables.md)|尾根为 r 张任意不同表各取一数相乘，可任意删至剩 X^{-σ} 比例，仍用原 r+1 项几乎处处。每表只须多项式高度、至少 X^θ 个数，无小倍增要求。还允许带任意低交互项的尾值。|仅有限环临界谱证明不依赖外部几何。不能指定单个 n。|
|[AJ TailExpansion](TailExpansion.md) + [DensePivot](DensePivot.md)|对任意固定 θ>0 的至少 X^θ 个预置尾根，若差集仅扩大 X^σ 倍，可再删到剩 X^{-σ} 比例，仍在原项数下几乎处处有解。任意表可改用固定次数和集，或一个共同平移。|新的有限环乘积扩张不依赖外部几何，辅弧/主弧仍需 T、R4–5 的输入。不能针对单个 n 选表。|
|[AA Return](Return.md) §7|r=3，原四项例外 ≪X^{17/21+ε}，并可取四个正立方，三根各有指定区间大素因子。|纯幂 (K) 外部输入，有限合模部分已核验，逐点仍空缺。|
|[AB QuarticReturn](QuarticReturn.md)|r=4，原五项例外 ≪X^{63/68+ε}，四个根可各有指定大素因子。|用 (K) 和 (V)，仅固定型。|
|[AH MovingDivisor](MovingDivisor.md)|所有固定 r≥3，每一长度 N^{1−1/r−δ/r} 的区间（δ>0 依 r）内，除幂节省个数外，都可取末 r 个根共有一个移动素因子。r=3 四个正立方。|只需 (K)，纸面研究证明，区间还很长。|
|[R7 Progressions](Progressions.md)|区间 [X/2,X] 内，任意长度至少 X^{1−1/r+ε} 的等差串，除幂节省比例的点外，都有长根表示，尾根与步长互素；r=3 可全取正立方。|TT* 截断的对角量级阻止直接继续缩短。|
|[R5 HostileTail](HostileTail.md)、[R6 Radical](Radical.md)|给定 X^θ 个多项式尾位置，可先任意删到 Y^{1−1/(2r)+ε} 个，采用更强的 (V) 时可删到 Y^{r/(r+1)+ε} 个。r=3 长项允许 x³+y³+16z³ 时无模 9 障碍。|要求留下的尾项 r-full 才对应原题；集合须在看单个 n 前给定。|
|[P Mellin](Mellin.md)、[R3 SparseTail](SparseTail.md)|几乎每个 n 的一个加数可小至任意预指定的 n^θ，θ>0。r=3 纯立方可将尾根置于任意预先指定的稀疏多项式进程，按局部条件筛选 n。|仍有幂节省个数的例外。|
|[Z PrimeRoot](PrimeRoot.md)|令末根有指定尺度的大质因子。原项数全长例外 ≪X^{1−1/(r(r+1))+ε}；r≥5 时优于 I。|较强版用外部 (V)，第 3 节有不依赖它的较弱版本。|
|[Y Fibres](Fibres.md)|三项 3-full 重数逐点 ≪m^{1/6+ε}，删去显式六次族后 ≪m^{1/7+ε}；接上任意事后选取尾表的四项计数上界。|用 H1 与 (V)，只有上界，六次族下界另有核验证。|
|[I Mini](Mini.md)|原 r+1 项例外 ≪X^{1−2^{2−r}/r+ε}，r=3 为 5/6+ε；较弱短尾情形有显式指数。|这是上界，不代表最优或逐点。|
|[BR LogWronski](LogWronski.md)|r≥max{s(s−1),s(s−1)(s−2)/2} 时，任意移动实正权的 s 项 r-full 定和在 N 盒内仅 N^ε 量级；原 r≥12 重数 ≤P^{r−3}N^ε，r≥30 ≤P^{r−4}N^ε。|依赖 (V)、BP；四份 Lean 已核验完整一元低根定理及矩阵因子，非整体计数。|
|[BQ CurveCut](CurveCut.md)|移动定和曲线上的全核点数 ≤N^{1/(2r+1_{2∣r})+ε}；所有 r≥4 原项数重数上界改为 P^{r−3} N^{1/(2r)+ε}，r 偶末指数换为 (1−1/r)/(2r+1)。特别五个 4-full 数降到 N^{1/3+ε}。|依赖 (V)、BP、H1；不需要变域 (V*)。仍非正下界。|
|[AR/AS SurfaceCount](SurfaceCount.md)|所有 r≥4 全核原项数逐点表示数上界 P^{r−2−2/(5r−3)+ε}，P=X^{1/r}；五个 4-full 数给 X^{8/17+ε}。固定正系数型为 P^{r−3+ε}。|用 H1、BP 和 (V*) 的有界域型；无变域论证时可取分母 5r+2。只是上界。|
|[H FullCritical](FullCritical.md)|整个 r-full 集的临界加权矩；原表示数均方幂节省，r=3 四项正表示数逐点 ≪n^{1/3+ε}。|逐点是**上界**。另须独立核验多权一般型、外部 U。|
|[G GeneralMean](GeneralMean.md)、[F FourMoment](FourMoment.md)|核分解、全体表示平均式、奇异级数；G 的固定型还给逐点 **2r+1 项**。F 为 r=3 的另一均方路线。|2r+1 不是 r+1；新预印本均未局部重放。|
|[K CoprimeSieve](CoprimeSieve.md)|可另要求全体非纯幂、两两互素、各自仅一个素因子恰为 r+1 次，其余为 r 次。|r+1 项仍几乎处处，2r+1 项才逐点。|

### 解析推导的依赖

* [B/C FixedForms](FixedForms.md) 是同一型所有模数的局部密度论证。[G](GeneralMean.md) 处理固定系数与无限核尾，分开了核乘积的绝对收敛和不可随便作的乘法性假设。
* [I §1](Mini.md) 错位矩 + [P](Mellin.md) 的乘积权 → [R2 Mobile](Mobile.md) 任意平移小弧 → [T Tubes](Tubes.md) 任意平移乘法管。R7 直接从 T 出发。
* [R4 Spectrum](Spectrum.md) 用质因子返回图把 T 推到有反集中条件的任意频率权，得到 2r 项漏点在每条短进程上的高阶加法能量下界；给 R5/R6 提供辅弧。R5 反向前缀主弧用于不光滑尾表。BA2 绕开了频率权的反集中条件，未断言该条件本身普遍成立。
* [AT PrimeSlab](PrimeSlab.md) 对高度为多项式的任意整数表，以 (V) 及 BP 抽样排除几乎所有小素数幂上任意非零频率的幂宽短弧集中，含有界秩小体积进程。尚非 R4 的任意小能量界。
* [AK CriticalTransfer](CriticalTransfer.md) 用原 r+1 项的误差估计 → 2r 项例外集在全尺度的遗传加法能量下界。六正立方的漏点总数 ≪X^{1/7+ε}，在 d 次幂串上 ≪X^{1/(7d)+ε}，第 4 节另给变系数稀疏多项式的研究论证。本条基于外部几何输入，非四项结论。
* [AL TangentPacking](TangentPacking.md) → [AN ProgressionPacking](ProgressionPacking.md) 以 (V) 及切空间格子处理 k<r 个根的和，在有界秩广义进程及实频小盒的任意平移中删幂少根组后重数有界。需独立复核。[AM PackingTransfer](PackingTransfer.md) 接回原 r+1 项漏集，给出中间项数短表漏点上界。
* 凡引用 (K)、(I1)、U 的步骤，采用 [Davidson–Wooley v2](https://hexagonmath.org/pdf/2612.01182v2#page=1) 的纯幂定理或几何输入；R6 还用 [该二人另一稿引理 4.5](https://hexagonmath.org/pdf/2612.02184v1#page=24) 的截断 Vojta 输入。外部依据与可能交叉点均见各文。**本目录 Lean 重放不覆盖这些外部证明、解析或几何论证。**

## 二、反例方向和无例外子族

* [BF AlgebraicBlocks](AlgebraicBlocks.md) → [BG PowerBlocks](PowerBlocks.md) → [BH NaturalBlocks](NaturalBlocks.md)：每个给定进程中有一个子进程，其中下相对密度 ≥1−ε 的起点 n，随后的 L 个数各为四正立方，且其**每个**合法表示同时避开预定的任意有限组精确代数关系；每个实际依赖 ≥2 个坐标的 P 还满足 |P|>目标^δ（固定 δ<1/2），依赖 ≥3 个坐标时可取 δ<2/3。BG 幂宽计数部分对一般 r≥3 有效，精确关系部分用三次曲面。不能排除无关系约束的原表。
* [AI FreeFifth](FreeFifth.md)：任意固定 ε>0 下，全部充分大且有 H⁵|n、n^{3/20+ε}≤H≤n^{1/6−ε} 的 n 有四个正 3-full 表示；无需 H 稠密或固定乘子。也涵盖含有 ≥n^{3/4+ε} 的固定底数幂为因子的所有充分大 n。**完整 Lean 证明，仍只是子族**。[整数构造](free-fifth.py) 及 [65 次大整数复核](free-fifth.log)。
* [AG SixFull](SixFull.md)：在 Wang 三次四维簇计数渐近猜想下，三个正 3-full 和的下密度大于 51%，每个大 n 有 ≫n 个互异长项六元表示。不是无条件，也不是原四项；[有理数证书](ag-certificate.py) 只核有限常数。
* [AF Quotients](Quotients.md)：h 的相邻除数比不超过 38 时，所有 m³≤(3h)⁵ 均有 (3600h)⁵m 的四项表示；1≤m≤38h 可用三个正项，外加任意合法尾项。**整个论证已在 Lean 中验证。**
* [AC PellCubes](PellCubes.md)：两族无例外长进程，公差分别为目标的 1/2 与 5/12 次幂量级；仍含公因子。
* [AY Balanced](Balanced.md)：公首项二次根的四纯立方扫描，尖锐双参数步长下界 n^{4/9}R^{1/3} 和达到该阶的全段构造；强整除排除大素数，首项可以无界。
* [AZ UnitCycle](UnitCycle.md)：换权后首次在本线得到首项与公差互素、任意长的四个正三重数整段；可预指定与 30 互素的模数，任意一个完整周期命中全部剩余类。
* [D HardBlocks](HardBlocks.md) → [E Quantitative](Quantitative.md) → [E2 HarderBlocks](HarderBlocks.md)：有真正四立方表示的长块，且每个合法四项列表均排除小项、重项和低高度近仿射关系。基于 [Beyer de Ryke 三项缺口](https://arxiv.org/abs/2609.35772)，并不是四项的反例。E2 有随 X 增长的排除范围。
* [BN NormBarrier](NormBarrier.md) → [BO NormalCrossing](NormalCrossing.md)：任意 r≥3，完整数域范数不可能在任一非空开锥由 r+1 个不超次数、因子至少 r 重的多项式正表示。平方自由单项式的这种齐次分解只可能是三等组的四符号立方。BN 另排除三次范数平方的正二次根立方。没有排除按目标离散选取。
* [BC CofactorCut](CofactorCut.md)：任意 r、任意次数的 r+1 项代数满数多项式，最高梯度乘子无公因子、和的次数在 1..r−1 时，至多 r−1 个代数独立项。
* [AW TripleJacobian](TripleJacobian.md) 与 [AX LinearModuli](LinearModuli.md)：三个代数三重多项式的线性、二次靶无隐藏方向，次数不限。任意固定次数和步长的三项线性整值配方模平移只有有限种，正靶有界（用 Siegel）。(V) 版有步长的幂上界。
* [AP QuadraticBarrier](QuadraticBarrier.md)、[AQ PolynomialFull](PolynomialFull.md)：原四项若各为次数 ≤6 且每个非常数因子重数 ≥3 的多项式，并有共同正点，和至多二次，则仅依赖两个线性坐标。外加 (V) 时，移动系数的多项式在大盒上有足够多 3-full 取值也必须此形。不能据此否定非参数化方案。
* [J Pencils](Pencils.md)：四个正立方的显式长等差族、高次公因子下连续商族，恒等式及正性已形式化。还给出一大类二次根仿射族的有界步长障碍。
* [N/O3 Transition](Transition.md) 是 r **变化**的下侧稠密缺口和上侧无例外区间。[W Windows](Windows.md) 的基础网格 → [S Digits](Digits.md) 的大上端。不能与固定 r 的几乎处处结论拼成逐点，也没有统一的固定 r 无限漏点。
* [Templates](Templates.md)：有限菜单、单个固定型、最少扭曲位置数、最少菜单张数是不同概念。新近的三四长项最优设计见下表。

## 三、核内已验证的部分

只在本目录执行 `./replay.sh`：直接使用 Lean 4.36.0 和已有 mathlib、Full.olean，串行 `-j1`，不调用依赖构建。日志 [replay.log](replay.log) 包含命令、stdout、stderr、退出码。[replay.sha256](replay.sha256) 是上次重编译快照；`./replay.sh --check` 只重算哈希并查日志，不能替代重编译。2026-12-26 17:43 UTC 快照 141 文件，622 条 `#print axioms`，无警告，无额外公理。可单个运行 `./lean-one.sh -o Name.olean Name.lean`，前置本地 import 须先按拓扑顺序生成。若后续添加了文件，以最近重放快照为准。

|文件组（.lean）|范围|
|---|---|
|WronskiBase、WronskiOrders、WronskiFull、WronskiSpan|BR 任意列数 Wronskian 非退化、异常根准确损失、加权次数、取子基。在代数闭特征零域上核验完整的一元两低根定理。|
|CurveChart、CurveKernel、CurveScale|BQ 有理参数的首一化与逐素数类数、偶核与根基、单根凸性和指数交接。|
|CrossRank、CrossCubic、CrossSlice、CrossBlocks|BO 无限域线性幂和的秩界、符号及正性排除、微分值切片邻域刚性、分块传递。不是完整几何证明。|
|NormInterpolation、NormWeights、NormMoments|BL 二元二次型幂的两套插值、极点公式和主图恒等式；非素数分布定理。|
|ConicCore、ConicLift、LucasCheck、ConicExamples|BJ 双符号参数恒等式、约去固定因子、返回原 List。全部 45 个已证漏点 m，逐一找到并验证某个素数 p>m，任一 $p\mid H$ 时 $mH³$ 可表。|
|AntiBias、GapGraph、GapLine、GapMoment、RatioEnergy|BF 统一局部偏差选点；BG 二元活跃格计边、移位幂代数低次障碍、Hölder 端点插值；BH 混合乘性能量。几何计数和整个解析论证未形式化。|
|MixedSieve、MixedLift、MixedScale、MixedFifth、MixedWindow、MixedTwist、MixedWitness|BE 混合余模四正项证明、任意余模的扭转归约；[24 组整数实测](mixed-fifth.log)逐个验证原项数。|
|CloudLocal、CloudRows、CloudSperner、CloudNorm|BD 逆五次幂末位消去、分子零点数界、双表正交计数、反集中和范数。|
|CloudHit、CloudWitness|BD 四次幂扭转与实窗命中后的正四项；5 个 9530–13510 比特的原命题定点见证，15 个有序分解。|
|TopProduct、CofactorDescent、TopCramer、DifferentialCut|BC 的本原余子式下降、任意阶 Cramer、梯度与纯幂实际偏导。|
|BalancedProgress、BalancedShape、BalancedBound、BalancedNecessary、BalancedContent、BalancedPrime|AY 的全参数正族和原列表、系数必要充分、步长下界、整除与素数排除。|
|UnitPencil、UnitSegment、UnitCycle|AZ 整段无公因子、正性、原列表与任选模数定理（与 30 互素）。|
|TwistedCorner、LayerGrowth、LayerCount|BB 的交叉配对恒等式、Petridis 最小增长子集、漏集扩张和层能量。|
|PairIndex、FibreWeights、FibreJensen|BA 的模 q 导数指标、条件化的正谱权、加权 Jensen 与单纤维估计；不含几何计数和整个谱引理。|
|LinearPair、LinearMotion|AW/AX 两三重多项式之和不可能是 t；三项一阶运动的全次数等号与最高比例。|
|UnitPivot、ScalarCover、ScalarIteration、ScalarPopular、ArrayMixed|AV 的定量热门乘子引理（覆盖、复合、枢轴、全部迭代）和 AV-T 任意维数组的混合差分。|
|SlabPrime|AT 中固定图的素数个数界。|
|PositiveSurface、KernelPenalty|AR 正幂和严格凸、原 Full 的坏素数惩罚、独立组及 AS 两种指数平衡。|
|QuadraticCut、FullSlices|AP 正三次极化与单向量平移冲突，AQ 任意本原多项式在素数幂的根类压缩。|
|FifthHit、FifthShift、FifthWitness|AO 单次命中还原、逆立方根一阶平移和正交性、两份具体表示。不含大筛和迭代估计。|
|GramFrame、HashPair、HashFrame、PackingTransfer|AL/AN 素数同余抽样的方差、无非零正交向量、AM 回到 Nat.Full 列表的精确双计数。不含几何输入。|
|PivotMissing、PivotEnergy、PivotFull、Mixed、MixedSigned、BoxCount、BoxToProduct|AJ 的比值步长与注入、全方向碰撞、任意步长混合差分和立方体计数。不含稠密图提取与临界辅弧。|
|SmallSieve、SieveBound、Flex、FlexWeight、FlexSelect、FlexLift、FlexGap、FlexArc、FlexScale、FlexHeight、FreeFifth、FifthWindow、FifthSmooth、FifthRich|AI 全部：变权三立方线性族、短筛、第四项提升、无附加同余的五次幂窗及大除数小根基推论。|
|MovingDivisor|AH 的列表还原、同商、张号 CRT、任意次数相位曲率不退化代数。|
|Reflection|AG 的有限二矩阈值、反射、六项列表；不包含 Wang 猜想及数值。|
|Local、Primitive|两项命中任意同余，可互素且任意大；另有界的版本。|
|Binary、Dyadic、ThreeTemplates|2 的幂指数的障碍、正向提升、三张单扭曲表最优。|
|PrimeSkeleton、Raise、TemplateCore、Design、Dictionary|有限域幂像、单位提升、CRT、r² 张的显式全模菜单。|
|Triple、HighTail、TwistedTriple|三立方精确排除 4,5 mod 9；混合高幂尾精确条件；1,1,16 三项型可接任意给定尾项。|
|QuarticCore、QuarticOdd、QuarticPair、QuarticGap|r=4 固定第五项后，四个长项的两个全模菜单 1,1,3⁵,b⁵，b=5 或 11，即已足够；单一型不可能。|
|Affine、Bitset、Finite、Pencils|四元组与列表、消元、精确有限口径与显式正族。|
|Slope、Sixth、Rigidity|仿射步长障碍；三项六次族的下界和刚性代数计算。|
|ReturnKernel、ReturnPowers|单位上乘方合模的有限 Fourier 能量与峰值张数；三次、四次相位分离。|
|PellCubes、ShortStep|两族 Pell 恒等式、任意长度与全段正表示。|
|AllQuotients、ThreeQuotients、CubeLift、LiftQuotients|四项与三项全商段、稠密除数归纳、二进提升、全部 m³≤(3h)⁵。|
|Kernel、Lattice|标准核唯一性；H 的次数和指数格、估值补偿的整数部分。|
|Mesh、Greedy、Relay、Radix、Channels|变 r 固定指数窗、光滑替代数字与 CRT 项数；S 的随机存在性未形式化。|
|Cost、Weight、Block、Sparse、Gap|变 r 的 6.1^r 计数缺口，含显式阈值。|

## 四、复现实验

* `python3 -B conic-primes.py` → `python3 -B conic-audit.py`，再编译 ConicExamples。见 [45 个实例](conic-primes.log)、[206 节点 Lucas 证书](conic-cert.json)、[独立校验](conic-audit.log)。
* `./cubic.sh 1000000000 > rerun.log` 与 `python3 -B check-cubic.py rerun.log`。原日志 [cubic-1e9.log](cubic-1e9.log)、[cubic-check.log](cubic-check.log)。C 程序穷举至 10⁹（包含重复及补零），45 个四项漏点，最大 2039。Python 独立核对加数表、三元总数与有限前缀；Lean [Finite.lean](Finite.lean) 完备核到 10000。三种证据的覆盖上限不可混同。
* `python3 -B templates.py 100`、`python3 -B scan-pencils.py 60`。程序只复验有限参数，论证见相关正文。大算例无外部提交。

# Erdős 研究笔记 · #68、#282、#1107

**2026-12-27｜阶段性成果，未解决原题。** 这里收录三道题的四条研究路线，包含数学推导、反例检验、部分 Lean 证明及失败路线。由 Yuanhongde Wang（[zianyan233](https://github.com/zianyan233)）整理，研究使用了 AI 辅助。没有把计算验证、条件定理或某种构造的失败当成猜想的证明。

## 从哪里开始

| 原题 | 本次收录的主要结果 | 仍缺什么 |
|---|---|---|
| [#68](jsp-deepmind/screen/68.lean) 阶乘级数的无理性 | [整数近似矩阵的秩](jsp-deepmind/e68/Shadow.md) · [临界同余与阶乘代价](jsp-deepmind/e68/Appell.md) | 必须在同一组整数上同时证明线性形式足够小且非零。向量非零并不保证取值非零。 |
| [#282](jsp-deepmind/screen/282.lean) 奇数贪心 | [带符号三项式归约](erdos282/theory-exploration/round118/r118-O/report.md) · [早期仓库](https://github.com/zianyan233/erdos282-odd-greedy-notes) | 三项式仍需满足实际贪心规则，尚未排除所有无限轨道。 |
| #282 平方贪心 | [有限素数集障碍](erdos282/theory-exploration/round19/r19-X/report.md) · [整数幂构造检验](erdos282/theory-exploration/round124/r124-X/report.md) · [早期仓库](https://github.com/zianyan233/erdos282-square-greedy-notes) | 各深度分别有幸存输入，不等于存在一个合法有理数永不终止。 |
| [#1107](jsp-deepmind/screen/1107.lean) 至多 r+1 个 r-full 数的表示 | [中心化计数归约](jsp-deepmind/e1107/CenteredTrace.md) · [三角构造的限制](jsp-deepmind/e1107/DigitSection.md) · [条件性 Lean 推论](jsp-deepmind/e1107/Artin387/README.md) | 带符号联合平均的下界未证。特殊整数族不覆盖任意固定 r 下的所有充分大整数。 |

按研究顺序阅读：[68 时间线](jsp-deepmind/e68/progress.md) · [282 实验室](erdos282/README.md)与[后续工作](erdos282/theory-exploration/) · [1107 索引](jsp-deepmind/e1107/README.md)与[时间线](jsp-deepmind/e1107/progress.md)。较晚的纠错可能取代先前结论。目录中的历史编号只用于定位。

## 复核范围

- [五个 Lean 条件引理](formal/Criteria.lean)：两个贪心反例判据、有限有理数族判据、无理性判据及 r-full 表示的反例判据。本次使用 Lean 4.36.0 编译通过，[公理输出](checks/lean.txt)仅含三个标准公理。关键假设仍需证明，并未给出原题的无条件解答。
- [有限计算样本](check-sample.sh)：重跑 #68 的 Appell、Shadow，#1107 的陪集及射影截面检查，逐字节比对四份记录；另运行 #282 Phase 3 有限回归。见[本次记录](checks/python.txt)。
- 其余历史记录供复查，不代表此次发布重跑了全库。部分历史脚本依赖旧目录、Lean 4.36.0 和 Mathlib 环境，引用的本地缓存、网页与二进制不随附。

在仓库根目录执行：

```sh
shasum -a 256 -c SHA256SUMS
./check-sample.sh
# 需要已含 Mathlib 构建缓存的 Lake 工程，LEAN 为对应的 Lean 可执行文件
MATHLIB_ROOT=/path/to/lake-project LEAN=/path/to/lean ./formal/check.sh
```

## 权利与引用

Copyright © 2026 Yuanhongde Wang (zianyan233). **All rights reserved.** 公开供阅读、核查与学术引用，不是开源授权。引用请注明作者、文件路径及提交版本。原创材料的复制、再分发、商业利用和模型训练等限制见 [LICENSE](LICENSE)。[第三方材料](THIRD_PARTY.md)保留原授权。

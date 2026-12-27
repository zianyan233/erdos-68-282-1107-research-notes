SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 50｜OPEN_PARTIAL

接续 8d41da1。两道原题均未解决，以下是纸面结果。

**平方贪心：五步是精确的界。** 固定真实前缀和任意有限组素数精度，可将既约分母 q 改成 $qP^{16}$，使新起点满足全部精度、保持前缀并恰好再走五步终止。统一改成至多四步不可能。由此 R49 用有限素数取得的秩与交集证据即使同时成立，也不足以单独排除有限尾。代价是换了分母，不能保留相对于新分母的高度切点。[构造及最优性](r50-X/report.md)

**奇数贪心：超过半次幂的单素数范围。** 净上升 G 的一段上，如 $3<p\le(\log G)^\rho$ 持续整除分母，超过 3 的累计上升超额至少为常数乘 $G/p$。指数从任意小于 1/2 推到任意小于 $513/1024$。对这个范围内的素数幂，即使后来选择高位损失，第一次爬到损失所需高度时已经支付了代价。只提升了指数范围，未排除大幅上升。[证明](r50-O/report.md)

[内部审计及纠错](r50-redteam/report.md) · [复跑入口](replay.py) · [账本](replay.json)

后续：平方线研究有真实高度约束的尾部分母消去；奇数线考察切换点前后两侧的联合限制。

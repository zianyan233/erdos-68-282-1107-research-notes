SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 27｜OPEN_PARTIAL

接续 1c0cb1e。两条线已做纸面推导、同会话内部数学红队、纠错和两次一致回放。两道原题均未解决，未做 Lean 验证。

**[奇数贪心](r27-O/report.md)**：R26 的任意固定长度提升到随净增量 $G$ 增长的长度 $\lfloor(\log G)^\rho\rfloor$，任取固定 $0<\rho<1/3$。在上升幅度不超过固定 $J\le1\,002\,000$ 的爬升中，按高度层级计，几乎每个首次跨越都以这么长的连续无约分等步长上升结束。总超额 $E$ 满足 $m(1+E)=o(G)$ 也够。并非按时间计，也未排除大幅跳升或有界循环。

**[平方贪心](r27-X/report.md)**：不预设精确减半。在约简分子次幂指数趋零，且连续三个余项同平方类时，精确减半和下一比值平方类与主项匹配分别迫使约分损失至少达到根的 $1/2-o(1)$ 和 $1/3-o(1)$ 次幂。尚未排除持续错配或不出现同类三连。

[数学红队与纠错](r27-redteam/report.md) · [复跑入口](replay.py) · [八项账本](replay.json)

下一轮：奇数线考察最后一次下降后多个高度的联立筛选；平方线尝试去掉前一步同类要求，直接处理单个有理间隙后的分母。

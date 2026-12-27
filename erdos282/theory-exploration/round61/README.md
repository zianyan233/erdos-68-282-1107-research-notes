SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 61｜OPEN_PARTIAL

接续 cb19f6a。两道原题均未解决。

**平方贪心。** 对同一真实轨道的连续四个普通根 $n_0,\ldots,n_3$，令 $S_i$ 为第 i 次选取前的实际余项。三个重叠对中至少一处有
$$ \mathrm{den}(n_i n_{i+1} S_i)\gg n_i^{1/9}. $$
与 R60 的稀疏起点统计不同，这是对每个区块的必要条件，无论后来是否终止。证明单独处理了判别量恰好为零的情况。仍缺少强制轨道反向违反此界的机制。[推导](r61-X/report.md)

**奇数贪心。** 在 R54 的素数对和步升限制下，把“正比例间隔内可由单次变步切换”的稀疏性推到 $\rho<5/13$。在对应例外集之外，若仍能实现，就必须在几乎所有选定间隔中多次变步。不是把 R60 的整体排除范围推进到 $5/13$。[推导](r61-O/report.md)

[内部红队](r61-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：将相邻分母条件转到原始有理数和整段根的最小公倍数上；检验多变步是否必然带来可筛的额外高度。

SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 75｜OPEN_PARTIAL

接续 7a81af0。

- [平方](r75-X/report.md)：在当前节点最小清分母上重算，将 R74 的七方向降到四方向；有理平方时至多三方向。只需 $n>Q^{2000}$，不再要求历史或深度。关键是若存在第五个方向，它会使其余四个方向满足一个系数高度受控的非零四次方程。
- [奇数](r75-O/report.md)：在 R73 短降分支，若降前一步是上升，它只能升 1。把前一步也代回后，双升的高度对筛权从 1/2 增至 9/8。第三层拉回出现两个同步分裂的判别式，给出精确局部权。
- [内部红队](r75-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：检查四方向饱和时的代数逼近与三项尾的最小清分母；奇数继续追查峰顶附近的确定性限制，而非单纯增加筛权。

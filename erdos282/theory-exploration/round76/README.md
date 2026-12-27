SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 76｜OPEN_PARTIAL

接续 bdf0be0。

- [平方](r76-X/report.md)：对四个不同归一化终止双尾，若尺度至多 Q、四个严格天花板间距均至少 $1/R$，则横跨所有高度的共同有理输入数至多 $(QR)^{O(1)}$。固定 Q 时若不同输入无穷多，必有一个分支的间距趋零。未得到最大根界。
- [奇数](r76-O/report.md)：纠正峰顶奇偶筛，构造精确四步词族，实现先升 1、再降 63、再升 3、3，且满足短降尺度。前三个提取因子能同时避开任意固定的小素数集。说明仅靠这种有限筛无法删除最小降幅；并非无限反例。
- [内部红队](r76-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：奇数研究四次等式不成立时的整除例外集以及有下降的短块；平方研究三项终止尾和微小间距的分母代价。

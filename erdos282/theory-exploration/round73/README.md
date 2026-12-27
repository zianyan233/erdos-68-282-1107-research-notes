SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 73｜OPEN_PARTIAL

接续 183f543。

- [平方](r73-X/report.md)：把四项推到任意长度 r。每条边的提升仍须小于局部根的一定小幂，但只有首次换类的三项提升需要绝对上界 B。全部高度的方向数为 $O(2^r B^3\log^2(2B))$；跨所有长度，归一化入口值数为 $O(B^3\log^2(2B))$。深度 16 后每个已固定的前缀至多有两种延续比例。
- [奇数](r73-O/report.md)：在 R72 的临界有界约分分支，素数转合数时只降 1 的大分子会在两步内大幅下降。若小幅回落后连续上升两次，两次均为 +3，回落量属于稀疏二次序列。审查剔除了两个假重启点。
- [内部红队](r73-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：平方减少对逐步小提升的要求，检查同一初始比例下不同延续的尺度代价；奇数检查二次降幅的符号与后续同余。

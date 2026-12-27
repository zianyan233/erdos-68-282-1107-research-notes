SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 74｜OPEN_PARTIAL

接续 401e3b6。

- [平方](r74-X/report.md)：去掉后续小提升假设。固定入口和已走过的比例，在足够深处剩两项就终止的延续至多七种方向。另给出任意大公因子分支的上界。中间任意分支仍不受控。
- [奇数](r74-O/report.md)：在 R73 的临界小降分支，连续三升的可行高度对上界从二次菜单的 $X^{9/8}$ 再省一个 $(\log X)^{21/32-o(1)}$ 因子。延长固定连续 +3 块可进一步筛除。不是全轨道计数。
- [内部红队](r74-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：平方改在当前节点重置最小清分母；奇数研究回拉树随长度增长的有效筛权，避免将一个分支的低密度误报为整个原题的排除。

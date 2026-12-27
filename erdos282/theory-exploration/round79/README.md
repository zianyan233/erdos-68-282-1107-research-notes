SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 79｜OPEN_PARTIAL

接续 5c5ce83。

- [平方](r79-X/report.md)：给出两根逆向计数到普通入口网格的传递不等式。对 R77 的 3/2 型终止三项再加两根，取消入口分母平方自由限制；分母至多 Q 的这类五项词合计 $O_\epsilon(Q^{27/32+\epsilon})$。这不是全部五项词，更不是任意长度定理。
- [奇数](r79-O/report.md)：在临界约分分支，处理约分 3、9 及无约分，得到对任意偶分母中心同时成立的后续跌落条件，并保留非互素分母的整除收益。
- [内部红队](r79-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：平方用实际根对及最小分母对传递定理做双向强化，尝试处理不止两个前驱；奇数转向持续高位区间的约束，检查局部跌落是否能沿转移累积。

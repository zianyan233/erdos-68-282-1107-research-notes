SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 70｜OPEN_PARTIAL

接续 1874f83。

1. [奇数](r70-O/report.md)：仍在无界、步升至多三、$g^{3/2}/a$ 有界的分支。余因子从关于时间的指数上界降为关于历史最高分子 H 的多项式上界；全程余因子与约分之比的乘积也受 H 的多项式控制。核心是按当前分子动态决定是否给整项指数损失计费。
2. [平方](r70-X/report.md)：相邻同类精确 3:2 共振的局部状态，固定根的倍增区间、前两次提升不超过 Y，跨所有域和种子统一上界 $O(Y^{3/2}\log^2(2Y))$。输入状态计数不是初始有理数计数。
3. [内部红队](r70-redteam/report.md) · [复跑](replay.py) · [证据](replay.json)

下一步：检查奇数主素数比的乘积与真实障碍高度；平方从精确配对转向非共振的连续小提升。

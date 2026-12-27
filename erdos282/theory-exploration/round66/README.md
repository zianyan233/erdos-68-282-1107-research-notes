SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 66｜OPEN_PARTIAL

接续 66cafd0，未解决两道原题。

**奇数线**：[长上升必须支付的代价](r66-O/report.md)。去掉 R65 的事前约分和步长限制，改为同时约束二者。对固定分子的绝大多数起点，可选同一批素数，任何延迟后连续 H 次同升 s，每个素数要么整除 s，要么此前至少有一次约分含其平方。得到累计下降和等待时间下界；多个素数可以在一步里同时消失。

**平方线**：[局部可行与原分母上限分离](r66-X/report.md)。保持实际前缀，仅加两个共同晚归根就能构造在指定素数处任意精确、严格终止的另一个有理数。其分母必越过原上限；五个共同根甚至可达到 R65 未缩放的最小正范数平方余数。由此停止单纯提高局部精度或增列联合余数，下一步直接研究固定输入的分母预算。

[内部红队](r66-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

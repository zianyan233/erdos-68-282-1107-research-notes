SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 29｜OPEN_PARTIAL

接续 94fcc43。两条原题均有纸面结果，已完成同会话红队、纠偏和两次一致回放。没有 Lean 验证，也没有解出原题。

**[奇数贪心](r29-O/report.md)**：固定起始分子与合法正步长，构造真正按原规则运行的任意长无约分等步长上升。对分母以负步长为余数的整条等差数列，给出强制长度 $L$ 所需最小模数的精确一阶对数代价；其他余数若想显著节省，必须大量出现远距离导数为零的历史。这限制了仅凭长上升段排除逃逸的策略，并非无穷反例。

**[平方贪心](r29-X/report.md)**：改查隔一步回到同一平方类，不要求中间同类。相邻根除掉公因数后的平方和若由一个大素因子主导，回归会迫使两步约分损失；给出对大素数幂也适用的根计数界。尚未覆盖一般复合数。

[红队记录](r29-redteam/report.md) · [回放入口](replay.py) · [七项账本](replay.json)

下一轮：奇数线回到有界八周期，检查坏素数处的局部符号；平方线研究归一平方和本身为平方或接近平方时的精确舍入。

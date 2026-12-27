SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 56｜OPEN_PARTIAL

接续 ce2eb9d。两道原题均未解决。

**平方贪心。** 对末三根为普通选择 $5\le n<m<N$ 且其入口既约分母 $q\mid nm$ 的终止词，允许任意长前缀，原始起点分母无平方因子的恰为 $3/65,17/65,3/442$ 及各自加一。此前仅分类到末三项入口。一般三项得到 $s\mid wX^3$，将末根比值的分母整除界从十次降到三次；推出即使轨道不终止，普通根超过 13 后也不可能相隔三步两端分母都无平方因子。另有按前缀最小公倍数的不限长度计数。[证明与分类](r56-X/report.md)

**奇数贪心。** 对固定 P，把伴随素数的范围推广到对数增长的比值、长度至少 $P^{1/2+\sigma}$ 的搜索区间。对同一份例外表以外的素数，在每个指定宽度的分子高度窗口都须有大步升穿越，且分离出逆元共振弧。不能据此排除单条例外轨道。[证明](r56-O/report.md)

[内部红队](r56-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮检验同 P 短区间内两伴随素数是否可能共用两个不同斜率的穿越点；平方线直接用降次后的参数重建非单位 w，并检验前缀反推。

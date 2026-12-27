SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 46｜OPEN_PARTIAL

接续 4695f1b。两题研究、内部数学审查、修正及两次复跑。本轮结论为纸面推导，原始两个命题仍未解决。

**平方贪心：累计损失与仍然缺失的素因子不同。** 固定 $C\ge1$，取原题两个窗口中分母 q 的既约起点，按根 $n_i\le q^C$ 截止。令 $r\sim\log\log q/\log(3/2)$。对无立方因子的 q，逐步最小公倍数的真损失的对数之和除以 $\sqrt r$，依概率趋于 $\sqrt\pi$；一般 q 有修正项。另一方面，累计最小公倍数与实际余项分母的比值对数仅为 $O_{\Pr}(\log r)$。除去比例趋零的起点，**每个大于 r 的前缀素数都不缺阶**，所以任何有限终止尾都必须重新供应这些因子。还不能排除非常晚的回收。

[主结论](r46-X/report.md) · [局部计算](r46-X/local.md) · [网格转移](r46-X/transfer.md)

**奇数贪心：定位大步升。** 抽象例子说明仅靠短间距的二点重数控制不够。对真实素数倍数，利用同一对素数随间距变化的旋转，推导密集素数带持续存在时，每个足够长的局部高度窗口都必须有超额上升，适用到首次可能约分之前。还缺一般轨道上的密度或相反方向的上界。

[窗口估计](r46-O/report.md) · [抽象例子](r46-O/model.md) · [内部审查](r46-redteam/report.md) · [复跑](replay.py) · [证据](replay.json)

下一轮：平方线直接研究典型前缀后的有限尾如何同时承担这些素数，尤其能否在很少的位置完成；奇数线检验不同尺度的同时旋转能否消除密集素数带的前提。

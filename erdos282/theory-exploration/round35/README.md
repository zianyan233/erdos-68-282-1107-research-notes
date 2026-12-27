SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 35｜OPEN_PARTIAL

接续 84106f1。两原题均未解决。内部数学审计、纠错和两次回放完成。

**[奇数贪心](r35-O/report.md)**：在分子无界、最终单步上升不超过 3、约分量满足 $\limsup_{a_i\to\infty}g_i^{3/2}/a_i\le4.55$ 的假设下，某些首次损失前的最后一个素数选择之后必须出现至少 $\log_2\log P-O(1)$ 个连续合数选择。首个余因子为 3，下一个只能为 5、7、11、13；从第二个起到指定截点都两两互素、与 3 互素。临界常数 4.5 时还要求新素数对的 CRT 阻挡高度渐近达到乘积上界。尚未排除这一结构，未提高常数。

**[平方贪心](r35-X/report.md)**：首根 $X\le n<2X$，起点 $a/b$，偏差 $B=an^2-b>0$。若 $B/n=U/V$ 约简且 $a,U,V\le X^{1/1000}$，则第二步后约简分子不超过 X 的起点只有 $O(X^{.992+o(1)})$ 个（含第二步终止），不限制是否换平方类。固定可行三参数时，第二步后分子指数按起点密度趋于 3/2。这不是单条轨道的无穷结论。

[红队记录](r35-redteam/report.md) · [复跑入口](replay.py) · [证据账本](replay.json)

下一步：去掉平方线小斜率高度条件，以真实分母全区间计数；奇数线把临界 CRT 饱和解码为前后相邻分子的同余约束。

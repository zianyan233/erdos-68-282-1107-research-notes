SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 33｜OPEN_PARTIAL

接续 d85713e。原题均未解，已完成同会话红队、纠偏和双次回放。没有 Lean 或外部验证。

**[Odd Greedy](r33-O/report.md)**：对五条有界词各固定一个相位，若该词永久存活，必有无穷多个切点，其带固定同余限制的实际首返周期，剔除含小素因子或有平方因子的周期后，倍数集合仍有自然密度一。消除 R32 的额外因子 d，代价是部分相位使用多一位的素数幂模数。这里仍未排除这些周期的供应。

**[Square Greedy](r33-X/report.md)**：起始同平方类的有限窗口计数从次幂指数趋零推广到约简分子不超过相应根的 1/20 次幂。在首根位于 $[X,2X)$、观察长度至少 $(\log_2 X)/2$ 时，满足条件的起始有理数数量至多 $X^{3049/3200+o(1)}$。短窗口项有匹配的构造。没有证明一般起点一定受此约束。

[内部审计](r33-redteam/report.md) · [复跑入口](replay.py) · [十项证据](replay.json)

下一步：奇数线检验是否能将固定非 1 条件加强为非平凡主单位条件；平方线直接处理初始平方类发生变化时的根与约分，先从小偏差分子切入。

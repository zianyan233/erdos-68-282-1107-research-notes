SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 43｜OPEN_PARTIAL

接续 ac01d5f。两条原题研究、内部审查、修正及两次回放。未证明或反驳任一原命题。

**平方贪心。** 对任意固定 $C\ge1$，在原题两个窗口、每个趋于无穷的分母 q 上，除 $o(\varphi(q))$ 个既约起点外，考察截至 $q^C$ 的所选根。把任一前缀增删至多 $\lfloor0.12\log\log q\rfloor$ 项，余数都不能写成两个有理数的平方和。这包括把较早项任意放回一条假想终止尾。对所有子集形成的不同余数，还给出模两平方范数及模平方的近满秩下界。它仍允许很长的有限终止尾。[推导](r43-X/report.md)

**奇数贪心。** 把多素数同时估计从净升幅的四次方根推进到立方根。假想存活轨道的分母已有 $k\ge2$ 个 $[X,2X]$ 中不同素数的 h 次幂，固定 $h\ge2$，分子低于 $X^{h+1}/4$。到至少 $k-1$ 个幂各自损失过一次，超过 3 的步升总量至少为常数乘 $X^{h-1}k^3(\log X)^\rho$，固定 $0<\rho<1/2$。也给出首次损失前和多尺度的版本。仍缺一般轨道上的上界或幂次供应。[推导](r43-O/report.md)

[内部红队](r43-redteam/report.md) · [复跑入口](replay.py) · [证据](replay.json)

下一轮重点：平方线直接检查不限制终止高度的末项回收；奇数线处理一次幂付款与剩余分母 3 的相容性。若机制存在真实反例，局部止损而不扩大计算范围。

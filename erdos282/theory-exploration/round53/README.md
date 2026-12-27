SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 53｜OPEN_PARTIAL

接续 844f35a。两题均未解决。以下是纸面结果。

**奇数贪心。** 在无界分子、此后每次上升不超过 3 的分支，若 $a_n<P<Q$、$P^hQ\mid b_n$，P、Q 为足够大的素数，令 $\delta=Q-2P^h$。新必要条件为
$$ \delta>2Q/P,\qquad \delta^2\ge 2(1-1/P)Q . $$
原平方差下界提高一倍。若平方差仍小于 $4(1-1/P)Q$，只能是首幂、$\delta\equiv3\bmod4$，并有额外整除限制。没有排除全部素数对，也未解除步升上限。[推导](r53-O/report.md)

**平方贪心。** 对普通终止词，任取至少两项倒数平方，若它们的和仍是有理平方，设所取索引跨度 m、总词长 R、末根 N、起点分母 q，则
$$ N^{1/2^{R-2}}\le8q^{1-1/(192\cdot2^m)}. $$
还可任意删除前缀中的项、保留整个余项，这时用前缀窗口计费。对正归一化增长极限的假想无限轨道，晚期每个固定宽度的窗口都排除这类平方和。未证明终止词必须出现这类关系。[推导](r53-X/report.md)

[内部审计](r53-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

后续：平方线直接数归一化末根接近上限的起点，不再要求出现平方关系。奇数线进一步检查短距离换道在真实整除条件下的可行性。

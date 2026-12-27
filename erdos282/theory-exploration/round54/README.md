SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 54｜OPEN_PARTIAL

接续 8821e84。内部数学审查后保留两项纸面结果，两道原题均未解决。

**平方贪心：几乎每个分母上，同时控制全部起点。** 令 $\epsilon=10^{-13}$，从 0 编号。除 $O(Q^{1-\epsilon})$ 个 $[Q,2Q)$ 中的分母 q 外，在原题两个窗口中任取既约起点，实际出现的每一个 $t\ge2$ 都满足
$$ n_t^{1/2^{t-1}}\le q^{23/32-\epsilon} . $$
不再要求存在平方关系，也不先指定终止长度。核心是固定首根而改变未约分的第一余项分子，联合除数计数与两次取整。它限制根能有多大，不能排除极晚终止。[主推导](r54-X/report.md) · [短等差数列证明](r54-X/progressions.md)

**奇数贪心：把靠近两倍的素数对一起筛掉。** 在无界分子、步升至多 3 的分支，若 $a_n<P<Q$ 且 $PQ\mid b_n$，P、Q 为素数。固定 $0<\rho<1/5,\ 0\le\kappa<\rho/2$，对 $X\le P<2X$、$0<Q-2P\le C\sqrt X(\log X)^\kappa$，所有轨道合起来，可能出现的素数对数至多
$$ O(X\exp[-c(\log X)^\rho\log\log X]). $$
尚不能排除全部例外，也没证明轨道必须有这样的素数对。[联合计数](r54-O/report.md) · [局部返回排除](r54-O/switch.md)

[内部审计及纠错](r54-redteam/report.md) · [复跑脚本](replay.py) · [账本](replay.json)

下一轮：平方线尝试把剩余轨道的增长约束转化为终止所需的实际长度或相消代价；奇数线试探大范围素数对中是否仍有足够多的短间隔强制换道。

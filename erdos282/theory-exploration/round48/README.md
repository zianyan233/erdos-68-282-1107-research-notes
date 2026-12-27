SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 48｜OPEN_PARTIAL

接续 baed265。两道原题仍未解决。以下为纸面推导；内部数学审查、修订及两轮复跑不替代形式化验证。

**平方贪心：系数可由这条轨道自己生成。** 固定 $C\ge1$、$0<B<\log 2$，分母 q 趋于无穷时，原题两窗口中除 $o(\varphi(q))$ 个既约起点外，选完不超过 $q^C$ 的根后，余项不能表示为两个有理平方的加权和，哪怕两个系数都允许各自任取此前所有状态的乘积，再分别乘正整数 u、v，$uv\le(\log q)^B$。若在更晚的任意高度终止，从该尾巴任删一项，其余之和的平方类也不能由截至切点的全部状态和单个这样的小权重给出。没有证明尾巴必须压缩为这种形式。[主证明](r48-X/report.md) · [多项式估计](r48-X/character.md)

**奇数贪心：把大素数条件加入同一个筛。** 在异尺度、小带有足够多持续素数、窗口上端受限的情形，将所需大带素数数量降至 $Y/(\log Y)^{9/4-\epsilon}$，获得与两带素数个数乘积同阶的下界。仅一枚小素数时找到避开全部指定短配对的真实素数族，不能直接推广。没有推出一般轨道必然具备所需素数。[窗口定理](r48-O/report.md) · [配对方法反例](r48-O/alignment.md)

[内部红队](r48-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮转向直接约束实际终止词的不同切分，而非再扩大小权重菜单；奇数线回到不预设大带密度的首次损失与恢复。

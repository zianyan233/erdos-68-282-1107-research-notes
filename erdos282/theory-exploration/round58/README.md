SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 58｜OPEN_PARTIAL

接续 9d705d3。两道原题尚未解决。以下为内部审计后的纸面结果。

**奇数贪心。** 在分子无界、后续步升不超过 3 的假想存活分支，若当前分子小于充分大素数 P 且 $P^h Q$ 整除分母，$P<Q$ 均素，则令 $\delta=Q-2P^h,\ R=(1-1/P)Q$，有 $\delta^2>4R$。这排除了 Round 53 在 $2R$ 到 $4R$ 之间残留的分支。若 $\delta^2<7R$，还必须 $h=1$、$\delta\mid P-1$，且 $P,Q\equiv1$、$\delta\equiv19$、$(P-1)/\delta\equiv0$（模 20）。利用两步同余多出的一因子 2、模 5 分母状态和允许任意折返的有限图，不是密度推测。[证明及更大区间的精确边界](r58-O/report.md)

**平方贪心。** 以三项之和既约分母中最大平方因子的平方根 b 计，首根 $n\ll b^{32}$，比上轮直接代入的 44 次更强。对相隔四步的两个无平方因子分母状态（允许终点为 0），若后面三步是普通选择，第一根为 h，则第二根 $n\ll h^{127/4}$。关键是把第一步的约分条件转成一个不含后续大根的正整数倍数。找到一个确实发生非平凡约分的四步实例，防止过强猜测。[推导和实例](r58-X/report.md)

[红队与修正](r58-redteam/report.md) · [复跑脚本](replay.py) · [账本](replay.json)

下一轮追踪奇数线首个残余类的必要转移，平方线检验任意分母的四步回返及计数。

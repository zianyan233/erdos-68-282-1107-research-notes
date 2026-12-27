SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 60｜OPEN_PARTIAL

接续 d29e7ea。两道原题均未解决。以下是内部审查后的纸面结果。

**平方贪心。** 不再假定第三步终止。对从普通两根 $5\le n<m$ 起步的既约输入 $a/q$，固定 $w=q/\gcd(q,nm)$，得到 $q\le Q$ 下的计数主项 $C_wQ^{1/5}$，误差 $O_\epsilon(w^{5+\epsilon})$，$C_w=w^{4/5+o(1)}$。在 $w=Q^{o(1)}$ 时，从第二步之后起算，任意固定长度的取整偏移联合趋于均匀。因此对任意固定 B，这类起点中以不超过 $q^B$ 的末根终止的比例趋零。仍可能全部更晚终止。[推导及完整 w=1 分类](r60-X/report.md)

**奇数贪心。** 在无界分子、后续步升至多 3 的分支，对 $a_n<P,\ PQ\mid b_n$，$X\le P<2X$ 和 $0<Q-2P\le C\sqrt X(\log X)^\kappa$ 内的素数对，把 R54 的例外上界 $O(X\exp[-c(\log X)^\rho\log\log X])$ 从 $\rho<1/5$ 推到 $\rho<1/3$，仍需 $0\le\kappa<\rho/2$。关键是用相邻转折位置之差约束整段负跳的平方自由核。不能排除所有例外。[推导和三个移动高度的限制](r60-O/report.md)

[内部红队](r60-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮直接检查相邻两组普通根能否连续具有小 w，以及在强制间隔内能否将首处偏离的筛与其他步方程联用。

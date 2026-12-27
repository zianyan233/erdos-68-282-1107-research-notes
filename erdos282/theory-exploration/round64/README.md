SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 64｜OPEN_PARTIAL

接续 637c9d9。两道原题均未解决。

**奇数贪心：排除 R63 的两条重置。** 若新鲜尾段无限存活、后续步升至多 3，从任意 $2/b$ 必须先连续 70 次升 1。把这个条件接回上一轮从 4 到 2 的两条候选分支，分别在模 71、模 41 产生矛盾。因此从 $4/B,\ 3\mid B$ 必须连续 64 次升 3 到 196，不再需要 $27\mid B$。不能把这个结论推到无穷。[证明与证书](r64-O/report.md)

**平方贪心：共同晚归的联合余数。** 在 R63 的条件样本上，即使允许同一对晚根承担许多素数的回归，给定其任意非空子集乘积 D 和参数首位，仅列出全部单位平方的 $1/\log Q$ 也以趋于零的概率命中任何一个子集的联合目标。规则须在取样前固定，尚未证明所有真实终止尾部都能由这样的短表覆盖。[精确量词与推导](r64-X/report.md)

[内部红队](r64-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：奇数线寻找把有限受迫上升推广为结构性限制的方法；平方线把余数约束同最后两根在实数方向的大小和近似关系相接。

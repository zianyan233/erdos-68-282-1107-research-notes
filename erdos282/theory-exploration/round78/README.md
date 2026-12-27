SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 78｜OPEN_PARTIAL

接续 5057940。

- [平方](r78-X/report.md)：固定任意正有理余项，若向前加两个逆平方后分母平方自由，可行根对数至多为余项分母的任意小正幂（带常数）。进一步对 R77 的精确尾型，平方自由分母至多 Q 的五项普通起点数为 $O_\\epsilon(Q^{53/80+\\epsilon})$。审计纠正了首版程序漏掉一类分母的问题。
- [奇数](r78-O/report.md)：在 R77 的小降后若回升 1，下一步必至少跌去当前分子的 $1/(3d^4)$；若先小降，除相同的大跌外只留下带平方因子的离散负跳幅。
- [内部红队](r78-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：将双前驱除数界推广至任意入口平方部，寻求能向前迭代的条件；奇数处理第二步已经大跌时的原始输出和约分选择。

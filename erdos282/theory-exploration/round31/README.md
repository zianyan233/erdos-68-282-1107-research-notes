SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 31｜OPEN_PARTIAL

接续 5ae145f。两道原题均未解，已完成同会话数学红队、纠错、两次一致回放。未经过 Lean 或外部验证。

**[奇数贪心](r31-O/report.md)**：把上一轮的必要条件从一条八周期词扩展到五条。每条若永久存活，表中必有一个相位，在无穷多个切点各自引出无穷多个不同的私有素数，并带有指定同余限制。多数位置改用模素数平方，限制比模素数弱。没有排除这些供给，也未解决高分子分支。

**[平方贪心](r31-X/report.md)**：在前两项约简分子很小、剔除精确舍入例外时，两根平方和为完全平方的根对数上界从 $X^{1/2+o(1)}$ 降到 $X^{1/3+o(1)}$。一般近平方带的计数节省延伸到所有固定幂次小于 1 的宽度。不能把根对计数解释为轨道频率。

[同会话审计](r31-redteam/report.md) · [回放入口](replay.py) · [证据账本](replay.json)

下一步：奇数线检查这些素数的周期是否还要服从独立的约束；平方线回到被剔除的精确舍入分支，用再下一项的约简条件判断能否压缩它。

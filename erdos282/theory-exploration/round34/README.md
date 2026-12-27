SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 34｜OPEN_PARTIAL

接续 be723e8。两原题仍未解决，已完成同会话红队、修正与两次相同回放。没有 Lean 或外部验证。

**[平方贪心](r34-X/report.md)**：不再要求第一步保持平方类。若起始约简分子 a 和偏差 $B=an^2-b$ 均不超过 $X^{1/20}$、第一根 $X\le n<2X$，且首步改变平方类，第二次相减后分子不超过 X 的起点至多 $X^{97/100+o(1)}$ 个，包含该步恰好终止。与 R33 合并，同一小偏差范围内不论首步是否改类，严格运行且分子始终不超过相应根的 1/20 次幂，持续至少半个二进对数长度的起点也服从该界。这是起点计数，不是沿单轨道的概率。

**[奇数贪心](r34-O/report.md)**：五条有界词上的实际周期倍数覆盖，现在可以只用满足 $q^{p-1}\not\equiv1\bmod p^{e+1}$ 的私有素数。模数不变，剔除的剩余类从一个扩大到 p−1 个。没有证明这类素数不够用。

[红队审计](r34-redteam/report.md) · [复跑](replay.py) · [九项账本](replay.json)

下一步：平方线转向偏差与首根成固定比例的另一端；奇数线回到高分子分支，检查既有首次损失归纳中最后一个素数选择之后的合数链。

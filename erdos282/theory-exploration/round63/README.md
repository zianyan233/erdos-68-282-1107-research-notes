SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 63｜OPEN_PARTIAL

接续 8065d75。两道原题均未解决。

**奇数贪心。** 原题新鲜尾段若无限存活、后续步升至多 3，在 $4/B,\ 3\mid B$ 处，必须先连续 21 次升 3 到 67。在输入 193 以前及该处，首次偏离只能从 67 经 50、13 到 2，或从 193 经 98、85 到 2；否则连续 64 次升 3 到 196。这两种只是尚未排除的必要形状。对 G8 短障碍 $z\le5P^{h+1}/2$ 的无界分子分支，证明第一次指定素数幂损失必须落到这种 $4/B$，并给出损失前分子的模限制。[证明和计算证书说明](r63-O/report.md)

**平方贪心。** 在 R62 的普通首对样本 $q\le Q,\ w=q/\gcd(q,nm)\le Q^{1/21-\epsilon}$ 中，对任意固定 $C\ge1$，除比例趋零的起点外，可选出 $(1/2+o(1))\log\log Q$ 个同时恰一次整除 q 和 n 的 $3\bmod4$ 素数。它们各自在根高 $Q^C$ 以前未再出现；若最终终止，每个都必须在更晚的至少两个根中出现。还得到这些素数上的余数分布，不能据此认定晚归不可能。[推导与取样规则](r63-X/report.md)

[内部红队与纠错](r63-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：追踪奇数线在重置到 2 后的真实分母条件；平方线检验不同素数共用同一对晚根时的联合约束，而不是把不同素数当作不同晚根。

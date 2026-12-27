SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 57｜OPEN_PARTIAL

接续 1c194e3。两道原题均未解决，以下是带证明的局部结果。

**平方贪心｜精确极值。** 任取连续三个普通选择 $5\le n<m<N$，以三项之和的既约分母 q 定义 $w=q/\gcd(q,nm)$。对每个正整数 w，首根 n 的最大值恰为
$$ 2w^2[(1+4w^{10})^2+4w^8]. $$
每个 w 都能在原问题下窗口达到，取等的三根唯一。以前只有多项式上界，现在知道 w 的 22 次幂最优。适用于不停机轨道中的区块，但不能以此控制 w 自身。[极值证明与构造](r57-X/report.md)

**奇数贪心｜同时出现时的大步升代价。** 固定 P，在 $[2P,4P]$ 内长度 $P^{1/2+\sigma}\le U\le P^{1-\sigma}$ 的一个区间里，去除 $O(U/(D\log P))$ 个素数后，若还有 k 个伴随素数与 P 同时持续整除分母、分子从 $P^2/2$ 以下升到 $2P^2$，则至少 $\gg\min(kD,D^2)$ 个不同整数高度被大于 3 的步升穿越。$D=\lfloor(\log P)^\rho\rfloor,\ 0<\rho<13/24,\ 0<\sigma<1/4$。解决了该范围内重复计价的一部分问题，不保证每条轨道都有这些素数。[证明](r57-O/report.md)

[内部审计](r57-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：将 w 上的极值转到真实轨道两端的分母，检验平方自由前驱；奇数线尝试排除同一中心线造成的重叠或扩大伴随区间。

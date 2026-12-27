SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 65｜OPEN_PARTIAL

接续 640716f。两道原题都未解决。

- **奇数贪心**：[任意固定起始分子的长等步长段筛](r65-O/report.md)。固定分子，分母 $\le B$，令 $T=\min(B,H)$。若此前约分均不超过 $\exp(2\sqrt{\log T})$，则无论等待多久，某时能连续 H 步同升 1 或同升 3 的起点数对每个固定 A 都是 $O_A(B/(\log T)^A)$。证明允许更广步长。与 R64 不同，这是随长度变化的估计，不是把有限强迫延长到无穷。
- **平方贪心**：[任意回归次数下的整数向量代价](r65-X/report.md)。在 R63 原题样本内，一阶回归素数任意子集的积为 D 时，把所有回归根与第一根的逆比按同一单位缩放后取整数代表，连同缩放因子的欧氏长度必须至少达到 $D^{2/3-o(1)}$（概率趋一，若终止）。固定缩放为 1 时达到 $D^{1-o(1)}$。高阶另有确定性界。不再要求预先列出尾部猜测表。
- [内部红队](r65-redteam/report.md) · [复跑程序](replay.py) · [结果账本](replay.json)

下一轮：在奇数线研究第一次长上升前必须付出的约分；在平方线检查整数向量代价是否本就能被少数自由回归根满足，避免把局部下界误读成矛盾。

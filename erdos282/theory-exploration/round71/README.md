SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 71｜OPEN_PARTIAL

接续 609bae9。

- [奇数](r71-O/report.md)：从任意充分晚的相邻主素数对出发，以首次损失前的最后素数选择作为下一个索引。在无界、步升至多三、约分比有界的分支，沿这条链的实际损失比几何平均下极限至少为 9/2。若最终满足精确上限 9/2，则每个相邻主素数对的短障碍都至少是 $(1/3-o(1))P^3$。没有提高全局 9/2 常数。
- [平方](r71-X/report.md)：相邻换平方类、三次提升均不超过 B 的两步状态，除去共同倍率后，跨全部根高度和所有种子共有 $O(B^3\log^2(2B))$ 种。引用 R18 第一层定量覆盖和单位方程计数，不依赖同一轨道内的间隔。未排除提升无界或大量前缀汇入同一状态。
- [审查](r71-redteam/report.md) · [复跑代码](replay.py) · [账本](replay.json)

下一步检验奇数统一下界能否限制素数选择后首个合数的头部；平方转向把跨高度计数用于真正的终止尾部，审查共同倍率。

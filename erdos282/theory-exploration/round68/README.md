SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 68｜OPEN_PARTIAL

接续 3bba1d8。

- [奇数线](r68-O/report.md)：假设分子无界、步升至多三且 $g^{3/2}/a$ 有界。除 $\log_2\log H$ 坐标上的稀疏区间外，首次到达 H 的最后高位段内，从首次到 $0.80H$ 到首次到 $0.95H$ 之间的选择全部为素数，包括回落步骤。旧有有界合数条数结论适用范围更宽；本轮在较窄范围内把指定区间的合数清零。
- [平方线](r68-X/report.md)：给出历史因子重用率、实际增长与清分母高度之间的精确关系。重用率接近极限且入口代价可忽略时，同平方类三连的占比趋零，至少约一半相邻状态须换类。关键局部排除只看三个严格步骤，不再要求无限轨道或长距离前瞻；需同时满足增长和提升条件。
- [内部红队](r68-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

后续直接检验两条缺口：能否绕开异常 3 幂、单靠同类二次范数能否压缩重用极限附近的可行模式。两原题尚未解决。

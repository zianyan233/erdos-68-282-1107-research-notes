SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 72｜OPEN_PARTIAL

接续 83c8180。

- [平方](r72-X/report.md)：终止三项与四项有真实区别。三项即便固定提升为 $(18,2,1)$、入口用最小平方清分母尺度，也有无穷多种去公因子后的根元组。四项若四个提升均不超过 B，则所有根高度合计只有 $O(B^3\log^2(2B))$ 种方向；每个方向的倍数也只有有限多个，但未给它们的多项式界。
- [奇数](r72-O/report.md)：在无界、步升至多三、最终精确满足 $g^{3/2}\le 9a/2$ 的分支，素数选择之后紧接合数选择时，两次选择之间分子必须下降。若只降一，则入口分母不含 3，后续头部受两个显式分支限制。
- [内部审查](r72-redteam/report.md) · [复跑代码](replay.py) · [账本](replay.json)

后续从末端四项向更长终止词推进，研究能否取消对单个提升的独立求和；奇数检验首个合数之前的单位回落能否继续。

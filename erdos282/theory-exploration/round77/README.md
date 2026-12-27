SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 77｜OPEN_PARTIAL

接续 a808cda。

- [平方](r77-X/report.md)：R72 中无限多方向的 3/2 末三项结构不能出现在平方自由分母起步的普通四项终止词中。该结构自身在分母至多 Q 时有恰为 $\Theta(Q^{1/4})$ 个输入，末根上界 $O(Q^{9/8})$ 且幂次可达。仅精确结构定理，不是所有三项或四项的结论。
- [奇数](r77-O/report.md)：把小幅回落后两步的限制扩展到带下降的情形，并将按高度对计数的稀疏性推过原来的四次根门槛。对固定小跳幅且 $T\le X^{2/3-\delta}$，允许的高度对至多 $O(X\sqrt T)$。
- [内部红队](r77-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一步：平方追查再向前一步能否仍从平方自由分母进入精确 3/2 尾；奇数从固定小跳幅转向小回落后再一次任意大小回落的间隔。

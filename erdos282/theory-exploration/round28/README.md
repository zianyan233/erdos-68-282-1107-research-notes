SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 28｜OPEN_PARTIAL

接续 41fe97f。研究、同会话数学红队、纠错、两次一致回放完成。两道原题均未解决，无 Lean 或外审结论。

**[奇数贪心](r28-O/report.md)**：净增量 $G$ 的爬升中，几乎每一层的首次跨越以无约分等步长上升结束。可保证的长度范围从 $(\log G)^\rho,\ \rho<1/3$ 提高到任意固定 $\rho<1/2$。仍要求固定上升上限 $J\le1\,002\,000$，或总超额满足 $m(1+E)=o(G)$。核心是八个不同高度的逆像筛和同时失效的计数，已纠正额外偏移量漏计。不是迭代时间密度。

**[平方贪心](r28-X/report.md)**：在实际约简分子为次幂指数趋零的分支，不再要求连续三个余项同平方类。同类相邻一对已经足够推出下一根增长指数至多 $16/9+o(1)$；精确减半时至多 $18/11+o(1)$，且约分损失指数至少 $4/11-o(1)$。零常数项特例用三次、五次多项式分开排除。不能推出余项必然同类。

[内部审计](r28-redteam/report.md) · [回放入口](replay.py) · [十一项账本](replay.json)

下一轮从首次跨越统计转向等步长块中的分母约束；平方线研究跨一步回到同类时的整除关系，而非预设相邻同类。

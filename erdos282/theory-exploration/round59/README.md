SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 59｜OPEN_PARTIAL

接续 be7b09c。两个原题未解决。以下为内部纸面推导与有限验证。

**奇数贪心。** 对无界分子、后续步升至多 3 的存活分支，沿用 R58 的近界素数对假设。若 $\delta^2<7(1-1/P)Q$，则 $\delta=Q-2P$，$k=(P-1)/\delta$ 必为 **140 的倍数**，且 $\delta$ 模 140 只能是 39 或 119。更重要的是，四个指定高度都必须出现同一段步升 $3,3,-1,3,3$。另一方面，任取固定模数和有限组指定间隔，若各段之间可以重新选分母，仅靠这些局部步方程和符号条件不能全排除。下一步应检验真实高度上的因子或不同段间的传递。[证明与界限](r59-O/report.md)

**平方贪心。** 对连续四根 $h<n<m<N$、后三根为普通选择的区块，设 b 是后三项既约分母中最大平方因子的平方根。固定 H 为四项和相应平方部分根的任意倍数，不设根高上限，满足 $b^{32}/n\le K$ 的不同区块数至多 $O_\epsilon(H^\epsilon K^{2/3+\epsilon})$。通过对起点平方部分和前缀最小公倍数加权，也得到任意长度的终止词计数。没有覆盖全部终止词。[证明](r59-X/report.md)

[内部审计](r59-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：平方线把三根公式改成两根后的任意实余量，检验能否消除已知尾长；奇数线追踪四个强制切换中心上的真实整数因子限制。

SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 51｜OPEN_PARTIAL

接续 fbed5b3。两个原题都未解决；以下为纸面证明，非形式化认证。

**平方贪心。** 这次不改变起点分母。若一个分母 q 的起点恰好走 R 步终止，$R\ge3$，末根为 N，则
$$ N^{1/2^{R-2}}\ll q/(\log(2q))^{1/102400}. $$
普通区段在倒数第三根或更早出现相邻余项之比是有理平方，右侧可换成 $O(q^{7/8})$。互不重叠的非退化重复可以累积节省。前者对任意长度都用同一常数，但不是独立于长度的末根上界。[证明、退化出口与三根加强](r51-X/report.md)

**奇数贪心。** 在下降落点多回看一步，得到四次方程的额外局部排除，并控制三个例外条件重叠的计数。若分母在净上升 G 的整段中持续含素数 $3<p\le(\log G)^\rho$，累计超过 3 的上升超额 $\gg_\rho G/p$。允许的指数从严格小于 $513/1024$ 提高到严格小于 $21/40$。没有一般超额上界。[证明与计数表](r51-O/report.md)

[红队审计](r51-redteam/report.md) · [复跑入口](replay.py) · [账本](replay.json)

后续：检验非相邻的任意平方类关系是否也必付出增长损失；奇数线处理更深逆像中重复分支和额外权重。

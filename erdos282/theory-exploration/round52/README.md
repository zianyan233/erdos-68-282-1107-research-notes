SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 52｜OPEN_PARTIAL

接续 7cde0f3。两个原始问题均未解决。以下是纸面推导。

**平方贪心：任意子集，而非仅相邻两项。** 设分母 q 的起点在 R 步终止，末根 N。若在末根之前有一组余项相乘为有理平方，其首尾索引差为 k，则
$$ N^{1/2^{R-2}}\ll q^{1-1/(96\cdot 2^k)}. $$
方法是用首一整数多项式把每个余项平方类关系变成一个平方值问题；真正的多项式平方只来自精确减半。假如一条无限有理轨道满足 $\lim 2^{-i}\log n_i>0$，那么每种固定长度的连续余项最终都必须平方类线性无关，且前 j 项的秩至少为 $\log_2 j-\log_2\log_2 j+\omega(1)$。没有证明该极限必为正，或所有终止词都出现所需关系。[窗口定理](r52-X/report.md) · [无限轨道的代价](r52-X/mass.md)

**奇数贪心：补回一类原来失效的局部测试。** 在净上升 G 的区段内若素数 $3<p\le(\log G)^\rho$ 持续整除既约分母，则超过 3 的累计上升超额至少为常数乘 $G/p$。指数范围由严格小于 $21/40$ 提高至严格小于 $13/24$。本轮没有推出超额的上界。[证明](r52-O/report.md)

[内部审计与纠错](r52-redteam/report.md) · [复跑程序](replay.py) · [账本](replay.json)

后续：平方线考察真实尾项的加法组合，而非仅余项之间的乘法关系；奇数线回到首个素数幂损失前能否跨过更短的双素数障碍。

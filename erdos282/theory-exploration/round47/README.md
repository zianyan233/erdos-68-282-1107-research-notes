SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 47｜OPEN_PARTIAL

接续 0e79903。两道原题都还没有解出。研究、内部反向检查、纠错及两次复跑；以下均为依赖前轮论证的纸面结果。

**平方贪心：排除带权的两平方压缩。** 固定 $C\ge1$、$0<B<\log 2$。在原题两个窗口，分母 q 趋于无穷时，除去 $o(\varphi(q))$ 个既约起点，截至根 $q^C$ 的每个前缀余数都不能写成 $u x^2+v y^2$，其中 x、y 是任意有理数，u、v 是正整数且 $uv\le(\log q)^B$。如果存在终止尾，删去其中任意一项后，剩下的和所属的正平方类的无平方因子代表必超过这一阈值。还证明任意两块的比值平方类很小，就必须有很多大素数同时以奇数阶进入两块的分子。并未证明一定存在这种压缩。[两块定理](r47-X/binary.md) · [另一组素数对一般分块的限制](r47-X/report.md)

**奇数贪心：异尺度的局部代价。** 若一段净上升期间分母持续带有 $[X,2X]$ 中 a 个素数、$[Y,2Y]$ 中 k 个素数，$4\le X\le Y$，大带满足密度条件，那么在规定范围内每个宽 $\sigma XY$ 的高度窗口，超过 3 的步升跨过的不同整数层至少为常数乘 $\alpha\sigma^2ak$，$\alpha=\min(1,k\log Y/Y)$。小带只需一枚素数也适用。还没有证明一般轨道满足持续性与大带密度。[推导](r47-O/report.md)

[内部红队与两处数学纠错](r47-redteam/report.md) · [复跑入口](replay.py) · [证据](replay.json)

下一轮：平方线检验能否让两块的系数来自轨道自身而非固定小整数；奇数线检验稀疏大带能否不用逆元平均，或是否有不可去掉的聚集例外。

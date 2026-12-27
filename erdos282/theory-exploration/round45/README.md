SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 45｜OPEN_PARTIAL

接续 fdd77a0。两题研究、内部审查、纠错与两次回放。本轮没有证明或反驳任何一个原命题。

**平方贪心。** 无论末根如何分解、终止多晚，早期约 $r\sim\log\log q/\log(3/2)$ 枚所选根都能给出一个整除 R44 全词商 U 的整数 B。对每个趋于无穷的分母，在两个窗口除 $o(\varphi(q))$ 个既约起点外，$\log B=(1+o(1))r\log r$。对每个固定 $C\ge0$，有限终止且 $U\le e^{Cr}$ 的起点数至多 $\varphi(q)\exp[-r\log\log r+O_C(r)]$。这排除了接近取等的典型终止方式，不排除 U 很大。[证明与量词](r45-X/report.md)

**奇数贪心。** 对 R44 的密集素数带，不引入三素数独立性，把一次幂清除推进到多尺度二择一：要么累计超额有额外的对数幂增益，要么在至少 1000 个分离尺度必须有大量超过原平方根聚集阈值一个幂因子的障碍。第二种可能仍开放。[证明与参数](r45-O/report.md)

[内部审查](r45-redteam/report.md) · [回放入口](replay.py) · [证据](replay.json)

下一轮：平方线检查早期额外因子是否能强制整个后续过程的约分量增长；奇数线测试只靠二元间距上界能否进一步排除多尺度集中，并尝试利用实际素数倍数的额外结构。

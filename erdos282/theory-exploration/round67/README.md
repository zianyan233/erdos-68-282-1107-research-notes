SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 67｜OPEN_PARTIAL

承接 59f9876。两道原题仍未解决。

**奇数线**：[消失次序与同时消失的代价](r67-O/report.md)。从低于一批分母素数的分子出发，若后续步升至多 3，被追踪的素数只能由小到大逐个首次消失。放开步升上限后，同步消失和乱序消失的代价可累加，即使轨道多次经过同一高度也成立。结合 R66 的筛，首次到达高位就能强迫多次不同的大约分（有总超额限制），不再要求出现连续等步长上升。

**平方线**：[末根素因子出现时间与高度上界](r67-X/report.md)。对所有有限普通终止词，把各素数达到最高阶的具体位置写进高度估计。倒数两根在同一惰性素数上阶数不同且原分母未付足时，至少再多一份素数幂代价。没有证明这部分对一般终止词必然足够大。

[内部红队](r67-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：考察素数首次消失后重新出现的限制，以及平方线的分母预算能否在真正需要的无界长度上产生增长底数约束。

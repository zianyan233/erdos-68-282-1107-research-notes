SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 39｜OPEN_PARTIAL

接续 16d0fc2。研究、内部红队和两次复跑完成。两道原题都未解决。

**平方贪心。** 对每个整数分母 q 的原题两个窗口，从第一个超过 $q^{1/3}$ 的根开始，再走任意预先固定的 k 步。记此时的根为 m、此前含本步的根积为 P、剩余约简分母为 B。纸面推导得到：对任意固定 $\epsilon>0$，除去 $o(\varphi(q))$ 个起点，余项仍为正且
$$ 1\le qP^2/B\le q^\epsilon . $$
这比仅证明还没终止更强：截至这里，连累计约分都很小。关键在于用整数多项式同时记录旧根，并用公差与最高系数的奇偶条件保证结式非零。尾部若终止，后续根的最小公倍数必须几乎补回旧积，**但无界长的尾部仍可能做到**。

[平方证明](r39-X/report.md) · [实网格](r39-redteam/grid.py)

**奇数贪心。** 分子无界、最终每次上升至多 3 时，去掉 R38 的约分临界上界。若当前分子为 Y，分母含 k 个位于 $[X,2X]$ 的不同素数，$k\ge2$ 且 X 充分大，则
$$Y\ge (X-14)(X^2/2)^{k-2}.$$
多个不相交的素数组共享同一上限；正文还处理了素数幂。仍允许相距很远的素数以及更大步升。

[奇数证明](r39-O/report.md) · [内部审查](r39-redteam/report.md) · [运行入口](replay.py) · [证据账本](replay.json)

下一步：平方线研究非终止之外的尾部首次大约分，奇数线检验有大步升时的有限区间支付。没有对外提交。

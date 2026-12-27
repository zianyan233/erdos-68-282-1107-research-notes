SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 30｜OPEN_PARTIAL

接续 882906e。两道原题均未解。已做同会话数学红队、纠错、双次一致回放，未做 Lean 验证。

**[奇数贪心](r30-O/report.md)**：第一条有界八周期词若能永久存活，必有一个指定相位（6、0、4 之一）在无限多个切点各自引出无穷多个互不共用的素数，且不等于指定模数（11 或 13）下的 1。取消了 R25 的额外好素数触发条件，代价是不能指定周期或保证奇数重数。这不排除该词。

**[平方贪心](r30-X/report.md)**：从单位分数出发，若两步后正余项与起点之比是有理平方，则两根平方和不可能是完全平方，另得上下两侧不同的间隔界。下侧界要求无穷尾的约简分子为次幂指数趋零。对一般小分子给出近平方根对计数，不要求同类回归，须分离精确舍入例外。

[内部审计](r30-redteam/report.md) · [回放](replay.py) · [七项证据](replay.json)

接下来检验其余有界词是否容许同样的角分量探针；平方线把整除约束与完全平方的参数化合并，检验是否还能排除或压缩可行根对。

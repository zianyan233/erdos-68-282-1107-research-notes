SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 62｜OPEN_PARTIAL

接续 f36398c。两道原题均未解决。

**平方贪心：终止必须在极远处重新供应几乎整个首对乘积。** 在 R60 的普通首对 $5\le n<m$ 样本中，固定 $w=q/\gcd(q,nm)\le Q^{1/21-\epsilon}$，$q\le Q$。对任意固定 C，除比例趋零的起点外，轨道会越过 $Q^C$；若最终终止，越过之后的根的最小公倍数 L 必须满足 $nm/\gcd(nm,L)=Q^{o(1)}$，且 $nm=(Q/w)Q^{o(1)}$。这是对稀疏族的比例结论，不是一个永不终止的反例。[推导](r62-X/report.md)

**奇数贪心：把多次折返纳入联合筛。** 对无界分子、后续步升至多 3、$a_n<P,\ PQ\mid b_n$ 的原题分支，若 $X\le P<2X,\ 0<Q-2P\le C\sqrt X(\log X)^\kappa$，素数对例外集的拉伸指数节省现在允许任意 $\kappa<13/48$，原 R60 为 $\kappa<1/6$。在更宽的带内另给出两项上界，区分极短逆位移；未排除全部例外。[证明与参数范围](r62-O/report.md)

[内部审计与纠错](r62-redteam/report.md) · [复跑](replay.py) · [账本](replay.json)

下一轮：平方线检查跨越因子以什么同余条件回归，特别是首对本身已带入分母的素数；奇数线检查在极短逆位移区能否利用 m 的因子结构，避免把这一整区当作例外。

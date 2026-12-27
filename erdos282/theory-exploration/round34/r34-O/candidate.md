SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R34-O | Replace the non-1 test by a principal-unit test

Use the absolute phase choice in [R33](../../round33/r33-O/report.md). Ask for $q^{p-1}\ne1\bmod p^h$ for one fixed h. This would exclude the entire group of lifted nonzero residues of order dividing p-1 rather than only 1. The clique argument with angular components raised to p-1 should survive; in restoration the two arguments already agree after stripping through one digit, so equality of powers restores all h digits by unit derivative. The problem is forcing the limit Y to be periodic.

The [coarse graph](principal.py) leaves branching in four cases. Refine only mixed or surviving edges by extending right itineraries through one or two extra symbols (compute lifts by digit inversion). For a constant powered colour it suffices that all recurrent components are **simple cycles**, not necessarily reversal. Force the shifts divisible by a common multiple of their periods before passing to the limit. Bound adjacent cancellation orders along those cycles and choose h high enough for restoration if orders vary. Watch for adjacent zero sums: exact zeros imply constant tails but finite observations may lose all digits.

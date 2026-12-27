SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R29 | Internal mathematical red team

This is a same-session mathematical review with separate test paths, not a Lean proof or external referee report.

## Odd

* **Rejected extrapolation.** A unique surviving residue between two singular rows at 3 or 19 does not give a unique lift. In the normalized coordinate $x=(a/v-1)(b/v+1)$ the update is $x'=x+x^2/t^2$, $t=a/v-1$. Upon rescaling at multiples of $p$, one cannot reimpose the original unit constraint on the rescaled variable. For instance modulo 3 the effective map sends 1 at $t=1$ to 2 at $t=2$ and then to 0. No induction on uniqueness is used.
* **Boundary cases.** Use all $L+1$ heads, including the final reduced state. The prime 2 is never charged as a singleton, since integrality of a choice is weaker than oddness. Start the telescoping induction at $X_1$; a prime of $A-v$ may cost digits at the initial point. The first prime hit with an invertible derivative forces a second digit only when a later hit exists (or the first head itself needs more digits).
* [Actual greedy iteration](../r29-O/cylinder.py) starts with the reduced fraction and picks odd denominators by division independently of the recurrence: 348 inputs, final denominator bit length up to 138,816. [Separate lift check](audit_o.py) finds 1,024 nonsingular and 450 singular local examples. All nonsingular examples reach the prescribed bad lift; 136 short critical witnesses were checked against rational critical numerators. A singular derivative does not assert that one digit suffices.
* The centered progression result gives no lower bound on a single seed, and no diagonal passage from long finite ascents to one nonterminating orbit.

## Square

* **Denominator pitfall.** Removing every prime of $g$ from the primitive norm could discard a large power. The proof only charges $J_p$ to the second-step cancellation and retains the rest. A large prime and a large power of a small prime are not interchangeable in the loss bound. The factor 2 is excluded because the two signs need not be coprime there.
* [Generated rows](../r29-X/skip.py) include 21,772 strict intervening changes among 21,781 parameterized returns. [Signed factor test](../r29-X/split.py) checks both nontrivial signs as well as tied factors. [Independent reduced inputs](audit_x.py) select returns by testing the rational ratio, recover cancellation from the unreduced numerator and check 4,097 prime-power occurrences on 1,604 returns. There are 126 prime norms, so prime norms are emphatically not excluded unconditionally. The audit includes 77 tied odd prime powers.
* The root count is across starting fractions with fixed first root. It cannot be multiplied across windows, and the full range of composite norms is not controlled.

Both original targets remain open in this project.

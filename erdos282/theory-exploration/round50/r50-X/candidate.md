SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R50-X | Can the whole R49 obstruction coexist with actual finite tails?

Test this sharp limitation instead of enlarging the list of signs. Fix a rational start in an original open window and a nonterminal prefix with positive margin, keeping all denominator primes of the start and prefix and any finite list of other primes (e.g. all private witnesses). Prescribe any finite precision there and real precision. Can one find a nearby **terminating** start preserving this prefix and all tests, whose reduced denominator is the original q times powers of only two fresh primes, and whose extra greedy tail has absolutely bounded length? This does not keep q fixed. Require arbitrarily large first appended root; explicitly mark the height leak. Compare the existing fixed-local shadows at R5 and R9.

Candidate construction: choose C supported at the tested primes clearing the target tail R via $C^2 R$ integral. Use roots C times powers of two new primes. Modulo the required precision (including $C^2$) make the inverse-square sum after scaling equal
$$ x^2+x^6+y^2+k. $$
The variables are inverse residues of the primes, realized via progression primes. Extra k terms are powers with exponents 0 modulo the unit period. Exponents can always be lifted to enforce strict greedy gaps. For large p use [R48](../../round48/r48-X/character.md) after removing square factors of $r-x^6-x^2$: never a constant times a square in odd characteristic, as coefficient comparison shows. Demand both variables nonzero and lift through y. For the finitely many exceptional small primes choose k by CRT so x=y=1 initially works (modulo 8 at 2); lift y. Thus k can be bounded independently of the starting data. Test for an explicit small menu and a self-contained bound; determine what happens to rational heights and the exact reduced denominator. The [finite test](pattern.py) found misses only at 3,5,7,11 through 599 for the sixth power, whereas the fourth power has an infinite candidate obstruction. This does not yet prove coverage for every large p.

This would separate an actual finite terminal model with private signs from one at the **same height cutoff tied to its own denominator**. Do not describe it as an original counterexample.

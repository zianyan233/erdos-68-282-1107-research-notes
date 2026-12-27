SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R64-O | Both of the apparent resets are impossible

On the original fresh odd greedy suffix assume infinite survival with all subsequent rises at most three. Then the following two implications hold, **without** any unboundedness assumption:

1. At any reduced state $2/b$, the next 70 jumps are +1, through the move $71\to72$.
2. At any reduced state $4/B$ with $3\mid B$, the next 64 jumps are +3, through the move $193\to196$.

The first implication is a finite computation on necessary conditions. The second removes both exceptions of [R63](../../round63/r63-O/report.md) by using the first implication **on the very same denominator trajectory**. An independently chosen restart at 2 need not give a contradiction.

## 1. The free restart

Use [unit.py](unit.py) starting at height 2 with all odd denominators, allowing every residue including zero at odd primes. Use the [R63 choice transfer](../../round63/r63-redteam/choices.py) with the list through 251 from [its driver](../../round63/r63-redteam/escape.py). At each $x=2,\ldots,71$ separately retain the continuation $x\to x+1$ and try every other next numerator and cancellation. Continue each departure branch without further restrictions on its shape, keeping the previous height, previous cancellation and separate local denominator sets as in R63. The largest depth of a nonempty departure layer is 18 (including departure); **all** alternative layers die before the safety limit. Thus an infinite path must take the unit step at every one of these inputs.

For an independent implementation, [unit2.py](../r64-redteam/unit2.py) uses [R63 denominator lifting](../../round63/r63-O/local.py), different prime powers, no two-step congruence, no preceding height in its state, and the same unrestricted starting condition at odd primes. It tests the same alternatives; again every one dies. These projections lose information at lifts and mergers, but cannot exclude an actual continuation, by R63 §2. In particular the proof does not infer necessity just by following the candidate +1 itinerary.

## 2. A single prime across the reset

The only possible first departures from +3 at 4 through input 193 in R63 were
$$
 67\xrightarrow{1}50\xrightarrow{1}13\xrightarrow{9}2,
 \qquad
 193\xrightarrow{3}98\xrightarrow{1}85\xrightarrow{81}2,
$$
with cancellation labels. By §1 the ensuing ascent from 2 would be by ones through input 71. Work modulo one prime p, on a path with current height a, next height y, cancellation g and current denominator residue b. At every input with $p\nmid ag$ the next residue is forced:
$$ b'\equiv b(b+gy)/(ag)\bmod p . $$
If the ascent reaches input p and next rises to $p+1$, it needs $b_p=-1\bmod p$. Start with **every** residue at the indicated height; this drops even the condition of coprimality.

|departure|p|start of calculation|possible residues on landing at 2|residues at p|
|---|---:|---:|---|---|
|67|71|4|0,18,60|0|
|193|41|85 on the **ascent by threes**|0,3|0,16|

For the second row the earlier ascent crosses a multiple of 41 at 82, so no division is made there: restart the bound at 85, then go by threes to 193 and only then follow the drops, including a second visit to 85. All inputs through the move into p are units at p, as are the cancellations. Neither last column contains $-1$. The [forward residue check](block.py) uses exactly these recurrences; the [backward check](../r64-redteam/reverse.py) starts from $-1$ at p and tries all choices d with $b=ad-gy,\ bd=gb'$ modulo p. No possible predecessor at the indicated start remains. This proves the second assertion.

## 3. Effect and boundary

In particular every first loss in [R63 §3](../../round63/r63-O/report.md) must continue from 4 all the way to 196 along the same lane. At every input in this stretch the incoming denominator remains divisible by 3. The result does not prove that a departure at a still larger height is impossible. In fact local agreement with any fixed finite +3 stretch alone cannot give an impossibility argument: the formal state $b=-3,d=1$ satisfies each step, and positive denominators congruent to $-3$ modulo a multiple of $2\prod a$ for the finitely many inputs a can follow it to that depth (take the multiple also divisible by 3). Indeed one step loses at most the current a from the modulus in the formula for $b'$; retain twice the product of all remaining inputs **including the final height** so that reducedness holds also at the last step. Equivalently enlarge the initial modulus by the final height. Choose the initial denominator sufficiently large that choices exceed any fixed used prefix. The obstruction proved here is at the change of lane, not the mere feasibility of long constant finite words.

SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R82-X | A five-term determinant obstruction after a rational square

**Paper result for the original square greedy rule.** No termination assumption is used in §§1–4. Consider any strict ordinary choice n from a rational square state $P^2/Q^2$, $P,Q$ positive integers. Put
$$
 r=Pn-Q>0,\quad B=nQ,\quad u=(Pn)^2-Q^2,\qquad
 m=\left\lceil B/\sqrt u\right\rceil,\qquad w=\frac{m}{(m,B)}.
$$
We use $n\ge5$, so m is the actual next root. Its input is $u/B^2$. The integer w is the new factor beyond B; it is a lower bound for the new multiplier of the **minimal** square clearer of $u/B^2$ on adjoining m. It need not be a new factor beyond an unrelated larger history.

**Theorem.** With an absolute implied constant,
$$
 \boxed{w\gg\frac{u^{3/10}}{P^{4/5}r^{12/5}}.} \tag{1}
$$
If $u$ is a square the right side is still allowed, but the proof below explains how to handle the possibility of immediate equality. For any fixed P this gives $w\gg_P Q^{3/10}$ on strict choices as $Q\to\infty$, since $1\le r<P$. A direct integrality bound from the positive next lift alone gives only $Q^{1/4}$ here.

**Endpoint version.** Also allow $P=1,Q=a,n=a+1$ (a strict-endpoint *auxiliary* choice), so $u=2a+1$, $B=a(a+1)$, $r=1$. Then m is the ordinary first root of the actual rational $\Delta_a=a^{-2}-(a+1)^{-2}$ in [R81-X](../../round81/r81-X/report.md), not a modified greedy problem. For every sufficiently large a,
$$
 \boxed{w^5\left(\left|1-(8\theta)^4\right|+u^{-1/2}\right)\gg u^{3/2},
 \qquad \theta=m-B/\sqrt u.} \tag{2}
$$
Moreover, if along an unbounded sequence of labels $V=u w^2-(B/(m,B))^2$ is $u^{o(1)}$ but never 1, then $w\ge u^{1/2-o(1)}$. These are deterministic, not almost-all, statements.

## 1. Integrality at the next step

Write
$$ g=(B,m),\quad s=B/g,\quad
 V=u w^2-s^2,\quad b=r^4. $$
Then $(s,w)=1$ and $u^2-b=4P r^2 B$. The last identity, including the **small** residue $r^4$, is crucial. For the theorem it suffices to treat
$$ u\ge 10^6 P^2 r^8 $$
since otherwise the right side of (1) is bounded absolutely. In this range $B=(u^2-b)/(4Pr^2)$, $m\asymp B/\sqrt u$. If $V=0$, $w=1$ and $s=\sqrt u$ by coprimality, so $s\mid B$ and $s\mid b$. This would give $u\le r^8$, impossible. Thus $V>0$. We have
$$
 V/w^2=u\left(2\theta/m-\theta^2/m^2\right)\le 9Pr^2/\sqrt u,\qquad
 s\asymp w\sqrt u. \tag{3}
$$
In particular $V^2<b w^4/2$. The integer
$$ K=(b w^2-uV)/s $$
exists since $s\mid u^2-b$ and $V=u w^2-s^2$. Set
$$
 C_2=w^2,\qquad C_3=K w^2+V s=\frac{b w^4-V^2}{s},\qquad
 C_{i+1}=K C_i+bV C_{i-1}\quad(i\ge3).
$$
All are integers. The determinant identity is
$$
 C_{i-1}C_{i+1}-C_i^2=V^3(-bV)^{i-3}\quad(i\ge3). \tag{4}
$$
Indeed $C_2 C_4-C_3^2=V(b w^4-s C_3)=V^3$, and the recurrence multiplies each determinant by $-bV$.

## 2. The fifth integer

By (3)–(4),
$$
 C_3\asymp\frac{b w^3}{\sqrt u},\quad
 0<C_4=\frac{C_3^2+V^3}{w^2}
 \ll\frac{b^2 w^4}{u}\left(1+\frac{P^3}{r^2\sqrt u}\right),\quad
 C_5=\frac{C_4^2-bV^4}{C_3}.
$$
Consequently
$$
 |C_5|\ll
 \frac{b^3 w^5}{u^{3/2}}\left[
  \left(1+\frac{P^3}{r^2\sqrt u}\right)^2+P^4
 \right]
 \ll\frac{P^4 r^{12} w^5}{u^{3/2}}. \tag{5}
$$
When $C_5\ne0$, this proves (1). When $C_5=0$, $C_4=r^2 V^2$ and $C_3^2=V^2((rw)^2-V)$. Thus $(rw)^2-V$ is an integer square **strictly below** $(rw)^2$ and so $V\ge2rw-1\ge rw$. Equation (3) gives $w\gg\sqrt u/(Pr)$, which implies (1) under the displayed large-u assumption. This handles the zero determinant alternative without assuming a generic offset.

The endpoint case admits a stronger check. Here $(s,u)=1$ since $(B,u)=1$; also $(s,V)=(w,V)=1$. Reducing $K s=w^2-uV$ gives $(K,V)=1$, so $(C_i,V)=1$ for all $i\ge2$ by the recurrence. Hence $C_5=0$ would force $V=1$, and $C_3^2=w^2-1$ would force $w=1,C_3=0$, impossible by (3).

## 3. Offset sensitivity and small lifts

At an endpoint, (3) more precisely gives $V\sqrt u/w^2=8\theta+O(u^{-3/2})$ uniformly for $0<\theta<1$ by $m=(u^2-1)/(4\sqrt u)+\theta$. Thus
$$
 C_3=\frac{w^3}{\sqrt u}(1+O(u^{-1})),\qquad
 C_4=\frac{w^4}u(1+O(u^{-1/2})),\qquad
 C_5=\frac{w^5}{u^{3/2}}\left(1-(8\theta)^4+O(u^{-1/2})\right).
$$
Since $C_5$ is a nonzero integer, this proves (2). For instance, proximity $|\theta-1/8|\le u^{-1/2}$ implies $w\gg u^{2/5}$, without asserting that such encounters occur infinitely often.

For the last assertion extend the endpoint sequence to $C_0=u,C_1=s$; the same recurrence holds from the start. Its roots are
$$ \lambda,\mu=\tfrac12(K\pm\sqrt{K^2+4V}),\qquad
 C_i=\alpha\lambda^i+\beta\mu^i,\quad
 \alpha+\beta=u,\quad \alpha\beta=V/(K^2+4V). \tag{6}
$$
The final identity follows from $C_0 C_2-C_1^2=V$. Suppose $V>1$ but $V=u^{o(1)}$, and on a subsequence $w=u^{1/2-\delta+o(1)}$ for some fixed $\delta>0$; such a subsequence exists if the claim fails, by boundedness of the log ratios. Then $K<0$ and $|K|=u^{\delta+o(1)}$; $\lambda=u^{-\delta+o(1)}$, $|\mu|=u^{\delta+o(1)}$. Both weights in (6) are positive, and $C_1=s>0$ forces $\alpha\asymp u$. Therefore $\beta=u^{-1-2\delta+o(1)}$. Choose a fixed integer j with $1/\delta<j<2+1/\delta$. Each summand in (6) tends to zero, contradicting the nonzero integrality of $C_j$ (coprimality with $V>1$). The hypothesis $V\ne1$ is used here, not silently imposed on (1)–(2).

## 4. The Pell identity behind the recurrence

At an endpoint set $R=(u^2-1)/s=4g$. Then $s=Ku+VR$, so
$$ u^2-KuR-VR^2=1,\qquad
 (u-2Kg)^2-(K^2+4V)(2g)^2=1 .
$$
Indeed $s-Ku=V(u^2-1)/s$ by the definition of K. Thus a Pell equation is present even for a nonterminal first subtraction, together with the square requirement $C_2=w^2$. This does **not** supply arbitrary solutions: the sign, the ceiling inequality (3), and the exact positivity of $u,s,w$ still matter.


## 5. Exact audit family at an endpoint

For $a\ge5$, $\Delta_a$ never has a one-term expansion: $u$ is coprime to $B>0$ and $u>1$, so $B/\sqrt u$ cannot be integral. It has exactly two terms $m,N$ if and only if there are positive integers $s>h$, w and $\ell$ such that
$$
 (s,h)=1,\quad B=\ell sh,\quad s^2+h^2=u w^2,\qquad
 m=\ell wh,\quad N=\ell ws,\quad (m-1)^2u<B^2.
 \tag{7}
$$
Indeed the post-m remainder is $V/(Bw)^2$. For equality at N one must have $V=h^2$ and $N=B w/h=g s w/h$. Since $(V,sw)=1$, $h\mid g$, so write $g=\ell h$. Conversely (7) gives the exact sum, strict ordinary first choice, and $(w,s)=(w,h)=1$ by the norm equation. Thus the w in (7) really is $m/(B,m)$. In particular s and h are of opposite parity, w is odd and $u=1\bmod4$, so a is even. Every inert prime dividing $a+1$ must divide neither s nor h, since $u=-1\bmod p$ and $w$ is a unit if either s or h vanishes. Hence the entire inert part of $a+1$ divides $\ell$. No analogous unrestricted assertion is made about primes dividing a.

For a search bounded by w, note $w=1$ or $w=1\bmod4$ since $-1$ is a square modulo $w^2$ and w is odd. For $u\ge11$ the exact offset formula gives
$$
 h^2/w^2<2u^{3/2}/B\le9/\sqrt u,
 \qquad s<9w^3/h^2.
$$
Also $s>w\sqrt{u/2}$, so $u^2>4sh>2\sqrt2\,wh\sqrt u$, forcing $h^7<9^3 w^5$ (even the factor $2\sqrt2$ can be dropped). Enumerate $s\equiv h r_0\bmod w^2$ where $r_0^2=-1\bmod w^2$, keeping $s>h,\ s\ge2w$. The cheap filter $s\mid w^4-h^4$ follows from (4)'s expression for $C_3$. Then test (7).

Reproduction in this directory:

* python3 -B search.py 2000: exactly six hits, with $(a,w)$ equal to $(8,1),(18,1),(14,13),(36,13),(53618,17),(168,17)$. The six N are divisible by 3. This is **not** a claimed theorem for all N.
* python3 -B audit.py: direct ceiling and rational equality tests, determinant and Pell checks. The near-miss family there illustrates why the bare recurrence cannot replace the actual ceiling.

The results above constrain a directly specified initial family and square-state visits at arbitrary depth. They do not force an ordinary rational trajectory ever to visit such a state before its last step, nor exclude a large finite successor of an endpoint.


# Proof of the dimension and counting laws

We count words with a distinguished time origin. All logarithms are natural. Write \(a=f(d,g)\) once existence is established. In counting stretches after a one, that one is at local time 0 and the stretch consists of dates 1 through its length.

## 1. Incentives and the frequency coordinate

Subtract \(P\) from each stage payoff. Either player can guarantee a nonnegative continuation after every history by always defecting. At a prescribed C, defecting immediately gains \(T-R\) against C and \(P-S\) against D. The discounted future surplus must cover this gain, by the deviation that thereafter always defects. These conditions also suffice. Prescribe the schedule until any departure, then perpetual DD. At one's own C the inclusive value from compliance is at least the current surplus from D, hence nonnegative. Before the next own C all own D surpluses are nonnegative, including the case of D forever. Thus a first departure from D loses immediately and forfeits a nonnegative continuation. A first departure from C cannot improve by the tests, since the best continuation against punishment gives zero. This argument applies after each history, also by conditioning on a randomized first departure. During punishment D is optimal.

For binary play the test is precisely \(V_t\ge g\) at ones, independently of \(S\). Its maximum possible left side is \(d/(1-d)\), attained by perpetual CC. An interruption requires an adjacent 10, giving the additional bound \(g\le d^2/(1-d)\), attained at the first date of \(10111\ldots\) with larger tails thereafter. For \(g=1\) the two thresholds are \(1/2\) and \((\sqrt5-1)/2\). Cooperation every \(n\) dates gives \(d^n/(1-d^n)\), requiring and sufficing that \(d\ge(g/(1+g))^{1/n}\).

For \(F_t(j)=\sum_{i=1}^j x_{t+i}\), geometric summation gives
\[
 V_t=(1-d)\sum_{j\ge1}d^jF_t(j),\qquad
 U(u,d)=(1-d)\sum_{j\ge1}d^j\lfloor ju\rfloor.                 \tag{1}
\]
Indeed the \(k\)-th increase in the floor occurs at \(\lceil k/u\rceil\). Extend \(U\) by zero at slope zero. The second series is strictly increasing in slope since some floor strictly increases. Domination by \(jd^j\) gives right continuity and continuity at irrationals. At \(p/q\) the left limit loses one in the floor exactly at multiples of \(q\), giving the stated jump. Grouping the defining sum in batches of \(p\) terms gives the rational formula.

The least \(u\) with \(U(u,d)\ge g\) therefore exists on \(D_g\) and is positive. For any \(0<v<u\), choose \(m\) with
\(U(v,d)+(1-d)\sum_{j>m}jd^j<g\).
After each one, (1) forces \(F_t(j)>jv\) for some \(j\le m\). The first such crossing ends at a one. Iterate, starting at the first one, counting disjoint stretches open on the left. Each completed stretch has average greater than \(v\), and the unfinished remainder has length less than \(m\). This proves the lower bound \(u\) by letting \(v\uparrow u\). Conversely the floor word
\(w_i=\lfloor iu\rfloor-\lfloor(i-1)u\rfloor\)
has density \(u\), and after every date its next \(j\) letters contain at least \(\lfloor ju\rfloor\) ones. It passes by (1), so \(a=u\). In particular \(\mathcal M_0\) is nonempty.

Strict increase with an intermediate slope shows \(U(v,d)<L(u,d)\) for \(v<u\). Thus the test for \(f=u\) is exactly \(L\le g\le U\), including both endpoints. For each positive slope both limits are continuous strictly increasing functions of \(d\) from zero to infinity by (1) and its left-limit version (their coefficients in the original power sums are nonnegative, with infinitely many ones). Their roots at \(g\) belong to \(D_g\). This gives the claimed levels and surjectivity. Monotonicity in \(d\) follows from the minimum formula, and a jump would skip values, proving continuity.

For completeness, restrict irrational roots to \(d\le\rho<1\). Cutting slopes at fractions of denominator at most \(m\) gives \(O(m^2)\) cells. Within each open cell the first \(m\) floor letters coincide. For two roots \(d_1<d_2\) there, evaluate the series with root \(d_1\) at \(d_2\). Its increase is at least \(g(d_2-d_1)\), since all powers grow by at least the factor \(d_2/d_1\). Its difference from the other series is at most \(\rho^{m+1}/(1-\rho)\). Covering by these cell images gives dimension zero by summing any positive power of their diameters. Take a countable union as \(\rho\uparrow1\).

## 2. A bound on stretches below the target slope

Consider any stretch of length \(l\) after a one at \(t\), satisfying
\(F_t(j)\le\lfloor ja\rfloor\) through \(l\). Its continuation can be arbitrary provided the test at \(t\) holds. This includes padding by all ones. Put
\[
 e_j=\lfloor ja\rfloor-F_t(j),\qquad
 B=(U(a,d)-g)/(1-d).
\]
For rational \(a\), \(B\le r/(1-r)\), \(r=d^q\). For irrational \(a\), \(B=0\). By (1),
\[
 \sum_{j=1}^l d^j e_j\le B+\frac{d^{l+1}}{(1-d)^2}.            \tag{2}
\]
Indeed \(F_t(l+i)\le\lfloor la\rfloor+i\). All deficits through \(l\) are nonnegative integers.

A return is a positive \(j\le l\) with \(F_t(j)=ja\). It must be a multiple of \(q\) for rational \(a\), and ends at a one since the preceding count is strictly smaller. A return resets the floor comparison exactly by subtraction. Call the part up to and including the first return an excursion, and also allow a final segment without a return. At any new origin the test holds when the schedule passes at all its ones.

Here is the key bound, valid even at \(g=L\). For an excursion or final segment of length \(l\), all letters except possibly its last \(H\) are fixed by the slope and their local indices. In fact, for \(1\le j\le l-H\),
\[
 e_j=\mathbf 1_{\{q\mid j\}} \quad\text{in the rational case},\qquad
 e_j=0 \quad\text{in the irrational case}.                    \tag{3}
\]
For irrational slopes choose any \(H\ge1\) satisfying the same numerical inequality as in the statement. To prove (3), every multiple of \(q\) strictly before \(l\) already costs at least one deficit unit. Subtracting these charges from (2) leaves at most
\[
 \sum_{kq\ge l}d^{kq}+\frac{d^{l+1}}{(1-d)^2}
 \le d^l\big((1-d)^{-1}+(1-d)^{-2}\big)<d^{l-H}
\]
for \(l\ge1\), with \(k\ge1\). In the irrational case only the error term is needed. One extra unit at any index through \(l-H\) would exceed this bound. Taking successive count differences gives the letter assertion. Consequently even a fragment of a single excursion, at known starting residue modulo \(q\), has at most \(2^H\) possibilities for a given length in the rational case. The forced letters are periodic in the local index except for the initial convention \(e_0=0\). For a fragment starting strictly inside an excursion use the periodic rule including the preceding index, while a fragment starting at its origin uses \(e_0=0\).

One further consequence is a uniform lower discrepancy bound
\[
 F_t(l)-la\ge -(H+2)                                         \tag{4}
\]
for any such stretch passing at its ones. Remove complete excursions of zero discrepancy. In the remaining segment apply (3) through its forced part and lose at most \(H\) more in the suffix.

## 3. Turning finite words into freely concatenable words

Assume \(a=p/q<1\) and \(q\mid n\). Let \(w\) be the floor word of slope \(a\), extended periodically in both directions. At multiples of \(q\) it is 1 with tail exactly \(U\), and every phase has tail at least \(U\).

Take a string counted by \(A_n\), with the origin as in the statement. Split it at returns. A complete excursion of length \(q\) need not equal the floor word if there is a deficit before date \(q\). Accordingly call a piece defective if it has **any** positive deficit within its first \(q\) letters (or within its length if shorter). A piece longer than \(q\) is necessarily defective. Every nondefective piece agrees with the reference.

Choose the last defective piece whose origin \(s\) satisfies \(s+q\le n-H\). If there is one, retain dates through \(s\) and replace the rest by \(w_{s+1},\ldots,w_n\). Otherwise output \(w_1,\ldots,w_n\). The output always ends at a one and has \(na\) ones. In the first case there is a positive deficit at some \(j\le q\) relative to \(s\). All later prefix counts from \(s\) through \(n\) are bounded by the floor comparison. For any retained one at \(t\le s\), including the origin, replacing the suffix gains at least
\[
 (1-d)d^{s+q-t}-d^{n+1-t}/(1-d)>0                         \tag{5}
\]
in its tail, even if the continuation after \(n\) is all zeros instead of the optimistic ones. This follows from (1) on the finite differences of the replaced letters, with the terminal count difference nonnegative, and the choice of \(H\). The estimate is uniform for fixed \(n\).

For a reference suffix ending at \(n\), if the tail at \(n\) is at least \(g\), a one at \(t<n\) in that suffix has tail at least
\[
 U-d^{n-t}(U-g)\ge g.
\]
The same holds for the origin of a full reference block. To concatenate, first append the infinite reference after any finite list of outputs, and argue backwards using (5) or the reference estimate at each origin. Then take the limit of growing lists, using continuity of discounted tails. Boundary ones are checked as the next origin. If \(g<U\), the reference estimate for \(t<n\) gives margin at least \((1-d)(U-g)\), and (5) supplies a uniform positive bound for all retained ones. This proves the margin assertion.

For a fixed output, recovering the input costs at most \(C_n\) choices. Record the chosen \(s\) and the end of its piece (or the no-choice case), at most \((n+2)^2\) possibilities. The retained prefix is known. By (3) the chosen piece has at most \(2^H\) possibilities. Subsequent pieces agree with the reference until at most the final \(H+q\) letters, by the last-choice rule. The same last-letter bound holds for the whole input if there was no choice. This proves the stated polynomial loss. In particular long excursions at the right endpoint do not require a bound on their lengths.

Write \(J_n\) for the number of distinct outputs. Repetition gives \(P_n\ge J_n\ge A_n/C_n\). The set of infinite concatenations has dimension \(\log J_n/(n\log 2)\). Indeed there are \(J_n^k\) cylinders of length \(kn\), and under independent uniform block choice a cylinder of length \(l\) has mass at most \(J_n^{-\lfloor l/n\rfloor}\). Any set of diameter at most \(2^{-l}\) is contained in such a cylinder, giving the lower bound directly by summing masses over covers. Thus the same lower estimate applies to \(\exp(n(\log 2)\dim_H\mathcal M_0)\).

Conversely extend any counted periodic word to both sides. Its cumulative count minus \(a\) times date is periodic. At a maximum just after a letter that letter must be a one, since a zero decreases the discrepancy. From there all future counts lie below or on the target line. Reading the next \(n\) letters and padding optimistically gives a string counted by \(A_n\), so \(P_n\le nA_n\).

## 4. Upper dimension for the liminf definition

Fix the first one at date 0. Arbitrary finite initial zeros are covered by countably many similarity copies. Parse dates 1 through \(N\) by ending a piece on the first strict crossing \(F_t(j)>ja\) after its origin and restarting there. A crossing letter is a one. Before that letter there is a stretch of the kind studied in Section 2. The final unfinished stretch obeys (4). Along prefix lengths with \(F_0(N)/N\to a\), the sum of all completed positive excesses is therefore \(o(N)\). The number of crossings is \(o(N)\) too. For any fixed \(k\) those of length at most \(k\) contribute at least
\(\min_{1\le j\le k}(\lfloor ja\rfloor+1-ja)>0\)
each, and longer pieces number at most \(N/k\). Such a subsequence exists for every member of \(\mathcal M\).

For an irrational slope no returns are possible. Once crossing positions are marked, each intervening stretch has at most \(2^H\) choices by (3). Prefixes with at most \(\eta N\) crossings therefore number at most
\(\sum_{j\le\eta N}\binom Nj 2^{H(j+1)}\).
Their upper exponential rate tends to zero with \(\eta\downarrow0\), by the binomial bound \(\binom Nj\le(eN/j)^j\) for \(j>0\). The same dimension-zero assertion at \(a=1\) follows by counting prefixes with at most \(\eta N\) zeros.

For rational \(a<1\), fix \(n\) divisible by \(q\). Any length-\(n\) fragment inside a stretch without strict crossings has at most \(C_n A_n\) possibilities. Indeed cut at the first return in the fragment, using cut length zero if it starts at an origin (just after a return or at the stretch origin), and length \(n\) if no return intervenes. The initial fragment of a single piece has at most \((q+1)2^H\) possibilities given its length, by (3) with the origin convention. The rest starts at a fresh origin if nonempty. Truncate this rest to a multiple of \(q\), losing fewer than \(q\) letters. It passes with all-one padding since the original continuation passed. Prepend enough whole reference periods to obtain length \(n\). The result is counted by \(A_n\), by the reference suffix estimate of Section 3 applied to the prepended periods and the fresh origin test. The empty rest can be encoded by the reference alone. The bound follows from
\((n+1)(q+1)2^{H+q}\le C_n\).

Divide dates 1 through \(N\) into disjoint \(n\)-blocks and a remainder. With at most \(\eta N\) marked crossings, at most \(\eta N\) blocks meet a mark. Use arbitrary letters in those and the remainder. An upper count is
\[
 \left(\sum_{j\le\eta N}\binom Nj\right)
 2^{n\eta N+n}(C_n A_n)^{N/n}.
\]
For clarity, if a family of length-\(N\) prefixes has upper exponential rate \(c\), the set covered by these prefixes for infinitely many \(N\) has dimension at most \(c/\log 2\). For \(s>c/\log 2\), summing cylinder diameters to power \(s\) over all \(N\) beyond a cutoff gives a vanishing geometric tail. Apply this fact and take \(\eta\downarrow0\). Thus \(nh\le\log(C_n A_n)\). Combining the bounds with \(\log C_n=o(n)\) proves the dimension equality, the limit and all the finite estimates.

## 5. A second binary schedule inside the first

Take a periodic minimizer in maximum-discrepancy phase as in Section 3. Deficits \(e_j\) relative to the origin are nonnegative forever, and (1) gives
\(\sum_{j\ge1}d^j e_j\le B\).
This also holds from every return, and there is a return by time \(mq\). If \(B\le r\), a positive deficit through date \(q\) is impossible since it would cost at least \(r\) and repeat periodically. The next \(q\) letters are therefore the reference and return to the maximum. Iterating gives only the \(q\) phases of the floor word, with minimal period \(q\) by reduced density. This proves \(h=0\) in this range.

Suppose first \(d+r<1\). In each excursion ending at \(kq\) there are compulsory charges \(r,\ldots,r^{k-1}\). The remaining budget is at most \(r^k/(1-r)<d^{kq-1}\). Any extra deficit before the end would cost at least \(d^{kq-1}\). Hence the only deficits are single units at interior multiples of \(q\). Under the alternative hypothesis \(B<\min(d^{q-1},r+r^2)\), there is no deficit before \(q\). A deficit there must be one unit, and no other unit through \(2q\) is possible. Thus again only single units at interior multiples occur, now with return by \(2q\).

These count changes are exactly the disjoint swaps \(10\mapsto01\) at \(jq,jq+1\) for a periodic sequence of missing returns. Let \(y_j=1\) at surviving grid sites and 0 at swapped sites. At least one site survives. Conversely start from any such nonzero \(y\), even without the two parameter restrictions, and make these swaps. Put \(E_i=1\) at the swap sources and 0 elsewhere. For every actual one at \(t\), \(E_t=0\) and
\[
 F_t(l)=\lfloor(t+l)a\rfloor-\lfloor ta\rfloor-E_{t+l}.
\]
When \(q\nmid t\), a subtracted unit is at an integral \((t+l)a\) and the floor difference there is \(\lfloor la\rfloor+1\). Consequently \(V_t\ge U\). At a surviving grid site \(t=jq\),
\[
 V_t=U-(1-d)\sum_{k\ge1}r^k(1-y_{j+k}).
\]
The test is precisely the one defining \(Q_m\). This construction preserves density. In the indicated phase the discrepancy up to an additive constant is \(-\{ia\}-E_i\), with \(\{\cdot\}\) fractional part. Its maximum occurs exactly at surviving grid sites. Their common residue determines the shift modulo \(q\), and then their locations recover \(y\) uniquely. This proves the bijection.

When \(B>r\), choose an integer \(k\ge2\) with \(r/(1-r^k)\le B\). In a cyclic grid of length \(m\) divisible by \(k\), independently allow a swap at each multiple of \(k\). From any surviving site the charge is at most \(r/(1-r^k)\). Even without a classification of all words this gives at least \(2^{m/k}\) distinct minimizers. The limit in Section 4 proves positivity. At \(B=r/(1-r)\) and \(d+r<1\) every nonzero \(y\) qualifies, proving the exact endpoint count and value.

In the example, \(g=1/6\), \(U(1/2,1/2)=1/3\), \(L(1/2,1/2)=1/6\), and \(d+r=3/4\). Thus this is the right endpoint for \(q=2\). The right-hand limit follows in Section 6.

### Rate near the onset of positive dimension

Fix \(d,p/q\). For sufficiently small positive \(\epsilon=B-r\) the second reduction hypothesis holds. There cannot be consecutive swapped sites on the grid, since the surviving site before a run would incur at least \(r+r^2\). If the next swap after one swap is \(k\) sites away (counting cyclically), the site immediately before the first pays at least \(r+r^{k+1}\). Thus \(k\ge M-1\). Conversely all cyclic choices with gaps at least \(K=\lceil M\rceil+c\) work for a fixed positive integer \(c\) with \(r^{c+1}/(1-r)\le1\), since
\[
 r/(1-r^K)-r\le r^{K+1}/(1-r)\le\epsilon.
\]

For the upper rate, at most \(m/(M-1)\) sites can be swapped. By the binomial bound the exponential rate per grid site is at most \(\log(e(M-1))/(M-1)\) for large \(M\). For the lower rate take consecutive blocks of \(K+J\) grid sites with \(J=\lfloor K/\log K\rfloor\). Place one swap anywhere in the first \(J\) sites of each. All cyclic gaps are at least \(K\) and the rate along multiples of \(K+J\) is at least \(\log J/(K+J)\). Both bounds are asymptotic to \(\log M/M\). The factor \(q\) for phases has zero exponential rate, and each grid step uses \(q\) dates. The limit gives Theorem 2.

## 6. Regularity in the discount and variation

On a fixed plateau each periodic word can only gain feasibility as \(d\) increases. The counting limit gives monotonicity. Relative upper semicontinuity on a closed plateau follows from Section 4: for fixed \(n\), \(A_n\) is upper semicontinuous by finitely many closed tests. A common \(H\) works on the whole plateau since its right endpoint is less than 1. Take the infimum of \(\log(C_n A_n)/n\), equal to \(h\) by the estimates. For relative lower semicontinuity at \(g<U\), each finite family constructed in Section 3 has uniform positive margin. It persists at nearby discounts since discounted tails vary uniformly over all words, by domination on compact discount intervals. Its dimension gives the lower bound \(\log(A_n/C_n)/n\) evaluated at the original point. Taking \(n\to\infty\) proves lower semicontinuity. At \(g=U\) the value is zero. The level 1 is identically zero.

On a compact discount interval with upper bound \(\rho<1\), for every sufficiently large denominator \(q\), \(\rho+\rho^q<1\). Theorem 2 gives \(0\le h\le(\log 2)/q\) there. Along any sequence tending to a point from outside its own level, the rational denominators encountered must tend to infinity, since there are only finitely many bounded-denominator levels and they are closed. Irrational levels have value zero. This proves the discontinuity description, including the one-sided limits, using positivity at \(B=r/(1-r)>r\) for \(q>1\).

For \(s>2\), group any finite ordered sample by levels. In a rational plateau of maximum sampled height \(u\), monotonicity bounds its internal sum of \(s\)-powers by \(u^s\). A transition between heights \(u_1,u_2\ge0\) costs at most \(u_1^s+u_2^s\). Each level is visited in a single group. The total is bounded by three times the sum of the plateau height bounds to power \(s\), finite since there are at most \(q\) levels per denominator, and all but finitely many bounds are \((\log 2)/q\).

For divergence choose a nonempty open slope interval \((u,v)\subset(0,1)\) strictly inside the range of \(f\) on \(I\). All corresponding plateaus lie in the interior of \(I\). There are at least \(c N^2\) reduced fractions there of denominator \(N<q\le2N\) for all sufficiently large \(N\), with \(c>0\). Indeed counting all pairs \(uq<p<vq\) gives \(C N^2+O(N)\), \(C=3(v-u)/2\), by summing over denominators. Those divisible in both coordinates by \(j\ge2\) number \(C N^2/j^2+O(N/j+1)\), by scaling. Summing this upper bound to \(2N\) leaves a positive proportion coprime because \(\sum_{j\ge2}j^{-2}<1\) by comparison with \(1/(j(j-1))\), and the error is \(O(N\log N)\). Each such plateau for large \(N\) contributes a rise from zero to \((\log 2)/q\). Sample both endpoints for finitely many dyadic bands. Each band contributes at least \(cN^2(\log 2/(2N))^s\), forcing divergence for \(s\le2\).

## 7. Four outcomes

Let \(W_i(t)\) be the inclusive discounted sum of player \(i\)'s payoffs minus \(P\) per round. By Section 1 each \(W_i(t)\ge0\), and \(W_i(t)\ge T-P\) whenever the opponent cooperates. If \(T+S\le2P\), the total stage surplus is nonpositive except at CC. A path without CC then has both values zero at all times, excluding singles by the opponent bound. For any nontrivial path, adding the two future incentive tests at each CC gives
\[
 2(T-R)\le 2(R-P)\sum_{s\ge1}d^s \mathbf1_{\{x_{t+s}=\mathrm{CC}\}}.
\]
Consequently the CC indicator is a nonzero sustainable binary schedule. Each player's lower frequency and the lower average cost are at least \(f\), simultaneously attained by the binary floor schedule. Conversely if \(T+S>2P\), alternation CD, DC works at \(d\ge(P-S)/(T-P)<1\), since the sole cooperator's inclusive surplus is \((S-P+d(T-P))/(1-d^2)\). This proves the universal property is sharp.

For a cost minimizer along a subsequence realizing its lower average, the CC proportion tends to \(a\) and the proportion of single-cooperator dates tends to zero. Indeed cost is the CC indicator plus half the singles indicator and the former has lower average at least \(a\). In a periodic minimizer singles are therefore absent. For dimension fix the finite prefix up to the first CC, taking a countable union afterwards. Apply the prefix covers of Section 4 on that same subsequence to the CC indicator. For at most \(\eta N\) singles, decorating zeros costs at most \(\sum_{j\le\eta N}\binom Nj 2^j\) additional choices, with vanishing exponential rate as \(\eta\downarrow0\). Thus the upper dimension is unchanged. Binary minimizers with actual limiting density give the matching lower bound for both sets.

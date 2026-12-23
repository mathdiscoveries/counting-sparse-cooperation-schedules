# SparseCooperationStaircase: Counting the sparsest equilibrium schedules in the repeated prisoner's dilemma

Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`) of a self-posed question: how many subgame-perfect schedules of mutual cooperation and mutual defection attain the least cooperation frequency in the repeated prisoner's dilemma.

Companion page: https://mathdiscoveries.org/results/counting-sparse-cooperation-schedules

> **Status:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar Comparator verification of `Solution.lean` against `Challenge.lean` has not yet taken place.

## What the two comparisons count

| Record | Selection |
|---|---|
| Local specification audit archived in `SparseCooperationStaircase/receipt.json` | 68 definition entries checked, recorded as `kernel_audit.spec_comparator_definitions_checked` |
| Palomar selection in `comparator.json` | 39 named theorems and zero standalone definitions (`definition_names` is empty) |

The words “The comparator checks 68 definition entries” in the archived `SparseCooperationStaircase/fidelity.json` describe the **local specification comparator**. Both its `scope.note` and its `scope.specification_definitions` refer to that audit. The 68 entries contribute no extra theorem or definition names to the Palomar selection.

## Compared theorems

All 39 theorems are proved without external hypotheses, `sorry` or `native_decide`. The queries in `SparseCooperationStaircase/Verify.lean` report only `propext`, `Classical.choice` and `Quot.sound`.

Setting: stage payoffs T > R > P > S, discount 0 < d < 1, payoffs summed with weights d^t, perfect monitoring, g = (T-R)/(R-P) > 0. `M` is the set of schedules attaining the least lower cooperation frequency `f(d,g)`, `M_0` its subset with an actual limiting frequency, and `h(d,g) = (log 2) dim_H M`.

| Claim | Declaration | Name | Statement |
|---|---|---|---|
| **C1** | `SparseCooperationStaircase.sustainability_test` | Equilibrium test | For every stage game and 0 < d < 1, a schedule of CC and DD, written as a 0-1 sequence x, is the path of play of a subgame-perfect equilibrium in pure strategies if and only if V_t(x) = sum_{s>=1} d^s x_{t+s} >= g at every date t with x_t = 1. |
| **C2** | `SparseCooperationStaircase.behavior_equivalence` | Behaviour strategies | For every stage game, 0 < d < 1 and path over all four outcomes, the path has probability one at every date under some subgame-perfect equilibrium in behaviour strategies if and only if it is the path of play of a subgame-perfect equilibrium in pure strategies. |
| **C3** | `SparseCooperationStaircase.gain_realization` | Realization of gains | A real number g is the normalized gain (T-R)/(R-P) of some stage game with T + S <= 2P if and only if g > 0. |
| **C4** | `SparseCooperationStaircase.domain_characterization` | Domain | For g > 0 and 0 < d < 1, some schedule other than perpetual DD passes the test of C1 if and only if d lies in D_g = [g/(1+g), 1). |
| **C5** | `SparseCooperationStaircase.every_nth_threshold` | Cooperation every n-th date | For g > 0, 0 < d < 1 and s < n, cooperation exactly at the dates congruent to s mod n passes the test if and only if d >= (g/(1+g))^(1/n). |
| **C6** | `SparseCooperationStaircase.interruption_threshold` | Interruption threshold | For 0 < d < 1, some schedule that passes the test has a DD after a CC if and only if d^2/(1-d) >= g. |
| **C7** | `SparseCooperationStaircase.unit_gain_thresholds` | Thresholds at unit gain | At g = 1, permanent cooperation passes the test if and only if d >= 1/2, and some schedule that passes has a DD after a CC if and only if d >= (sqrt(5)-1)/2. |
| **C8** | `SparseCooperationStaircase.frequency_characterization` | Least cooperation frequency | For g > 0 and d in D_g, the infimum f(d,g) of the lower cooperation frequencies is the least a in (0,1] with U(a,d) = sum_{k>=1} d^ceil(k/a) >= g. It is attained by a schedule with an actual limiting frequency. For 0 < a <= 1, f = a if and only if L(a,d) <= g <= U(a,d), where L(a,d) is the limit of U from the left in a. |
| **C9** | `SparseCooperationStaircase.frequency_in_discount` | Dependence on the discount | For fixed g > 0, d -> f(d,g) is continuous and nonincreasing on D_g and maps D_g onto (0,1]. |
| **C10** | `SparseCooperationStaircase.rational_plateau` | Rational plateaus | For g > 0 and a reduced fraction 0 < p/q <= 1, the set of d in D_g with f(d,g) = p/q is a closed interval [l,r] with l < r, U(p/q,l) = g and L(p/q,r) = g. |
| **C11** | `SparseCooperationStaircase.staircase_formulas` | Closed forms | For 0 < d < 1 and a reduced fraction 0 < p/q <= 1, U(p/q,d) = (sum_{k=1}^p d^ceil(kq/p))/(1-d^q) and L(p/q,d) = U(p/q,d) - (1-d)d^q/(1-d^q). |
| **C12** | `SparseCooperationStaircase.irrational_levels` | Irrational levels | For g > 0, each irrational a in (0,1] is the value of f at exactly one d in D_g, and the set of d in D_g with irrational f(d,g) has Hausdorff dimension zero. |
| **C13** | `SparseCooperationStaircase.dimension_limiting_frequency` | Minimizers with a limiting frequency | For g > 0 and d in D_g, the set M of schedules attaining f and its subset M_0 with an actual limiting frequency both have Hausdorff dimension h/log 2, for the distance 2^(-j) at the first differing date j. |
| **C14** | `SparseCooperationStaircase.dimension_zero` | Zero dimension | For g > 0 and d in D_g, h(d,g) = 0 if f(d,g) is irrational or equal to 1. |
| **C15** | `SparseCooperationStaircase.counting_rate` | Dimension and periodic counting | Let g > 0, d in D_g, f(d,g) = p/q < 1 reduced, r = d^q and B = (U(p/q,d)-g)/(1-d). Then 0 <= B <= r/(1-r), log(P_{mq})/(mq) tends to h as m tends to infinity, and h > 0 if and only if B > r. Here P_n is the number of binary words of length n whose infinite repetition lies in M. |
| **C16** | `SparseCooperationStaircase.counting_sandwich` | Two-sided counting bound | In the setting of C15 let n be a positive multiple of q and H >= q an integer with d^H((1-d)^(-1)+(1-d)^(-2)) < 1, and put C_n = (n+2)^2 2^(2H+q+2). Then A_n/C_n <= min(P_n, e^{nh}) <= max(P_n, e^{nh}) <= C_n A_n, where A_n counts the strings x_1..x_n with x_1+...+x_j <= floor(jp/q) for 1 <= j <= n that pass the test at every one from date 0 to n when x_0 = 1 and x_i = 1 for i > n. |
| **C17** | `SparseCooperationStaircase.concatenation_words` | Freely concatenable words | In the setting of C16, without needing H >= q, there is a set of at least A_n/C_n distinct words of length n, each with np/q ones, all of whose infinite concatenations lie in M_0. If g < U(p/q,d), there is one mu > 0 with V_t >= g + mu at every one of every such concatenation. |
| **C18** | `SparseCooperationStaircase.interchanged_letters` | The interchanged letters | For 0 < p < q and every j >= 0, the floor word w_i = floor(ip/q) - floor((i-1)p/q) has w_{jq} = 1 and w_{jq+1} = 0. |
| **C19** | `SparseCooperationStaircase.reduction_bijection` | Exact reduction | In the setting of C15 suppose d + r < 1 or B < min(d^(q-1), r+r^2), and let m >= 1 and b = r/(1-r) - B. Send a word y of length m and a shift s in {0,...,q-1} to the word of length mq read from date s of the floor word in which the letters 10 at jq, jq+1 are interchanged for every j with y_j = 0, y repeated periodically. This is a bijection from the pairs with y nonzero and sum_{k>=1} r^k y_{j+k} >= b at every y_j = 1 onto the words of length mq whose repetition lies in M. |
| **C20** | `SparseCooperationStaircase.reduction_count` | Reduced count | Under the hypotheses of C19, P_{mq} = q Q_m(r,b), where Q_m(r,b) counts the nonzero words y of length m with sum_{k>=1} r^k y_{j+k} >= b at every y_j = 1, y repeated periodically. |
| **C21** | `SparseCooperationStaircase.onset_asymptotics` | Rate at the onset | Fix 0 < d < 1 and a reduced fraction 0 < p/q < 1. As g increases to U(p/q,d) - (1-d)d^q, epsilon = B - r decreases to 0, d stays in D_g with f(d,g) = p/q, and h is asymptotically equivalent to log(M)/(qM) with M = log(1/epsilon)/log(1/r). |
| **C22** | `SparseCooperationStaircase.plateau_regularity` | Regularity on plateaus | For g > 0 and a reduced fraction 0 < p/q <= 1, d -> h(d,g) is continuous and nondecreasing on the closed plateau where f(d,g) = p/q. |
| **C23** | `SparseCooperationStaircase.discontinuity_set` | Discontinuities | For g > 0, d -> h(d,g) on D_g is discontinuous at d if and only if d is the right endpoint of a plateau p/q < 1. |
| **C24** | `SparseCooperationStaircase.endpoint_jumps` | Endpoint jumps | At the right endpoint d of a plateau p/q < 1, h(d,g) > 0, the limit of h from the left is h(d,g), and the limit from the right is 0. |
| **C25** | `SparseCooperationStaircase.endpoint_dimension` | Endpoint value | At the right endpoint d of a plateau p/q < 1 with d + d^q < 1, h(d,g) = (log 2)/q and P_{mq} = q(2^m - 1) for every m >= 1. |
| **C26** | `SparseCooperationStaircase.example_half` | Worked example | For (T,R,P,S) = (8,7,1,-6) and d = 1/2, f = 1/2, the minimizers have Hausdorff dimension 1/2, P_{2m} = 2(2^m - 1) for every m >= 1, and h tends to 0 as d decreases to 1/2. |
| **C27** | `SparseCooperationStaircase.large_denominator_jumps` | Large denominators | For g > 0 and a compact subset K of D_g there is N such that for every reduced p/q < 1 with q >= N whose plateau has its right endpoint d in K, h(d,g) = (log 2)/q and P_{mq} = q(2^m - 1) for every m >= 1. |
| **C28** | `SparseCooperationStaircase.variation_dichotomy` | Variation dichotomy | For g > 0, real s and a compact interval I in D_g on which f is nonconstant, the supremum over finite increasing samples in I of the sums of \|h(d_i,g) - h(d_{i-1},g)\|^s is finite if and only if s > 2. |
| **C29** | `SparseCooperationStaircase.four_outcome_domain` | Domain with four outcomes | If T + S <= 2P and 0 < d < 1, some subgame-perfect path over all four outcomes other than perpetual DD exists if and only if d lies in D_g. |
| **C30** | `SparseCooperationStaircase.least_frequency_pair` | Least pair of frequencies | If T + S <= 2P and d lies in D_g, (f,f) is attained and is the componentwise least pair of individual lower cooperation frequencies over the subgame-perfect paths over all four outcomes other than perpetual DD. |
| **C31** | `SparseCooperationStaircase.least_cost` | Least average cost | Let the cost of a date be half the number of cooperators. If T + S <= 2P and d lies in D_g, the minimum lower average cost over the paths of C30 is attained and equals f(d,g). |
| **C32** | `SparseCooperationStaircase.cost_minimizer_dimension` | Dimension of the cost minimizers | If T + S <= 2P and d lies in D_g, the paths of least lower average cost and those among them whose average cost converges both have Hausdorff dimension h/log 2 in the first-difference metric. |
| **C33** | `SparseCooperationStaircase.periodic_cost_minimizers` | Periodic cost minimizers | If T + S <= 2P, d lies in D_g and n >= 1, a path of period n has least lower average cost if and only if it is the CC/DD path of a schedule in M of period n. |
| **C34** | `SparseCooperationStaircase.cc_indicator_criterion` | Indicator criterion | The indicator of CC along every subgame-perfect path over four outcomes other than perpetual DD is a nonzero schedule that is itself the path of a subgame-perfect equilibrium, for every 0 < d < 1, if and only if T + S <= 2P. |
| **C35** | `SparseCooperationStaircase.alternating_play` | Alternation | If T + S > 2P, then 0 < (P-S)/(T-P) < 1, and for every d with (P-S)/(T-P) <= d < 1 the alternation CD, DC, CD, ... is a path of a subgame-perfect equilibrium other than perpetual DD. |
| **C36** | `SparseCooperationStaircase.deficit_bound` | Bound on the deficits | Let 0 < d < 1, 0 < a <= 1, F_t(j) = x_{t+1}+...+x_{t+j} and B = (U(a,d)-g)/(1-d). If V_t(x) >= g and F_t(l) <= floor(la), then sum_{j=1}^l d^j (floor(ja) - F_t(j)) <= B + d^(l+1)/(1-d)^2. |
| **C37** | `SparseCooperationStaircase.uniform_discrepancy` | Uniform discrepancy | Let g > 0, d in D_g, a = f(d,g) and let H be a natural number with d^H((1-d)^(-1)+(1-d)^(-2)) < 1. For every stretch, of any length l, that starts after a one at t, satisfies F_t(j) = x_{t+1}+...+x_{t+j} <= floor(ja) for j <= l and passes the test at its ones from t to t+l, F_t(l) - la >= -(H+2). |
| **C38** | `SparseCooperationStaircase.periodic_rigidity` | Periodic minimizers up to the onset | In the setting of C15 suppose B <= r, equality included, and let m >= 1. The words of length mq whose infinite repetition lies in M are exactly the q phases of the floor word of slope p/q, so P_{mq} = q, and for each of them a shift by k leaves the repetition unchanged if and only if q divides k. |
| **C39** | `SparseCooperationStaircase.periodic_family` | Periodic minimizers past the onset | In the setting of C15 suppose B > r. Then some integer k >= 2 satisfies r/(1-r^k) <= B, and for every such k and every positive multiple m of k, P_{mq} >= 2^(m/k). |

## Scope

The schedules in C1, C4 to C28 and C36 to C39 use only mutual cooperation and mutual defection, and perpetual defection is excluded from the minimization. The exact reduction in C19 and C20 needs one of its two stated inequalities; elsewhere on a plateau C16 gives two-sided bounds. The four-outcome results C29 to C33 assume `T + S <= 2P`, and C35 gives paths outside that range. C36 and C37 are the two estimates on stretches below the line of least slope used in the written proof; C38 and C39 describe the periodic minimizers on the two sides of the onset B = r. The periodic counting results make no claim where the least frequency is irrational.

### Variation and the two proof arguments

The source question asks about positive exponents. C28 extends it to every real exponent using Lean’s `Real.rpow` convention. A zero increment contributes one at exponent zero and zero at any nonzero exponent, including negative ones. For nonpositive exponents the divergence argument can use strictly positive rises alone.

* For the lower dimension bound in C13 and C15–C17 the written proof gives equal mass to each permitted block. In `CoverDim.lean`, `le_pathDim` instead labels the blocks with digits. For b ≥ 2 blocks of length n the resulting Hölder map covers [0,1] and gives the same lower bound log(b)/(n log 2). The single-block case has bound zero.
* For C28 the written proof counts coprime pairs in dyadic ranges of denominators. In `Variation.lean`, `powVar_eq_top` restricts to prime denominators q. An interior interval of slopes supplies at least a constant times q numerators for each sufficiently large prime. For exponents at most two, the rises of size log(2)/q contribute at least a constant times 1/q in total for that prime. The sum of the reciprocal primes diverges.

## Files

- `Challenge.lean`: the definitions and the 39 statements, with `sorry` as proof placeholders.
- `Solution.lean`: imports the library, which proves the same statements.
- `SparseCooperationStaircase/Defs.lean`: the definitions, as in `Challenge.lean`.
- `SparseCooperationStaircase/Main.lean`: the 39 compared theorems.
- `SparseCooperationStaircase/Series.lean`, `SparseCooperationStaircase/Slope.lean`: discounted sums, summation by parts, and the staircase functions as discounted tails.
- `SparseCooperationStaircase/Game.lean`, `SparseCooperationStaircase/Behavior.lean`: the equilibrium test in pure strategies and the equivalence with behaviour strategies.
- `SparseCooperationStaircase/Frequency.lean`, `SparseCooperationStaircase/Discount.lean`, `SparseCooperationStaircase/Coordinates.lean`: the least frequency, its dependence on the discount, the plateaus and the elementary thresholds.
- `SparseCooperationStaircase/CoverDim.lean`, `SparseCooperationStaircase/Excursion.lean`, `SparseCooperationStaircase/Fragments.lean`, `SparseCooperationStaircase/Outputs.lean`, `SparseCooperationStaircase/DimThm.lean`: the dimension bounds in sequence space and the counting argument.
- `SparseCooperationStaircase/Swap.lean`, `SparseCooperationStaircase/Onset.lean`, `SparseCooperationStaircase/Rate.lean`: the exact reduction, the positivity criterion and the rate at the onset.
- `SparseCooperationStaircase/Regularity.lean`, `SparseCooperationStaircase/Variation.lean`: continuity, jumps and the variation of the dimension.
- `SparseCooperationStaircase/FourOutcomes.lean`: the results for all four outcomes.
- `SparseCooperationStaircase/Sanity.lean`: tests of the definitions and witnesses for the hypotheses.
- `SparseCooperationStaircase/Verify.lean`: `#print axioms` queries.

`SparseCooperationStaircase/BARRIERS.md` states the scope and the prior work, with how much of each source was read.

## Build

```bash
lake build SparseCooperationStaircase Challenge Solution
lake build SparseCooperationStaircase.Sanity SparseCooperationStaircase.Verify
```

## Prior Work & Credit

The question is self-posed. The proof uses no result from the following background works as a hypothesis. The paper compares the relevant statements of Berg and Kitti, Laurent and Nogueira, and Morris and Sidorov. The four comparisons use the full texts of the preprints. The scope note gives the precise locators and distinguishes the additional background comparison.

- Michel Laurent and Arnaldo Nogueira, *Rotation number of interval contracted rotations*, [arXiv:1704.05130](https://arxiv.org/abs/1704.05130). Theorem 3 gives the translation intervals at fixed contraction.

- Kimmo Berg, Mitri Kitti, *Fractal geometry of equilibrium payoffs in discounted supergames*, Fractals 22(4) (2014), https://doi.org/10.1142/S0218348X14500169 . Studies the Hausdorff dimension of equilibrium payoff sets in discounted 2x2 supergames, that is of sets of payoffs in the plane and not of sets of paths of least cooperation.
- Kimmo Berg, Mitri Kitti, *Equilibrium paths in discounted supergames*, Discrete Applied Mathematics 260 (2019), https://doi.org/10.1016/j.dam.2019.01.026 . Describes pure-strategy equilibrium paths in discounted supergames by directed multigraphs.
- Charlene Kalle, Derong Kong, Niels Langeveld, Wenxia Li, *The beta-transformation with a hole at 0*, Ergodic Theory and Dynamical Systems 40(9) (2020), 2482-2514. Studies a staircase formed by the Hausdorff dimension of survivor sets of the beta-transformation.
- Ian D. Morris, Nikita Sidorov, *On a Devil's staircase associated to the joint spectral radii of a family of pairs of matrices*, arXiv:1107.3506; Journal of the European Mathematical Society (2013). Studies a staircase with rational plateaus and a zero-dimensional set of irrational parameters in a different setting.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

# Scope

All 39 compared claims are unconditional in their stated domains. None uses an external theorem as a hypothesis.

Subgame perfection is defined on the repeated game itself, by comparing discounted payoffs after every finite history against every unilateral change of strategy. The binary test is a theorem (C1), not a definition. Paths realized with probability one in behaviour strategies are the same as pure paths (C2). Randomized paths are not covered.

The minimization excludes perpetual mutual defection. C1, C4 to C28 and C36 to C39 concern schedules of mutual cooperation and mutual defection. C29 to C33 allow all four outcomes and assume T + S <= 2P. C35 exhibits paths when T + S > 2P; no minimum is claimed there.

The exact reduction of the periodic counts is proved when d + d^q < 1 or B < min(d^(q-1), d^q + d^(2q)). Elsewhere on a plateau the package proves the two-sided bound C16 and the exponential rate C15. At irrational least frequencies the dimension is zero (C14) and no periodic count is claimed.

## Reading the verification records

The comparator in the archived `fidelity.json` scope note is the local specification comparator. Its 68 definition entries are recorded in `receipt.json` under `kernel_audit.spec_comparator_definitions_checked`. The Palomar configuration in the root `comparator.json` selects 39 theorems and zero standalone definitions.

The source variation question uses positive exponents. C28 also treats zero and negative exponents with `Real.rpow`, so zero to the power zero is one and zero to a negative power is zero. The README explains the digit-map and prime-denominator proofs used by the formalization.

# Antecedents

- Kimmo Berg, Mitri Kitti, *Fractal geometry of equilibrium payoffs in discounted supergames*, Fractals 22(4) (2014). Studies the Hausdorff dimension of equilibrium payoff sets in discounted 2x2 supergames, that is of sets of payoffs in the plane and not of sets of paths of least cooperation.
- Kimmo Berg, Mitri Kitti, *Equilibrium paths in discounted supergames*, Discrete Applied Mathematics 260 (2019), 1–27. DOI 10.1016/j.dam.2019.01.026. Describes pure-strategy equilibrium paths in discounted supergames by directed multigraphs.
- Michel Laurent and Arnaldo Nogueira, *Rotation number of interval contracted rotations*, arXiv:1704.05130 (2017). Theorem 3 specifies translation intervals for a fixed contraction. The paper varies the discount with the gain held fixed.
- Charlene Kalle, Derong Kong, Niels Langeveld, Wenxia Li, *The beta-transformation with a hole at 0*, Ergodic Theory and Dynamical Systems 40(9) (2020), 2482-2514. Studies a staircase formed by the Hausdorff dimension of survivor sets of the beta-transformation.
- Ian D. Morris, Nikita Sidorov, *On a Devil's staircase associated to the joint spectral radii of a family of pairs of matrices*, arXiv:1107.3506; Journal of the European Mathematical Society (2013). Studies a staircase with rational plateaus and a zero-dimensional set of irrational parameters in a different setting.

The four manuscript comparisons use the full texts of the Berg and Kitti preprints (Aalto preprint, Propositions 1, 2 and 5, and discussion paper 96, Proposition 8 and equation (9)), Laurent and Nogueira (Theorem 3) and Morris and Sidorov (Theorem 2.3). The journal details for the two Berg and Kitti papers come from bibliographic records.

For background on survivor sets we also checked Theorem 1(2) in the Kalle and coauthors preprint (arXiv:1803.07338). The proof uses no inference from it.

- What is established here: the counting bounds and the exact reduction for schedules of least cooperation, the jumps of the dimension at plateau endpoints, the variation dichotomy, and the four-outcome extension. The staircase for the least frequency itself is a preliminary result.
- None of these results is assumed as a hypothesis or axiom in the Lean package.

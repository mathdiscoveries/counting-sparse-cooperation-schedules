/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Order.LeftRightLim

/-!
# The sparsest equilibrium schedules in the repeated prisoner's dilemma

Definitions and statements for the repeated prisoner's dilemma with perfect
monitoring: the staircase of least cooperation frequencies, the dimension and
the periodic counts of the schedules attaining it, the exact reduction of
those counts, the jumps and the variation of the dimension, and the case of
all four outcomes.
-/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped ENNReal

namespace SparseCooperationStaircase

/-! ### The repeated game -/

/-- Stage payoffs of a prisoner's dilemma, `T > R > P > S`. -/
structure Stage where
  /-- payoff to a defector against a cooperator -/
  T : ℝ
  /-- payoff to each player at `CC` -/
  R : ℝ
  /-- payoff to each player at `DD` -/
  P : ℝ
  /-- payoff to a cooperator against a defector -/
  S : ℝ
  hTR : R < T
  hRP : P < R
  hPS : S < P

/-- An action profile. The value `true` is `C`, the value `false` is `D`. -/
abbrev Profile : Type := Bool × Bool

/-- The payoff to a player choosing `own` against `other`. -/
def Stage.pay (G : Stage) (own other : Bool) : ℝ :=
  match own, other with
  | true, true => G.R
  | true, false => G.S
  | false, true => G.T
  | false, false => G.P

/-- A pure strategy: an action after every finite history (oldest first). -/
abbrev Strategy : Type := List Profile → Bool

/-- The history after `n` further rounds of play of `σ` starting at `h`. -/
def hist (σ : Strategy × Strategy) (h : List Profile) : ℕ → List Profile
  | 0 => h
  | n + 1 => hist σ h n ++ [(σ.1 (hist σ h n), σ.2 (hist σ h n))]

/-- The path of play of `σ` in the subgame after history `h`. -/
def play (σ : Strategy × Strategy) (h : List Profile) (n : ℕ) : Profile :=
  (σ.1 (hist σ h n), σ.2 (hist σ h n))

/-- Discounted payoff of the first player along a path. -/
noncomputable def value₁ (G : Stage) (d : ℝ) (ω : ℕ → Profile) : ℝ :=
  ∑' t : ℕ, d ^ t * G.pay (ω t).1 (ω t).2

/-- Discounted payoff of the second player along a path. -/
noncomputable def value₂ (G : Stage) (d : ℝ) (ω : ℕ → Profile) : ℝ :=
  ∑' t : ℕ, d ^ t * G.pay (ω t).2 (ω t).1

/-- Subgame perfection: after every history no player gains by any
unilateral change of strategy. -/
def IsSPE (G : Stage) (d : ℝ) (σ : Strategy × Strategy) : Prop :=
  ∀ h : List Profile,
    (∀ τ : Strategy, value₁ G d (play (τ, σ.2) h) ≤ value₁ G d (play σ h)) ∧
    (∀ τ : Strategy, value₂ G d (play (σ.1, τ) h) ≤ value₂ G d (play σ h))

/-- A path is sustainable if it is the path of play of a subgame-perfect
equilibrium. -/
def Sustainable (G : Stage) (d : ℝ) (ω : ℕ → Profile) : Prop :=
  ∃ σ : Strategy × Strategy, IsSPE G d σ ∧ play σ [] = ω

/-- A behaviour strategy: the probability of `C` after every finite history.
The two players randomize independently. -/
abbrev BStrategy : Type := List Profile → Set.Icc (0 : ℝ) 1

/-- The probability of an action when `C` has probability `p`. -/
def chance (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- The probability that `σ` plays the profile `a` after the history `h`. -/
def prob (σ : BStrategy × BStrategy) (h : List Profile) (a : Profile) : ℝ :=
  chance (σ.1 h) a.1 * chance (σ.2 h) a.2

/-- Expected discounted sum of the stage payoff `u` over the next `n` rounds
of play of `σ` after the history `h`. -/
noncomputable def expSum (d : ℝ) (u : Profile → ℝ) (σ : BStrategy × BStrategy) :
    ℕ → List Profile → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ a : Profile, prob σ h a * (u a + d * expSum d u σ n (h ++ [a]))

/-- Expected discounted payoff after the history `h`: the limit of the
expected sums over the next `n` rounds. -/
noncomputable def expValue (d : ℝ) (u : Profile → ℝ) (σ : BStrategy × BStrategy)
    (h : List Profile) : ℝ :=
  limUnder atTop fun n => expSum d u σ n h

/-- Subgame perfection in behaviour strategies: after every history no player
gains by any unilateral change of behaviour strategy. -/
def IsBehaviorSPE (G : Stage) (d : ℝ) (σ : BStrategy × BStrategy) : Prop :=
  ∀ h : List Profile,
    (∀ τ : BStrategy, expValue d (fun a => G.pay a.1 a.2) (τ, σ.2) h ≤
      expValue d (fun a => G.pay a.1 a.2) σ h) ∧
    (∀ τ : BStrategy, expValue d (fun a => G.pay a.2 a.1) (σ.1, τ) h ≤
      expValue d (fun a => G.pay a.2 a.1) σ h)

/-- A path is realized deterministically by a subgame-perfect equilibrium in
behaviour strategies: at every date, after the outcomes of `ω` so far, the
next outcome of `ω` has probability one. -/
def BehaviorSustainable (G : Stage) (d : ℝ) (ω : ℕ → Profile) : Prop :=
  ∃ σ : BStrategy × BStrategy, IsBehaviorSPE G d σ ∧
    ∀ n, prob σ ((List.range n).map ω) (ω n) = 1

/-- The path with outcome `CC` at ones and `DD` at zeros. -/
def enc (x : ℕ → Bool) (t : ℕ) : Profile := (x t, x t)

/-- The normalized gain `g = (T - R) / (R - P)`. -/
noncomputable def Stage.gain (G : Stage) : ℝ := (G.T - G.R) / (G.R - G.P)

/-- The stage game with `(T, R, P, S) = (8, 7, 1, -6)`. -/
noncomputable def exampleStage : Stage where
  T := 8
  R := 7
  P := 1
  S := -6
  hTR := Nat.cast_lt.mpr (Nat.lt_succ_self 7)
  hRP := Nat.one_lt_ofNat
  hPS := (neg_lt_zero.mpr Nat.ofNat_pos).trans one_pos

/-! ### Binary schedules -/

/-- The discounted tail `V_t(x) = ∑_{s ≥ 1} d^s x_{t+s}`. -/
noncomputable def V (d : ℝ) (x : ℕ → Bool) (t : ℕ) : ℝ :=
  ∑' s : ℕ, d ^ (s + 1) * ((x (t + (s + 1))).toNat : ℝ)

/-- The test `V_t ≥ g` at every one. -/
def Passes (d g : ℝ) (x : ℕ → Bool) : Prop :=
  ∀ t, x t = true → g ≤ V d x t

/-- The schedules that pass the tests, perpetual `DD` excluded. -/
def Admissible (d g : ℝ) (x : ℕ → Bool) : Prop :=
  Passes d g x ∧ ∃ t, x t = true

/-- The average of `c` over the first `N` dates. -/
noncomputable def avg (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, c t) / N

/-- The indicator of cooperation, as a real sequence. -/
def freq (x : ℕ → Bool) (t : ℕ) : ℝ := ((x t).toNat : ℝ)

/-- The lower frequency of ones. -/
noncomputable def lowFreq (x : ℕ → Bool) : ℝ := liminf (avg (freq x)) atTop

/-- The least lower frequency `f(d,g)`. -/
noncomputable def f (d g : ℝ) : ℝ := sInf (lowFreq '' {x | Admissible d g x})

/-- The set `𝓜` of schedules attaining `f(d,g)`. -/
def minimizers (d g : ℝ) : Set (ℕ → Bool) :=
  {x | Admissible d g x ∧ lowFreq x = f d g}

/-- The set `𝓜₀` of members of `𝓜` with an actual limiting frequency. -/
def minimizers₀ (d g : ℝ) : Set (ℕ → Bool) :=
  {x | x ∈ minimizers d g ∧ ∃ l, Tendsto (avg (freq x)) atTop (𝓝 l)}

/-- Hausdorff dimension of a set of sequences for the distance `2^{-j}` at
the first differing date `j` (and `0` for equal sequences). -/
noncomputable def pathDim {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (A : Set (ℕ → α)) : ℝ≥0∞ :=
  @dimH (ℕ → α) (@MetricSpace.toEMetricSpace _ PiNat.metricSpace) A

/-- The function `h(d,g) = (log 2) dim_H 𝓜`. -/
noncomputable def h (d g : ℝ) : ℝ :=
  Real.log 2 * (pathDim (minimizers d g)).toReal

/-- The domain `D_g = [g/(1+g), 1)`. -/
def Dom (g : ℝ) : Set ℝ := Set.Ico (g / (1 + g)) 1

/-! ### The staircase -/

/-- `U(a,d) = ∑_{k ≥ 1} d^{⌈k/a⌉}`. -/
noncomputable def U (a d : ℝ) : ℝ :=
  ∑' k : ℕ, d ^ ⌈((k + 1 : ℕ) : ℝ) / a⌉₊

/-- `L(a,d) = U(a-,d)`, the limit from the left in the slope. -/
noncomputable def L (a d : ℝ) : ℝ := Function.leftLim (fun u => U u d) a

/-- `B = (U(a,d) - g) / (1 - d)`. -/
noncomputable def budget (a d g : ℝ) : ℝ := (U a d - g) / (1 - d)

/-! ### Finite words -/

/-- Infinite repetition of a word of length `n` (all zeros if `n = 0`). -/
def rep {n : ℕ} (w : Fin n → Bool) (t : ℕ) : Bool :=
  if hn : 0 < n then w ⟨t % n, Nat.mod_lt t hn⟩ else false

/-- `P_n`: the number of words of length `n` whose infinite repetition is in
`𝓜`. -/
noncomputable def P (d g : ℝ) (n : ℕ) : ℕ :=
  {w : Fin n → Bool | rep w ∈ minimizers d g}.ncard

/-- The sequence `1, x_1, …, x_n, 1, 1, …`. -/
def padOnes {n : ℕ} (x : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => if ht : t < n then x ⟨t, ht⟩ else true

/-- The number of ones at the dates `t+1, …, t+j`. -/
def cnt (x : ℕ → Bool) (t j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (x (t + (i + 1))).toNat

/-- The strings counted by `A_n`. -/
def ASet (a d g : ℝ) (n : ℕ) : Set (Fin n → Bool) :=
  {x | (∀ j, 1 ≤ j → j ≤ n → cnt (padOnes x) 0 j ≤ ⌊(j : ℝ) * a⌋₊) ∧
    ∀ t ≤ n, padOnes x t = true → g ≤ V d (padOnes x) t}

/-- The number `A_n`. -/
noncomputable def A (a d g : ℝ) (n : ℕ) : ℕ := (ASet a d g n).ncard

/-- The constant `C_n = (n+2)^2 2^{2H+q+2}`. -/
def C (q H n : ℕ) : ℕ := (n + 2) ^ 2 * 2 ^ (2 * H + q + 2)

/-- The concatenation of a sequence of words of length `n`. -/
def concat {n : ℕ} (W : ℕ → Fin n → Bool) (t : ℕ) : Bool :=
  if hn : 0 < n then W (t / n) ⟨t % n, Nat.mod_lt t hn⟩ else false

/-- The words counted by `Q_m(r,b)`: nonzero words `y` of length `m` whose
repetition satisfies `∑_{k ≥ 1} r^k y_{j+k} ≥ b` at every `y_j = 1`. -/
def QSet (r b : ℝ) (m : ℕ) : Set (Fin m → Bool) :=
  {y | (∃ j, y j = true) ∧ Passes r b (rep y)}

/-- The number `Q_m(r,b)`. -/
noncomputable def Q (r b : ℝ) (m : ℕ) : ℕ := (QSet r b m).ncard

/-- The floor word `w_i = ⌊i a⌋ - ⌊(i-1) a⌋` on dates `i ≥ 0`. -/
noncomputable def floorWord (a : ℝ) (i : ℕ) : Bool :=
  decide (⌊(i : ℝ) * a⌋ - ⌊((i : ℝ) - 1) * a⌋ = 1)

/-- The word `w` with the letters at `jq, jq+1` interchanged for every `j`
with `y_j = 0`. -/
noncomputable def swapped (a : ℝ) (q : ℕ) (y : ℕ → Bool) (i : ℕ) : Bool :=
  if i % q = 0 ∧ y (i / q) = false then floorWord a (i + 1)
  else if 1 ≤ i ∧ (i - 1) % q = 0 ∧ y ((i - 1) / q) = false then
    floorWord a (i - 1)
  else floorWord a i

/-- The word of length `m q` read from `swapped a q (rep y)` at shift `s`. -/
noncomputable def swapWord (a : ℝ) (q m : ℕ) (y : Fin m → Bool) (s : Fin q) :
    Fin (m * q) → Bool :=
  fun t => swapped a q (rep y) (t + s)

/-! ### Variation -/

/-- `V_s(φ; I)`: the supremum of `∑ |φ(d_i) - φ(d_{i-1})|^s` over finite
increasing samples `d_0 < ⋯ < d_k` in `I`. -/
noncomputable def powVar (s : ℝ) (φ : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (u : Fin (k + 1) → ℝ) (_ : StrictMono u) (_ : ∀ i, u i ∈ I),
    ∑ i : Fin k, ENNReal.ofReal (|φ (u i.succ) - φ (u i.castSucc)| ^ s)

/-! ### Four outcomes -/

/-- Sustainable paths over all four outcomes, perpetual `DD` excluded. -/
def Admissible₄ (G : Stage) (d : ℝ) (ω : ℕ → Profile) : Prop :=
  Sustainable G d ω ∧ ∃ t, ω t ≠ (false, false)

/-- Lower cooperation frequency of the first player. -/
noncomputable def lowFreq₁ (ω : ℕ → Profile) : ℝ := lowFreq fun t => (ω t).1

/-- Lower cooperation frequency of the second player. -/
noncomputable def lowFreq₂ (ω : ℕ → Profile) : ℝ := lowFreq fun t => (ω t).2

/-- The cost at a date: half the number of cooperators. -/
noncomputable def cost (ω : ℕ → Profile) (t : ℕ) : ℝ :=
  (((ω t).1.toNat + (ω t).2.toNat : ℕ) : ℝ) / 2

/-- Lower average cost. -/
noncomputable def lowCost (ω : ℕ → Profile) : ℝ := liminf (avg (cost ω)) atTop

/-- The paths of least lower average cost. -/
def costMinimizers (G : Stage) (d : ℝ) : Set (ℕ → Profile) :=
  {ω | Admissible₄ G d ω ∧ ∀ ω', Admissible₄ G d ω' → lowCost ω ≤ lowCost ω'}

/-- The members of `costMinimizers` whose average cost converges. -/
def costMinimizers₀ (G : Stage) (d : ℝ) : Set (ℕ → Profile) :=
  {ω | ω ∈ costMinimizers G d ∧ ∃ l, Tendsto (avg (cost ω)) atTop (𝓝 l)}

/-- The indicator of the outcome `CC`. -/
def ccInd (ω : ℕ → Profile) (t : ℕ) : Bool := (ω t).1 && (ω t).2

/-! ### The game and frequency coordinates -/

/-- A schedule of `CC` and `DD` is the path of a subgame-perfect equilibrium
exactly when `V_t ≥ g` at every date of cooperation. -/
theorem sustainability_test (G : Stage) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (x : ℕ → Bool) :
    Sustainable G d (enc x) ↔ ∀ t, x t = true → G.gain ≤ V d x t := by
  sorry

/-- Over all four outcomes, a path has probability one in some subgame-perfect
equilibrium in behaviour strategies exactly when it is the path of a pure one. -/
theorem behavior_equivalence (G : Stage) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    (ω : ℕ → Profile) : BehaviorSustainable G d ω ↔ Sustainable G d ω := by
  sorry

/-- Every `g > 0` is the normalized gain of a stage game, also with
`T + S ≤ 2P`. -/
theorem gain_realization (g : ℝ) :
    (∃ G : Stage, G.gain = g ∧ G.T + G.S ≤ 2 * G.P) ↔ 0 < g := by
  sorry

/-- Schedules other than perpetual `DD` exist exactly on `D_g`. -/
theorem domain_characterization (d g : ℝ) (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Admissible d g x) ↔ d ∈ Dom g := by
  sorry

/-- Cooperation at every `n`-th date, from any starting date `s < n`, is
sustainable exactly for `d ≥ (g/(1+g))^{1/n}`. -/
theorem every_nth_threshold (d g : ℝ) (n s : ℕ) (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1)
    (hs : s < n) :
    Passes d g (fun t => decide (t % n = s)) ↔ (g / (1 + g)) ^ ((1 : ℝ) / n) ≤ d := by
  sorry

/-- Some sustainable schedule has a `DD` after a `CC` exactly for
`d²/(1-d) ≥ g`. -/
theorem interruption_threshold (d g : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Passes d g x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔ g ≤ d ^ 2 / (1 - d) := by
  sorry

/-- At `g = 1` the thresholds for permanent cooperation and for an
interruption are `1/2` and `(√5 - 1)/2`. -/
theorem unit_gain_thresholds (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (Passes d 1 (fun _ => true) ↔ 1 / 2 ≤ d) ∧
    ((∃ x, Passes d 1 x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔
      (Real.sqrt 5 - 1) / 2 ≤ d) := by
  sorry

/-- On `D_g`, `f = min {a : U(a,d) ≥ g}`, the minimum frequency is attained by
a schedule with an actual limiting frequency, and `f = a` exactly for
`L(a,d) ≤ g ≤ U(a,d)`. -/
theorem frequency_characterization (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    IsLeast {a | 0 < a ∧ a ≤ 1 ∧ g ≤ U a d} (f d g) ∧
    (minimizers₀ d g).Nonempty ∧
    ∀ a, 0 < a → a ≤ 1 → (f d g = a ↔ L a d ≤ g ∧ g ≤ U a d) := by
  sorry

/-- For fixed `g > 0`, `f` is continuous and nonincreasing from `D_g` onto
`(0,1]`. -/
theorem frequency_in_discount (g : ℝ) (hg : 0 < g) :
    ContinuousOn (fun d => f d g) (Dom g) ∧ AntitoneOn (fun d => f d g) (Dom g) ∧
    (fun d => f d g) '' Dom g = Ioc 0 1 := by
  sorry

/-- Each reduced rational level is a closed nondegenerate interval whose left
and right endpoints solve `U = g` and `L = g`. -/
theorem rational_plateau (g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) :
    ∃ l r, l ∈ Dom g ∧ r ∈ Dom g ∧ l < r ∧ U ((p : ℝ) / q) l = g ∧ L ((p : ℝ) / q) r = g ∧
      {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} = Icc l r := by
  sorry

/-- The closed forms of `U` and `L` at a reduced rational. -/
theorem staircase_formulas (d : ℝ) (p q : ℕ) (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p)
    (hpq : p ≤ q) (hc : p.Coprime q) :
    U ((p : ℝ) / q) d =
      (∑ k ∈ Finset.Icc 1 p, d ^ ⌈((k * q : ℕ) : ℝ) / p⌉₊) / (1 - d ^ q) ∧
    L ((p : ℝ) / q) d = U ((p : ℝ) / q) d - (1 - d) * d ^ q / (1 - d ^ q) := by
  sorry

/-- Irrational levels are singletons and their union has Hausdorff dimension
zero. -/
theorem irrational_levels (g : ℝ) (hg : 0 < g) :
    (∀ a, 0 < a → a ≤ 1 → Irrational a → ∃ d₀, {d | d ∈ Dom g ∧ f d g = a} = {d₀}) ∧
    dimH {d | d ∈ Dom g ∧ Irrational (f d g)} = 0 := by
  sorry

/-! ### Dimension and periodic counting -/

/-- The minimizers and the minimizers with an actual limiting frequency both
have Hausdorff dimension `h / log 2`. -/
theorem dimension_limiting_frequency (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    pathDim (minimizers d g) = ENNReal.ofReal (h d g / Real.log 2) ∧
    pathDim (minimizers₀ d g) = ENNReal.ofReal (h d g / Real.log 2) := by
  sorry

/-- `h = 0` for irrational `f` and for `f = 1`. -/
theorem dimension_zero (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g)
    (hf : Irrational (f d g) ∨ f d g = 1) : h d g = 0 := by
  sorry

/-- On the plateau `p/q < 1`: the range of `B`, the exponential rate of the
periodic counts, and the criterion for positive dimension. -/
theorem counting_rate (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) :
    budget ((p : ℝ) / q) d g ∈ Icc 0 (d ^ q / (1 - d ^ q)) ∧
    Tendsto (fun m : ℕ => Real.log (P d g (m * q)) / (m * q : ℕ)) atTop (𝓝 (h d g)) ∧
    (0 < h d g ↔ d ^ q < budget ((p : ℝ) / q) d g) := by
  sorry

/-- `A_n / C_n ≤ min(P_n, e^{nh}) ≤ max(P_n, e^{nh}) ≤ C_n A_n`. -/
theorem counting_sandwich (d g : ℝ) (p q H n : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) (hqH : q ≤ H)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (hqn : q ∣ n) (hn : 0 < n) :
    (A ((p : ℝ) / q) d g n : ℝ) / C q H n ≤ min (P d g n : ℝ) (Real.exp (n * h d g)) ∧
    min (P d g n : ℝ) (Real.exp (n * h d g)) ≤ max (P d g n : ℝ) (Real.exp (n * h d g)) ∧
    max (P d g n : ℝ) (Real.exp (n * h d g)) ≤ C q H n * A ((p : ℝ) / q) d g n := by
  sorry

/-- At least `A_n / C_n` words of length `n`, each with `na` ones, concatenate
freely inside `𝓜₀`, with a common positive margin if `g < U`. -/
theorem concatenation_words (d g : ℝ) (p q H n : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (hqn : q ∣ n) (hn : 0 < n) :
    ∃ J : Finset (Fin n → Bool),
      (A ((p : ℝ) / q) d g n : ℝ) / C q H n ≤ J.card ∧
      (∀ w ∈ J, ((∑ i, (w i).toNat : ℕ) : ℝ) = n * ((p : ℝ) / q)) ∧
      (∀ W : ℕ → Fin n → Bool, (∀ k, W k ∈ J) → concat W ∈ minimizers₀ d g) ∧
      (g < U ((p : ℝ) / q) d → ∃ μ > 0, ∀ W : ℕ → Fin n → Bool, (∀ k, W k ∈ J) →
        ∀ t, concat W t = true → g + μ ≤ V d (concat W) t) := by
  sorry

/-! ### The exact reduction -/

/-- The letters of the floor word at the dates `jq, jq+1` are `1, 0`. -/
theorem interchanged_letters (p q j : ℕ) (hp : 0 < p) (hpq : p < q) :
    floorWord ((p : ℝ) / q) (j * q) = true ∧ floorWord ((p : ℝ) / q) (j * q + 1) = false := by
  sorry

/-- If `d + d^q < 1` or `B < min(d^(q-1), d^q + d^(2q))`, then interchanging the
letters `10` at `jq, jq+1` for every `y_j = 0`, together with the `q` shifts, is
a bijection from the words counted by `Q_m(r, b)` times the shifts onto the
words counted by `P_{mq}`. Here `r = d^q` and `b = r/(1-r) - B`. -/
theorem reduction_bijection (d g : ℝ) (p q m : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hcase : d + d ^ q < 1 ∨
      budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2)) (hm : 0 < m) :
    BijOn (fun z : (Fin m → Bool) × Fin q => swapWord ((p : ℝ) / q) q m z.1 z.2)
      (QSet (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m ×ˢ univ)
      {w | rep w ∈ minimizers d g} := by
  sorry

/-- If `d + d^q < 1` or `B < min(d^(q-1), d^q + d^(2q))`, then
`P_{mq} = q Q_m(r, b)` with `r = d^q` and `b = r/(1-r) - B`. -/
theorem reduction_count (d g : ℝ) (p q m : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hcase : d + d ^ q < 1 ∨
      budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2)) (hm : 0 < m) :
    P d g (m * q) = q * Q (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m := by
  sorry

/-- Fix `d` and `p/q < 1`. As `g` increases to `U - (1-d) d^q`, that is as
`ε = B - r` decreases to `0`, the slope stays `p/q` and `h ~ log M / (q M)`
with `M = log(1/ε) / log(1/r)`. -/
theorem onset_asymptotics (d : ℝ) (p q : ℕ) (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) :
    Tendsto (fun g => budget ((p : ℝ) / q) d g - d ^ q)
      (𝓝[<] (U ((p : ℝ) / q) d - (1 - d) * d ^ q)) (𝓝[>] 0) ∧
    (∀ᶠ g in 𝓝[<] (U ((p : ℝ) / q) d - (1 - d) * d ^ q),
      0 < g ∧ d ∈ Dom g ∧ f d g = (p : ℝ) / q) ∧
    (fun g => h d g) ~[𝓝[<] (U ((p : ℝ) / q) d - (1 - d) * d ^ q)] fun g =>
      Real.log (Real.log (1 / (budget ((p : ℝ) / q) d g - d ^ q)) / Real.log (1 / d ^ q)) /
        (q * (Real.log (1 / (budget ((p : ℝ) / q) d g - d ^ q)) / Real.log (1 / d ^ q))) := by
  sorry

/-! ### Jumps and variation -/

/-- On each closed rational plateau `h` is continuous and nondecreasing. -/
theorem plateau_regularity (g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) :
    ContinuousOn (fun d => h d g) {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} ∧
    MonotoneOn (fun d => h d g) {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} := by
  sorry

/-- The discontinuities of `h` on `D_g` are exactly the right endpoints of the
plateaus `p/q < 1`. -/
theorem discontinuity_set (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    ¬ ContinuousWithinAt (fun y => h y g) (Dom g) d ↔
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
        IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d := by
  sorry

/-- At the right endpoint of a plateau `p/q < 1` the value of `h` is positive,
the left limit equals it and the right limit is zero. -/
theorem endpoint_jumps (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hd : IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d) :
    0 < h d g ∧ Tendsto (fun y => h y g) (𝓝[<] d) (𝓝 (h d g)) ∧
      Tendsto (fun y => h y g) (𝓝[>] d) (𝓝 0) := by
  sorry

/-- At the right endpoint of a plateau `p/q < 1` with `d + d^q < 1`,
`h = log 2 / q` and `P_{mq} = q (2^m - 1)`. -/
theorem endpoint_dimension (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hd : IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d)
    (hcase : d + d ^ q < 1) :
    h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := by
  sorry

/-- The example `(T, R, P, S) = (8, 7, 1, -6)` at `d = 1/2`. -/
theorem example_half :
    f (1 / 2) exampleStage.gain = 1 / 2 ∧
    pathDim (minimizers (1 / 2) exampleStage.gain) = 1 / 2 ∧
    (∀ m, 0 < m → P (1 / 2) exampleStage.gain (2 * m) = 2 * (2 ^ m - 1)) ∧
    Tendsto (fun d => h d exampleStage.gain) (𝓝[>] (1 / 2)) (𝓝 0) := by
  sorry

/-- On a compact subset of `D_g` all sufficiently large denominators have this
exact jump whenever their right endpoint lies in the subset. -/
theorem large_denominator_jumps (g : ℝ) (hg : 0 < g) (K : Set ℝ) (hK : IsCompact K)
    (hKD : K ⊆ Dom g) :
    ∃ N : ℕ, ∀ p q : ℕ, N ≤ q → 0 < p → p < q → p.Coprime q →
      ∀ d ∈ K, IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d →
        h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := by
  sorry

/-- On a compact interval in `D_g` on which `f` is nonconstant, the
`s`-variation of `h` is finite if and only if `s > 2`. -/
theorem variation_dichotomy (g s α β : ℝ) (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g)
    (hne : ∃ x ∈ Icc α β, ∃ y ∈ Icc α β, f x g ≠ f y g) :
    powVar s (fun d => h d g) (Icc α β) < ⊤ ↔ 2 < s := by
  sorry

/-! ### Four outcomes -/

/-- If `T + S ≤ 2P`, sustainable paths over the four outcomes other than
perpetual `DD` exist exactly on `D_g`. -/
theorem four_outcome_domain (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P) (hd0 : 0 < d)
    (hd1 : d < 1) : (∃ ω, Admissible₄ G d ω) ↔ d ∈ Dom G.gain := by
  sorry

/-- If `T + S ≤ 2P`, the componentwise least pair of individual lower
cooperation frequencies is `(f, f)`. -/
theorem least_frequency_pair (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) :
    IsLeast ((fun ω => (lowFreq₁ ω, lowFreq₂ ω)) '' {ω | Admissible₄ G d ω})
      (f d G.gain, f d G.gain) := by
  sorry

/-- If `T + S ≤ 2P`, the minimum lower average cost is `f`. -/
theorem least_cost (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    IsLeast (lowCost '' {ω | Admissible₄ G d ω}) (f d G.gain) := by
  sorry

/-- If `T + S ≤ 2P`, the cost minimizers and the cost minimizers with an
actual limiting average both have Hausdorff dimension `h / log 2`. -/
theorem cost_minimizer_dimension (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) :
    pathDim (costMinimizers G d) = ENNReal.ofReal (h d G.gain / Real.log 2) ∧
    pathDim (costMinimizers₀ G d) = ENNReal.ofReal (h d G.gain / Real.log 2) := by
  sorry

/-- If `T + S ≤ 2P`, the periodic cost minimizers are exactly the periodic
binary minimizers. -/
theorem periodic_cost_minimizers (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) (n : ℕ) (hn : 0 < n) (ω : ℕ → Profile)
    (hper : ∀ t, ω (t + n) = ω t) :
    ω ∈ costMinimizers G d ↔
      ∃ x ∈ minimizers d G.gain, (∀ t, x (t + n) = x t) ∧ ω = enc x := by
  sorry

/-- The `CC` indicator of every nontrivial sustainable path is a nonzero
sustainable binary schedule, for every discount, if and only if
`T + S ≤ 2P`. -/
theorem cc_indicator_criterion (G : Stage) :
    (∀ d : ℝ, 0 < d → d < 1 → ∀ ω, Admissible₄ G d ω →
      Sustainable G d (enc (ccInd ω)) ∧ ∃ t, ccInd ω t = true) ↔
      G.T + G.S ≤ 2 * G.P := by
  sorry

/-- If `T + S > 2P`, the alternation of `CD` and `DC` is a nontrivial
sustainable path at every discount factor from `(P - S)/(T - P)` on, and this
number lies in `(0,1)`. -/
theorem alternating_play (G : Stage) (hs : 2 * G.P < G.T + G.S) :
    0 < (G.P - G.S) / (G.T - G.P) ∧ (G.P - G.S) / (G.T - G.P) < 1 ∧
    ∀ d : ℝ, (G.P - G.S) / (G.T - G.P) ≤ d → d < 1 →
      Admissible₄ G d fun t => (decide (t % 2 = 0), decide (t % 2 = 1)) := by
  sorry

/-! ### Stretches below the line of least slope -/

/-- If the count after the date `t` is at most `⌊l a⌋` at length `l` and the
test holds at `t`, the deficits `⌊j a⌋ - (x_{t+1} + ⋯ + x_{t+j})`, weighted by
`d^j` and summed over `1 ≤ j ≤ l`, are at most `B + d^(l+1)/(1-d)²`. -/
theorem deficit_bound (a d g : ℝ) (x : ℕ → Bool) (t l : ℕ) (hd0 : 0 < d) (hd1 : d < 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hV : g ≤ V d x t) (hl : cnt x t l ≤ ⌊(l : ℝ) * a⌋₊) :
    ∑ j ∈ Finset.range l,
        d ^ (j + 1) * ((⌊((j + 1 : ℕ) : ℝ) * a⌋₊ : ℝ) - (cnt x t (j + 1) : ℝ)) ≤
      budget a d g + d ^ (l + 1) / (1 - d) ^ 2 := by
  sorry

/-- With one `H` for all lengths: a stretch of length `l` after a one at `t`
that satisfies `x_{t+1} + ⋯ + x_{t+j} ≤ ⌊j f⌋` for `j ≤ l` and passes at its
ones contains at least `l f - (H + 2)` ones, where `f = f(d,g)`. -/
theorem uniform_discrepancy (d g : ℝ) (H : ℕ) (hg : 0 < g) (hd : d ∈ Dom g)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (x : ℕ → Bool) (t l : ℕ)
    (hx : x t = true) (hp : ∀ s, t ≤ s → s ≤ t + l → x s = true → g ≤ V d x s)
    (h : ∀ j ≤ l, cnt x t j ≤ ⌊(j : ℝ) * f d g⌋₊) :
    (l : ℝ) * f d g - (H + 2) ≤ cnt x t l := by
  sorry

/-! ### Periodic minimizers on either side of the onset -/

/-- On the plateau `p/q < 1` with `B ≤ r = d^q`, equality included, the words
of length `m q` counted by `P_{mq}` are the `q` phases of the floor word, so
`P_{mq} = q`, and the periods of each repetition are the multiples of `q`. -/
theorem periodic_rigidity (d g : ℝ) (p q m : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hB : budget ((p : ℝ) / q) d g ≤ d ^ q) (hm : 0 < m) :
    {w : Fin (m * q) → Bool | rep w ∈ minimizers d g} =
        range (fun (s : Fin q) (t : Fin (m * q)) => floorWord ((p : ℝ) / q) (t + s)) ∧
      P d g (m * q) = q ∧
      ∀ w : Fin (m * q) → Bool, rep w ∈ minimizers d g →
        ∀ k, (∀ t, rep w (t + k) = rep w t) ↔ q ∣ k := by
  sorry

/-- On the plateau `p/q < 1` with `B > r = d^q` there is `k ≥ 2` with
`r/(1-r^k) ≤ B`, and for every such `k` and every positive multiple `m` of `k`
at least `2^(m/k)` words of length `m q` are counted by `P_{mq}`. -/
theorem periodic_family (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hB : d ^ q < budget ((p : ℝ) / q) d g) :
    (∃ k, 2 ≤ k ∧ d ^ q / (1 - (d ^ q) ^ k) ≤ budget ((p : ℝ) / q) d g) ∧
    ∀ k m, 2 ≤ k → d ^ q / (1 - (d ^ q) ^ k) ≤ budget ((p : ℝ) / q) d g → 0 < m → k ∣ m →
      2 ^ (m / k) ≤ P d g (m * q) := by
  sorry

end SparseCooperationStaircase

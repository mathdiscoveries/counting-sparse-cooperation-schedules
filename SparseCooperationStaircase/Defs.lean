/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Definitions for the sparsest equilibrium schedules

The repeated prisoner's dilemma with perfect monitoring and discount `d`,
subgame-perfect equilibria in pure strategies, binary schedules, lower
cooperation frequencies, the staircase functions `U` and `L`, the dimension
function `h`, and the finite counts `P n`, `A n` and `Q m`.
-/

@[expose] public section

open Filter Topology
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

end SparseCooperationStaircase

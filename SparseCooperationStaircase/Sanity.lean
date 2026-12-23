/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Definition tests and hypothesis witnesses

Affirmative and negative checks of the definitions in `Challenge.lean`,
followed by witnesses that the hypotheses of the compared theorems can be met.

Most tests use the stage game `(T, R, P, S) = (8, 7, 1, -6)`, whose normalized
gain is `1/6`, at the discount `1/2`. There `f = 1/2` and `1/2` is the right
endpoint of the plateau. A second point, `g = 4/5` and `d = 7/10`, has positive
dimension and meets only the second alternative of the reduction theorem.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase.Sanity

open SparseCooperationStaircase

/-! ### The repeated game -/

/-- The four stage payoffs of the example. -/
theorem pos_pay : exampleStage.pay true true = 7 ∧ exampleStage.pay true false = -6 ∧
    exampleStage.pay false true = 8 ∧ exampleStage.pay false false = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The payoff depends on who defects. -/
theorem neg_pay_symm (G : Stage) : G.pay true false ≠ G.pay false true := by
  have h1 := G.hTR; have h2 := G.hRP; have h3 := G.hPS
  simp only [Stage.pay]
  intro h; linarith

theorem pos_gain : exampleStage.gain = 1 / 6 := by norm_num [Stage.gain, exampleStage]

/-- The gain is divided by `R - P`, not by `T - P`. -/
theorem neg_gain : exampleStage.gain ≠ 1 / 7 := by rw [pos_gain]; norm_num

/-- Repeat the last action of the second player, starting with `C`. -/
def copycat (h : List Profile) : Bool := (h.getLast?.map Prod.snd).getD true

/-- Histories record the first player first and both strategies see them. -/
theorem pos_hist : hist (copycat, fun _ => false) [] 2 = [(true, false), (false, false)] := by
  simp [hist, copycat]

/-- Histories are listed oldest first. -/
theorem neg_hist : hist (copycat, fun _ => false) [] 2 ≠ [(false, false), (true, false)] := by
  simp [pos_hist]

theorem pos_play : play (copycat, fun _ => false) [] 0 = (true, false) ∧
    play (copycat, fun _ => false) [] 1 = (false, false) ∧
    play (copycat, fun _ => false) [(false, true)] 0 = (true, false) := by
  simp [play, hist, copycat]

/-- The strategies see the history of play. -/
theorem neg_play : play (copycat, fun _ => false) [] 1 ≠ (true, false) := by
  simp [pos_play.2.1]

theorem play_const (a b : Bool) (h : List Profile) :
    play (fun _ => a, fun _ => b) h = fun _ => (a, b) := rfl

theorem value_const (G : Stage) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (a : Profile) :
    value₁ G d (fun _ => a) = G.pay a.1 a.2 / (1 - d) ∧
    value₂ G d (fun _ => a) = G.pay a.2 a.1 / (1 - d) := by
  simp only [value₁, value₂, tsum_mul_right, tsum_geometric_of_lt_one hd0 hd1]
  constructor <;> ring

/-- Against a constant defector the two players have different values. -/
theorem pos_value : value₁ exampleStage (1 / 2) (fun _ => (true, false)) = -12 ∧
    value₂ exampleStage (1 / 2) (fun _ => (true, false)) = 16 := by
  obtain ⟨h1, h2⟩ := value_const exampleStage (1 / 2) (by norm_num) (by norm_num) (true, false)
  rw [h1, h2]
  norm_num [Stage.pay, exampleStage]

theorem neg_value : value₁ exampleStage (1 / 2) (fun _ => (true, false)) ≠
    value₂ exampleStage (1 / 2) (fun _ => (true, false)) := by
  rw [pos_value.1, pos_value.2]; norm_num

/-- Perpetual cooperation is sustainable at `d = 1/2`. -/
theorem pos_sustainable : Sustainable exampleStage (1 / 2) (enc fun _ => true) := by
  rw [sustainability_test _ _ (by norm_num) (by norm_num), pos_gain]
  intro t _
  rw [V_ones (by norm_num) (by norm_num)]
  norm_num

/-- Perpetual cooperation is not sustainable at `d = 1/10`. -/
theorem neg_sustainable : ¬ Sustainable exampleStage (1 / 10) (enc fun _ => true) := by
  rw [sustainability_test _ _ (by norm_num) (by norm_num), pos_gain]
  intro h
  have := h 0 rfl
  rw [V_ones (by norm_num) (by norm_num)] at this
  norm_num at this

theorem pos_isSPE : ∃ σ, IsSPE exampleStage (1 / 2) σ :=
  let ⟨σ, h, _⟩ := pos_sustainable
  ⟨σ, h⟩

/-- Unconditional cooperation is not subgame perfect. -/
theorem neg_isSPE : ¬ IsSPE exampleStage (1 / 2) (fun _ => true, fun _ => true) := by
  intro h
  have := (h []).1 fun _ => false
  rw [play_const, play_const, (value_const _ _ (by norm_num) (by norm_num) _).1,
    (value_const _ _ (by norm_num) (by norm_num) _).1] at this
  norm_num [Stage.pay, exampleStage] at this

theorem pos_enc : enc (fun t => decide (t = 0)) 0 = (true, true) ∧
    enc (fun t => decide (t = 0)) 1 = (false, false) := by
  simp [enc]

/-! ### Behaviour strategies -/

/-- The probability `1/2`. -/
noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

theorem pos_chance : chance (1 / 3) true = 1 / 3 ∧ chance (1 / 3) false = 2 / 3 := by
  norm_num [chance]

theorem neg_chance : chance (1 / 3) false ≠ 1 / 3 := by rw [pos_chance.2]; norm_num

theorem pos_prob (a : Profile) : prob (fun _ => half, fun _ => half) [] a = 1 / 4 := by
  rcases a with ⟨_ | _, _ | _⟩ <;> norm_num [prob, chance, half]

/-- The two players randomize independently. -/
theorem neg_prob : prob (fun _ => half, fun _ => half) [] (true, true) ≠ 1 / 2 := by
  rw [pos_prob]; norm_num

/-- The profile probabilities add up to one. -/
theorem pos_prob_sum (σ : BStrategy × BStrategy) (h : List Profile) :
    ∑ a : Profile, prob σ h a = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prob, chance]
  ring

theorem expSum_const (d : ℝ) (u : Profile → ℝ) (p q : Set.Icc (0 : ℝ) 1) (n : ℕ)
    (h : List Profile) :
    expSum d u (fun _ => p, fun _ => q) n h =
      (∑ a : Profile, chance p a.1 * chance q a.2 * u a) * ∑ k ∈ Finset.range n, d ^ k := by
  induction n generalizing h with
  | zero => simp [expSum]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [expSum, prob, ih, pow_succ, ← Finset.sum_mul, pow_zero]
    generalize ∑ k ∈ Finset.range n, d ^ k = s
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, chance]
    ring

theorem expValue_const (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (u : Profile → ℝ)
    (p q : Set.Icc (0 : ℝ) 1) (h : List Profile) :
    expValue d u (fun _ => p, fun _ => q) h =
      (∑ a : Profile, chance p a.1 * chance q a.2 * u a) * (1 - d)⁻¹ := by
  unfold expValue
  simp only [expSum_const]
  exact ((hasSum_geometric_of_lt_one hd0 hd1).tendsto_sum_nat.const_mul _).limUnder_eq

/-- Fair coins give one round `(7 - 6 + 8 + 1)/4 = 5/2` and in total `5`. -/
theorem pos_expValue :
    expSum (1 / 2) (fun a => exampleStage.pay a.1 a.2) (fun _ => half, fun _ => half) 1 [] =
      5 / 2 ∧
    expValue (1 / 2) (fun a => exampleStage.pay a.1 a.2) (fun _ => half, fun _ => half) [] =
      5 := by
  rw [expSum_const, expValue_const _ (by norm_num) (by norm_num)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  constructor <;> norm_num [chance, half, Stage.pay, exampleStage]

/-- The second round is discounted: two rounds give `5/2 + 5/4`. -/
theorem neg_expSum : expSum (1 / 2) (fun a => exampleStage.pay a.1 a.2)
    (fun _ => half, fun _ => half) 2 [] ≠ 5 := by
  rw [expSum_const]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num [chance, half, Stage.pay, exampleStage]

/-- The value is not normalized by the factor `1 - d`. -/
theorem neg_expValue : expValue (1 / 2) (fun a => exampleStage.pay a.1 a.2)
    (fun _ => half, fun _ => half) [] ≠ 5 / 2 := by
  rw [pos_expValue.2]; norm_num

theorem pos_behaviorSustainable :
    BehaviorSustainable exampleStage (1 / 2) (enc fun _ => true) :=
  (behavior_equivalence _ _ (by norm_num) (by norm_num) _).2 pos_sustainable

theorem neg_behaviorSustainable :
    ¬ BehaviorSustainable exampleStage (1 / 10) (enc fun _ => true) := fun h =>
  neg_sustainable ((behavior_equivalence _ _ (by norm_num) (by norm_num) _).1 h)

theorem pos_isBehaviorSPE : ∃ σ, IsBehaviorSPE exampleStage (1 / 2) σ :=
  let ⟨σ, h, _⟩ := pos_behaviorSustainable
  ⟨σ, h⟩

/-- Fair coins are not subgame perfect: defection gains `9 - 5`. -/
theorem neg_isBehaviorSPE :
    ¬ IsBehaviorSPE exampleStage (1 / 2) (fun _ => half, fun _ => half) := by
  intro h
  have := (h []).1 fun _ => ⟨0, by norm_num, by norm_num⟩
  rw [pos_expValue.2, expValue_const _ (by norm_num) (by norm_num)] at this
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at this
  norm_num [chance, half, Stage.pay, exampleStage] at this

/-! ### Binary schedules -/

/-- `V_t` starts one date after `t`. -/
theorem pos_V : V (1 / 2) (fun _ => true) 3 = 1 ∧
    V (1 / 2) (fun t => decide (t = 0)) 0 = 0 := by
  constructor
  · rw [V_ones (by norm_num) (by norm_num)]; norm_num
  · simp [V]

/-- The date `t` itself does not enter `V_t`. -/
theorem neg_V : V (1 / 2) (fun t => decide (t = 0)) 0 ≠ 1 := by rw [pos_V.2]; norm_num

/-- Perpetual `DD` passes the tests and is not admissible. -/
theorem pos_passes_zero : Passes (1 / 2) (1 / 6) fun _ => false := by simp [Passes]

theorem neg_admissible : ¬ Admissible (1 / 2) (1 / 6) fun _ => false := by
  simp [Admissible]

theorem pos_admissible : Admissible (1 / 2) (1 / 6) fun _ => true := by
  refine ⟨fun t _ => ?_, 0, rfl⟩
  rw [V_ones (by norm_num) (by norm_num)]
  norm_num

/-- A single round of cooperation fails the test. -/
theorem neg_passes : ¬ Passes (1 / 2) (1 / 6) fun t => decide (t = 0) := by
  intro h
  have := h 0 (by simp)
  rw [pos_V.2] at this
  norm_num at this

theorem pos_avg : avg (fun t => t) 3 = 1 := by norm_num [avg, Finset.sum_range_succ]

/-- The dates `0, 1, 2` are averaged with weight `1/3`. -/
theorem neg_avg : avg (fun t => t) 3 ≠ 3 / 2 := by rw [pos_avg]; norm_num

theorem pos_freq : freq (fun t => decide (t = 0)) 0 = 1 ∧
    freq (fun t => decide (t = 0)) 1 = 0 := by
  simp [freq]

theorem neg_freq : freq (fun t => decide (t = 0)) 1 ≠ 1 := by rw [pos_freq.2]; norm_num

theorem lowFreq_const (b : Bool) : lowFreq (fun _ => b) = (b.toNat : ℝ) := by
  have : Tendsto (avg (freq fun _ => b)) atTop (𝓝 (b.toNat : ℝ)) :=
    tendsto_avg_of_bdd (K := 0) (Eventually.of_forall fun N => by simp [freq, mul_comm])
  exact this.liminf_eq

theorem pos_lowFreq : lowFreq (fun _ => true) = 1 ∧ lowFreq (fun _ => false) = 0 ∧
    lowFreq (floorWord (1 / 2)) = 1 / 2 := by
  refine ⟨by simp [lowFreq_const], by simp [lowFreq_const], ?_⟩
  exact lowFreq_floorWord (by norm_num) (by norm_num)

theorem neg_lowFreq : lowFreq (floorWord (1 / 2)) ≠ 1 := by rw [pos_lowFreq.2.2]; norm_num

theorem pos_dom : (1 / 2 : ℝ) ∈ Dom (1 / 6) := by unfold Dom; constructor <;> norm_num

theorem neg_dom : (1 / 10 : ℝ) ∉ Dom (1 / 6) := fun h => absurd h.1 (by norm_num)

/-- The right end is excluded. -/
theorem neg_dom_one (g : ℝ) : (1 : ℝ) ∉ Dom g := fun h => lt_irrefl _ h.2

/-! ### The staircase -/

theorem U_half (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    U (((1 : ℕ) : ℝ) / (2 : ℕ)) d = d ^ 2 / (1 - d ^ 2) := by
  rw [U_rat hd0.le hd1 one_pos one_le_two]
  have : ⌈((1 * 2 : ℕ) : ℝ) / (1 : ℕ)⌉₊ = 2 := by
    rw [show ((1 * 2 : ℕ) : ℝ) / (1 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [Finset.Icc_self, Finset.sum_singleton, this]

theorem L_half (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    L (((1 : ℕ) : ℝ) / (2 : ℕ)) d = d ^ 3 / (1 - d ^ 2) := by
  rw [L_rat hd0.le hd1 one_pos one_le_two (by norm_num), U_half d hd0 hd1]
  ring

theorem pos_U_L : U (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) = 1 / 3 ∧
    L (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) = 1 / 6 := by
  rw [U_half _ (by norm_num) (by norm_num), L_half _ (by norm_num) (by norm_num)]
  norm_num

/-- `U(·, d)` jumps at the slope `1/2`. -/
theorem neg_U_L : L (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) ≠ U (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) := by
  rw [pos_U_L.1, pos_U_L.2]; norm_num

theorem pos_budget : budget (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) (1 / 6) = 1 / 3 := by
  rw [budget, pos_U_L.1]; norm_num

/-- The difference `U - g = 1/6` is divided by `1 - d`. -/
theorem neg_budget : budget (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) (1 / 6) ≠ 1 / 6 := by
  rw [pos_budget]; norm_num

theorem f_half : f (1 / 2) (1 / 6) = ((1 : ℕ) : ℝ) / (2 : ℕ) := by
  rw [f_eq_iff (by norm_num) pos_dom (by norm_num) (by norm_num), pos_U_L.1, pos_U_L.2]
  norm_num

theorem pos_f : f (1 / 2) (1 / 6) = 1 / 2 := by rw [f_half]; norm_num

theorem neg_f : f (1 / 2) (1 / 6) ≠ 1 := by rw [pos_f]; norm_num

/-- At the left end of the domain the least frequency is one. -/
theorem f_left : (1 / 7 : ℝ) ∈ Dom (1 / 6) ∧ f (1 / 7) (1 / 6) = 1 := by
  have hD : (1 / 7 : ℝ) ∈ Dom (1 / 6) := by unfold Dom; constructor <;> norm_num
  refine ⟨hD, ?_⟩
  have e : (1 : ℝ) = ((1 : ℕ) : ℝ) / (1 : ℕ) := by norm_num
  have hU : U 1 (1 / 7) = 1 / 6 := by
    rw [e, U_rat (by norm_num) (by norm_num) one_pos le_rfl]
    norm_num
  have hL : L 1 (1 / 7) ≤ 1 / 6 := by
    rw [e, L_rat (by norm_num) (by norm_num) one_pos le_rfl (by norm_num), ← e, hU]
    norm_num
  exact (f_eq_iff (by norm_num) hD one_pos le_rfl).2 ⟨hL, hU.ge⟩

theorem greatest_half :
    IsGreatest {y | y ∈ Dom (1 / 6) ∧ f y (1 / 6) = ((1 : ℕ) : ℝ) / (2 : ℕ)} (1 / 2) :=
  (isGreatest_level_iff (by norm_num) one_pos one_le_two (by norm_num) (by norm_num)
    (by norm_num)).2 pos_U_L.2

/-! ### Minimizers and dimension -/

theorem pos_minimizers₀ : floorWord (((1 : ℕ) : ℝ) / (2 : ℕ)) ∈ minimizers₀ (1 / 2) (1 / 6) :=
  mem_minimizers₀_of (floorWord_admissible (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [pos_U_L.1]; norm_num))
    (tendsto_floorWord (by norm_num) (by norm_num)) f_half

theorem pos_minimizers : floorWord (((1 : ℕ) : ℝ) / (2 : ℕ)) ∈ minimizers (1 / 2) (1 / 6) :=
  pos_minimizers₀.1

/-- Perpetual cooperation is sustainable and does not attain the minimum. -/
theorem neg_minimizers : (fun _ => true) ∉ minimizers (1 / 2) (1 / 6) := fun h => by
  have := h.2
  rw [pos_f, pos_lowFreq.1] at this
  norm_num at this

theorem neg_minimizers₀ : (fun _ => true) ∉ minimizers₀ (1 / 2) (1 / 6) := fun h =>
  neg_minimizers h.1

/-- The paths `0000…` and `0101…` first differ at date `1`, and their distance
is `1/2`. -/
theorem pos_dist :
    @dist (ℕ → Bool) PiNat.dist (rep ![false]) (rep ![false, true]) = 1 / 2 := by
  have h0 : rep ![false] 0 = rep ![false, true] 0 := by simp [rep]
  have h1 : rep ![false] 1 ≠ rep ![false, true] 1 := by simp [rep]
  have hne : rep ![false] ≠ rep ![false, true] := fun h => h1 (congrFun h 1)
  rw [PiNat.dist_eq_of_ne hne]
  have : PiNat.firstDiff (rep ![false]) (rep ![false, true]) = 1 := by
    have h2 := PiNat.apply_firstDiff_ne hne
    have h3 : PiNat.firstDiff (rep ![false]) (rep ![false, true]) ≤ 1 := by
      by_contra h
      exact h1 (PiNat.apply_eq_of_lt_firstDiff (not_le.1 h))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with h | h
    · rw [h] at h2; exact absurd h0 h2
    · exact h
  rw [this, pow_one]

theorem pos_pathDim_singleton (x : ℕ → Bool) : pathDim {x} = 0 :=
  @dimH_singleton _ (@MetricSpace.toEMetricSpace _ PiNat.metricSpace) x

theorem pos_pathDim : pathDim (minimizers (1 / 2) (1 / 6)) = 1 / 2 := by
  rw [← pos_gain]; exact example_half.2.1

/-- The dimension of the minimizers is below one. -/
theorem neg_pathDim : pathDim (minimizers (1 / 2) (1 / 6)) ≠ 1 := by
  rw [pos_pathDim]
  exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne

/-- Positive and zero values of `h`. -/
theorem pos_h : h (1 / 2) (1 / 6) = Real.log 2 / (2 : ℕ) ∧ 0 < h (1 / 2) (1 / 6) ∧
    h (1 / 7) (1 / 6) = 0 := by
  have h1 := (endpoint_dimension (1 / 2) (1 / 6) 1 2 (by norm_num) one_pos one_lt_two
    (by norm_num) greatest_half (by norm_num)).1
  refine ⟨h1, ?_, h_one f_left.2⟩
  rw [h1]
  have := Real.log_pos one_lt_two
  positivity

/-- `h` carries the factor `log 2`: it is not the dimension `1/2`. -/
theorem neg_h : h (1 / 2) (1 / 6) ≠ 1 / 2 := by
  have := Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)
  rw [pos_h.1]
  intro h
  push_cast at h
  linarith

/-! ### Finite words -/

theorem pos_rep : rep ![true, false] 2 = true ∧ rep ![true, false] 3 = false ∧
    rep (![] : Fin 0 → Bool) 5 = false := by
  simp [rep]

theorem neg_rep : rep ![true, false] 3 ≠ true := by simp [pos_rep.2.1]

/-- The counts at lengths `2` and `4`. -/
theorem pos_P : P (1 / 2) (1 / 6) (1 * 2) = 2 ∧ P (1 / 2) (1 / 6) (2 * 2) = 6 := by
  have h1 := (endpoint_dimension (1 / 2) (1 / 6) 1 2 (by norm_num) one_pos one_lt_two
    (by norm_num) greatest_half (by norm_num)).2
  exact ⟨by rw [h1 1 one_pos]; norm_num, by rw [h1 2 two_pos]; norm_num⟩

/-- At length `4` more than two words are counted. -/
theorem neg_P : P (1 / 2) (1 / 6) (2 * 2) ≠ 2 := by rw [pos_P.2]; norm_num

theorem pos_padOnes : padOnes ![false, false] 0 = true ∧ padOnes ![false, false] 1 = false ∧
    padOnes ![false, false] 2 = false ∧ padOnes ![false, false] 3 = true := by
  simp [padOnes]

theorem neg_padOnes : padOnes ![false, false] 0 ≠ false := by simp [padOnes]

theorem pos_cnt : cnt (fun t => decide (t = 2)) 0 2 = 1 ∧
    cnt (fun t => decide (t = 2)) 2 5 = 0 := by
  decide

/-- The date `t` itself is not counted. -/
theorem neg_cnt : cnt (fun t => decide (t = 2)) 2 5 ≠ 1 := by decide

/-- Exactly `00` and `01` are counted by `A_2` at slope `1/2`. -/
theorem pos_A : ASet (1 / 2) (1 / 2) (1 / 6) 2 = {![false, false], ![false, true]} ∧
    A (1 / 2) (1 / 2) (1 / 6) 2 = 2 := by
  have fl1 : ⌊((1 : ℕ) : ℝ) * (1 / 2)⌋₊ = 0 := by rw [Nat.floor_eq_zero]; norm_num
  have fl2 : ⌊((2 : ℕ) : ℝ) * (1 / 2)⌋₊ = 1 := by
    rw [show ((2 : ℕ) : ℝ) * (1 / 2) = ((1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have v2 : ∀ x : Fin 2 → Bool, V (1 / 2) (padOnes x) 2 = 1 := fun x => by
    rw [V_congr (y := fun _ => true), V_ones (by norm_num) (by norm_num)]
    · norm_num
    · intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp [padOnes, show ¬ k < 2 by omega]
  have v0 : ∀ x : Fin 2 → Bool, 1 / 6 ≤ V (1 / 2) (padOnes x) 0 := fun x => by
    rw [V_split (by norm_num) (by norm_num) _ 0 2, zero_add, v2]
    have : 0 ≤ ∑ i ∈ Finset.range 2,
        (1 / 2 : ℝ) ^ (i + 1) * ((padOnes x (0 + (i + 1))).toNat : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have key : ASet (1 / 2) (1 / 2) (1 / 6) 2 = {![false, false], ![false, true]} := by
    ext x
    simp only [ASet, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, -⟩
      have := h1 1 le_rfl one_le_two
      rw [fl1] at this
      have h0 : x 0 = false := by
        cases e : x 0
        · rfl
        · simp [cnt, padOnes, e] at this
      cases e1 : x 1
      · left; ext i; fin_cases i <;> simp [h0, e1]
      · right; ext i; fin_cases i <;> simp [h0, e1]
    · intro hx
      have h0 : x 0 = false := by rcases hx with rfl | rfl <;> rfl
      refine ⟨fun j hj1 hj2 => ?_, fun t ht hpt => ?_⟩
      · interval_cases j
        · rw [fl1]; simp [cnt, padOnes, h0]
        · rw [fl2]
          rcases hx with rfl | rfl <;> simp [cnt, padOnes, Finset.sum_range_succ]
      · interval_cases t
        · exact v0 x
        · simp [padOnes, h0] at hpt
        · rw [v2]; norm_num
  refine ⟨key, ?_⟩
  rw [A, key]
  exact Set.ncard_pair fun h => by simpa using congrFun h 1

/-- The prefix `1` exceeds the bound `⌊1/2⌋ = 0`. -/
theorem neg_ASet : ![true, false] ∉ ASet (1 / 2) (1 / 2) (1 / 6) 2 := by
  rw [pos_A.1]
  rintro (h | h) <;> simpa using congrFun h 0

theorem neg_A : A (1 / 2) (1 / 2) (1 / 6) 2 ≠ 2 ^ 2 := by rw [pos_A.2]; norm_num

theorem pos_C : C 2 3 2 = 16384 := by decide +kernel

/-- The factor `(n + 2)^2` is present. -/
theorem neg_C : C 2 3 2 ≠ 2 ^ (2 * 3 + 2 + 2) := by rw [pos_C]; norm_num

theorem pos_concat :
    concat (fun k => if k = 0 then ![true, false] else ![false, true]) 0 = true ∧
    concat (fun k => if k = 0 then ![true, false] else ![false, true]) 2 = false ∧
    concat (fun k => if k = 0 then ![true, false] else ![false, true]) 3 = true := by
  simp [concat]

theorem neg_concat :
    concat (fun k => if k = 0 then ![true, false] else ![false, true]) 2 ≠ true := by
  simp [concat]

theorem rep_one : rep ![true] = fun _ => true := by
  ext t; simp [rep]

/-- The word `1` is counted at `b = 0` and not at `b = 1`, since its sum is
`1/3`. The zero word is never counted. -/
theorem pos_QSet : ![true] ∈ QSet (1 / 4) 0 1 :=
  ⟨⟨0, rfl⟩, fun t _ => V_nonneg (by norm_num) _ _⟩

theorem neg_QSet : ![true] ∉ QSet (1 / 4) 1 1 := fun h => by
  have := h.2 0 (by rw [rep_one])
  rw [rep_one, V_ones (by norm_num) (by norm_num)] at this
  norm_num at this

theorem neg_QSet_zero : ![false] ∉ QSet (1 / 4) 0 1 := fun h => by
  obtain ⟨j, hj⟩ := h.1
  fin_cases j
  simp at hj

theorem pos_Q : Q (1 / 4) 0 1 = 1 := by
  have : QSet (1 / 4) 0 1 = {![true]} := by
    ext y
    constructor
    · rintro ⟨⟨j, hj⟩, -⟩
      ext i
      rw [Subsingleton.elim i j, hj]
      fin_cases j; rfl
    · rintro rfl
      exact pos_QSet
  rw [Q, this, Set.ncard_singleton]

/-- The zero word is left out of the count. -/
theorem neg_Q : Q (1 / 4) 0 1 ≠ 2 := by rw [pos_Q]; norm_num

theorem floorWord_half (i : ℕ) : floorWord (1 / 2) i = decide (i % 2 = 0) := by
  have e : ∀ j : ℕ, ⌊(j : ℝ) * (1 / 2)⌋ = ((j / 2 : ℕ) : ℤ) := fun j => by
    rw [show (j : ℝ) * (1 / 2) = (j : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring,
      ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_natCast,
      Nat.floor_natCast]
  rcases i with _ | i
  · have : ⌊(((0 : ℕ) : ℝ) - 1) * (1 / 2)⌋ = -1 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [floorWord, this]
    simp
  · rw [floorWord, e, show (((i + 1 : ℕ) : ℝ) - 1) = (i : ℝ) by push_cast; ring, e]
    congr 1
    rw [eq_iff_iff]
    omega

theorem floorWord_inv_two (i : ℕ) : floorWord 2⁻¹ i = decide (i % 2 = 0) := by
  rw [← one_div, floorWord_half]

/-- The floor word of slope `1/2` is `1, 0, 1, 0, …`. -/
theorem pos_floorWord : floorWord (1 / 2) 0 = true ∧ floorWord (1 / 2) 1 = false ∧
    floorWord (1 / 2) 2 = true := by
  simp [floorWord_inv_two]

theorem neg_floorWord : floorWord (1 / 2) 1 ≠ true := by simp [floorWord_inv_two]

/-- The letters `10` at the dates `0, 1` become `01` when `y_0 = 0`. The other
block is unchanged. -/
theorem pos_swapped :
    swapped (1 / 2) 2 (fun j => decide (j = 1)) 0 = false ∧
    swapped (1 / 2) 2 (fun j => decide (j = 1)) 1 = true ∧
    swapped (1 / 2) 2 (fun j => decide (j = 1)) 2 = true ∧
    swapped (1 / 2) 2 (fun j => decide (j = 1)) 3 = false := by
  simp [swapped, floorWord_inv_two]

theorem neg_swapped :
    swapped (1 / 2) 2 (fun j => decide (j = 1)) 0 ≠ floorWord (1 / 2) 0 := by
  simp [swapped, floorWord_inv_two]

theorem pos_swapWord : swapWord (1 / 2) 2 1 ![true] 0 = ![true, false] ∧
    swapWord (1 / 2) 2 1 ![true] 1 = ![false, true] := by
  constructor <;> ext t <;> fin_cases t <;>
    simp [swapWord, swapped, floorWord_inv_two, rep]

/-- The word depends on the shift. -/
theorem neg_swapWord : swapWord (1 / 2) 2 1 ![true] 1 ≠ swapWord (1 / 2) 2 1 ![true] 0 := by
  rw [pos_swapWord.1, pos_swapWord.2]
  exact fun h => by simpa using congrFun h 0

/-! ### Variation -/

theorem pos_powVar_const (c : ℝ) : powVar 1 (fun _ => c) (Icc 0 1) = 0 := by
  simp [powVar]

/-- The identity has variation at least one on `[0, 1]`. -/
theorem pos_powVar : 1 ≤ powVar 1 (fun y => y) (Icc 0 1) := by
  unfold powVar
  have hm : StrictMono (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hi : ∀ i, (![0, 1] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp
  refine le_iSup_of_le 1 (le_iSup_of_le ![0, 1] (le_iSup_of_le hm (le_iSup_of_le hi ?_)))
  simp

theorem neg_powVar : powVar 1 (fun y => y) (Icc 0 1) ≠ 0 :=
  (zero_lt_one.trans_le pos_powVar).ne'

/-! ### Four outcomes -/

theorem example_side : exampleStage.T + exampleStage.S ≤ 2 * exampleStage.P := by
  norm_num [exampleStage]

theorem dom_example : (1 / 2 : ℝ) ∈ Dom exampleStage.gain := by rw [pos_gain]; exact pos_dom

theorem pos_admissible₄ : Admissible₄ exampleStage (1 / 2) (enc fun _ => true) :=
  ⟨pos_sustainable, 0, by simp [enc]⟩

theorem neg_admissible₄ : ¬ Admissible₄ exampleStage (1 / 2) fun _ => (false, false) :=
  fun h => by simpa using h.2

/-- The two players are distinguished. -/
theorem pos_lowFreq₁₂ : lowFreq₁ (fun _ => (true, false)) = 1 ∧
    lowFreq₂ (fun _ => (true, false)) = 0 :=
  ⟨pos_lowFreq.1, pos_lowFreq.2.1⟩

theorem neg_lowFreq₁₂ : lowFreq₁ (fun _ => (true, false)) ≠
    lowFreq₂ (fun _ => (true, false)) := by
  rw [pos_lowFreq₁₂.1, pos_lowFreq₁₂.2]; norm_num

theorem pos_cost : cost (fun _ => (true, false)) 0 = 1 / 2 ∧
    cost (fun _ => (true, true)) 0 = 1 ∧ cost (fun _ => (false, false)) 0 = 0 := by
  norm_num [cost]

/-- One cooperator costs half as much as two. -/
theorem neg_cost : cost (fun _ => (true, false)) 0 ≠ 1 := by rw [pos_cost.1]; norm_num

theorem pos_lowCost : lowCost (fun _ => (true, false)) = 1 / 2 := by
  have : Tendsto (avg (cost fun _ => (true, false))) atTop (𝓝 (1 / 2)) :=
    tendsto_avg_of_bdd (K := 0) (Eventually.of_forall fun N => by simp [cost, mul_comm])
  exact this.liminf_eq

theorem neg_lowCost : lowCost (fun _ => (true, false)) ≠ 1 := by rw [pos_lowCost]; norm_num

theorem pos_ccInd : ccInd (fun _ => (true, true)) 0 = true ∧
    ccInd (fun _ => (true, false)) 0 = false := ⟨rfl, rfl⟩

theorem neg_ccInd : ccInd (fun _ => (true, false)) 0 ≠ true := by simp [ccInd]

theorem floorWord_period (t : ℕ) : floorWord (((1 : ℕ) : ℝ) / (2 : ℕ)) (t + 2) =
    floorWord (((1 : ℕ) : ℝ) / (2 : ℕ)) t := by
  rw [show ((1 : ℕ) : ℝ) / (2 : ℕ) = 1 / 2 by norm_num, floorWord_half, floorWord_half]
  simp

theorem pos_costMinimizers :
    enc (floorWord (((1 : ℕ) : ℝ) / (2 : ℕ))) ∈ costMinimizers exampleStage (1 / 2) := by
  refine (periodic_cost_minimizers _ _ example_side dom_example 2 two_pos _
    fun t => ?_).2 ⟨_, ?_, floorWord_period, rfl⟩
  · simp only [enc, floorWord_period]
  · rw [pos_gain]; exact pos_minimizers

/-- Perpetual cooperation is sustainable and not of least cost. -/
theorem neg_costMinimizers : enc (fun _ => true) ∉ costMinimizers exampleStage (1 / 2) := by
  intro h
  obtain ⟨x, hx, -, e⟩ := (periodic_cost_minimizers _ _ example_side dom_example 1 one_pos _
    fun t => rfl).1 h
  have : x = fun _ => true := by
    ext t
    have := congrArg Prod.fst (congrFun e t)
    simpa [enc] using this.symm
  rw [this, pos_gain] at hx
  exact neg_minimizers hx

theorem pos_costMinimizers₀ : (costMinimizers₀ exampleStage (1 / 2)).Nonempty := by
  refine ⟨_, pos_costMinimizers, 1 / 2, ?_⟩
  have h := tendsto_floorWord (a := ((1 : ℕ) : ℝ) / (2 : ℕ)) (by norm_num) (by norm_num)
  convert h using 2
  · ext t
    simp only [cost, enc, freq]
    push_cast; ring
  · norm_num

theorem neg_costMinimizers₀ : enc (fun _ => true) ∉ costMinimizers₀ exampleStage (1 / 2) :=
  fun h => neg_costMinimizers h.1

/-! ### Hypothesis witnesses

The hypotheses `0 < g` and `d ∈ Dom g` hold at `g = 1/6`, `d = 1/2` by
`pos_dom`. -/

/-- `counting_rate`, `counting_sandwich` and `concatenation_words`, with
`g < U`. -/
theorem counting_nonvacuous : ∃ (d g : ℝ) (p q H n : ℕ), 0 < g ∧ d ∈ Dom g ∧ 0 < p ∧ p < q ∧
    p.Coprime q ∧ f d g = (p : ℝ) / q ∧ q ≤ H ∧
    d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1 ∧ q ∣ n ∧ 0 < n ∧ g < U ((p : ℝ) / q) d :=
  ⟨1 / 2, 1 / 6, 1, 2, 3, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    by norm_num, by norm_num, dvd_rfl, two_pos, by rw [pos_U_L.1]; norm_num⟩

/-- `dimension_zero`: both alternatives occur. -/
theorem dimension_zero_alternatives :
    (∃ d g : ℝ, 0 < g ∧ d ∈ Dom g ∧ Irrational (f d g)) ∧
    ∃ d g : ℝ, 0 < g ∧ d ∈ Dom g ∧ f d g = 1 := by
  refine ⟨?_, 1 / 7, 1 / 6, by norm_num, f_left⟩
  have hs : (√2)⁻¹ ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)⟩
  rw [← (frequency_in_discount (1 / 6) (by norm_num)).2.2] at hs
  obtain ⟨d, hd, e⟩ := hs
  exact ⟨d, 1 / 6, by norm_num, hd, by rw [show f d (1 / 6) = (√2)⁻¹ from e]
                                       exact irrational_sqrt_two.inv⟩

theorem second_dom : (7 / 10 : ℝ) ∈ Dom (4 / 5) := by unfold Dom; constructor <;> norm_num

theorem second_f : f (7 / 10) (4 / 5) = ((1 : ℕ) : ℝ) / (2 : ℕ) := by
  rw [f_eq_iff (by norm_num) second_dom (by norm_num) (by norm_num),
    U_half _ (by norm_num) (by norm_num), L_half _ (by norm_num) (by norm_num)]
  norm_num

/-- `reduction_bijection` and `reduction_count`: each alternative of the side
condition occurs, the second one without the first. -/
theorem reduction_nonvacuous :
    (∃ (d g : ℝ) (p q : ℕ), 0 < g ∧ d ∈ Dom g ∧ 0 < p ∧ p < q ∧ p.Coprime q ∧
      f d g = (p : ℝ) / q ∧ d + d ^ q < 1) ∧
    ∃ (d g : ℝ) (p q : ℕ), 0 < g ∧ d ∈ Dom g ∧ 0 < p ∧ p < q ∧ p.Coprime q ∧
      f d g = (p : ℝ) / q ∧ ¬ d + d ^ q < 1 ∧
      budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2) := by
  refine ⟨⟨1 / 2, 1 / 6, 1, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    by norm_num⟩, 7 / 10, 4 / 5, 1, 2, by norm_num, second_dom, one_pos, one_lt_two,
    by norm_num, second_f, by norm_num, ?_⟩
  rw [budget, U_half _ (by norm_num) (by norm_num), lt_min_iff]
  norm_num

/-- `discontinuity_set`, `endpoint_jumps` and `endpoint_dimension`. -/
theorem endpoint_nonvacuous : ∃ (d g : ℝ) (p q : ℕ), 0 < g ∧ 0 < p ∧ p < q ∧ p.Coprime q ∧
    IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d ∧ d + d ^ q < 1 :=
  ⟨1 / 2, 1 / 6, 1, 2, by norm_num, one_pos, one_lt_two, by norm_num, greatest_half,
    by norm_num⟩

theorem interval_dom : Icc (1 / 7 : ℝ) (1 / 2) ⊆ Dom (1 / 6) := fun y hy =>
  ⟨f_left.1.1.trans hy.1, hy.2.trans_lt (by norm_num)⟩

/-- `large_denominator_jumps`: a compact set that contains right endpoints with
arbitrarily large denominators. -/
theorem large_denominator_nonvacuous : ∃ (g : ℝ) (K : Set ℝ), 0 < g ∧ IsCompact K ∧
    K ⊆ Dom g ∧ ∀ N : ℕ, ∃ p q : ℕ, N ≤ q ∧ 0 < p ∧ p < q ∧ p.Coprime q ∧
      ∃ d ∈ K, IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d := by
  have hg : (0 : ℝ) < 1 / 6 := by norm_num
  refine ⟨1 / 6, Icc (1 / 7) (1 / 2), hg, isCompact_Icc, interval_dom, fun N =>
    ⟨N + 2, 2 * N + 3, by omega, by omega, by omega, ?_, ?_⟩⟩
  · rw [show 2 * N + 3 = (N + 2) + (N + 1) by ring, Nat.coprime_self_add_right]
    exact (Nat.coprime_self_add_left (m := N + 1) (n := 1)).2 (Nat.coprime_one_left _)
  · have hc : (N + 2).Coprime (2 * N + 3) := by
      rw [show 2 * N + 3 = (N + 2) + (N + 1) by ring, Nat.coprime_self_add_right]
      exact (Nat.coprime_self_add_left (m := N + 1) (n := 1)).2 (Nat.coprime_one_left _)
    obtain ⟨l, r, -, hr, hlr, -, -, e⟩ :=
      rational_plateau (1 / 6) (N + 2) (2 * N + 3) hg (by omega) (by omega) hc
    have hG : IsGreatest {y | y ∈ Dom (1 / 6) ∧
        f y (1 / 6) = ((N + 2 : ℕ) : ℝ) / (2 * N + 3 : ℕ)} r := by
      rw [e]; exact isGreatest_Icc hlr.le
    refine ⟨r, ⟨le_trans (by norm_num) hr.1, ?_⟩, hG⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := (frequency_in_discount (1 / 6) hg).2.1 pos_dom hr hlt.le
    simp only at h1
    rw [hG.1.2, pos_f, div_le_div_iff₀ (by positivity) two_pos] at h1
    push_cast at h1
    linarith

/-- `variation_dichotomy`. -/
theorem variation_nonvacuous : ∃ g α β : ℝ, 0 < g ∧ α ≤ β ∧ Icc α β ⊆ Dom g ∧
    ∃ x ∈ Icc α β, ∃ y ∈ Icc α β, f x g ≠ f y g :=
  ⟨1 / 6, 1 / 7, 1 / 2, by norm_num, by norm_num, interval_dom, 1 / 7,
    ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, by
      rw [f_left.2, pos_f]; norm_num⟩

/-- The four-outcome theorems: the side condition `T + S ≤ 2P` can hold and can
fail, and there is a periodic cost minimizer. -/
theorem four_outcome_nonvacuous :
    (∃ (G : Stage) (d : ℝ), G.T + G.S ≤ 2 * G.P ∧ d ∈ Dom G.gain ∧
      ∃ ω ∈ costMinimizers G d, ∀ t, ω (t + 2) = ω t) ∧
    ∃ G : Stage, ¬ G.T + G.S ≤ 2 * G.P := by
  refine ⟨⟨exampleStage, 1 / 2, example_side, dom_example, _, pos_costMinimizers, fun t => ?_⟩,
    ⟨8, 7, 1, 0, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  simp only [enc, floorWord_period]

/-! ### One witness per compared theorem

For each compared theorem `T` with hypotheses, `T_nonvacuous` says that all
hypotheses of `T` hold together at an explicit point. -/

theorem behavior_equivalence_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : 0 < d) (_ : d < 1)
    (ω : ℕ → Profile), True :=
  ⟨exampleStage, 1 / 2, by norm_num, by norm_num, enc fun _ => true, trivial⟩

theorem sustainability_test_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : 0 < d) (_ : d < 1)
    (x : ℕ → Bool), True :=
  ⟨exampleStage, 1 / 2, by norm_num, by norm_num, fun _ => true, trivial⟩

theorem interruption_threshold_nonvacuous : ∃ (d g : ℝ) (_ : 0 < d) (_ : d < 1), True :=
  ⟨1 / 2, 1 / 6, by norm_num, by norm_num, trivial⟩

theorem every_nth_threshold_nonvacuous : ∃ (d g : ℝ) (n s : ℕ) (_ : 0 < g) (_ : 0 < d) (_ : d < 1)
    (_ : s < n), True :=
  ⟨1 / 2, 1 / 6, 2, 1, by norm_num, by norm_num, by norm_num, one_lt_two, trivial⟩

theorem unit_gain_thresholds_nonvacuous : ∃ (d : ℝ) (_ : 0 < d) (_ : d < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

theorem domain_characterization_nonvacuous : ∃ (d g : ℝ) (_ : 0 < g) (_ : 0 < d) (_ : d < 1),
    True :=
  ⟨1 / 2, 1 / 6, by norm_num, by norm_num, by norm_num, trivial⟩

theorem staircase_formulas_nonvacuous : ∃ (d : ℝ) (p q : ℕ) (_ : 0 < d) (_ : d < 1) (_ : 0 < p)
    (_ : p ≤ q) (_ : p.Coprime q), True :=
  ⟨1 / 2, 1, 2, by norm_num, by norm_num, one_pos, one_le_two, by norm_num, trivial⟩

theorem frequency_characterization_nonvacuous : ∃ (d g : ℝ) (_ : 0 < g) (_ : d ∈ Dom g), True :=
  ⟨1 / 2, 1 / 6, by norm_num, pos_dom, trivial⟩

theorem frequency_in_discount_nonvacuous : ∃ (g : ℝ) (_ : 0 < g), True :=
  ⟨1 / 6, by norm_num, trivial⟩

theorem irrational_levels_nonvacuous : ∃ (g : ℝ) (_ : 0 < g), True :=
  ⟨1 / 6, by norm_num, trivial⟩

theorem rational_plateau_nonvacuous : ∃ (g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : 0 < p) (_ : p ≤ q)
    (_ : p.Coprime q), True :=
  ⟨1 / 6, 1, 2, by norm_num, one_pos, one_le_two, by norm_num, trivial⟩

theorem plateau_regularity_nonvacuous : ∃ (g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : 0 < p) (_ : p ≤ q)
    (_ : p.Coprime q), True :=
  ⟨1 / 6, 1, 2, by norm_num, one_pos, one_le_two, by norm_num, trivial⟩

theorem dimension_limiting_frequency_nonvacuous : ∃ (d g : ℝ) (_ : 0 < g) (_ : d ∈ Dom g), True :=
  ⟨1 / 2, 1 / 6, by norm_num, pos_dom, trivial⟩

theorem dimension_zero_nonvacuous : ∃ (d g : ℝ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : Irrational (f d g) ∨ f d g = 1), True :=
  ⟨1 / 7, 1 / 6, by norm_num, f_left.1, Or.inr f_left.2, trivial⟩

theorem counting_rate_nonvacuous : ∃ (d g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : d ∈ Dom g) (_ : 0 < p)
    (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q), True :=
  ⟨1 / 2, 1 / 6, 1, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half, trivial⟩

theorem counting_sandwich_nonvacuous : ∃ (d g : ℝ) (p q H n : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : 0 < p) (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q) (_ : q ≤ H)
    (_ : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (_ : q ∣ n) (_ : 0 < n), True :=
  ⟨1 / 2, 1 / 6, 1, 2, 3, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    by norm_num, by norm_num, dvd_rfl, two_pos, trivial⟩

theorem concatenation_words_nonvacuous : ∃ (d g : ℝ) (p q H n : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : 0 < p) (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q)
    (_ : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (_ : q ∣ n) (_ : 0 < n), True :=
  ⟨1 / 2, 1 / 6, 1, 2, 3, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    by norm_num, dvd_rfl, two_pos, trivial⟩

theorem interchanged_letters_nonvacuous : ∃ (p q j : ℕ) (_ : 0 < p) (_ : p < q), True :=
  ⟨1, 2, 1, one_pos, one_lt_two, trivial⟩

theorem reduction_bijection_nonvacuous : ∃ (d g : ℝ) (p q m : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : 0 < p) (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q)
    (_ : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (_ : 0 < m), True :=
  ⟨1 / 2, 1 / 6, 1, 2, 1, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    Or.inl (by norm_num), one_pos, trivial⟩

theorem reduction_count_nonvacuous : ∃ (d g : ℝ) (p q m : ℕ) (_ : 0 < g) (_ : d ∈ Dom g) (_ : 0 < p)
    (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q)
    (_ : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (_ : 0 < m), True :=
  ⟨1 / 2, 1 / 6, 1, 2, 1, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    Or.inl (by norm_num), one_pos, trivial⟩

theorem endpoint_dimension_nonvacuous : ∃ (d g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : 0 < p) (_ : p < q)
    (_ : p.Coprime q) (_ : IsGreatest {y : ℝ | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d)
    (_ : d + d ^ q < 1), True :=
  ⟨1 / 2, 1 / 6, 1, 2, by norm_num, one_pos, one_lt_two, by norm_num, greatest_half, by norm_num,
    trivial⟩

theorem onset_asymptotics_nonvacuous : ∃ (d : ℝ) (p q : ℕ) (_ : 0 < d) (_ : d < 1) (_ : 0 < p)
    (_ : p < q) (_ : p.Coprime q), True :=
  ⟨1 / 2, 1, 2, by norm_num, by norm_num, one_pos, one_lt_two, by norm_num, trivial⟩

theorem discontinuity_set_nonvacuous : ∃ (d g : ℝ) (_ : 0 < g) (_ : d ∈ Dom g), True :=
  ⟨1 / 2, 1 / 6, by norm_num, pos_dom, trivial⟩

theorem endpoint_jumps_nonvacuous : ∃ (d g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : 0 < p) (_ : p < q)
    (_ : p.Coprime q) (_ : IsGreatest {y : ℝ | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d), True :=
  ⟨1 / 2, 1 / 6, 1, 2, by norm_num, one_pos, one_lt_two, by norm_num, greatest_half, trivial⟩

theorem large_denominator_jumps_nonvacuous : ∃ (g : ℝ) (_ : 0 < g) (K : Set ℝ) (_ : IsCompact K)
    (_ : K ⊆ Dom g), True :=
  ⟨1 / 6, by norm_num, Icc (1 / 7) (1 / 2), isCompact_Icc, interval_dom, trivial⟩

theorem variation_dichotomy_nonvacuous : ∃ (g s α β : ℝ) (_ : 0 < g) (_ : α ≤ β)
    (_ : Icc α β ⊆ Dom g) (_ : ∃ x ∈ Icc α β, ∃ y ∈ Icc α β, f x g ≠ f y g), True :=
  ⟨1 / 6, 1, 1 / 7, 1 / 2, by norm_num, by norm_num, interval_dom,
    ⟨1 / 7, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, by rw [f_left.2, pos_f]; norm_num⟩,
    trivial⟩

theorem four_outcome_domain_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : G.T + G.S ≤ 2 * G.P) (_ : 0 < d)
    (_ : d < 1), True :=
  ⟨exampleStage, 1 / 2, example_side, by norm_num, by norm_num, trivial⟩

theorem least_frequency_pair_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : G.T + G.S ≤ 2 * G.P)
    (_ : d ∈ Dom G.gain), True :=
  ⟨exampleStage, 1 / 2, example_side, dom_example, trivial⟩

theorem least_cost_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : G.T + G.S ≤ 2 * G.P)
    (_ : d ∈ Dom G.gain), True :=
  ⟨exampleStage, 1 / 2, example_side, dom_example, trivial⟩

theorem cost_minimizer_dimension_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : G.T + G.S ≤ 2 * G.P)
    (_ : d ∈ Dom G.gain), True :=
  ⟨exampleStage, 1 / 2, example_side, dom_example, trivial⟩

theorem periodic_cost_minimizers_nonvacuous : ∃ (G : Stage) (d : ℝ) (_ : G.T + G.S ≤ 2 * G.P)
    (_ : d ∈ Dom G.gain) (n : ℕ) (_ : 0 < n) (ω : ℕ → Profile) (_ : ∀ t : ℕ, ω (t + n) = ω t),
    True :=
  ⟨exampleStage, 1 / 2, example_side, dom_example, 1, one_pos, enc fun _ => true, fun _ => rfl,
    trivial⟩

theorem cc_indicator_criterion_nonvacuous : ∃ (G : Stage), True :=
  ⟨exampleStage, trivial⟩

theorem alternating_play_nonvacuous : ∃ (G : Stage) (_ : 2 * G.P < G.T + G.S), True :=
  ⟨⟨5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩, by norm_num, trivial⟩

theorem deficit_bound_nonvacuous : ∃ (a d g : ℝ) (x : ℕ → Bool) (t l : ℕ) (_ : 0 < d) (_ : d < 1)
    (_ : 0 < a) (_ : a ≤ 1) (_ : g ≤ V d x t) (_ : cnt x t l ≤ ⌊(l : ℝ) * a⌋₊), True :=
  ⟨1, 1 / 2, 1 / 6, fun _ => true, 0, 3, by norm_num, by norm_num, by norm_num, le_rfl,
    by rw [V_ones (by norm_num) (by norm_num)]; norm_num,
    by rw [show ((3 : ℕ) : ℝ) * 1 = ((3 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]; exact cnt_le 3,
    trivial⟩

/-- The first two letters after date `0` of the floor word of slope `1/2`. -/
theorem uniform_discrepancy_nonvacuous : ∃ (d g : ℝ) (H : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (x : ℕ → Bool) (t l : ℕ)
    (_ : x t = true) (_ : ∀ s, t ≤ s → s ≤ t + l → x s = true → g ≤ V d x s)
    (_ : ∀ j ≤ l, cnt x t j ≤ ⌊(j : ℝ) * f d g⌋₊), True := by
  have hp : Passes (1 / 2) (1 / 6) (floorWord (1 / 2)) := by
    have h := (floorWord_admissible (d := 1 / 2) (g := 1 / 6) (a := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_).1
    · exact h
    · have h := pos_U_L.1
      norm_num at h ⊢
      rw [h]; norm_num
  refine ⟨1 / 2, 1 / 6, 3, by norm_num, pos_dom, by norm_num, floorWord (1 / 2), 0, 2,
    floorWord_zero (by norm_num) (by norm_num), fun s _ _ hs => hp s hs, fun j _ => ?_, trivial⟩
  rw [pos_f, cnt_floorWord_zero (by norm_num) (by norm_num)]
  exact le_rfl

/-- The left end of a plateau: `d = 1/2`, `g = 1/3`, where `B = 0`. -/
theorem left_end_half : (1 / 2 : ℝ) ∈ Dom (1 / 3) ∧
    f (1 / 2) (1 / 3) = ((1 : ℕ) : ℝ) / (2 : ℕ) ∧
    budget (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) (1 / 3) = 0 := by
  have hD : (1 / 2 : ℝ) ∈ Dom (1 / 3) := by unfold Dom; constructor <;> norm_num
  refine ⟨hD, ?_, by rw [budget, pos_U_L.1]; norm_num⟩
  rw [f_eq_iff (by norm_num) hD (by norm_num) (by norm_num), pos_U_L.1, pos_U_L.2]
  norm_num

theorem periodic_rigidity_nonvacuous : ∃ (d g : ℝ) (p q m : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : 0 < p) (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q)
    (_ : budget ((p : ℝ) / q) d g ≤ d ^ q) (_ : 0 < m), True :=
  ⟨1 / 2, 1 / 3, 1, 2, 3, by norm_num, left_end_half.1, one_pos, one_lt_two, by norm_num,
    left_end_half.2.1, by rw [left_end_half.2.2]; norm_num, by norm_num, trivial⟩

/-- Here `B = 1/3 > 1/4 = r`, and `k = 2` is admitted: `r/(1-r²) = 4/15`. -/
theorem periodic_family_nonvacuous : ∃ (d g : ℝ) (p q : ℕ) (_ : 0 < g) (_ : d ∈ Dom g)
    (_ : 0 < p) (_ : p < q) (_ : p.Coprime q) (_ : f d g = (p : ℝ) / q)
    (_ : d ^ q < budget ((p : ℝ) / q) d g), True :=
  ⟨1 / 2, 1 / 6, 1, 2, by norm_num, pos_dom, one_pos, one_lt_two, by norm_num, f_half,
    by rw [pos_budget]; norm_num, trivial⟩

/-- Both sides of the onset at `d = 1/2`: two words of length `6` at `g = 1/3`, and by the
family with `k = 2`, `m = 4` at least four words of length `8` at `g = 1/6`. -/
theorem onset_sides : P (1 / 2) (1 / 3) (3 * 2) = 2 ∧ 4 ≤ P (1 / 2) (1 / 6) (4 * 2) := by
  refine ⟨(periodic_rigidity (1 / 2) (1 / 3) 1 2 3 (by norm_num) left_end_half.1 one_pos
    one_lt_two (by norm_num) left_end_half.2.1 (by rw [left_end_half.2.2]; norm_num)
    (by norm_num)).2.1, ?_⟩
  have h := (periodic_family (1 / 2) (1 / 6) 1 2 (by norm_num) pos_dom one_pos one_lt_two
    (by norm_num) f_half (by rw [pos_budget]; norm_num)).2 2 4 le_rfl
    (by rw [pos_budget]; norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end SparseCooperationStaircase.Sanity

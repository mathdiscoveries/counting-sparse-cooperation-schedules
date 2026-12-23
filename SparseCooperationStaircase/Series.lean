/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Defs
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted sums and summation by parts

The transform `Phi d S = (1 - d) ∑ d^j S_j`, the identity `V = Phi (cnt)`,
and elementary estimates for discounted tails.
-/

@[expose] public section

open Filter Topology

namespace SparseCooperationStaircase

/-- The transform `(1 - d) ∑_{j ≥ 0} d^j S_j`. -/
noncomputable def Phi (d : ℝ) (S : ℕ → ℝ) : ℝ := (1 - d) * ∑' j, d ^ j * S j

variable {d : ℝ}

lemma summable_lin (hd0 : 0 ≤ d) (hd1 : d < 1) {S : ℕ → ℝ} {K : ℝ}
    (hS : ∀ j, |S j| ≤ K * (j + 1)) : Summable fun j => d ^ j * S j := by
  have hn : ‖d‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hd0]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h2 := summable_geometric_of_lt_one hd0 hd1
  refine Summable.of_norm_bounded ((h1.add h2).mul_left K) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 j)]
  calc d ^ j * |S j| ≤ d ^ j * (K * (j + 1)) :=
        mul_le_mul_of_nonneg_left (hS j) (pow_nonneg hd0 j)
    _ = _ := by ring

lemma tsum_succ_mul_pow (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑' i : ℕ, d ^ i * ((i : ℝ) + 1) = 1 / (1 - d) ^ 2 := by
  have hn : ‖d‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hd0]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h2 := summable_geometric_of_lt_one hd0 hd1
  have e : (fun i : ℕ => d ^ i * ((i : ℝ) + 1)) =
      fun i : ℕ => ((i : ℝ) ^ 1 * d ^ i) + d ^ i := by
    funext i; ring
  rw [e, h1.tsum_add h2, tsum_geometric_of_lt_one hd0 hd1]
  have e2 : (fun i : ℕ => ((i : ℝ) ^ 1 * d ^ i)) = fun i : ℕ => (i : ℝ) * d ^ i := by
    funext i; ring
  rw [e2, tsum_coe_mul_geometric_of_norm_lt_one hn]
  have : (1 - d) ≠ 0 := by linarith
  field_simp
  ring

/-- Summation by parts. -/
lemma abel (hd0 : 0 ≤ d) (hd1 : d < 1) {S c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1)
    (h0 : S 0 = 0) (hs : ∀ j, S (j + 1) = S j + c j) :
    ∑' j, d ^ (j + 1) * c j = Phi d S := by
  have hS : ∀ j, |S j| ≤ 1 * ((j : ℝ) + 1) := by
    intro j
    have : |S j| ≤ j := by
      induction j with
      | zero => simp [h0]
      | succ j ih =>
        rw [hs]; push_cast
        exact (abs_add_le _ _).trans (add_le_add ih (hc j))
    linarith
  have s1 := summable_lin hd0 hd1 hS
  have s2 : Summable fun j => d ^ (j + 1) * S (j + 1) :=
    (summable_nat_add_iff (f := fun j => d ^ j * S j) 1).2 s1
  have e : (fun j => d ^ (j + 1) * c j) =
      fun j => d ^ (j + 1) * S (j + 1) - d * (d ^ j * S j) := by
    funext j; rw [hs]; ring
  rw [e, s2.tsum_sub (s1.mul_left d), tsum_mul_left, Phi]
  have := s1.tsum_eq_zero_add
  simp only [h0, mul_zero, zero_add] at this
  rw [← this]; ring

lemma Phi_sub (hd0 : 0 ≤ d) (hd1 : d < 1) {S S' : ℕ → ℝ} {K K' : ℝ}
    (hS : ∀ j, |S j| ≤ K * (j + 1)) (hS' : ∀ j, |S' j| ≤ K' * (j + 1)) :
    Phi d (fun j => S j - S' j) = Phi d S - Phi d S' := by
  have s1 := summable_lin hd0 hd1 hS
  have s2 := summable_lin hd0 hd1 hS'
  unfold Phi
  rw [← mul_sub, ← s1.tsum_sub s2]
  congr 1
  exact tsum_congr fun j => by ring

lemma Phi_mono (hd0 : 0 ≤ d) (hd1 : d < 1) {S S' : ℕ → ℝ} {K K' : ℝ}
    (hS : ∀ j, |S j| ≤ K * (j + 1)) (hS' : ∀ j, |S' j| ≤ K' * (j + 1))
    (hle : ∀ j, S j ≤ S' j) : Phi d S ≤ Phi d S' := by
  unfold Phi
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact (summable_lin hd0 hd1 hS).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (hle j) (pow_nonneg hd0 j))
    (summable_lin hd0 hd1 hS')

lemma Phi_lt (hd0 : 0 < d) (hd1 : d < 1) {S S' : ℕ → ℝ} {K K' : ℝ}
    (hS : ∀ j, |S j| ≤ K * (j + 1)) (hS' : ∀ j, |S' j| ≤ K' * (j + 1))
    (hle : ∀ j, S j ≤ S' j) {i : ℕ} (hi : S i < S' i) : Phi d S < Phi d S' := by
  unfold Phi
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  exact Summable.tsum_lt_tsum (i := i)
    (fun j => mul_le_mul_of_nonneg_left (hle j) (pow_nonneg hd0.le j))
    (mul_lt_mul_of_pos_left hi (pow_pos hd0 i))
    (summable_lin hd0.le hd1 hS) (summable_lin hd0.le hd1 hS')

/-- The basic lower estimate with the whole initial sum: terms at `l + i` at
least `-(i+1)`. -/
lemma Phi_lower_sum (hd0 : 0 ≤ d) (hd1 : d < 1) {e : ℕ → ℝ} {K : ℝ} {l : ℕ}
    (hK : ∀ j, |e j| ≤ K * (j + 1)) (he' : ∀ i : ℕ, -((i : ℝ) + 1) ≤ e (i + l)) :
    (1 - d) * (∑ i ∈ Finset.range l, d ^ i * e i) - d ^ l / (1 - d) ≤ Phi d e := by
  have s := summable_lin hd0 hd1 hK
  have s2 : Summable fun i => d ^ (i + l) * e (i + l) :=
    (summable_nat_add_iff (f := fun j => d ^ j * e j) l).2 s
  have s3 : Summable fun i : ℕ => d ^ i * ((i : ℝ) + 1) :=
    summable_lin (K := 1) hd0 hd1 fun j => by
      rw [abs_of_nonneg (by positivity)]; simp
  have h2 : -(d ^ l * (1 / (1 - d) ^ 2)) ≤ ∑' i, d ^ (i + l) * e (i + l) := by
    rw [← tsum_succ_mul_pow hd0 hd1, ← tsum_mul_left, ← tsum_neg]
    refine (s3.mul_left _).neg.tsum_le_tsum (fun i => ?_) s2
    have := mul_le_mul_of_nonneg_left (he' i) (pow_nonneg hd0 (i + l))
    calc _ = d ^ (i + l) * -((i : ℝ) + 1) := by rw [pow_add]; ring
      _ ≤ _ := this
  unfold Phi
  rw [← s.sum_add_tsum_nat_add l]
  have hd : 0 < 1 - d := by linarith
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (∑ i ∈ Finset.range l, d ^ i * e i)) h2) hd.le
  refine le_trans (le_of_eq ?_) h3
  field_simp
  ring

/-- The basic lower estimate: nonnegative terms before `l`, and terms at
`l + i` at least `-(i+1)`. -/
lemma Phi_lower (hd0 : 0 ≤ d) (hd1 : d < 1) {e : ℕ → ℝ} {K : ℝ} {l j₀ : ℕ}
    (hK : ∀ j, |e j| ≤ K * (j + 1)) (he : ∀ j < l, 0 ≤ e j)
    (he' : ∀ i : ℕ, -((i : ℝ) + 1) ≤ e (i + l)) (hj : j₀ < l) :
    (1 - d) * (d ^ j₀ * e j₀) - d ^ l / (1 - d) ≤ Phi d e := by
  have h1 : d ^ j₀ * e j₀ ≤ ∑ i ∈ Finset.range l, d ^ i * e i :=
    Finset.single_le_sum (f := fun i => d ^ i * e i)
      (fun i hi => mul_nonneg (pow_nonneg hd0 i) (he i (Finset.mem_range.1 hi)))
      (Finset.mem_range.2 hj)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - d)
  linarith [Phi_lower_sum hd0 hd1 hK he']

/-! ### Counts -/

variable {x y : ℕ → Bool} {t : ℕ}

lemma toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

@[simp] lemma cnt_zero : cnt x t 0 = 0 := by simp [cnt]

lemma cnt_succ (j : ℕ) : cnt x t (j + 1) = cnt x t j + (x (t + (j + 1))).toNat := by
  simp [cnt, Finset.sum_range_succ]

lemma cnt_add (i j : ℕ) : cnt x t (i + j) = cnt x t i + cnt x (t + i) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, cnt_succ, ih, cnt_succ]
    have : t + (i + j + 1) = t + i + (j + 1) := by ring
    rw [this]; ring

lemma cnt_le (j : ℕ) : cnt x t j ≤ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [cnt_succ]; have := toNat_le_one (x (t + (j + 1))); omega

lemma cnt_mono {i j : ℕ} (hij : i ≤ j) : cnt x t i ≤ cnt x t j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [cnt_add]; omega

lemma cnt_add_le (i j : ℕ) : cnt x t (i + j) ≤ cnt x t i + j := by
  rw [cnt_add]; have := cnt_le (x := x) (t := t + i) j; omega

lemma cnt_shift (k j : ℕ) : cnt (fun i => x (i + k)) t j = cnt x (t + k) j := by
  unfold cnt
  refine Finset.sum_congr rfl fun i _ => ?_
  have : t + (i + 1) + k = t + k + (i + 1) := by ring
  simp only [this]

lemma cnt_congr {j : ℕ} (hxy : ∀ i, t < i → i ≤ t + j → x i = y i) :
    cnt x t j = cnt y t j := by
  unfold cnt
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [hxy _ (by omega) (by omega)]

lemma cnt_mono_word {j : ℕ} (hxy : ∀ i, t < i → i ≤ t + j → x i = true → y i = true) :
    cnt x t j ≤ cnt y t j := by
  unfold cnt
  refine Finset.sum_le_sum fun i hi => ?_
  have := Finset.mem_range.1 hi
  have h := hxy (t + (i + 1)) (by omega) (by omega)
  cases hx : x (t + (i + 1))
  · simp
  · simp [h hx]

lemma abs_cnt (j : ℕ) : |(cnt x t j : ℝ)| ≤ 1 * ((j : ℝ) + 1) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have : (cnt x t j : ℝ) ≤ j := by exact_mod_cast cnt_le j
  linarith

/-! ### Tails -/

lemma V_eq_Phi (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    V d x t = Phi d fun j => (cnt x t j : ℝ) := by
  unfold V
  refine abel hd0 hd1 (S := fun j => (cnt x t j : ℝ)) (fun j => ?_) (by simp)
    fun j => by rw [cnt_succ]; push_cast; ring
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast toNat_le_one _

lemma summable_V (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    Summable fun s : ℕ => d ^ (s + 1) * ((x (t + (s + 1))).toNat : ℝ) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((summable_geometric_of_lt_one hd0 hd1).mul_left d)
  have : ((x (t + (s + 1))).toNat : ℝ) ≤ 1 := by exact_mod_cast toNat_le_one _
  calc _ ≤ d ^ (s + 1) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma V_nonneg (hd0 : 0 ≤ d) (x : ℕ → Bool) (t : ℕ) : 0 ≤ V d x t :=
  tsum_nonneg fun s => by positivity

lemma V_succ (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    V d x t = d * ((x (t + 1)).toNat + V d x (t + 1)) := by
  have := (summable_V hd0 hd1 x t).tsum_eq_zero_add
  unfold V at *
  rw [this, mul_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun s => ?_
    have : t + (s + 1 + 1) = t + 1 + (s + 1) := by ring
    rw [this]; ring

lemma V_mono_word (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hxy : ∀ i, t < i → x i = true → y i = true) : V d x t ≤ V d y t := by
  refine (summable_V hd0 hd1 x t).tsum_le_tsum (fun s => ?_) (summable_V hd0 hd1 y t)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := hxy (t + (s + 1)) (by omega)
  cases hx : x (t + (s + 1))
  · simp
  · simp [h hx]

lemma V_ones (hd0 : 0 ≤ d) (hd1 : d < 1) (t : ℕ) :
    V d (fun _ => true) t = d / (1 - d) := by
  unfold V
  simp only [Bool.toNat_true, Nat.cast_one, mul_one, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hd0 hd1]
  field_simp

lemma V_le (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    V d x t ≤ d / (1 - d) := by
  rw [← V_ones hd0 hd1 t]
  exact V_mono_word hd0 hd1 fun _ _ _ => rfl

lemma V_congr (hxy : ∀ i, t < i → x i = y i) : V d x t = V d y t := by
  unfold V
  exact tsum_congr fun s => by rw [hxy _ (by omega)]

lemma V_shift (k : ℕ) : V d (fun i => x (i + k)) t = V d x (t + k) := by
  unfold V
  refine tsum_congr fun s => ?_
  have : t + (s + 1) + k = t + k + (s + 1) := by ring
  simp only [this]

/-- Two schedules that agree on `t+1, …, t+j`. -/
lemma V_agree (hd0 : 0 ≤ d) (hd1 : d < 1) (j : ℕ) :
    ∀ t, (∀ i, t < i → i ≤ t + j → x i = y i) →
      V d x t - V d y t = d ^ j * (V d x (t + j) - V d y (t + j)) := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t hxy
    rw [V_succ hd0 hd1 x t, V_succ hd0 hd1 y t, hxy (t + 1) (by omega) (by omega)]
    have := ih (t + 1) fun i h1 h2 => hxy i (by omega) (by omega)
    have e : t + 1 + j = t + (j + 1) := by ring
    rw [e] at this
    rw [pow_succ, mul_assoc, mul_comm (d ^ j), mul_assoc, mul_comm _ (d ^ j), ← this]
    ring

lemma V_mono_d {d' : ℝ} (hd0 : 0 ≤ d) (hdd : d ≤ d') (hd1 : d' < 1)
    (x : ℕ → Bool) (t : ℕ) : V d x t ≤ V d' x t := by
  refine (summable_V hd0 (hdd.trans_lt hd1) x t).tsum_le_tsum (fun s => ?_)
    (summable_V (hd0.trans hdd) hd1 x t)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hdd _) (by positivity)

/-- Uniform control of the change of a tail with the discount. -/
lemma V_sub_d {d' : ℝ} (hd0 : 0 ≤ d) (hdd : d ≤ d') (hd1 : d' < 1)
    (x : ℕ → Bool) (t : ℕ) :
    V d' x t - V d x t ≤ d' / (1 - d') - d / (1 - d) := by
  have h0' := hd0.trans hdd
  have h1 := hdd.trans_lt hd1
  rw [← V_ones h0' hd1 t, ← V_ones hd0 h1 t]
  unfold V
  rw [← (summable_V h0' hd1 x t).tsum_sub (summable_V hd0 h1 x t),
    ← (summable_V h0' hd1 (fun _ => true) t).tsum_sub
      (summable_V hd0 h1 (fun _ => true) t)]
  refine ((summable_V h0' hd1 x t).sub (summable_V hd0 h1 x t)).tsum_le_tsum
    (fun s => ?_) ((summable_V h0' hd1 (fun _ => true) t).sub
      (summable_V hd0 h1 (fun _ => true) t))
  have hp : d ^ (s + 1) ≤ d' ^ (s + 1) := pow_le_pow_left₀ hd0 hdd _
  cases x (t + (s + 1)) <;> simp [hp]

end SparseCooperationStaircase

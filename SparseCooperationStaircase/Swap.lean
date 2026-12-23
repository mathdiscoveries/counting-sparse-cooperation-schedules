/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.DimThm

/-!
# A second binary schedule inside the first

Interchanging letters of the floor word at grid sites, and the classification
of all periodic minimizers under either parameter restriction.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d g : ℝ} {p q m : ℕ} {y z : ℕ → Bool}

lemma tsum_grid (hq : 0 < q) (d : ℝ) {e : ℕ → ℝ} (h0 : e 0 = 0) (h : ∀ l, ¬ q ∣ l → e l = 0) :
    ∑' l : ℕ, d ^ l * e l = ∑' k : ℕ, (d ^ q) ^ (k + 1) * e (q * (k + 1)) := by
  have hinj : Function.Injective fun k : ℕ => q * (k + 1) := fun k k' h => by
    simpa [hq.ne'] using h
  rw [← hinj.tsum_eq]
  · simp only [pow_mul]
  · intro j hj
    by_cases h1 : q ∣ j
    · obtain ⟨k, rfl⟩ := h1
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (by simp [h0]) hj
      · exact ⟨k - 1, by simp only [Nat.sub_add_cancel hk]⟩
    · exact absurd (by simp [h j h1]) hj

/-! ### The swapped word -/

/-- The unit missing after the first of two interchanged letters. -/
def ebit (q : ℕ) (y : ℕ → Bool) (i : ℕ) : ℕ := if i % q = 0 ∧ y (i / q) = false then 1 else 0

lemma ebit_le (i : ℕ) : ebit q y i ≤ 1 := by unfold ebit; split_ifs <;> omega

lemma ebit_eq_one {i : ℕ} : ebit q y i = 1 ↔ i % q = 0 ∧ y (i / q) = false := by
  unfold ebit; split_ifs with h <;> simp [h]

lemma mod_ne (hq : 2 ≤ q) {i : ℕ} (h : i % q = 0) : (i + 1) % q ≠ 0 := fun h' => by
  have h1 := (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h)).1 (Nat.dvd_of_mod_eq_zero h')
  exact absurd (Nat.le_of_dvd one_pos h1) (by omega)

lemma floorWord_off (hp : 0 < p) (hpq : p < q) {i : ℕ} (h : i % q = 0) :
    floorWord ((p : ℝ) / q) (i + 1) = false := by
  have h1 := cnt_floorWord_mul hp hpq.le (Nat.dvd_of_mod_eq_zero h) 1
  have h2 : fl ((p : ℝ) / q) 1 = 0 := by
    unfold fl
    rw [Nat.floor_eq_zero, Nat.cast_one, one_mul, div_lt_one (by exact_mod_cast hp.trans hpq)]
    exact_mod_cast hpq
  rw [h2, cnt_succ, cnt_zero] at h1
  cases hv : floorWord ((p : ℝ) / q) (i + 1) with
  | false => rfl
  | true => rw [zero_add, hv] at h1; simp at h1

lemma swapped_grid (hp : 0 < p) (hpq : p < q) (y : ℕ → Bool) {i : ℕ} (h : i % q = 0) :
    swapped ((p : ℝ) / q) q y i = y (i / q) := by
  unfold swapped
  cases hv : y (i / q) with
  | false => rw [ite_eq_left ⟨h, rfl⟩]; exact floorWord_off hp hpq h
  | true =>
    rw [ite_eq_right (by simp), ite_eq_right]
    · exact floorWord_mul hp hpq.le (Nat.dvd_of_mod_eq_zero h)
    · rintro ⟨h1, h2, -⟩
      have := mod_ne (by omega) h2
      rw [Nat.sub_add_cancel h1] at this; exact this h

lemma swapped_step (hp : 0 < p) (hpq : p < q) (y : ℕ → Bool) (i : ℕ) :
    (swapped ((p : ℝ) / q) q y (i + 1)).toNat + ebit q y (i + 1) =
      (floorWord ((p : ℝ) / q) (i + 1)).toNat + ebit q y i := by
  by_cases h1 : (i + 1) % q = 0
  · have h2 : ebit q y i = 0 := by
      unfold ebit; rw [ite_eq_right]
      exact fun h => mod_ne (by omega) h.1 h1
    rw [swapped_grid hp hpq y h1, h2, floorWord_mul hp hpq.le (Nat.dvd_of_mod_eq_zero h1)]
    unfold ebit
    cases y ((i + 1) / q) <;> simp [h1]
  · have h2 : ebit q y (i + 1) = 0 := by
      unfold ebit; rw [ite_eq_right]; exact fun h => h1 h.1
    rw [h2]
    unfold swapped ebit
    rw [ite_eq_right (fun h => h1 h.1)]
    simp only [Nat.add_sub_cancel]
    by_cases h3 : i % q = 0 ∧ y (i / q) = false
    · rw [ite_eq_left ⟨by omega, h3⟩, ite_eq_left h3, floorWord_off hp hpq h3.1,
        floorWord_mul hp hpq.le (Nat.dvd_of_mod_eq_zero h3.1)]
      rfl
    · rw [ite_eq_right (fun h => h3 h.2), ite_eq_right h3]

lemma cnt_swapped (hp : 0 < p) (hpq : p < q) (y : ℕ → Bool) (t l : ℕ) :
    cnt (swapped ((p : ℝ) / q) q y) t l + ebit q y (t + l) =
      cnt (floorWord ((p : ℝ) / q)) t l + ebit q y t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have := swapped_step hp hpq y (t + l)
    rw [cnt_succ, cnt_succ, ← add_assoc]; omega

lemma ebit_of_one (hp : 0 < p) (hpq : p < q) {t : ℕ}
    (h : swapped ((p : ℝ) / q) q y t = true) : ebit q y t = 0 := by
  unfold ebit
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rw [swapped_grid hp hpq y h1, h2] at h; cases h

/-- At grid sites a floor difference is exact; elsewhere integral endpoints gain a unit. -/
lemma cnt_floorWord_off (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) {t l : ℕ}
    (ht : t % q ≠ 0) (hl : (t + l) % q = 0) :
    (l : ℝ) * ((p : ℝ) / q) < cnt (floorWord ((p : ℝ) / q)) t l := by
  have hq : 0 < q := hp.trans hpq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := cnt_floorWord (slope_pos hp hq) (slope_le_one hpq.le) t l
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hl
  have h2 : ((t + l : ℕ) : ℝ) * ((p : ℝ) / q) = ((k * p : ℕ) : ℤ) := by
    rw [hk]; push_cast; field_simp
  rw [h2, Int.floor_intCast] at h1
  have h3 : ((⌊(t : ℝ) * ((p : ℝ) / q)⌋ : ℤ) : ℝ) < t * ((p : ℝ) / q) := by
    refine lt_of_le_of_ne (Int.floor_le _) fun he => ht (Nat.mod_eq_zero_of_dvd ?_)
    have h4 : ((⌊(t : ℝ) * ((p : ℝ) / q)⌋ * q : ℤ) : ℝ) = ((t * p : ℕ) : ℤ) := by
      push_cast; rw [he]; field_simp
    have h5 : ⌊(t : ℝ) * ((p : ℝ) / q)⌋ * q = ((t * p : ℕ) : ℤ) := by exact_mod_cast h4
    exact hc.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 ⟨_, by rw [← h5]; ring⟩)
  have h6 : (cnt (floorWord ((p : ℝ) / q)) t l : ℝ) =
      (((k * p : ℕ) : ℤ) : ℝ) - (⌊(t : ℝ) * ((p : ℝ) / q)⌋ : ℤ) := by exact_mod_cast h1
  rw [h6, ← h2]; push_cast; linarith

lemma fl_le_cnt_off (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (y : ℕ → Bool) {t : ℕ}
    (ht : t % q ≠ 0) (l : ℕ) :
    fl ((p : ℝ) / q) l ≤ cnt (swapped ((p : ℝ) / q) q y) t l := by
  have hq : 0 < q := hp.trans hpq
  have h1 := cnt_swapped hp hpq y t l
  have h2 := fl_le_cnt_floorWord (slope_pos hp hq) (slope_le_one hpq.le) t l
  have h3 := ebit_le (q := q) (y := y) (t + l)
  rcases Nat.eq_zero_or_pos (ebit q y (t + l)) with h0 | h0
  · omega
  · have h4 := (ebit_eq_one.1 (le_antisymm h3 h0)).1
    have h5 := cnt_floorWord_off hp hpq hc ht h4
    have h6 := fl_le (slope_pos hp hq).le l
    have h7 : fl ((p : ℝ) / q) l < cnt (floorWord ((p : ℝ) / q)) t l := by
      exact_mod_cast h6.trans_lt h5
    omega

lemma V_off (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
    (y : ℕ → Bool) {t : ℕ} (ht : t % q ≠ 0) :
    U ((p : ℝ) / q) d ≤ V d (swapped ((p : ℝ) / q) q y) t := by
  have hq : 0 < q := hp.trans hpq
  rw [V_eq_Phi hd0.le hd1, U_eq_Phi hd0.le hd1 (slope_pos hp hq) (slope_le_one hpq.le)]
  exact Phi_mono hd0.le hd1 (abs_fl (slope_pos hp hq).le (slope_le_one hpq.le)) abs_cnt
    fun j => by exact_mod_cast fl_le_cnt_off hp hpq hc y ht j

lemma one_sub_V {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℕ → Bool) (j : ℕ) :
    ∑' k : ℕ, r ^ (k + 1) * (1 - ((y (j + (k + 1))).toNat : ℝ)) = r / (1 - r) - V r y j := by
  have h1 := summable_V hr0 hr1 (fun _ => true) j
  rw [← V_ones hr0 hr1 j]
  unfold V
  rw [← h1.tsum_sub (summable_V hr0 hr1 y j)]
  refine tsum_congr fun k => ?_
  simp; ring

lemma V_grid (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) {j : ℕ}
    (hj : y j = true) : V d (swapped ((p : ℝ) / q) q y) (q * j) =
      U ((p : ℝ) / q) d - (1 - d) * (d ^ q / (1 - d ^ q) - V (d ^ q) y j) := by
  have hq : 0 < q := hp.trans hpq
  have hm : ∀ k, (q * j + q * k) % q = 0 := fun k => by rw [← mul_add]; exact Nat.mul_mod_right _ _
  have he0 : ebit q y (q * j) = 0 := by
    unfold ebit; rw [ite_eq_right]; rintro ⟨-, h⟩
    rw [Nat.mul_div_cancel_left _ hq, hj] at h; cases h
  have h1 : ∀ l, (fl ((p : ℝ) / q) l : ℝ) - cnt (swapped ((p : ℝ) / q) q y) (q * j) l =
      ebit q y (q * j + l) := fun l => by
    have h := cnt_swapped hp hpq y (q * j) l
    rw [cnt_floorWord_mul hp hpq.le (dvd_mul_right q j), he0, add_zero] at h
    rw [← h]; push_cast; ring
  have h2 := Phi_sub hd0.le hd1 (abs_fl (slope_pos hp hq).le (slope_le_one hpq.le))
    (abs_cnt (x := swapped ((p : ℝ) / q) q y) (t := q * j))
  rw [← V_eq_Phi hd0.le hd1, ← U_eq_Phi hd0.le hd1 (slope_pos hp hq) (slope_le_one hpq.le)] at h2
  simp only [h1] at h2
  have h3 := tsum_grid hq d (e := fun l => (ebit q y (q * j + l) : ℝ)) (by simp [he0])
    fun l hl => by
      have : ebit q y (q * j + l) = 0 := by
        unfold ebit; rw [ite_eq_right]; rintro ⟨h, -⟩
        exact hl ((Nat.dvd_add_right (dvd_mul_right q j)).1 (Nat.dvd_of_mod_eq_zero h))
      rw [this, Nat.cast_zero]
  have h4 : ∀ k : ℕ, (ebit q y (q * j + q * (k + 1)) : ℝ) =
      1 - ((y (j + (k + 1))).toNat : ℝ) := fun k => by
    unfold ebit
    rw [← mul_add, Nat.mul_div_cancel_left _ hq]
    cases y (j + (k + 1)) <;> simp
  simp only [h4] at h3
  rw [one_sub_V (pow_nonneg hd0.le q) (pow_lt_one₀ hd0.le hd1 hq.ne')] at h3
  unfold Phi at h2
  rw [h3] at h2; linarith

/-- The tests on the swapped word are the tests on `y` at discount `d^q`. -/
theorem swapped_passes (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hU : g ≤ U ((p : ℝ) / q) d) :
    Passes d g (swapped ((p : ℝ) / q) q y) ↔
      Passes (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) y := by
  have hq : 0 < q := hp.trans hpq
  have h1d : 0 < 1 - d := sub_pos.2 hd1
  have key : ∀ j, y j = true → (g ≤ V d (swapped ((p : ℝ) / q) q y) (q * j) ↔
      d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g ≤ V (d ^ q) y j) := fun j hj => by
    rw [V_grid hd0 hd1 hp hpq hj, budget]
    have : (1 - d) * ((U ((p : ℝ) / q) d - g) / (1 - d)) = U ((p : ℝ) / q) d - g := by field_simp
    constructor
    · intro h
      refine le_of_mul_le_mul_left ?_ h1d
      rw [mul_sub] at h ⊢; linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h h1d.le
      rw [mul_sub] at this ⊢; linarith
  constructor
  · intro h j hj
    refine (key j hj).1 (h _ ?_)
    rw [swapped_grid hp hpq y (Nat.mul_mod_right q j), Nat.mul_div_cancel_left _ hq, hj]
  · intro h t ht
    by_cases h0 : t % q = 0
    · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [swapped_grid hp hpq y h0, Nat.mul_div_cancel_left _ hq] at ht
      exact (key j ht).2 (h j ht)
    · exact hU.trans (V_off hd0 hd1 hp hpq hc y h0)

lemma floorWord_add (hq : 0 < q) (i c : ℕ) :
    floorWord ((p : ℝ) / q) (i + c * q) = floorWord ((p : ℝ) / q) i := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold floorWord
  have h1 : ((i + c * q : ℕ) : ℝ) * ((p : ℝ) / q) = i * ((p : ℝ) / q) + ((c * p : ℕ) : ℤ) := by
    push_cast; field_simp
  have h2 : (((i + c * q : ℕ) : ℝ) - 1) * ((p : ℝ) / q) =
      ((i : ℝ) - 1) * ((p : ℝ) / q) + ((c * p : ℕ) : ℤ) := by
    push_cast; field_simp; ring
  rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast, add_sub_add_right_eq_sub]

lemma swapped_add (hp : 0 < p) (hpq : p < q) (y : ℕ → Bool) (i c : ℕ) :
    swapped ((p : ℝ) / q) q y (i + c * q) = swapped ((p : ℝ) / q) q (fun k => y (k + c)) i := by
  have hq : 0 < q := hp.trans hpq
  have e1 : ∀ i, (i + c * q) % q = i % q := fun i => Nat.add_mul_mod_self_right _ _ _
  have e2 : ∀ i, (i + c * q) / q = i / q + c := fun i => Nat.add_mul_div_right _ _ hq
  cases i with
  | zero =>
    rw [swapped_grid hp hpq y (by rw [e1]; exact Nat.zero_mod _),
      swapped_grid hp hpq _ (Nat.zero_mod _), e2]
  | succ i =>
    unfold swapped
    have e3 : i + 1 + c * q = i + c * q + 1 := by ring
    have e4 : i + 1 + c * q + 1 = i + 1 + 1 + c * q := by ring
    rw [e1, e2, e4, floorWord_add hq, floorWord_add hq, e3]
    simp only [Nat.add_sub_cancel, e1, e2, floorWord_add hq, Nat.le_add_left, true_and]

lemma rep_shift (y : Fin m → Bool) (k : ℕ) : (fun i => rep y (i + k * m)) = rep y :=
  funext fun i => rep_add_mul y i k

lemma rep_swapWord (hp : 0 < p) (hpq : p < q) (hm : 0 < m) (y : Fin m → Bool) (s : Fin q) :
    rep (swapWord ((p : ℝ) / q) q m y s) =
      fun t => swapped ((p : ℝ) / q) q (rep y) (t + s) := by
  have hq : 0 < q := hp.trans hpq
  funext t
  unfold rep
  rw [dite_eq_left (Nat.mul_pos hm hq)]
  unfold swapWord
  dsimp only
  have h1 : t + s = t % (m * q) + s + (t / (m * q) * m) * q := by
    have := Nat.mod_add_div t (m * q)
    have e : t / (m * q) * m * q = m * q * (t / (m * q)) := by ring
    omega
  conv_rhs => rw [h1]
  have h2 := swapped_add hp hpq (rep y) (t % (m * q) + s) (t / (m * q) * m)
  rw [rep_shift] at h2
  exact h2.symm

/-! ### Swapped words are minimizers -/

lemma cnt_rep_period {n : ℕ} (w : Fin n → Bool) (t : ℕ) :
    cnt (rep w) t n = cnt (rep w) 0 n := by
  have h1 := cnt_rep_add w t
  rw [cnt_add, zero_add] at h1; omega

lemma tendsto_swapped (hp : 0 < p) (hpq : p < q) (y : ℕ → Bool) (s : ℕ) :
    Tendsto (avg (freq fun t => swapped ((p : ℝ) / q) q y (t + s))) atTop (𝓝 ((p : ℝ) / q)) := by
  have hq : 0 < q := hp.trans hpq
  refine tendsto_avg_of_bdd (K := 4) (Eventually.of_forall fun N => ?_)
  have h1 := sum_freq_cnt (fun t => swapped ((p : ℝ) / q) q y (t + s)) N
  rw [cnt_shift, zero_add] at h1
  have h2 := cnt_swapped hp hpq y s N
  have h3 := ebit_le (q := q) (y := y) s
  have h4 := ebit_le (q := q) (y := y) (s + N)
  have h5 := cnt_floorWord (slope_pos hp hq) (slope_le_one hpq.le) s N
  have h6 := Int.floor_le (((s + N : ℕ) : ℝ) * ((p : ℝ) / q))
  have h7 := Int.lt_floor_add_one (((s + N : ℕ) : ℝ) * ((p : ℝ) / q))
  have h8 := Int.floor_le ((s : ℝ) * ((p : ℝ) / q))
  have h9 := Int.lt_floor_add_one ((s : ℝ) * ((p : ℝ) / q))
  have h5' : (cnt (floorWord ((p : ℝ) / q)) s N : ℝ) =
      (⌊((s + N : ℕ) : ℝ) * ((p : ℝ) / q)⌋ : ℝ) - ⌊(s : ℝ) * ((p : ℝ) / q)⌋ := by
    exact_mod_cast h5
  have h2' : (cnt (swapped ((p : ℝ) / q) q y) s N : ℝ) + ebit q y (s + N) =
      cnt (floorWord ((p : ℝ) / q)) s N + ebit q y s := by exact_mod_cast h2
  have h3' : (ebit q y s : ℝ) ≤ 1 := by exact_mod_cast h3
  have h4' : (ebit q y (s + N) : ℝ) ≤ 1 := by exact_mod_cast h4
  have h3'' : (0 : ℝ) ≤ ebit q y s := Nat.cast_nonneg _
  have h4'' : (0 : ℝ) ≤ ebit q y (s + N) := Nat.cast_nonneg _
  have e : ((s + N : ℕ) : ℝ) * ((p : ℝ) / q) = s * ((p : ℝ) / q) + p / q * N := by push_cast; ring
  rw [e] at h5' h6 h7
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma swapped_minimizer (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hU : g ≤ U ((p : ℝ) / q) d) (hf : f d g = (p : ℝ) / q)
    (hy : Passes (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) y)
    {s : ℕ} (hy1 : ∃ j, s ≤ q * j ∧ y j = true) :
    (fun t => swapped ((p : ℝ) / q) q y (t + s)) ∈ minimizers₀ d g := by
  refine mem_minimizers₀_of ⟨fun t ht => ?_, ?_⟩ (tendsto_swapped hp hpq y s) hf
  · rw [V_shift]; exact (swapped_passes hd0 hd1 hp hpq hc hU).2 hy _ ht
  · obtain ⟨j, h1, h2⟩ := hy1
    refine ⟨q * j - s, ?_⟩
    simp only [Nat.sub_add_cancel h1]
    rw [swapped_grid hp hpq y (Nat.mul_mod_right q j),
      Nat.mul_div_cancel_left _ (hp.trans hpq), h2]

lemma swapWord_mem (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hU : g ≤ U ((p : ℝ) / q) d) (hf : f d g = (p : ℝ) / q) (hm : 0 < m)
    {y : Fin m → Bool}
    (hy : y ∈ QSet (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m) (s : Fin q) :
    rep (swapWord ((p : ℝ) / q) q m y s) ∈ minimizers d g := by
  obtain ⟨⟨j, hj⟩, hy⟩ := hy
  rw [rep_swapWord hp hpq hm]
  refine (swapped_minimizer hd0 hd1 hp hpq hc hU hf hy ⟨j + 1 * m, ?_, ?_⟩).1
  · nlinarith [s.2]
  · rw [rep_add_mul, rep_lt hm, hj]

/-- Dates of maximal discrepancy of the swapped word are the surviving grid sites. -/
lemma top_iff (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
    (hy : ∀ t, ∃ j, t ≤ q * j ∧ y j = true) (t : ℕ) :
    (swapped ((p : ℝ) / q) q y t = true ∧
      ∀ l, (cnt (swapped ((p : ℝ) / q) q y) t l : ℝ) ≤ l * ((p : ℝ) / q)) ↔
    t % q = 0 ∧ y (t / q) = true := by
  have hq : 0 < q := hp.trans hpq
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : t % q = 0 := by
      by_contra h0
      obtain ⟨j, hj1, hj2⟩ := hy t
      have h3 := h2 (q * j - t)
      have h4 := cnt_swapped hp hpq y t (q * j - t)
      rw [ebit_of_one hp hpq h1, Nat.add_sub_cancel' hj1] at h4
      have h5 : ebit q y (q * j) = 0 := by
        unfold ebit; rw [ite_eq_right]; rintro ⟨-, h⟩
        rw [Nat.mul_div_cancel_left _ hq, hj2] at h; cases h
      rw [h5, add_zero, add_zero] at h4
      have h6 := cnt_floorWord_off hp hpq hc (l := q * j - t) h0
        (by rw [Nat.add_sub_cancel' hj1]; exact Nat.mul_mod_right _ _)
      rw [← h4] at h6; linarith
    exact ⟨h0, by rwa [swapped_grid hp hpq y h0] at h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [swapped_grid hp hpq y h0, h1], fun l => ?_⟩
    have h4 := cnt_swapped hp hpq y t l
    rw [cnt_floorWord_mul hp hpq.le (Nat.dvd_of_mod_eq_zero h0)] at h4
    have h5 : ebit q y t = 0 := by
      unfold ebit; rw [ite_eq_right]; rintro ⟨-, h⟩; rw [h1] at h; cases h
    refine le_trans ?_ (fl_le (slope_pos hp hq).le l)
    exact_mod_cast (by omega : cnt (swapped ((p : ℝ) / q) q y) t l ≤ fl ((p : ℝ) / q) l)

theorem swapWord_injOn (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hm : 0 < m) :
    InjOn (fun z : (Fin m → Bool) × Fin q => swapWord ((p : ℝ) / q) q m z.1 z.2)
      {z | ∃ j, z.1 j = true} := by
  rintro ⟨y, s⟩ ⟨j₀, hj₀⟩ ⟨y', s'⟩ ⟨j₁, hj₁⟩ he
  have hq : 0 < q := hp.trans hpq
  dsimp only at he hj₀ hj₁
  have he' := congrArg rep he
  rw [rep_swapWord hp hpq hm, rep_swapWord hp hpq hm] at he'
  have recu : ∀ (y : Fin m → Bool) j, y j = true → ∀ t, ∃ i, t ≤ q * i ∧ rep y i = true :=
    fun y j hj t => ⟨j + t * m, by nlinarith [Nat.mul_le_mul hq hm, Nat.zero_le (q * j)], by
      rw [rep_add_mul, rep_lt hm, hj]⟩
  have key : ∀ t, ((t + s) % q = 0 ∧ rep y ((t + s) / q) = true) ↔
      ((t + s') % q = 0 ∧ rep y' ((t + s') / q) = true) := fun t => by
    rw [← top_iff hp hpq hc (recu y j₀ hj₀), ← top_iff hp hpq hc (recu y' j₁ hj₁)]
    have h1 := congrFun he' t
    have h2 : ∀ l, cnt (swapped ((p : ℝ) / q) q (rep y)) (t + s) l =
        cnt (swapped ((p : ℝ) / q) q (rep y')) (t + s') l := fun l => by
      rw [← cnt_shift, ← cnt_shift, he']
    simp only [h1, h2]
  have key' : ∀ i : ℕ, 1 ≤ i → rep y i = true → s = s' := fun i hi h => by
    have h1 := (key (q * i - s)).1 (by
      have : (s : ℕ) ≤ q * i := by nlinarith [s.2]
      rw [Nat.sub_add_cancel this]
      exact ⟨Nat.mul_mod_right _ _, by rwa [Nat.mul_div_cancel_left _ hq]⟩)
    have h2 : (s : ℕ) ≤ q * i := by nlinarith [s.2]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1.1
    have h3 : (s' : ℕ) + q * i = q * k + s := by omega
    have h4 := congrArg (· % q) h3
    simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod] at h4
    rw [Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt s'.2] at h4
    exact Fin.ext h4.symm
  have hs : s = s' := key' (j₀ + 1 * m) (by omega) (by rw [rep_add_mul, rep_lt hm, hj₀])
  subst hs
  refine Prod.ext (funext fun j => ?_) rfl
  dsimp only
  have h1 := key (q * (j + 1 * m) - s)
  have h2 : (s : ℕ) ≤ q * (j + 1 * m) := by nlinarith [s.2, Nat.zero_le (q * j)]
  rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel_left _ hq, rep_add_mul, rep_add_mul, rep_lt hm,
    rep_lt hm] at h1
  simp only [Nat.mul_mod_right, true_and] at h1
  exact Bool.eq_iff_iff.2 h1

/-! ### Classification of deficits -/

/-- A cooperating date after which no count exceeds the target line. -/
def Good (a : ℝ) (z : ℕ → Bool) (t : ℕ) : Prop := z t = true ∧ ∀ l, cnt z t l ≤ fl a l

lemma deficit_sum (hd0 : 0 < d) (hd1 : d < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hz : Passes d g z) {t : ℕ} (ht : Good a z t) (S : Finset ℕ) :
    ∑ j ∈ S, d ^ j * ((fl a j - cnt z t j : ℕ) : ℝ) ≤ budget a d g := by
  have h1 := Phi_sub hd0.le hd1 (abs_fl ha0.le ha1) (abs_cnt (x := z) (t := t))
  rw [← V_eq_Phi hd0.le hd1, ← U_eq_Phi hd0.le hd1 ha0 ha1] at h1
  have h2 : ∀ j, (fl a j : ℝ) - cnt z t j = ((fl a j - cnt z t j : ℕ) : ℝ) := fun j => by
    rw [Nat.cast_sub (ht.2 j)]
  simp only [h2] at h1
  have h3 : Summable fun j => d ^ j * ((fl a j - cnt z t j : ℕ) : ℝ) := by
    refine summable_lin hd0.le hd1 (K := 1) fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans ?_ ((le_abs_self _).trans (abs_fl ha0.le ha1 j))
    exact_mod_cast Nat.sub_le _ _
  have h4 := h3.sum_le_tsum S fun j _ => by positivity
  refine h4.trans ?_
  rw [budget, le_div_iff₀ (sub_pos.2 hd1), mul_comm]
  unfold Phi at h1
  rw [h1]; linarith [hz t ht.1]

lemma grid_sum (hd0 : 0 < d) (hd1 : d < 1) (hq : 0 < q) (k : ℕ) (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range (k * q), d ^ l * (if 1 ≤ l ∧ q ∣ l then (1 : ℝ) else 0) =
      (d ^ q - (d ^ q) ^ k) / (1 - d ^ q) := by
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  have hr : 1 - d ^ q ≠ 0 := by linarith
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, sub_self, zero_div]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [ite_eq_right, mul_zero]
    rintro ⟨h1, h2⟩
    have := Nat.le_of_dvd h1 h2
    have := Finset.mem_range.1 hl
    omega
  | succ k hk ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_eq_single 0]
    · rw [add_zero, ite_eq_left ⟨Nat.mul_pos hk hq, dvd_mul_left q k⟩, mul_comm k q, pow_mul]
      field_simp; ring
    · intro l hl h0
      rw [ite_eq_right, mul_zero]
      rintro ⟨-, h2⟩
      have h3 := (Nat.dvd_add_right (dvd_mul_left q k)).1 h2
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h3
      have := Finset.mem_range.1 hl
      omega
    · intro h; exact absurd (Finset.mem_range.2 hq) h

/-- Before the first return every deficit is a single unit at a multiple of `q`. -/
lemma excursion (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hB : budget ((p : ℝ) / q) d g ≤ d ^ q / (1 - d ^ q))
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hz : Passes d g z) {t : ℕ} (ht : Good ((p : ℝ) / q) z t) {k : ℕ} (hk : 1 ≤ k)
    (hkl : ∀ j, 1 ≤ j → j < k → cnt z t (q * j) ≠ p * j) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < k * q) :
    cnt z t i + (if q ∣ i then 1 else 0) = fl ((p : ℝ) / q) i := by
  have hq : 0 < q := hp.trans hpq
  have hS := deficit_sum hd0 hd1 (slope_pos hp hq) (slope_le_one hpq.le) hz ht
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  set B := budget ((p : ℝ) / q) d g
  have hdef : ∀ j, 1 ≤ j → j < k → 1 ≤ fl ((p : ℝ) / q) (q * j) - cnt z t (q * j) :=
    fun j h1 h2 => by
      have h3 := ht.2 (q * j)
      have h4 := hkl j h1 h2
      rw [fl_mul hq] at h3 ⊢; omega
  have hge : ∀ l, 1 ≤ l → l < k * q → (if q ∣ l then 1 else 0) ≤
      fl ((p : ℝ) / q) l - cnt z t l := fun l h1 h2 => by
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      exact hdef j (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1)
        (by rw [mul_comm] at h2; exact lt_of_mul_lt_mul_right h2 (Nat.zero_le q))
    · exact Nat.zero_le _
  by_contra hne
  have hle := ht.2 i
  have hex : (if q ∣ i then 1 else 0) + 1 ≤ fl ((p : ℝ) / q) i - cnt z t i := by
    have := hge i hi1 hi; omega
  rcases hcase with hc | hc
  · have h1 := hS (Finset.range (k * q))
    have h2 : ∑ l ∈ Finset.range (k * q), d ^ l * (if 1 ≤ l ∧ q ∣ l then (1 : ℝ) else 0) + d ^ i ≤
        ∑ j ∈ Finset.range (k * q), d ^ j * ((fl ((p : ℝ) / q) j - cnt z t j : ℕ) : ℝ) := by
      have h3 : d ^ i = ∑ l ∈ Finset.range (k * q), if l = i then d ^ l else 0 := by
        rw [Finset.sum_ite_eq']; rw [ite_eq_left (Finset.mem_range.2 hi)]
      rw [h3, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      have hdl := pow_pos hd0 l
      by_cases hli : l = i
      · subst hli
        rw [ite_eq_left rfl]
        have h4 : ((if q ∣ l then (1 : ℝ) else 0) + 1) ≤
            ((fl ((p : ℝ) / q) l - cnt z t l : ℕ) : ℝ) := by exact_mod_cast hex
        have h5 := mul_le_mul_of_nonneg_left h4 hdl.le
        simp only [hi1, true_and]; linarith
      · rw [ite_eq_right hli, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hdl.le
        rcases Nat.eq_zero_or_pos l with rfl | h0
        · simp
        · simp only [Nat.succ_le_of_lt h0, true_and]
          exact_mod_cast hge l h0 hl'
    rw [grid_sum hd0 hd1 hq k hk] at h2
    have h3 : d ^ (k * q - 1) ≤ d ^ i := pow_le_pow_of_le_one hd0.le hd1.le (by omega)
    have h4 : (d ^ q) ^ k = d * d ^ (k * q - 1) := by
      rw [← pow_mul, mul_comm q k, ← pow_succ']; congr 1; omega
    have h5 : d ^ (k * q - 1) ≤ (d ^ q) ^ k / (1 - d ^ q) := by
      have : (d ^ q - (d ^ q) ^ k) / (1 - d ^ q) =
        d ^ q / (1 - d ^ q) - (d ^ q) ^ k / (1 - d ^ q) := sub_div _ _ _
      linarith
    rw [h4, le_div_iff₀ (by linarith)] at h5
    have h6 := pow_pos hd0 (k * q - 1)
    nlinarith
  · have hc1 := hc.trans_le (min_le_left _ _)
    have hc2 := hc.trans_le (min_le_right _ _)
    rcases lt_trichotomy i q with h | h | h
    · have h1 := hS {i}
      rw [Finset.sum_singleton] at h1
      have h2 : (1 : ℝ) ≤ ((fl ((p : ℝ) / q) i - cnt z t i : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_add_left 1 _).trans hex
      have h3 : d ^ (q - 1) ≤ d ^ i := pow_le_pow_of_le_one hd0.le hd1.le (by omega)
      have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos hd0 i).le
      linarith
    · subst h
      have h1 := hS {i}
      rw [Finset.sum_singleton] at h1
      rw [ite_eq_left (dvd_refl i)] at hex
      have h2 : (2 : ℝ) ≤ ((fl ((p : ℝ) / i) i - cnt z t i : ℕ) : ℝ) := by exact_mod_cast hex
      have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos hd0 i).le
      nlinarith
    · have hk2 : 2 ≤ k := by
        by_contra h0
        have : k = 1 := by omega
        subst this; omega
      have h2 : (1 : ℝ) ≤ ((fl ((p : ℝ) / q) q - cnt z t q : ℕ) : ℝ) := by
        have := hdef 1 le_rfl (by omega)
        rw [mul_one] at this; exact_mod_cast this
      have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos hd0 q).le
      have pair : ∀ l, q < l → l ≤ 2 * q → 1 ≤ fl ((p : ℝ) / q) l - cnt z t l → False :=
        fun l h5 h6 h7 => by
          have h1 := hS {q, l}
          rw [Finset.sum_pair (by omega)] at h1
          have h8 : (1 : ℝ) ≤ ((fl ((p : ℝ) / q) l - cnt z t l : ℕ) : ℝ) := by exact_mod_cast h7
          have h9 := mul_le_mul_of_nonneg_left h8 (pow_pos hd0 l).le
          have h10 : (d ^ q) ^ 2 ≤ d ^ l := by
            rw [← pow_mul]; exact pow_le_pow_of_le_one hd0.le hd1.le (by omega)
          linarith
      rcases le_or_gt i (2 * q) with h5 | h5
      · exact pair i h h5 ((Nat.le_add_left 1 _).trans hex)
      · refine pair (2 * q) (by omega) le_rfl ?_
        have := hdef 2 (by omega) (lt_of_mul_lt_mul_right (h5.trans hi) (Nat.zero_le q))
        rwa [mul_comm] at this

lemma Good_return (hp : 0 < p) (hpq : p < q) {t k : ℕ} (hk : 1 ≤ k)
    (ht : Good ((p : ℝ) / q) z t) (h : cnt z t (q * k) = p * k) :
    Good ((p : ℝ) / q) z (t + q * k) := by
  have hq : 0 < q := hp.trans hpq
  constructor
  · obtain ⟨n, hn⟩ : ∃ n, q * k = n + 1 := ⟨q * k - 1, by have := Nat.mul_pos hq hk; omega⟩
    have h1 := ht.2 n
    have h2 : fl ((p : ℝ) / q) n < p * k := by
      have h3 := fl_le (slope_pos hp hq).le n
      have h4 : (n : ℝ) * ((p : ℝ) / q) < p * k := by
        have h5 : (n : ℝ) + 1 = q * k := by exact_mod_cast hn.symm
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq
        have hp' : (0 : ℝ) < p := by exact_mod_cast hp
        rw [mul_div_assoc', div_lt_iff₀ hq']; nlinarith
      exact_mod_cast h3.trans_lt h4
    rw [hn, cnt_succ] at h
    rw [hn]
    cases hv : z (t + (n + 1)) with
    | true => rfl
    | false => rw [hv] at h; simp at h; omega
  · intro l
    have h1 := ht.2 (q * k + l)
    rw [cnt_add, h, add_comm (q * k) l, fl_add_mul hq] at h1; omega

lemma deficits (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hB : budget ((p : ℝ) / q) d g ≤ d ^ q / (1 - d ^ q))
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hz : Passes d g z) (hret : ∀ t, ∃ k, 1 ≤ k ∧ cnt z t (q * k) = p * k) (l : ℕ) :
    ∀ t, Good ((p : ℝ) / q) z t →
      cnt z t l + (if q ∣ l ∧ cnt z t l ≠ fl ((p : ℝ) / q) l then 1 else 0) =
        fl ((p : ℝ) / q) l := by
  classical
  have hq : 0 < q := hp.trans hpq
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro t ht
    have hex := hret t
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
    have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → cnt z t (q * j) ≠ p * j := fun j h1 h2 h3 =>
      Nat.find_min hex h2 ⟨h1, h3⟩
    generalize Nat.find hex = k at *
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    rcases lt_or_ge l (k * q) with h | h
    · have h1 := excursion hd0 hd1 hp hpq hB hcase hz ht hk1 hmin hl h
      split_ifs at h1 ⊢ with h2 h3 h4 <;> simp_all
    · obtain ⟨l', rfl⟩ : ∃ l', l = q * k + l' := ⟨l - q * k, by rw [mul_comm]; omega⟩
      have h1 := ih l' (by have := Nat.mul_pos hq hk1; omega) _ (Good_return hp hpq hk1 ht hk2)
      have e : q ∣ q * k + l' ↔ q ∣ l' := Nat.dvd_add_right (dvd_mul_right q k)
      have e2 : p * k + cnt z (t + q * k) l' ≠ fl ((p : ℝ) / q) l' + p * k ↔
        cnt z (t + q * k) l' ≠ fl ((p : ℝ) / q) l' := by omega
      rw [cnt_add, hk2, add_comm (q * k) l', fl_add_mul hq, add_comm l']
      simp only [e, e2]
      omega

/-- After a good date the schedule is a swapped floor word. -/
lemma eq_swapped (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q)
    (hB : budget ((p : ℝ) / q) d g ≤ d ^ q / (1 - d ^ q))
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hz : Passes d g z) (hret : ∀ t, ∃ k, 1 ≤ k ∧ cnt z t (q * k) = p * k) {t : ℕ}
    (ht : Good ((p : ℝ) / q) z t) (i : ℕ) :
    z (t + i) = swapped ((p : ℝ) / q) q (fun k => decide (cnt z t (q * k) = p * k)) i := by
  have hq : 0 < q := hp.trans hpq
  set y : ℕ → Bool := fun k => decide (cnt z t (q * k) = p * k)
  have hy0 : y 0 = true := by simp [y]
  have h1 : ∀ l, cnt (swapped ((p : ℝ) / q) q y) 0 l = cnt z t l := fun l => by
    have h2 := cnt_swapped hp hpq y 0 l
    have h3 := deficits hd0 hd1 hp hpq hB hcase hz hret l t ht
    have h4 : ebit q y 0 = 0 := by unfold ebit; simp [hy0]
    have h5 : ebit q y l = if q ∣ l ∧ cnt z t l ≠ fl ((p : ℝ) / q) l then 1 else 0 := by
      unfold ebit
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h6, h7⟩
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h6
        rw [Nat.mul_div_cancel_left _ hq] at h7
        rw [fl_mul hq]
        exact ⟨dvd_mul_right q k, by simpa [y] using h7⟩
      · rintro ⟨⟨k, rfl⟩, h7⟩
        rw [fl_mul hq] at h7
        rw [Nat.mul_div_cancel_left _ hq]
        exact ⟨Nat.mul_mod_right _ _, by simpa [y] using h7⟩
    rw [zero_add, h4, add_zero, cnt_floorWord_mul hp hpq.le (dvd_zero q), h5] at h2
    omega
  cases i with
  | zero => rw [add_zero, ht.1, swapped_grid hp hpq y (Nat.zero_mod _), Nat.zero_div, hy0]
  | succ i =>
    have h2 := h1 (i + 1)
    rw [cnt_succ, cnt_succ, h1 i, zero_add] at h2
    generalize swapped ((p : ℝ) / q) q y (i + 1) = u at *
    generalize z (t + (i + 1)) = v at *
    cases u <;> cases v <;> simp at h2 ⊢

lemma budget_le (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
    (hL : L ((p : ℝ) / q) d ≤ g) :
    budget ((p : ℝ) / q) d g ≤ d ^ q / (1 - d ^ q) := by
  rw [L_rat hd0.le hd1 hp hpq.le hc] at hL
  rw [budget, div_le_iff₀ (sub_pos.2 hd1)]
  have : (1 - d) * d ^ q / (1 - d ^ q) = d ^ q / (1 - d ^ q) * (1 - d) := by ring
  linarith

/-- **The reduction.** -/
theorem reduction_bijOn (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hm : 0 < m) :
    BijOn (fun z : (Fin m → Bool) × Fin q => swapWord ((p : ℝ) / q) q m z.1 z.2)
      (QSet (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m ×ˢ univ)
      {w | rep w ∈ minimizers d g} := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  rw [hf] at ha0 ha1 hL hU
  have hn : 0 < m * q := Nat.mul_pos hm hq
  refine ⟨fun z hz => swapWord_mem hd0 hd1 hp hpq hc hU hf hm hz.1 _,
    (swapWord_injOn hp hpq hc hm).mono fun z hz => hz.1.1, fun w hw => ?_⟩
  have hw : rep w ∈ minimizers d g := hw
  have hn' : (0 : ℝ) < (m * q : ℕ) := by exact_mod_cast hn
  have h1 : (cnt (rep w) 0 (m * q) : ℝ) = (m * q : ℕ) * ((p : ℝ) / q) := by
    have h2 := hw.2
    rw [lowFreq_rep hn, hf, div_eq_iff hn'.ne'] at h2
    rw [h2, mul_comm]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1' : cnt (rep w) 0 (m * q) = p * m := by
    have : ((m * q : ℕ) : ℝ) * ((p : ℝ) / q) = (p * m : ℕ) := by push_cast; field_simp
    rw [this] at h1; exact_mod_cast h1
  have hret : ∀ t, cnt (rep w) t (q * m) = p * m := fun t => by
    rw [mul_comm q m, cnt_rep_period, h1']
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_max_date hn ha0 w h1
  have hG : Good ((p : ℝ) / q) (rep w) t := ⟨ht3, fun l => (le_fl_iff ha0.le).2 (ht4 l)⟩
  have hX := eq_swapped hd0 hd1 hp hpq (budget_le hd0 hd1 hp hpq hc hL) hcase hw.1.1
    (fun t => ⟨m, hm, hret t⟩) hG
  set y : ℕ → Bool := fun k => decide (cnt (rep w) t (q * k) = p * k)
  have hyper : ∀ k c, y (k + c * m) = y k := fun k c => by
    have h2 : cnt (rep w) t (q * (k + c * m)) = cnt (rep w) t (q * k) + p * (c * m) := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [show q * (k + (c + 1) * m) = q * (k + c * m) + q * m by ring, cnt_add, ih, hret]; ring
    simp only [y]
    rw [h2, mul_add]
    exact decide_eq_decide.2 (by omega)
  have hyp : Passes (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) y := by
    refine (swapped_passes hd0 hd1 hp hpq hc hU).1 fun i hi => ?_
    have h2 : swapped ((p : ℝ) / q) q y = fun i => rep w (i + t) := by
      funext i; rw [← hX, add_comm]
    rw [h2] at hi ⊢
    rw [V_shift]; exact hw.1.1 _ hi
  -- the shift
  set c := (m * q - t) / q with hcdef
  have hs : (m * q - t) % q < q := Nat.mod_lt _ hq
  have hsum : (m * q - t) % q + c * q = m * q - t := by
    rw [hcdef]; exact Nat.mod_add_div' _ _
  have hrep : rep (fun j : Fin m => y (j + c)) = fun k => y (k + c) := by
    funext k
    unfold rep
    rw [dite_eq_left hm]; dsimp only
    rw [← hyper (k % m + c) (k / m)]
    congr 1
    have := Nat.mod_add_div k m; rw [mul_comm m] at this; omega
  refine ⟨(fun j => y (j + c), ⟨_, hs⟩), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
  · refine ⟨⟨(m * c + m - c) % m, Nat.mod_lt _ hm⟩, ?_⟩
    dsimp only
    have h2 : c ≤ m * c + m := by nlinarith
    rw [← hyper _ ((m * c + m - c) / m)]
    have h3 : (m * c + m - c) % m + c + (m * c + m - c) / m * m = 0 + (c + 1) * m := by
      have := Nat.mod_add_div (m * c + m - c) m
      have e : (c + 1) * m = m * c + m := by ring
      rw [mul_comm m ((m * c + m - c) / m)] at this
      omega
    rw [h3, hyper]; simp [y]
  · rw [hrep]; intro k hk; rw [V_shift]; exact hyp _ hk
  · funext i
    dsimp only
    rw [← rep_lt hn (swapWord _ _ _ _ _), rep_swapWord hp hpq hm, hrep]
    dsimp only
    rw [← swapped_add hp hpq y, add_assoc, hsum, ← hX, ← rep_lt hn w, ← rep_add_mul w i 1]
    congr 1; omega

theorem P_eq_Q (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hm : 0 < m) :
    P d g (m * q) = q * Q (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m := by
  have h1 := reduction_bijOn hg hd hp hpq hc hf hcase hm
  rw [P, ← h1.image_eq, h1.injOn.ncard_image, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm, Q]

end SparseCooperationStaircase

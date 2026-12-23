/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Rate

/-!
# Elementary thresholds and the irrational levels
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d g : ℝ} {x : ℕ → Bool} {n : ℕ}

/-- Nontrivial sustainable binary schedules exist exactly on `Dom g`. -/
theorem exists_admissible_iff (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Admissible d g x) ↔ d ∈ Dom g := by
  rw [Dom_iff hg]
  constructor
  · rintro ⟨x, hx, t, ht⟩
    exact ⟨hd1, (hx t ht).trans (V_le hd0.le hd1 x t)⟩
  · rintro ⟨-, h⟩
    exact ⟨fun _ => true, fun t _ => by rwa [V_ones hd0.le hd1], 0, rfl⟩

lemma V_every (hd0 : 0 < d) (hd1 : d < 1) (hn : 0 < n) {t : ℕ} (ht : n ∣ t) :
    V d (fun t => decide (n ∣ t)) t = d ^ n / (1 - d ^ n) := by
  have hr1 : d ^ n < 1 := pow_lt_one₀ hd0.le hd1 hn.ne'
  have h1 := V_split hd0.le hd1 (fun t => decide (n ∣ t)) t n
  have h2 : V d (fun t => decide (n ∣ t)) (t + n) = V d (fun t => decide (n ∣ t)) t := by
    rw [← V_shift n]
    exact V_congr fun i _ => decide_eq_decide.2 (Nat.dvd_add_self_right)
  have h3 : ∑ i ∈ Finset.range n, d ^ (i + 1) *
      (((fun t => decide (n ∣ t)) (t + (i + 1))).toNat : ℝ) = d ^ n := by
    rw [Finset.sum_eq_single (n - 1)]
    · have : n ∣ t + (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]; exact ht.add (dvd_refl n)
      simp only [this, decide_true, Bool.toNat_true, Nat.cast_one, mul_one]
      rw [Nat.sub_add_cancel hn]
    · intro i hi hne
      have hi := Finset.mem_range.1 hi
      have : ¬ n ∣ t + (i + 1) := fun h => by
        have h4 := Nat.le_of_dvd (Nat.succ_pos i) ((Nat.dvd_add_right ht).1 h)
        omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [h2, h3] at h1
  rw [eq_div_iff (by linarith)]; linarith

lemma ratio_iff {y : ℝ} (hg : 0 < g) (hy1 : y < 1) : g ≤ y / (1 - y) ↔ g / (1 + g) ≤ y := by
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Cooperation every `n`-th date. -/
theorem every_nth_iff (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1) (hn : 0 < n) :
    Passes d g (fun t => decide (n ∣ t)) ↔ (g / (1 + g)) ^ ((1 : ℝ) / n) ≤ d := by
  have hr1 : d ^ n < 1 := pow_lt_one₀ hd0.le hd1 hn.ne'
  have h1 : Passes d g (fun t => decide (n ∣ t)) ↔ g ≤ d ^ n / (1 - d ^ n) := by
    constructor
    · intro h
      have := h 0 (by simp)
      rwa [V_every hd0 hd1 hn (dvd_zero n)] at this
    · intro h t ht
      rwa [V_every hd0 hd1 hn (of_decide_eq_true ht)]
  rw [h1, ratio_iff hg hr1, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hd0.le
    (by exact_mod_cast hn), Real.rpow_natCast]

/-- Some passing schedule has a zero after a one. -/
theorem interruption_iff (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Passes d g x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔ g ≤ d ^ 2 / (1 - d) := by
  have e : d ^ 2 / (1 - d) = d * (d / (1 - d)) := by ring
  constructor
  · rintro ⟨x, hx, s, t, hst, hs, ht⟩
    obtain ⟨u, hu, hu'⟩ : ∃ u, x u = true ∧ x (u + 1) = false := by
      by_contra hcon
      push Not at hcon
      have : ∀ u, s ≤ u → x u = true := fun u hu => by
        induction u, hu using Nat.le_induction with
        | base => exact hs
        | succ u _ ih => exact Bool.eq_true_of_not_eq_false (hcon u ih)
      rw [this t hst.le] at ht; exact Bool.noConfusion ht
    refine (hx u hu).trans ?_
    rw [V_succ hd0.le hd1, hu', e]
    have := V_le hd0.le hd1 x (u + 1)
    simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
    exact mul_le_mul_of_nonneg_left this hd0.le
  · intro h
    have h1 : ∀ t, 1 ≤ t → V d (fun t => decide (t ≠ 1)) t = d / (1 - d) := fun t ht => by
      rw [← V_ones hd0.le hd1 t]
      exact V_congr fun i hi => decide_eq_true (by omega)
    refine ⟨fun t => decide (t ≠ 1), fun t ht => ?_, 0, 1, one_pos, by simp, by simp⟩
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [V_succ hd0.le hd1, h1 _ le_rfl]
      simpa [e] using h
    · rw [h1 t h0]
      refine h.trans ?_
      rw [e]
      exact mul_le_of_le_one_left (div_nonneg hd0.le (by linarith)) hd1.le

/-- Permanent cooperation at `g = 1`. -/
theorem permanent_one_iff (hd0 : 0 < d) (hd1 : d < 1) :
    Passes d 1 (fun _ => true) ↔ 1 / 2 ≤ d := by
  have h : Passes d 1 (fun _ => true) ↔ 1 ≤ d / (1 - d) :=
    ⟨fun h => by simpa [V_ones hd0.le hd1] using h 0 rfl, fun h t _ => by
      rwa [V_ones hd0.le hd1]⟩
  rw [h, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- An interruption at `g = 1`. -/
theorem interruption_one_iff (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Passes d 1 x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔
      (Real.sqrt 5 - 1) / 2 ≤ d := by
  rw [interruption_iff hd0 hd1, le_div_iff₀ (by linarith), div_le_iff₀ two_pos,
    sub_le_iff_le_add, Real.sqrt_le_iff]
  constructor
  · intro h; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨-, h⟩; nlinarith

/-! ### Irrational levels -/

lemma cell_bound {ρ d₁ d₂ : ℝ} (hg : 0 < g) (h1 : d₁ ∈ Dom g) (h2 : d₂ ∈ Dom g)
    (i1 : Irrational (f d₁ g)) (i2 : Irrational (f d₂ g)) (h12 : d₁ ≤ d₂) (hρ : d₂ ≤ ρ)
    (hρ1 : ρ < 1) (n : ℕ)
    (hs : ∑ j ∈ Finset.range (n + 1), fl (f d₁ g) j = ∑ j ∈ Finset.range (n + 1), fl (f d₂ g) j) :
    g * (d₂ - d₁) ≤ ρ ^ n * (ρ / (1 - ρ)) := by
  have p1 := Dom_pos hg h1
  have p2 := Dom_pos hg h2
  obtain ⟨a0, a1, aL, aU⟩ := f_spec hg h1
  obtain ⟨b0, b1, bL, bU⟩ := f_spec hg h2
  have hba : f d₂ g ≤ f d₁ g := f_antitoneOn hg h1 h2 h12
  have hle : ∀ j ∈ Finset.range (n + 1), fl (f d₂ g) j ≤ fl (f d₁ g) j := fun j _ =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg j))
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hs.symm
  rw [L_eq_U_irr p1.le h1.2 a0 a1 i1] at aL
  rw [L_eq_U_irr p2.le h2.2 b0 b1 i2] at bL
  have e1 : V d₁ (flW (f d₁ g)) 0 = g := by rw [← U_eq_V a0 a1]; exact le_antisymm aL aU
  have e2 : V d₂ (flW (f d₂ g)) 0 = g := by rw [← U_eq_V b0 b1]; exact le_antisymm bL bU
  have h3 := V_agree p2.le h2.2 n 0 (x := flW (f d₁ g)) (y := flW (f d₂ g)) fun i hi hin => by
    have c1 := heq i (Finset.mem_range.2 (by omega))
    have c2 := heq (i - 1) (Finset.mem_range.2 (by omega))
    unfold flW incWord
    rw [c1, c2]
  have h4 := V_scale (x := flW (f d₁ g)) p1 h12 h2.2 0
  rw [e1] at h4
  rw [e2] at h3
  have h5 := V_le p2.le h2.2 (flW (f d₁ g)) (0 + n)
  have h6 := V_nonneg p2.le (flW (f d₂ g)) (0 + n)
  have hr : d₂ / (1 - d₂) ≤ ρ / (1 - ρ) := by
    have := h2.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h7 : d₂ ^ n * (V d₂ (flW (f d₁ g)) (0 + n) - V d₂ (flW (f d₂ g)) (0 + n)) ≤
      ρ ^ n * (ρ / (1 - ρ)) := by
    refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ ρ / (1 - ρ)) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p2.le hρ n)
      (div_nonneg (p2.le.trans hρ) (by linarith))
  rw [← h3] at h7
  have h8 : 0 ≤ ρ ^ n * (ρ / (1 - ρ)) :=
    mul_nonneg (pow_nonneg (p2.le.trans hρ) n) (div_nonneg (p2.le.trans hρ) (by linarith))
  have h9 : d₁ * V d₂ (flW (f d₁ g)) 0 ≤ d₁ * (g + ρ ^ n * (ρ / (1 - ρ))) :=
    mul_le_mul_of_nonneg_left (by linarith) p1.le
  have h10 : d₁ * (ρ ^ n * (ρ / (1 - ρ))) ≤ ρ ^ n * (ρ / (1 - ρ)) :=
    mul_le_of_le_one_left h8 h1.2.le
  linarith

lemma dimH_irr_le {ρ : ℝ} (hg : 0 < g) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dimH {d | d ∈ Dom g ∧ Irrational (f d g) ∧ d ≤ ρ} = 0 := by
  have hC : 0 < ρ / (1 - ρ) / g := div_pos (div_pos hρ0 (by linarith)) hg
  set C := ρ / (1 - ρ) / g
  refine le_antisymm ((dimH_le_of_null le_rfl fun s hs => ?_).trans_eq ENNReal.ofReal_zero) zero_le
  let t : ∀ n : ℕ, Fin (n * n + n + 1) → Set ℝ := fun n i =>
    {d | (d ∈ Dom g ∧ Irrational (f d g) ∧ d ≤ ρ) ∧
      ∑ j ∈ Finset.range (n + 1), fl (f d g) j = i}
  have hdiam : ∀ n i, Metric.ediam (t n i) ≤ ENNReal.ofReal (C * ρ ^ n) := fun n i => by
    have key : ∀ a ∈ t n i, ∀ b ∈ t n i, a ≤ b → b - a ≤ C * ρ ^ n := by
      rintro a ⟨⟨a1, a2, a3⟩, a4⟩ b ⟨⟨b1, b2, b3⟩, b4⟩ hab
      have := cell_bound hg a1 b1 a2 b2 hab b3 hρ1 n (a4.trans b4.symm)
      have e : C * ρ ^ n = ρ ^ n * (ρ / (1 - ρ)) / g := by simp only [C]; ring
      rw [e, le_div_iff₀ hg]; linarith
    refine Metric.ediam_le fun a ha b hb => ?_
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key a ha b hb h
    · rw [abs_of_nonneg (by linarith)]; exact key b hb a ha h
  have hρs : ρ ^ s < 1 := Real.rpow_lt_one hρ0.le hρ1 hs
  have hρs0 : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ0 s
  refine hausdorff_zero (fun n => Fin (n * n + n + 1)) t (fun n => ENNReal.ofReal (C * ρ ^ n))
    ?_ hdiam ?_ (fun n _ => ENNReal.ofReal (C ^ s * (ρ ^ s) ^ n)) ?_ ?_
  · rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  · intro n d hd
    have hb : ∑ j ∈ Finset.range (n + 1), fl (f d g) j < n * n + n + 1 := by
      obtain ⟨a0, a1, -, -⟩ := f_spec hg hd.1
      have : ∑ j ∈ Finset.range (n + 1), fl (f d g) j ≤ ∑ j ∈ Finset.range (n + 1), n := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 : fl (f d g) j ≤ j := by
          have h2 := fl_le a0.le j
          have h3 : (j : ℝ) * f d g ≤ j := mul_le_of_le_one_right (Nat.cast_nonneg j) a1
          exact_mod_cast h2.trans h3
        have := Finset.mem_range.1 hj
        omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      nlinarith
    exact mem_iUnion.2 ⟨⟨_, hb⟩, hd, rfl⟩
  · intro n i
    refine (ENNReal.rpow_le_rpow (hdiam n i) hs.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
      Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ0.le,
      mul_comm (n : ℝ) s, Real.rpow_mul hρ0.le, Real.rpow_natCast]
  · have h1 : ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ k * (ρ ^ s) ^ n) atTop (𝓝 0) := fun k =>
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos hρs0])
    have h2 := (((h1 2).add (h1 1)).add (h1 0)).const_mul (C ^ s)
    have h3 := ENNReal.tendsto_ofReal h2
    simp only [add_zero, mul_zero, ENNReal.ofReal_zero] at h3
    refine h3.congr fun n => ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast; ring

/-- The discounts with irrational level form a set of Hausdorff dimension zero. -/
theorem dimH_irrational_levels (hg : 0 < g) :
    dimH {d | d ∈ Dom g ∧ Irrational (f d g)} = 0 := by
  have e : {d | d ∈ Dom g ∧ Irrational (f d g)} =
      ⋃ k : ℕ, {d | d ∈ Dom g ∧ Irrational (f d g) ∧ d ≤ 1 - 1 / ((k : ℝ) + 2)} := by
    ext d
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h1.2)
      refine ⟨k, h1, h2, ?_⟩
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · rintro ⟨k, h1, h2, -⟩; exact ⟨h1, h2⟩
  rw [e, dimH_iUnion]
  refine le_antisymm (iSup_le fun k => ?_) zero_le
  have h1 : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact (dimH_irr_le hg (by linarith) (by linarith)).le

end SparseCooperationStaircase

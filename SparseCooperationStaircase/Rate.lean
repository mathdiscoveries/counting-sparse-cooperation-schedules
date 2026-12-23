/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Onset

/-!
# The rate at the onset of positive dimension
-/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d : ℝ} {p q : ℕ}

/-- The number of grid steps `log(1/ε)/log(1/d^q)`. -/
noncomputable def onsetM (d : ℝ) (q : ℕ) (ε : ℝ) : ℝ := Real.log (1 / ε) / Real.log (1 / d ^ q)

/-- The gain with `B = d^q + ε`. -/
noncomputable def onsetG (d : ℝ) (p q : ℕ) (ε : ℝ) : ℝ :=
  U ((p : ℝ) / q) d - (1 - d) * (d ^ q + ε)

lemma budget_onset (hd1 : d < 1) (ε : ℝ) :
    budget ((p : ℝ) / q) d (onsetG d p q ε) = d ^ q + ε := by
  have : 1 - d ≠ 0 := by linarith
  unfold budget onsetG; field_simp; ring

lemma onset_level (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < onsetG d p q ε ∧ d ∈ Dom (onsetG d p q ε) ∧
      f d (onsetG d p q ε) = (p : ℝ) / q ∧
      budget ((p : ℝ) / q) d (onsetG d p q ε) = d ^ q + ε := by
  have hq : 0 < q := hp.trans hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq.le
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  have h1 : d ^ q < d ^ q / (1 - d ^ q) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have h1d : 0 < 1 - d := by linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h1))] with ε (h2 : 0 < ε) h3
  have h3 : ε < d ^ q / (1 - d ^ q) - d ^ q := h3
  have hLr := L_rat hd0.le hd1 hp hpq.le hc
  have e : (1 - d) * d ^ q / (1 - d ^ q) = (1 - d) * (d ^ q / (1 - d ^ q)) := by ring
  rw [e] at hLr
  have hL : L ((p : ℝ) / q) d < onsetG d p q ε := by
    have := mul_lt_mul_of_pos_left (by linarith : d ^ q + ε < d ^ q / (1 - d ^ q)) h1d
    rw [hLr, onsetG]; linarith
  have hU : onsetG d p q ε ≤ U ((p : ℝ) / q) d := by
    have : 0 ≤ (1 - d) * (d ^ q + ε) := by positivity
    rw [onsetG]; linarith
  have hg : 0 < onsetG d p q ε := by
    refine lt_of_le_of_lt ?_ hL
    rw [L_eq_V hd0.le hd1 ha0 ha1]; exact V_nonneg hd0.le _ _
  exact ⟨hg, (Dom_iff hg).2 ⟨hd1, hU.trans (U_le hd0.le hd1 ha0 ha1)⟩,
    f_eq hd0 hd1 ha0 ha1 hL.le hU, budget_onset hd1 ε⟩

lemma tendsto_onsetM (hd0 : 0 < d) (hd1 : d < 1) (hq : 0 < q) :
    Tendsto (onsetM d q) (𝓝[>] 0) atTop := by
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  have h1 : 0 < Real.log (1 / d ^ q) :=
    Real.log_pos (by rw [lt_div_iff₀ (pow_pos hd0 q)]; linarith)
  refine Tendsto.atTop_div_const h1 ?_
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma tendsto_log_ratio : Tendsto (fun M : ℝ => Real.log (Real.log M) / Real.log M) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop

lemma tendsto_lo (c : ℝ) : Tendsto (fun M : ℝ =>
    (1 - Real.log (Real.log M) / Real.log M) * (1 + c / M + 1 / Real.log M)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun M : ℝ => c / M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun M : ℝ => 1 / Real.log M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 := (tendsto_log_ratio.const_sub 1).mul
    (((h1.const_add 1).add h2).inv₀ (by norm_num))
  simpa using h3

lemma tendsto_hi : Tendsto (fun M : ℝ =>
    (1 + (Real.log (M + 1) - Real.log M) / Real.log M) * (1 + 1 / (M - 1))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun M : ℝ => (Real.log (M + 1) - Real.log M) / Real.log M) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log 1).div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun M : ℝ => 1 / (M - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  simpa using (h1.const_add 1).mul (h2.const_add 1)

/-- **The onset rate.** -/
theorem onset_rate (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    (fun ε => h d (onsetG d p q ε)) ~[𝓝[>] 0]
      fun ε => Real.log (onsetM d q ε) / (q * onsetM d q ε) := by
  have hq : 0 < q := hp.trans hpq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set r := d ^ q with hr
  have hr0 : 0 < r := pow_pos hd0 q
  have hr1 : r < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  have hρ : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  have hρ' : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hMt := tendsto_onsetM hd0 hd1 hq
  have hrd : r < d ^ (q - 1) := pow_lt_pow_right_of_lt_one₀ hd0 hd1 (by omega)
  have hr2 : 0 < r ^ 2 := by positivity
  -- the constant shift
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, r ^ c' * (r / (1 - r)) ≤ 1 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (r / (1 - r))
    rw [zero_mul] at h1
    exact (h1.eventually_le_const one_pos).exists
  -- powers against the threshold
  have pw : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ((k : ℝ) < onsetM d q ε ↔ ε < r ^ k) := fun ε hε k => by
    rw [onsetM, ← hr, lt_div_iff₀ hρ, hρ', one_div, Real.log_inv,
      ← Real.log_lt_log_iff hε (pow_pos hr0 k), Real.log_pow r k]
    constructor <;> intro h <;> linarith
  have hMpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp 1 < onsetM d q ε :=
    hMt.eventually_gt_atTop _
  have he1 : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_lt_exp one_ne_zero; linarith
  have basic : ∀ M : ℝ, Real.exp 1 < M → 1 < M ∧ 1 < Real.log M := fun M hM =>
    ⟨he1.trans hM, by rw [Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hM)]; exact hM⟩
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [hMpos] with ε hε
    obtain ⟨h1, h2⟩ := basic _ hε
    have : 0 < Real.log (onsetM d q ε) / (q * onsetM d q ε) := by positivity
    exact this.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_lo (c' + 2)).comp hMt)
    (tendsto_hi.comp hMt) ?_ ?_
  · filter_upwards [hMpos, self_mem_nhdsWithin, onset_level hd0 hd1 hp hpq hc] with ε hM
      (hε : 0 < ε) ⟨hg, hd, hf, hB⟩
    obtain ⟨h1, h2⟩ := basic _ hM
    have hP := pw ε hε
    simp only [Function.comp, Pi.div_apply]
    generalize onsetM d q ε = M at *
    have hM0 : 0 < M := by linarith
    have hl0 : 0 < Real.log M := by linarith
    have hx : 0 < M / Real.log M := by positivity
    have hK : d ^ q / (1 - (d ^ q) ^ (⌈M⌉₊ + c')) ≤ budget ((p : ℝ) / q) d (onsetG d p q ε) := by
      have hLg := (f_spec hg hd).2.2.1
      rw [hf] at hLg
      have hBL := budget_le hd0 hd1 hp hpq hc hLg
      rw [hB] at hBL ⊢
      rw [← hr] at hBL ⊢
      have h3 : r ^ ⌈M⌉₊ ≤ ε := not_lt.1 fun h => absurd ((hP _).2 h) (not_lt.2 (Nat.le_ceil M))
      have h4 : r ^ (⌈M⌉₊ + c') < 1 := pow_lt_one₀ hr0.le hr1 (by
        have := Nat.ceil_pos.2 hM0; omega)
      rw [div_le_iff₀ (by linarith)]
      have h5 : (r + ε) * r ^ (⌈M⌉₊ + c') ≤ ε := by
        calc (r + ε) * r ^ (⌈M⌉₊ + c') ≤ r / (1 - r) * (ε * r ^ c') := by
              rw [pow_add]
              exact mul_le_mul hBL (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
                (by have : 0 < 1 - r := by linarith
                    positivity)
          _ = ε * (r ^ c' * (r / (1 - r))) := by ring
          _ ≤ ε := mul_le_of_le_one_right hε.le hc'
      linarith
    have hJ : 1 ≤ ⌈M / Real.log M⌉₊ := Nat.ceil_pos.2 hx
    have h3 := le_h_sparse hg hd hp hpq hc hf (by have := Nat.ceil_pos.2 hM0; omega) hJ hK
    have hJ' := Nat.le_ceil (M / Real.log M)
    have h4 : Real.log M - Real.log (Real.log M) ≤ Real.log ⌈M / Real.log M⌉₊ := by
      rw [← Real.log_div hM0.ne' hl0.ne']; exact Real.log_le_log hx hJ'
    have h5 : ((⌈M⌉₊ + c' + ⌈M / Real.log M⌉₊ : ℕ) : ℝ) ≤ M + (c' + 2) + M / Real.log M := by
      have := (Nat.ceil_lt_add_one hM0.le).le
      have := (Nat.ceil_lt_add_one hx.le).le
      push_cast; linarith
    have h6 : (0 : ℝ) < (⌈M⌉₊ + c' + ⌈M / Real.log M⌉₊ : ℕ) := by
      exact_mod_cast (by omega : 0 < ⌈M⌉₊ + c' + ⌈M / Real.log M⌉₊)
    have h7 : (Real.log M - Real.log (Real.log M)) / ((M + (c' + 2) + M / Real.log M) * q) ≤
        h d (onsetG d p q ε) := by
      refine le_trans (div_le_div₀ (Real.log_natCast_nonneg _) h4 (by positivity)
        (mul_le_mul_of_nonneg_right h5 hq'.le)) h3
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h7
    have h8 : 0 < M + (c' + 2) + M / Real.log M := by positivity
    have h9 : 1 + ((c' : ℝ) + 2) / M + 1 / Real.log M = (M + (c' + 2) + M / Real.log M) / M := by
      field_simp
    rw [h9]
    generalize M + ((c' : ℝ) + 2) + M / Real.log M = D at *
    field_simp
  · filter_upwards [hMpos, self_mem_nhdsWithin, onset_level hd0 hd1 hp hpq hc,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hrd)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr2)] with ε hM (hε : 0 < ε) ⟨hg, hd, hf, hB⟩ he2 he3
    have he2 : ε < d ^ (q - 1) - r := he2
    have he3 : ε < r ^ 2 := he3
    obtain ⟨h1, h2⟩ := basic _ hM
    have hP := pw ε hε
    simp only [Function.comp, Pi.div_apply]
    have hM2 : 2 < onsetM d q ε := by exact_mod_cast (hP 2).2 he3
    generalize onsetM d q ε = M at *
    have hM0 : 0 < M := by linarith
    have hl0 : 0 < Real.log M := by linarith
    have hc2 : 2 < ⌈M⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hM2)
    have h3 : ((⌈M⌉₊ - 1 : ℕ) : ℝ) < M := Nat.lt_ceil.1 (by omega)
    have h4 : M - 1 ≤ ((⌈M⌉₊ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; have := Nat.le_ceil M; push_cast; linarith
    have h5 := h_le_sparse hg hd hp hpq hc hf (k := ⌈M⌉₊ - 1) (by omega)
      (Or.inr (by rw [hB, ← hr]; exact lt_min (by linarith) (by linarith)))
      (by rw [hB, ← hr]; have := (hP _).1 h3; linarith)
    have h6 : h d (onsetG d p q ε) ≤ Real.log (M + 1) / ((M - 1) * q) := by
      refine h5.trans (div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log ?_ ?_)
        (mul_pos (by linarith) hq') (mul_le_mul_of_nonneg_right h4 hq'.le))
      · positivity
      · push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    refine h6.trans (le_of_eq ?_)
    have : M - 1 ≠ 0 := by linarith
    field_simp
    ring

end SparseCooperationStaircase

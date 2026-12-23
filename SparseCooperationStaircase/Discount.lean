/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Frequency
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Dependence on the discount

Continuity and strict monotonicity of tails in `d`, the roots of `U a = g`
and `L a = g`, the level sets of `f`, its continuity, and the rational
formulas.
-/

@[expose] public section

open Filter Topology Set

namespace SparseCooperationStaircase

variable {d a g u v : ℝ} {x : ℕ → Bool}

lemma continuousOn_ratio : ContinuousOn (fun d : ℝ => d / (1 - d)) (Ico 0 1) :=
  continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun d hd => by
    have := hd.2; exact (sub_pos.2 this).ne'

lemma abs_V_sub (x : ℕ → Bool) (t : ℕ) {d d' : ℝ} (hd : d ∈ Ico (0 : ℝ) 1)
    (hd' : d' ∈ Ico (0 : ℝ) 1) :
    |V d' x t - V d x t| ≤ |d' / (1 - d') - d / (1 - d)| := by
  have key : ∀ {b c : ℝ}, 0 ≤ b → b ≤ c → c < 1 →
      |V c x t - V b x t| ≤ |c / (1 - c) - b / (1 - b)| := fun {b c} h0 h1 h2 => by
    rw [abs_of_nonneg (sub_nonneg.2 (V_mono_d h0 h1 h2 x t))]
    exact (V_sub_d h0 h1 h2 x t).trans (le_abs_self _)
  rcases le_total d d' with h | h
  · exact key hd.1 h hd'.2
  · rw [abs_sub_comm, abs_sub_comm (d' / (1 - d'))]; exact key hd'.1 h hd.2

lemma continuousOn_V (x : ℕ → Bool) (t : ℕ) :
    ContinuousOn (fun d => V d x t) (Ico 0 1) := by
  intro d hd
  have h := continuousOn_ratio d hd
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with d' hd'
  exact abs_V_sub x t hd hd'

lemma V_strictMono_d {d d' : ℝ} (hd0 : 0 ≤ d) (hdd : d < d') (hd1 : d' < 1) {t s : ℕ}
    (hx : x (t + (s + 1)) = true) : V d x t < V d' x t := by
  refine Summable.tsum_lt_tsum (i := s) (fun j => ?_) ?_
    (summable_V hd0 (hdd.trans hd1) x t) (summable_V (hd0.trans hdd.le) hd1 x t)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hdd.le _) (by positivity)
  · rw [hx]; simpa using pow_lt_pow_left₀ hdd hd0 (Nat.succ_ne_zero s)

/-- All powers grow at least by the factor `d'/d`. -/
lemma V_scale {d d' : ℝ} (hd0 : 0 < d) (hdd : d ≤ d') (hd1 : d' < 1) (t : ℕ) :
    d' * V d x t ≤ d * V d' x t := by
  have h1 := summable_V hd0.le (hdd.trans_lt hd1) x t
  have h2 := summable_V (hd0.le.trans hdd) hd1 x t
  unfold V
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (h1.mul_left _).tsum_le_tsum (fun s => ?_) (h2.mul_left _)
  have := pow_le_pow_left₀ hd0.le hdd s
  have h3 : d' * d ^ (s + 1) ≤ d * d' ^ (s + 1) := by
    rw [pow_succ, pow_succ]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hd0.le (hd0.le.trans hdd))
    linarith
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

lemma V_zero_d (x : ℕ → Bool) (t : ℕ) : V 0 x t = 0 := by simp [V]

/-- Existence of a root of `V · x 0 = g`. -/
lemma exists_root (hg : 0 < g) {c : ℝ} (hc : 0 < c)
    (h : ∀ d, 0 ≤ d → d < 1 → c * (d / (1 - d)) - 1 ≤ V d x 0) :
    ∃ d, 0 < d ∧ d < 1 ∧ V d x 0 = g := by
  let e : ℝ := (g + 1) / c
  have he : 0 < e := by positivity
  have h0 : 0 ≤ e / (1 + e) := by positivity
  have h1 : e / (1 + e) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : g ≤ V (e / (1 + e)) x 0 := by
    have h3 := h _ h0 h1
    have h4 : e / (1 + e) / (1 - e / (1 + e)) = e := by
      have : 1 + e ≠ 0 := by positivity
      field_simp; ring
    rw [h4] at h3
    have : c * e = g + 1 := by simp only [e]; field_simp
    linarith
  have hsub : Icc 0 (e / (1 + e)) ⊆ Ico (0 : ℝ) 1 := fun z hz => ⟨hz.1, hz.2.trans_lt h1⟩
  obtain ⟨d, hd, hdg⟩ := intermediate_value_Icc h0 ((continuousOn_V x 0).mono hsub)
    (show g ∈ Icc (V 0 x 0) (V (e / (1 + e)) x 0) from ⟨by rw [V_zero_d]; exact hg.le, h2⟩)
  refine ⟨d, ?_, (hsub hd).2, hdg⟩
  rcases hd.1.eq_or_lt with h | h
  · subst h; simp only [V_zero_d] at hdg; exact absurd hdg hg.ne
  · exact h

lemma exists_one_of_V_pos {t : ℕ} (h : V d x t ≠ 0) :
    ∃ s, x (t + (s + 1)) = true := by
  by_contra hc
  push Not at hc
  simp only [ne_eq, Bool.not_eq_true] at hc
  exact h (by simp [V, hc])

lemma V_lt_iff (hg : 0 < g) {d₀ : ℝ} (h0 : 0 < d₀) (h1 : d₀ < 1) (h : V d₀ x 0 = g)
    (hd0 : 0 < d) (hd1 : d < 1) : g ≤ V d x 0 ↔ d₀ ≤ d := by
  obtain ⟨s, hs⟩ := exists_one_of_V_pos (h ▸ hg.ne')
  constructor
  · intro h2; by_contra hc
    have := V_strictMono_d hd0.le (not_le.1 hc) h1 hs
    linarith
  · intro h2; rw [← h]; exact V_mono_d h0.le h2 hd1 x 0

lemma V_le_iff (hg : 0 < g) {d₀ : ℝ} (h0 : 0 < d₀) (h1 : d₀ < 1) (h : V d₀ x 0 = g)
    (hd0 : 0 < d) (hd1 : d < 1) : V d x 0 ≤ g ↔ d ≤ d₀ := by
  obtain ⟨s, hs⟩ := exists_one_of_V_pos (h ▸ hg.ne')
  constructor
  · intro h2; by_contra hc
    have := V_strictMono_d h0.le (not_le.1 hc) hd1 hs
    linarith
  · intro h2; rw [← h]; exact V_mono_d hd0.le h2 h1 x 0

lemma mem_Dom_of_le_U (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (hg : 0 < g)
    (h : g ≤ U a d) : d ∈ Dom g :=
  (Dom_iff hg).2 ⟨hd1, h.trans (U_le hd0.le hd1 ha0 ha1)⟩

/-- Every level set of `f` in `(0,1]` is the closed interval between the
roots of `U a = g` and `L a = g`. -/
lemma level_eq (hg : 0 < g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ l r, l ∈ Dom g ∧ r ∈ Dom g ∧ l ≤ r ∧ U a l = g ∧ L a r = g ∧
      {d | d ∈ Dom g ∧ f d g = a} = Icc l r := by
  obtain ⟨l, hl0, hl1, hl⟩ := exists_root (x := flW a) hg ha0 fun d h0 h1 => by
    rw [← U_eq_V ha0 ha1]; exact (lin_le_L h0 h1 ha0 ha1).trans (L_le_U h0 h1 ha0 ha1)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_root (x := clW a) hg ha0 fun d h0 h1 => by
    rw [← L_eq_V h0 h1 ha0 ha1]; exact lin_le_L h0 h1 ha0 ha1
  have hUl : U a l = g := by rw [U_eq_V ha0 ha1, hl]
  have hLr : L a r = g := by rw [L_eq_V hr0.le hr1 ha0 ha1, hr]
  have hrD : r ∈ Dom g := mem_Dom_of_le_U hr0 hr1 ha0 ha1 hg
    (hLr.symm.le.trans (L_le_U hr0.le hr1 ha0 ha1))
  have hlr : l ≤ r := by
    rw [← V_lt_iff hg hl0 hl1 hl hr0 hr1, ← U_eq_V ha0 ha1, ← hLr]
    exact L_le_U hr0.le hr1 ha0 ha1
  refine ⟨l, r, mem_Dom_of_le_U hl0 hl1 ha0 ha1 hg hUl.symm.le, hrD, hlr, hUl, hLr, ?_⟩
  ext d
  constructor
  · rintro ⟨hd, hf⟩
    have hd0 := Dom_pos hg hd
    rw [f_eq_iff hg hd ha0 ha1, U_eq_V ha0 ha1, L_eq_V hd0.le hd.2 ha0 ha1,
      V_lt_iff hg hl0 hl1 hl hd0 hd.2, V_le_iff hg hr0 hr1 hr hd0 hd.2] at hf
    exact ⟨hf.2, hf.1⟩
  · rintro ⟨h1, h2⟩
    have hd0 := hl0.trans_le h1
    have hd1 := h2.trans_lt hr1
    have hU : g ≤ U a d := by rwa [U_eq_V ha0 ha1, V_lt_iff hg hl0 hl1 hl hd0 hd1]
    have hd := mem_Dom_of_le_U hd0 hd1 ha0 ha1 hg hU
    refine ⟨hd, (f_eq_iff hg hd ha0 ha1).2 ⟨?_, hU⟩⟩
    rwa [L_eq_V hd0.le hd1 ha0 ha1, V_le_iff hg hr0 hr1 hr hd0 hd1]

theorem f_antitoneOn (hg : 0 < g) : AntitoneOn (fun d => f d g) (Dom g) := by
  intro d hd d' hd' h
  obtain ⟨h0, h1, -, hU⟩ := f_spec hg hd
  refine (f_le_iff hg hd' h0 h1).2 (hU.trans ?_)
  rw [U_eq_V h0 h1, U_eq_V h0 h1]
  exact V_mono_d (Dom_pos hg hd).le h hd'.2 _ _

theorem f_image (hg : 0 < g) : (fun d => f d g) '' Dom g = Ioc 0 1 := by
  ext a
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨(f_spec hg hd).1, (f_spec hg hd).2.1⟩
  · rintro ⟨ha0, ha1⟩
    obtain ⟨l, r, -, -, hlr, -, -, h⟩ := level_eq hg ha0 ha1
    have : l ∈ {d | d ∈ Dom g ∧ f d g = a} := h ▸ ⟨le_rfl, hlr⟩
    exact ⟨l, this.1, this.2⟩

lemma continuousWithinAt_U (hg : 0 < g) (hd : d ∈ Dom g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ContinuousWithinAt (fun d => U a d) (Dom g) d := by
  simp only [U_eq_V ha0 ha1]
  exact ((continuousOn_V (flW a) 0) d ⟨(Dom_pos hg hd).le, hd.2⟩).mono
    fun z hz => ⟨(Dom_pos hg hz).le, hz.2⟩

lemma continuousWithinAt_L (hg : 0 < g) (hd : d ∈ Dom g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ContinuousWithinAt (fun d => L a d) (Dom g) d := by
  have h : ContinuousWithinAt (fun d => V d (clW a) 0) (Dom g) d :=
    ((continuousOn_V (clW a) 0) d ⟨(Dom_pos hg hd).le, hd.2⟩).mono
      fun z hz => ⟨(Dom_pos hg hz).le, hz.2⟩
  exact h.congr (fun z hz => L_eq_V (Dom_pos hg hz).le hz.2 ha0 ha1)
    (L_eq_V (Dom_pos hg hd).le hd.2 ha0 ha1)

theorem f_continuousOn (hg : 0 < g) : ContinuousOn (fun d => f d g) (Dom g) := by
  intro d hd
  have hd0 := Dom_pos hg hd
  obtain ⟨h0, h1, hL, hU⟩ := f_spec hg hd
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨v, hv, hvf⟩ := exists_between (max_lt hb h0)
    have hv0 : 0 < v := (le_max_right _ _).trans_lt hv
    have hv1 := hvf.le.trans h1
    have : L v d < g := (L_le_U hd0.le hd.2 hv0 hv1).trans_lt
      ((U_lt_L hd0 hd.2 hv0 hvf h1).trans_le hL)
    filter_upwards [(continuousWithinAt_L hg hd hv0 hv1).eventually_lt_const this,
      self_mem_nhdsWithin] with z hz hzD
    exact ((le_max_left _ _).trans_lt hv).trans_le ((le_f_iff hg hzD hv0 hv1).2 hz.le)
  · rcases h1.eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with z hzD
      exact ((f_spec hg hzD).2.1.trans h.symm.le).trans_lt hb
    · obtain ⟨u, hu, hub⟩ := exists_between (lt_min hb h)
      have hu0 := h0.trans hu
      have hu1 := (hub.trans_le (min_le_right _ _)).le
      have : g < U u d := hU.trans_lt (U_strictMono hd0 hd.2 h0 hu hu1)
      filter_upwards [(continuousWithinAt_U hg hd hu0 hu1).eventually_const_lt this,
        self_mem_nhdsWithin] with z hz hzD
      exact ((f_le_iff hg hzD hu0 hu1).2 hz.le).trans_lt (hub.trans_le (min_le_left _ _))

/-! ### Rational slopes -/

lemma V_split (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t n : ℕ) :
    V d x t = ∑ i ∈ Finset.range n, d ^ (i + 1) * ((x (t + (i + 1))).toNat : ℝ) +
      d ^ n * V d x (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, V_succ hd0 hd1 x (t + n)]
    rw [show t + n + 1 = t + (n + 1) by ring, pow_succ]; ring

variable {p q : ℕ}

lemma slope_pos (hp : 0 < p) (hq : 0 < q) : (0 : ℝ) < (p : ℝ) / q := by positivity

lemma slope_le_one (hpq : p ≤ q) : (p : ℝ) / q ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hpq) (Nat.cast_nonneg _)

/-- In the rational case `⌈j a⌉ - 1 = ⌊j a⌋ - 1_{q ∣ j}` for `j ≥ 1`. -/
lemma cl_rat (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) {j : ℕ} (hj : 1 ≤ j) :
    cl ((p : ℝ) / q) j + (if q ∣ j then 1 else 0) = fl ((p : ℝ) / q) j := by
  have ha0 := slope_pos hp hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := cl_lt ha0 hj
  have h2 := le_cl ha0 j
  have h3 := fl_le ha0.le j
  have h4 := lt_fl ((p : ℝ) / q) j
  have h5 := cl_le_fl ha0 j
  have h6 : fl ((p : ℝ) / q) j < cl ((p : ℝ) / q) j + 1 + 1 := by
    have : (fl ((p : ℝ) / q) j : ℝ) < ((cl ((p : ℝ) / q) j + 1 + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have e : ((q * k : ℕ) : ℝ) * ((p : ℝ) / q) = ((k * p : ℕ) : ℝ) := by
      push_cast; field_simp
    have h7 : fl ((p : ℝ) / q) (q * k) = k * p := by
      unfold fl; rw [e, Nat.floor_natCast]
    rw [e] at h1
    have : cl ((p : ℝ) / q) (q * k) < k * p := by exact_mod_cast h1
    omega
  · by_contra hne
    have h7 : fl ((p : ℝ) / q) j = cl ((p : ℝ) / q) j + 1 := by omega
    have h8 : (fl ((p : ℝ) / q) j : ℝ) = j * ((p : ℝ) / q) := by
      rw [h7] at h3 ⊢; push_cast at h3 ⊢; linarith
    have h9 : ((fl ((p : ℝ) / q) j * q : ℕ) : ℝ) = ((j * p : ℕ) : ℝ) := by
      push_cast; rw [h8]; field_simp
    have h10 : fl ((p : ℝ) / q) j * q = j * p := by exact_mod_cast h9
    exact h (hc.symm.dvd_of_dvd_mul_right (Dvd.intro_left _ h10))

/-- For irrational slopes the two counts agree. -/
lemma cl_irr (ha0 : 0 < a) (ha : Irrational a) (j : ℕ) : cl a j = fl a j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  refine le_antisymm (cl_le_fl ha0 j) ((le_cl_iff ha0 hj).2 ?_)
  refine lt_of_le_of_ne (fl_le ha0.le j) fun h => ?_
  exact (ha.natCast_mul (Nat.pos_iff_ne_zero.1 hj)).ne_nat _ h.symm

lemma L_eq_U_irr (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha : Irrational a) : L a d = U a d := by
  rw [L_eq_Phi hd0 hd1 ha0 ha1, U_eq_Phi hd0 hd1 ha0 ha1]
  simp only [cl_irr ha0 ha]

lemma tsum_dvd (hd0 : 0 ≤ d) (hd1 : d < 1) (hq : 0 < q) :
    ∑' j : ℕ, d ^ j * (if 1 ≤ j ∧ q ∣ j then (1 : ℝ) else 0) = d ^ q / (1 - d ^ q) := by
  have hr0 : 0 ≤ d ^ q := pow_nonneg hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0 hd1 hq.ne'
  have hinj : Function.Injective fun k : ℕ => q * (k + 1) := fun k k' h => by
    simpa [hq.ne'] using h
  rw [← hinj.tsum_eq]
  · have : ∀ k : ℕ, d ^ (q * (k + 1)) *
        (if 1 ≤ q * (k + 1) ∧ q ∣ q * (k + 1) then (1 : ℝ) else 0) =
        d ^ q * (d ^ q) ^ k := fun k => by
      rw [ite_eq_left ⟨Nat.mul_pos hq (Nat.succ_pos k), Dvd.intro _ rfl⟩, pow_mul, pow_succ]
      ring
    simp only [this]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; rfl
  · intro j hj
    have : 1 ≤ j ∧ q ∣ j := by
      by_contra hc; exact hj (by simp only [ite_eq_right hc, mul_zero])
    obtain ⟨h1, k, rfl⟩ := this
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at h1
    · exact ⟨k - 1, by simp only [Nat.sub_add_cancel hk]⟩

theorem L_rat (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q) :
    L ((p : ℝ) / q) d = U ((p : ℝ) / q) d - (1 - d) * d ^ q / (1 - d ^ q) := by
  have hq := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  have hb : ∀ j : ℕ, |(if 1 ≤ j ∧ q ∣ j then (1 : ℝ) else 0)| ≤ 1 * ((j : ℝ) + 1) := fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    split_ifs <;> simp; linarith
  rw [mul_div_assoc, ← tsum_dvd hd0 hd1 hq, U_eq_Phi hd0 hd1 ha0 ha1,
    L_eq_Phi hd0 hd1 ha0 ha1]
  change _ = _ - Phi d _
  rw [← Phi_sub hd0 hd1 (abs_fl ha0.le ha1) hb]
  congr 1; funext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have := cl_rat hp hq hc hj
    rw [← this]
    by_cases h : q ∣ j <;> simp [h, hj, Nat.succ_le_iff]

lemma fl_add_q (hq : 0 < q) (j : ℕ) :
    fl ((p : ℝ) / q) (j + q) = fl ((p : ℝ) / q) j + p := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold fl
  rw [show ((j + q : ℕ) : ℝ) * ((p : ℝ) / q) = (j : ℝ) * ((p : ℝ) / q) + (p : ℕ) by
    push_cast; field_simp]
  exact Nat.floor_add_natCast (by positivity) p

lemma flW_add_q (hq : 0 < q) {i : ℕ} (hi : 1 ≤ i) :
    flW ((p : ℝ) / q) (i + q) = flW ((p : ℝ) / q) i := by
  have e : i + q - 1 = i - 1 + q := by omega
  simp only [flW, incWord, e, fl_add_q hq]
  simp

/-- The tail equation `U = (first q terms) + d^q U`. -/
lemma U_period (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) :
    U ((p : ℝ) / q) d = (∑ i ∈ Finset.range q,
      d ^ (i + 1) * ((flW ((p : ℝ) / q) (i + 1)).toNat : ℝ)) / (1 - d ^ q) := by
  have hq := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0 hd1 hq.ne'
  have h := V_split hd0 hd1 (flW ((p : ℝ) / q)) 0 q
  have h2 : V d (flW ((p : ℝ) / q)) (0 + q) = V d (flW ((p : ℝ) / q)) 0 := by
    rw [← V_shift]; exact V_congr fun i hi => flW_add_q hq hi
  rw [h2, ← U_eq_V ha0 ha1] at h
  simp only [zero_add] at h
  rw [eq_div_iff (by linarith)]; linarith

theorem U_rat (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) :
    U ((p : ℝ) / q) d =
      (∑ k ∈ Finset.Icc 1 p, d ^ ⌈((k * q : ℕ) : ℝ) / p⌉₊) / (1 - d ^ q) := by
  have hq := hp.trans_le hpq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha0 := slope_pos hp hq
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0 hd1 hq.ne'
  -- the first batch and the rest of the defining sum
  let F : ℕ → ℝ := fun k => d ^ ⌈((k + 1 : ℕ) : ℝ) / ((p : ℝ) / q)⌉₊
  have hF : ∀ k, F (k + p) = d ^ q * F k := fun k => by
    simp only [F]
    rw [← pow_add]; congr 1
    rw [show ((k + p + 1 : ℕ) : ℝ) / ((p : ℝ) / q) =
      ((k + 1 : ℕ) : ℝ) / ((p : ℝ) / q) + (q : ℕ) by push_cast; field_simp; ring,
      Nat.ceil_add_natCast (by positivity)]
    ring
  have hs : Summable F := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hd0 _) (fun k => ?_)
      (summable_geometric_of_lt_one hd0 hd1)
    refine pow_le_pow_of_le_one hd0 hd1.le ?_
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((p : ℝ) / q) := by
      rw [le_div_iff₀ ha0]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (slope_le_one hpq)
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (⌈((k + 1 : ℕ) : ℝ) / ((p : ℝ) / q)⌉₊ : ℝ) :=
      h1.trans (Nat.le_ceil _)
    have : k + 1 ≤ ⌈((k + 1 : ℕ) : ℝ) / ((p : ℝ) / q)⌉₊ := by exact_mod_cast h2
    omega
  have h := hs.sum_add_tsum_nat_add p
  simp only [hF] at h
  rw [tsum_mul_left] at h
  have e : ∑ k ∈ Finset.Icc 1 p, d ^ ⌈((k * q : ℕ) : ℝ) / p⌉₊ = ∑ k ∈ Finset.range p, F k := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun k _ => ?_
    simp only [F]
    congr 2
    push_cast; field_simp; ring
  rw [e, eq_div_iff (by linarith)]
  change (∑' k, F k) * _ = _
  linarith

/-- Rational plateaus. -/
theorem plateau (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q) :
    ∃ l r, l ∈ Dom g ∧ r ∈ Dom g ∧ l < r ∧ U ((p : ℝ) / q) l = g ∧ L ((p : ℝ) / q) r = g ∧
      {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} = Icc l r := by
  have hq := hp.trans_le hpq
  obtain ⟨l, r, hl, hr, hlr, hU, hL, h⟩ := level_eq hg (slope_pos hp hq) (slope_le_one hpq)
  refine ⟨l, r, hl, hr, lt_of_le_of_ne hlr ?_, hU, hL, h⟩
  rintro rfl
  have h0 := Dom_pos hg hl
  have h1 := L_rat h0.le hl.2 hp hpq hc
  have h2 : l ^ q < 1 := pow_lt_one₀ h0.le hl.2 hq.ne'
  have h3 : 0 < (1 - l) * l ^ q / (1 - l ^ q) :=
    div_pos (mul_pos (by linarith [hl.2]) (pow_pos h0 q)) (by linarith)
  linarith

/-- Irrational levels are single discounts. -/
theorem irrational_level (hg : 0 < g) (ha0 : 0 < a) (ha1 : a ≤ 1) (ha : Irrational a) :
    ∃ d₀, {d | d ∈ Dom g ∧ f d g = a} = {d₀} := by
  obtain ⟨l, r, hl, hr, hlr, hU, hL, h⟩ := level_eq hg ha0 ha1
  have h0 := Dom_pos hg hl
  have h1 := Dom_pos hg hr
  refine ⟨l, ?_⟩
  rw [h]
  rw [L_eq_U_irr h1.le hr.2 ha0 ha1 ha, U_eq_V ha0 ha1] at hL
  rw [U_eq_V ha0 ha1] at hU
  have : r ≤ l := (V_le_iff hg h0 hl.2 hU h1 hr.2).1 hL.le
  rw [le_antisymm hlr this, Icc_self]

end SparseCooperationStaircase

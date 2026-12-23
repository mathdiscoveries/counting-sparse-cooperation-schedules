/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Coordinates

/-!
# Regularity of the dimension in the discount
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d a g : ℝ} {p q n H : ℕ}

/-! ### Uniform continuity of the tails -/

lemma V_unif (hd0 : 0 < d) (hd1 : d < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d' in 𝓝 d, 0 < d' ∧ d' < 1 ∧ ∀ x t, |V d' x t - V d x t| < ε := by
  have hc : ContinuousAt (fun y : ℝ => y / (1 - y)) d :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
  filter_upwards [Ioi_mem_nhds hd0, Iio_mem_nhds hd1, Metric.tendsto_nhds.1 hc ε hε] with
    y (h0 : 0 < y) (h1 : y < 1) h2
  refine ⟨h0, h1, fun x t => ?_⟩
  rw [Real.dist_eq] at h2
  rcases le_total d y with h | h
  · have h3 := V_sub_d hd0.le h h1 x t
    have h4 := V_mono_d hd0.le h h1 x t
    rw [abs_of_nonneg (by linarith)]
    exact h3.trans_lt ((le_abs_self _).trans_lt h2)
  · have h3 := V_sub_d h0.le h hd1 x t
    have h4 := V_mono_d h0.le h hd1 x t
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm] at h2
    exact h3.trans_lt ((le_abs_self _).trans_lt h2)

lemma V_continuousAt (hd0 : 0 < d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    ContinuousAt (fun y => V y x t) d :=
  Metric.tendsto_nhds.2 fun _ hε => (V_unif hd0 hd1 hε).mono fun _ h => h.2.2 x t

lemma A_usc (hd0 : 0 < d) (hd1 : d < 1) (a : ℝ) (n : ℕ) :
    ∀ᶠ d' in 𝓝 d, A a d' g n ≤ A a d g n := by
  have h : ∀ x : Fin n → Bool, ∀ᶠ d' in 𝓝 d, x ∈ ASet a d' g n → x ∈ ASet a d g n := fun x => by
    by_cases hx : x ∈ ASet a d g n
    · exact Eventually.of_forall fun _ _ => hx
    by_cases h1 : ∀ j, 1 ≤ j → j ≤ n → cnt (padOnes x) 0 j ≤ ⌊(j : ℝ) * a⌋₊
    · have h2 : ¬ ∀ t ≤ n, padOnes x t = true → g ≤ V d (padOnes x) t := fun h2 => hx ⟨h1, h2⟩
      push Not at h2
      obtain ⟨t, ht, hxt, hV⟩ := h2
      filter_upwards [(V_continuousAt hd0 hd1 (padOnes x) t).eventually (gt_mem_nhds hV)] with
        y hy hy'
      exact absurd (hy'.2 t ht hxt) (not_le.2 hy)
    · exact Eventually.of_forall fun _ hy => absurd hy.1 h1
  filter_upwards [eventually_all.2 h] with y hy
  exact Set.ncard_le_ncard (fun x hx => hy x hx) (Set.toFinite _)

/-! ### On one plateau -/

/-- The discounts with `f = p/q`. -/
def level (g : ℝ) (p q : ℕ) : Set ℝ := {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q}

/-- The dimension is nondecreasing on each level. -/
theorem h_monotoneOn (hg : 0 < g) (p q : ℕ) : MonotoneOn (fun d => h d g) (level g p q) := by
  rintro d ⟨hd, hf⟩ d' ⟨hd', hf'⟩ hdd
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (pathDim_ne_top _) (pathDim_mono ?_))
    (Real.log_nonneg one_le_two)
  rintro x ⟨⟨hx, h1⟩, h2⟩
  exact ⟨⟨fun t ht => (hx t ht).trans (V_mono_d (Dom_pos hg hd).le hdd hd'.2 x t), h1⟩,
    h2.trans (hf.trans hf'.symm)⟩

lemma exists_scale (hd0 : 0 < d) (hd1 : d < 1) (hq : 0 < q) {η : ℝ} (hη : 0 < η) :
    ∃ H n, q ≤ H ∧ 0 < n ∧ q ∣ n ∧ d ^ H < (1 - d) ^ 2 ∧ 2 * (Real.log (C q H n) / n) < η := by
  obtain ⟨H, hqH, hH⟩ := exists_H' hd0 hd1 q
  have h1 := ((tendsto_log_C q H).const_mul 2).eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨m, hm, hm0⟩ := (((tendsto_mul_q hq).eventually h1).and (eventually_gt_atTop 0)).exists
  exact ⟨H, m * q, hqH, Nat.mul_pos hm0 hq, dvd_mul_left q m, hH, hm⟩

/-- The dimension is continuous on each rational level. -/
theorem h_continuousOn (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q) :
    ContinuousOn (fun d => h d g) (level g p q) := by
  rintro d ⟨hd, hf⟩
  have hq : 0 < q := hp.trans_le hpq
  have hd0 := Dom_pos hg hd
  have hd1 := hd.2
  have hU : g ≤ U ((p : ℝ) / q) d := by have := (f_spec hg hd).2.2.2; rwa [hf] at this
  have hL : L ((p : ℝ) / q) d ≤ g := by have := (f_spec hg hd).2.2.1; rwa [hf] at this
  refine Metric.continuousWithinAt_iff'.2 fun η hη => ?_
  obtain ⟨H, n, hqH, hn, hqn, hH, hC⟩ := exists_scale hd0 hd1 hq hη
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : 2 * Real.log (C q H n) < n * η := by
    have : 2 * (Real.log (C q H n) / n) = 2 * Real.log (C q H n) / n := by ring
    rw [this, div_lt_iff₀ hn'] at hC; linarith
  have hHe : ∀ᶠ y in 𝓝 d, y ^ H < (1 - y) ^ 2 :=
    (((continuous_id.pow H).tendsto d).eventually_lt
      (((continuous_const.sub continuous_id).pow 2).tendsto d) hH)
  obtain ⟨-, -, l1, l2⟩ := log_bounds hg hd hp hpq hc hf hH hqH hqn hn
  have h0 := h₀_le (d := d) (g := g)
  -- the upper bound
  have up : ∀ᶠ y in 𝓝[level g p q] d, h y g < h d g + η := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hHe,
      mem_nhdsWithin_of_mem_nhds (A_usc (g := g) hd0 hd1 ((p : ℝ) / q) n)] with y hy hyH hyA
    obtain ⟨-, -, -, k2⟩ := log_bounds hg hy.1 hp hpq hc hy.2 hyH hqH hqn hn
    have hpos : 0 < A ((p : ℝ) / q) y g n := A_pos (Dom_pos hg hy.1) hy.1.2 hp hpq
      (by have := (f_spec hg hy.1).2.2.2; rwa [hy.2] at this) hqn
    have k3 : Real.log (A ((p : ℝ) / q) y g n) ≤ Real.log (A ((p : ℝ) / q) d g n) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hyA)
    have k4 : (n : ℝ) * h₀ d g ≤ n * h d g := mul_le_mul_of_nonneg_left h0 hn'.le
    refine lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_ hn'.le
    linarith
  -- the lower bound
  have lo : ∀ᶠ y in 𝓝[level g p q] d, h d g < h y g + η := by
    rcases hU.eq_or_lt with hUe | hUl
    · have hz : h d g = 0 := by
        rcases hpq.eq_or_lt with rfl | hlt
        · exact h_one (by rw [hf, div_self (by exact_mod_cast hp.ne')])
        · have h1 := (h_pos_iff hg hd hp hlt hc hf).not.2 (by
            rw [budget, ← hUe, sub_self, zero_div]; exact not_lt.2 (pow_nonneg hd0.le q))
          exact le_antisymm (not_lt.1 h1) h_nonneg
      refine Eventually.of_forall fun y => ?_
      rw [hz]; have := h_nonneg (d := y) (g := g); linarith
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (V_unif hd0 hd1 (marg_pos (n := n) hd0 hd1 hH hUl))] with y hy hyV
      obtain ⟨-, k1⟩ := outF_lower (d' := y) hd0 hd1 hp hpq hc hH hg hU hqn hn (fun x t => by
        have := (abs_lt.1 (hyV.2.2 x t)).1; linarith) hy.2
      have k2 := A_le_outF (n := n) hd0 hd1 hp hpq hc hH hL
      have hpos : 0 < A ((p : ℝ) / q) d g n := A_pos hd0 hd1 hp hpq hU hqn
      have hO : 0 < (outF d g p q H n).card :=
        Finset.card_pos.2 (outF_pos hd0 hd1 hp hpq hU hqn)
      have hCp : 0 < C q H n := C_pos
      have k3 : Real.log (A ((p : ℝ) / q) d g n) ≤
          Real.log (C q H n) + Real.log (outF d g p q H n).card := by
        rw [← Real.log_mul (by exact_mod_cast hCp.ne') (by exact_mod_cast hO.ne')]
        exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast k2)
      rw [div_le_iff₀ hn'] at k1
      have k4 : h₀ y g * n ≤ h y g * n := mul_le_mul_of_nonneg_right h₀_le hn'.le
      refine lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_ hn'.le
      linarith
  filter_upwards [up, lo] with y h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Away from the own level -/

lemma exists_denominator {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ Real.log 2 / (N : ℝ) < η ∧
      ∀ d : ℝ, 0 < d → d ≤ ρ → ∀ q : ℕ, N ≤ q → d + d ^ q < 1 := by
  have h1 : Tendsto (fun N : ℕ => Real.log 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).eventually
    (gt_mem_nhds (sub_pos.2 hρ1))
  obtain ⟨N, ⟨h3, h4⟩, h5⟩ :=
    ((h1.eventually (gt_mem_nhds hη)).and h2 |>.and (eventually_gt_atTop 0)).exists
  refine ⟨N, h5, h3, fun d hd0 hd q hq => ?_⟩
  have h6 : d ^ q ≤ ρ ^ N := (pow_le_pow_left₀ hd0.le hd q).trans
    (pow_le_pow_of_le_one hρ0.le hρ1.le hq)
  linarith

/-- The dimension is small at nearby discounts of other levels. -/
theorem h_small (hg : 0 < g) (hd : d ∈ Dom g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝[Dom g] d, f y g ≠ f d g → h y g < η := by
  have hd0 := Dom_pos hg hd
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between hd.2
  obtain ⟨N, hN0, hN, hN2⟩ := exists_denominator (hd0.trans hρ) hρ1 hη
  let F : Set ℝ := (fun z : Fin N × Fin N => ((z.1 : ℕ) : ℝ) / ((z.2 : ℕ) : ℝ)) '' univ \ {f d g}
  have hF : F.Finite := (Set.toFinite _).sdiff
  have h1 : Fᶜ ∈ 𝓝 (f d g) := hF.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),
    (f_continuousOn hg d hd).eventually h1] with y hy (hyρ : y < ρ) hyF hne
  obtain ⟨b0, b1, -, -⟩ := f_spec hg hy
  rcases slope_cases b0 b1 with hi | hi | ⟨p, q, hp, hpq, hc, hf⟩
  · rwa [h_irr hg hy hi]
  · rwa [h_one hi]
  · have hqN : N ≤ q := by
      by_contra hlt
      rw [not_le] at hlt
      exact hyF ⟨⟨(⟨p, hpq.trans hlt⟩, ⟨q, hlt⟩), mem_univ _, hf.symm⟩, hne⟩
    have hy0 := Dom_pos hg hy
    refine (h_le_log_two hg hy hp hpq hc hf (hN2 y hy0 hyρ.le q hqN)).trans_lt
      (lt_of_le_of_lt ?_ hN)
    have : (0 : ℝ) < N := by exact_mod_cast hN0
    exact div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) this (by exact_mod_cast hqN)

/-! ### The discontinuities -/

/-- `d` is the right endpoint of the plateau of some reduced `p/q < 1`. -/
def IsRightEndpoint (g d : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ IsGreatest (level g p q) d

lemma L_strictMono_d (hg : 0 < g) {d' : ℝ} (hd0 : 0 < d) (hdd : d < d') (hd1 : d' < 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (h : L a d = g) : g < L a d' := by
  rw [L_eq_V hd0.le (hdd.trans hd1) ha0 ha1] at h
  rw [L_eq_V (hd0.trans hdd).le hd1 ha0 ha1, ← h]
  obtain ⟨s, hs⟩ : ∃ s, clW a (0 + (s + 1)) = true := by
    by_contra hcon
    push Not at hcon
    have : V d (clW a) 0 = 0 := by
      unfold V
      simp only [Bool.eq_false_of_not_eq_true (hcon _), Bool.toNat_false, Nat.cast_zero, mul_zero,
        tsum_zero]
    linarith
  exact V_strictMono_d hd0.le hdd hd1 hs

/-- The right endpoint of a plateau is the root of `L = g`. -/
theorem isGreatest_level_iff (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hd0 : 0 < d) (hd1 : d < 1) :
    IsGreatest (level g p q) d ↔ L ((p : ℝ) / q) d = g := by
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  obtain ⟨l, r, hl, hr, hlr, -, hLr, he⟩ := plateau hg hp hpq hc
  have hG : IsGreatest (level g p q) r := by
    unfold level; rw [he]; exact isGreatest_Icc hlr.le
  constructor
  · intro h; rw [h.unique hG]; exact hLr
  · intro h
    rcases lt_trichotomy d r with h1 | h1 | h1
    · exact absurd hLr (L_strictMono_d hg hd0 h1 hr.2 ha0 ha1 h).ne'
    · rwa [h1]
    · exact absurd h (L_strictMono_d hg (Dom_pos hg hr) h1 hd1 ha0 ha1 hLr).ne'

/-- **One-sided limits at a right endpoint.** -/
theorem endpoint_jump (hg : 0 < g) (h : IsRightEndpoint g d) :
    0 < SparseCooperationStaircase.h d g ∧
      Tendsto (fun y => SparseCooperationStaircase.h y g) (𝓝[<] d)
        (𝓝 (SparseCooperationStaircase.h d g)) ∧
      Tendsto (fun y => SparseCooperationStaircase.h y g) (𝓝[>] d) (𝓝 0) := by
  obtain ⟨p, q, hp, hpq, hc, hG⟩ := h
  have hq : 0 < q := hp.trans hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq.le
  obtain ⟨hd, hf⟩ := hG.1
  have hd0 := Dom_pos hg hd
  have hd1 := hd.2
  have hL := (isGreatest_level_iff hg hp hpq.le hc hd0 hd1).1 hG
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [h_pos_iff hg hd hp hpq hc hf]
    have := budget_L hd0 hd1 hp hpq hc
    rw [hL] at this
    rw [this, lt_div_iff₀ (by linarith)]; nlinarith
  · have hUg : g < U ((p : ℝ) / q) d := by
      have := L_rat hd0.le hd1 hp hpq.le hc
      have h2 : 0 < (1 - d) * d ^ q / (1 - d ^ q) :=
        div_pos (mul_pos (by linarith) hr0) (by linarith)
      linarith
    have hev : ∀ᶠ y in 𝓝[<] d, y ∈ level g p q := by
      rw [U_eq_V ha0 ha1] at hUg
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((V_continuousAt hd0 hd1 _ 0).eventually (lt_mem_nhds hUg)),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hd0)] with y (hy : y < d) hyU (hy0 : 0 < y)
      have hy1 : y < 1 := hy.trans hd1
      have h1 : g < U ((p : ℝ) / q) y := by rw [U_eq_V ha0 ha1]; exact hyU
      have h2 : L ((p : ℝ) / q) y ≤ g := by
        rw [← hL, L_eq_V hy0.le hy1 ha0 ha1, L_eq_V hd0.le hd1 ha0 ha1]
        exact V_mono_d hy0.le hy.le hd1 _ _
      exact ⟨(Dom_iff hg).2 ⟨hy1, h1.le.trans (U_le hy0.le hy1 ha0 ha1)⟩,
        f_eq hy0 hy1 ha0 ha1 h2 h1.le⟩
    have h3 : 𝓝[<] d ≤ 𝓝[level g p q] d :=
      le_inf inf_le_left (le_principal_iff.2 hev)
    exact (h_continuousOn hg hp hpq.le hc d hG.1).mono_left h3
  · have h3 : 𝓝[>] d ≤ 𝓝[Dom g] d := by
      refine le_inf inf_le_left (le_principal_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd1)] with
        y (h1 : d < y) h2
      exact ⟨hd.1.trans h1.le, h2⟩
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [self_mem_nhdsWithin, h3 self_mem_nhdsWithin, h3 (h_small hg hd hη)] with
      y (h1 : d < y) hy h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
    refine h2 fun h4 => ?_
    exact absurd (hG.2 ⟨hy, h4.trans hf⟩) (not_le.2 h1)

/-- **The discontinuities** of the dimension are the right endpoints of plateaus below one. -/
theorem continuousWithinAt_iff (hg : 0 < g) (hd : d ∈ Dom g) :
    ContinuousWithinAt (fun y => h y g) (Dom g) d ↔ ¬ IsRightEndpoint g d := by
  have hd0 := Dom_pos hg hd
  constructor
  · intro hcon hE
    obtain ⟨h1, -, h2⟩ := endpoint_jump hg hE
    have h3 : 𝓝[>] d ≤ 𝓝[Dom g] d := by
      refine le_inf inf_le_left (le_principal_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd.2)] with
        y (h1 : d < y) h2
      exact ⟨hd.1.trans h1.le, h2⟩
    exact h1.ne' (tendsto_nhds_unique (hcon.mono_left h3) h2)
  · intro hE
    obtain ⟨a0, a1, aL, aU⟩ := f_spec hg hd
    -- when the value is zero
    have zero : ∀ hz : h d g = 0, (∀ η > 0, ∀ᶠ y in 𝓝[Dom g] d, f y g = f d g → h y g < η) →
        ContinuousWithinAt (fun y => h y g) (Dom g) d := fun hz hs => by
      refine Metric.continuousWithinAt_iff'.2 fun η hη => ?_
      filter_upwards [hs η hη, h_small hg hd hη] with y h1 h2
      rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
      by_cases h3 : f y g = f d g
      · exact h1 h3
      · exact h2 h3
    rcases slope_cases a0 a1 with hi | hi | ⟨p, q, hp, hpq, hc, hf⟩
    · refine zero (h_irr hg hd hi) fun η hη => ?_
      filter_upwards [self_mem_nhdsWithin] with y hy hfy
      rwa [h_irr hg hy (by rwa [hfy])]
    · refine zero (h_one hi) fun η hη => ?_
      filter_upwards with y hfy
      rwa [h_one (hfy.trans hi)]
    · have hcW := h_continuousOn hg hp hpq.le hc d ⟨hd, hf⟩
      rcases h_nonneg.eq_or_lt with hz | hpos
      · refine zero hz.symm fun η hη => ?_
        have h1 := hcW.eventually (gt_mem_nhds (by rwa [← hz] : h d g < η))
        rw [eventually_nhdsWithin_iff] at h1 ⊢
        filter_upwards [h1] with y h2 hy hfy
        exact h2 ⟨hy, hfy.trans hf⟩
      · have hU : g < U (f d g) d := by
          refine lt_of_le_of_ne aU fun he => ?_
          rw [h_pos_iff hg hd hp hpq hc hf, budget, ← hf, ← he, sub_self, zero_div] at hpos
          exact absurd hpos (not_lt.2 (pow_nonneg hd0.le q))
        have hL : L (f d g) d < g := by
          refine lt_of_le_of_ne aL fun he => hE ⟨p, q, hp, hpq, hc, ?_⟩
          rw [isGreatest_level_iff hg hp hpq.le hc hd0 hd.2, ← hf]; exact he
        refine hcW.mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
        filter_upwards [self_mem_nhdsWithin,
          (continuousWithinAt_U hg hd a0 a1).eventually (lt_mem_nhds hU),
          (continuousWithinAt_L hg hd a0 a1).eventually (gt_mem_nhds hL)] with y hy h1 h2
        exact ⟨hy, ((f_eq_iff hg hy a0 a1).2 ⟨h2.le, h1.le⟩).trans hf⟩

/-- **Exact jumps for large denominators** on a compact set of discounts. -/
theorem large_denominators (hg : 0 < g) {K : Set ℝ} (hK : IsCompact K) (hKD : K ⊆ Dom g) :
    ∃ N : ℕ, ∀ p q : ℕ, N ≤ q → 0 < p → p < q → p.Coprime q → ∀ d ∈ K,
      IsGreatest (level g p q) d →
      h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ _ _ _ _ d hd => absurd hd (notMem_empty d)⟩
  obtain ⟨ρ, hρ, hmax⟩ := hK.exists_isGreatest hne
  obtain ⟨N, -, -, hN⟩ := exists_denominator (Dom_pos hg (hKD hρ)) (hKD hρ).2 one_pos
  refine ⟨N, fun p q hq hp hpq hc d hd hG => ?_⟩
  have hd0 := Dom_pos hg (hKD hd)
  exact endpoint_value hg (hKD hd) hp hpq hc
    ((isGreatest_level_iff hg hp hpq.le hc hd0 (hKD hd).2).1 hG) (hN d hd0 (hmax hd) q hq)

end SparseCooperationStaircase

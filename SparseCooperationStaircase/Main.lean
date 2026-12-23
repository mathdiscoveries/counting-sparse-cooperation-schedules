/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Behavior
public import SparseCooperationStaircase.FourOutcomes

/-!
# Main results

The statements compared against `Challenge.lean`.
-/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped ENNReal

namespace SparseCooperationStaircase

/-! ### The game and frequency coordinates -/

/-- A schedule of `CC` and `DD` is the path of a subgame-perfect equilibrium
exactly when `V_t ≥ g` at every date of cooperation. -/
theorem sustainability_test (G : Stage) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (x : ℕ → Bool) :
    Sustainable G d (enc x) ↔ ∀ t, x t = true → G.gain ≤ V d x t :=
  sustainable_enc_iff hd0.le hd1 x

/-- Over all four outcomes, a path has probability one in some subgame-perfect
equilibrium in behaviour strategies exactly when it is the path of a pure one. -/
theorem behavior_equivalence (G : Stage) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    (ω : ℕ → Profile) : BehaviorSustainable G d ω ↔ Sustainable G d ω :=
  behaviorSustainable_iff hd0.le hd1 ω

/-- Every `g > 0` is the normalized gain of a stage game, also with
`T + S ≤ 2P`. -/
theorem gain_realization (g : ℝ) :
    (∃ G : Stage, G.gain = g ∧ G.T + G.S ≤ 2 * G.P) ↔ 0 < g := by
  constructor
  · rintro ⟨G, rfl, -⟩
    exact gain_pos G
  · intro hg
    refine ⟨⟨1 + g, 1, 0, -(1 + g), by linarith, one_pos, by linarith⟩, ?_, ?_⟩
    · simp [Stage.gain]
    · simp

/-- Schedules other than perpetual `DD` exist exactly on `D_g`. -/
theorem domain_characterization (d g : ℝ) (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Admissible d g x) ↔ d ∈ Dom g :=
  exists_admissible_iff hg hd0 hd1

/-- Cooperation at every `n`-th date, from any starting date `s < n`, is
sustainable exactly for `d ≥ (g/(1+g))^{1/n}`. -/
theorem every_nth_threshold (d g : ℝ) (n s : ℕ) (hg : 0 < g) (hd0 : 0 < d) (hd1 : d < 1)
    (hs : s < n) :
    Passes d g (fun t => decide (t % n = s)) ↔ (g / (1 + g)) ^ ((1 : ℝ) / n) ≤ d := by
  have hn : 0 < n := by omega
  rw [← every_nth_iff hg hd0 hd1 hn]
  have key : ∀ t, t % n = s →
      V d (fun t => decide (t % n = s)) t = V d (fun t => decide (n ∣ t)) 0 := by
    intro t ht
    unfold V
    refine tsum_congr fun k => ?_
    have : (t + (k + 1)) % n = s ↔ n ∣ 0 + (k + 1) := by
      rw [zero_add, ← ht]
      exact ⟨fun e => (Nat.modEq_zero_iff_dvd).1
          (Nat.ModEq.add_left_cancel' t (show t + (k + 1) ≡ t + 0 [MOD n] from e)),
        fun e => (Nat.ModEq.add_left t ((Nat.modEq_zero_iff_dvd).2 e) :
          t + (k + 1) ≡ t + 0 [MOD n])⟩
    simp only [this]
  constructor
  · intro hx t ht
    have h1 := hx s (by simp [Nat.mod_eq_of_lt hs])
    rw [key s (Nat.mod_eq_of_lt hs)] at h1
    rwa [V_every hd0 hd1 hn (by simpa using ht),
      ← V_every hd0 hd1 hn (dvd_zero n)]
  · intro hx t ht
    rw [key t (by simpa using ht)]
    exact hx 0 (by simp)

/-- Some sustainable schedule has a `DD` after a `CC` exactly for
`d²/(1-d) ≥ g`. -/
theorem interruption_threshold (d g : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ x, Passes d g x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔ g ≤ d ^ 2 / (1 - d) :=
  interruption_iff hd0 hd1

/-- At `g = 1` the thresholds for permanent cooperation and for an
interruption are `1/2` and `(√5 - 1)/2`. -/
theorem unit_gain_thresholds (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (Passes d 1 (fun _ => true) ↔ 1 / 2 ≤ d) ∧
    ((∃ x, Passes d 1 x ∧ ∃ s t, s < t ∧ x s = true ∧ x t = false) ↔
      (Real.sqrt 5 - 1) / 2 ≤ d) :=
  ⟨permanent_one_iff hd0 hd1, interruption_one_iff hd0 hd1⟩

/-- On `D_g`, `f = min {a : U(a,d) ≥ g}`, the minimum frequency is attained by
a schedule with an actual limiting frequency, and `f = a` exactly for
`L(a,d) ≤ g ≤ U(a,d)`. -/
theorem frequency_characterization (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    IsLeast {a | 0 < a ∧ a ≤ 1 ∧ g ≤ U a d} (f d g) ∧
    (minimizers₀ d g).Nonempty ∧
    ∀ a, 0 < a → a ≤ 1 → (f d g = a ↔ L a d ≤ g ∧ g ≤ U a d) := by
  obtain ⟨h1, h2, -, h4⟩ := f_spec hg hd
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  exact ⟨f_isLeast hg hd, ⟨_, mem_minimizers₀_of (floorWord_admissible hd0 hd.2 h1 h2 h4)
    (tendsto_floorWord h1 h2) rfl⟩, fun a ha0 ha1 => f_eq_iff hg hd ha0 ha1⟩

/-- For fixed `g > 0`, `f` is continuous and nonincreasing from `D_g` onto
`(0,1]`. -/
theorem frequency_in_discount (g : ℝ) (hg : 0 < g) :
    ContinuousOn (fun d => f d g) (Dom g) ∧ AntitoneOn (fun d => f d g) (Dom g) ∧
    (fun d => f d g) '' Dom g = Ioc 0 1 :=
  ⟨f_continuousOn hg, f_antitoneOn hg, f_image hg⟩

/-- Each reduced rational level is a closed nondegenerate interval whose left
and right endpoints solve `U = g` and `L = g`. -/
theorem rational_plateau (g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) :
    ∃ l r, l ∈ Dom g ∧ r ∈ Dom g ∧ l < r ∧ U ((p : ℝ) / q) l = g ∧ L ((p : ℝ) / q) r = g ∧
      {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} = Icc l r :=
  plateau hg hp hpq hc

/-- The closed forms of `U` and `L` at a reduced rational. -/
theorem staircase_formulas (d : ℝ) (p q : ℕ) (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p)
    (hpq : p ≤ q) (hc : p.Coprime q) :
    U ((p : ℝ) / q) d =
      (∑ k ∈ Finset.Icc 1 p, d ^ ⌈((k * q : ℕ) : ℝ) / p⌉₊) / (1 - d ^ q) ∧
    L ((p : ℝ) / q) d = U ((p : ℝ) / q) d - (1 - d) * d ^ q / (1 - d ^ q) :=
  ⟨U_rat hd0.le hd1 hp hpq, L_rat hd0.le hd1 hp hpq hc⟩

/-- Irrational levels are singletons and their union has Hausdorff dimension
zero. -/
theorem irrational_levels (g : ℝ) (hg : 0 < g) :
    (∀ a, 0 < a → a ≤ 1 → Irrational a → ∃ d₀, {d | d ∈ Dom g ∧ f d g = a} = {d₀}) ∧
    dimH {d | d ∈ Dom g ∧ Irrational (f d g)} = 0 :=
  ⟨fun _ ha0 ha1 ha => irrational_level hg ha0 ha1 ha, dimH_irrational_levels hg⟩

/-! ### Dimension and periodic counting -/

/-- The minimizers and the minimizers with an actual limiting frequency both
have Hausdorff dimension `h / log 2`. -/
theorem dimension_limiting_frequency (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    pathDim (minimizers d g) = ENNReal.ofReal (h d g / Real.log 2) ∧
    pathDim (minimizers₀ d g) = ENNReal.ofReal (h d g / Real.log 2) := by
  have e : pathDim (minimizers d g) = ENNReal.ofReal (h d g / Real.log 2) := by
    rw [h, mul_div_cancel_left₀ _ (Real.log_pos one_lt_two).ne',
      ENNReal.ofReal_toReal (pathDim_ne_top _)]
  exact ⟨e, (dim_minimizers₀ hg hd).trans e⟩

/-- `h = 0` for irrational `f` and for `f = 1`. -/
theorem dimension_zero (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g)
    (hf : Irrational (f d g) ∨ f d g = 1) : h d g = 0 :=
  hf.elim (h_irr hg hd) h_one

/-- On the plateau `p/q < 1`: the range of `B`, the exponential rate of the
periodic counts, and the criterion for positive dimension. -/
theorem counting_rate (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) :
    budget ((p : ℝ) / q) d g ∈ Icc 0 (d ^ q / (1 - d ^ q)) ∧
    Tendsto (fun m : ℕ => Real.log (P d g (m * q)) / (m * q : ℕ)) atTop (𝓝 (h d g)) ∧
    (0 < h d g ↔ d ^ q < budget ((p : ℝ) / q) d g) := by
  have hq : 0 < q := hp.trans hpq
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  obtain ⟨h1, h2⟩ := (f_eq_iff hg hd (slope_pos hp hq) (slope_le_one hpq.le)).1 hf
  exact ⟨⟨div_nonneg (sub_nonneg.2 h2) (by linarith [hd.2]),
      budget_le hd0 hd.2 hp hpq hc h1⟩,
    h_limit hg hd hp hpq.le hc hf, h_pos_iff hg hd hp hpq hc hf⟩

/-- `A_n / C_n ≤ min(P_n, e^{nh}) ≤ max(P_n, e^{nh}) ≤ C_n A_n`. -/
theorem counting_sandwich (d g : ℝ) (p q H n : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) (hqH : q ≤ H)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (hqn : q ∣ n) (hn : 0 < n) :
    (A ((p : ℝ) / q) d g n : ℝ) / C q H n ≤ min (P d g n : ℝ) (Real.exp (n * h d g)) ∧
    min (P d g n : ℝ) (Real.exp (n * h d g)) ≤ max (P d g n : ℝ) (Real.exp (n * h d g)) ∧
    max (P d g n : ℝ) (Real.exp (n * h d g)) ≤ C q H n * A ((p : ℝ) / q) d g n :=
  have k := counting_bounds hg hd hp hpq hc hf hqH hH hqn hn
  ⟨k.1, min_le_max, k.2⟩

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
        ∀ t, concat W t = true → g + μ ≤ V d (concat W) t) :=
  concatenation_family hg hd hp hpq hc hf hH hqn hn

/-! ### The exact reduction -/

/-- The letters of the floor word at the dates `jq, jq+1` are `1, 0`. -/
theorem interchanged_letters (p q j : ℕ) (hp : 0 < p) (hpq : p < q) :
    floorWord ((p : ℝ) / q) (j * q) = true ∧ floorWord ((p : ℝ) / q) (j * q + 1) = false :=
  ⟨by
    have := floorWord_add (p := p) (hp.trans hpq) 0 j
    rw [zero_add] at this
    rw [this, floorWord_zero (slope_pos hp (hp.trans hpq)) (slope_le_one hpq.le)],
    floorWord_off hp hpq (Nat.mul_mod_left j q)⟩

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
      {w | rep w ∈ minimizers d g} :=
  reduction_bijOn hg hd hp hpq hc hf hcase hm

/-- If `d + d^q < 1` or `B < min(d^(q-1), d^q + d^(2q))`, then
`P_{mq} = q Q_m(r, b)` with `r = d^q` and `b = r/(1-r) - B`. -/
theorem reduction_count (d g : ℝ) (p q m : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hcase : d + d ^ q < 1 ∨
      budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2)) (hm : 0 < m) :
    P d g (m * q) = q * Q (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) m :=
  P_eq_Q hg hd hp hpq hc hf hcase hm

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
  have h1d : 0 < 1 - d := by linarith
  have e : ∀ g, onsetG d p q (budget ((p : ℝ) / q) d g - d ^ q) = g := fun g => by
    unfold onsetG budget; field_simp; ring
  have ht : Tendsto (fun g => budget ((p : ℝ) / q) d g - d ^ q)
      (𝓝[<] (U ((p : ℝ) / q) d - (1 - d) * d ^ q)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun g => budget ((p : ℝ) / q) d g - d ^ q := by
        unfold budget; fun_prop
      have := (hc.tendsto (U ((p : ℝ) / q) d - (1 - d) * d ^ q)).mono_left
        (nhdsWithin_le_nhds (s := Iio (U ((p : ℝ) / q) d - (1 - d) * d ^ q)))
      convert this using 2
      unfold budget; field_simp; ring
    · filter_upwards [self_mem_nhdsWithin] with g hg
      rw [mem_Iio] at hg
      rw [mem_Ioi, budget, sub_pos, lt_div_iff₀ h1d]
      linarith
  refine ⟨ht, ?_, ?_⟩
  · filter_upwards [ht.eventually (onset_level hd0 hd1 hp hpq hc)] with g hg
    rw [e g] at hg
    exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
  · have := (onset_rate hd0 hd1 hp hpq hc).comp_tendsto ht
    simpa only [Function.comp_def, e, onsetM] using this

/-! ### Jumps and variation -/

/-- On each closed rational plateau `h` is continuous and nondecreasing. -/
theorem plateau_regularity (g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) :
    ContinuousOn (fun d => h d g) {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} ∧
    MonotoneOn (fun d => h d g) {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} :=
  ⟨h_continuousOn hg hp hpq hc, h_monotoneOn hg p q⟩

/-- The discontinuities of `h` on `D_g` are exactly the right endpoints of the
plateaus `p/q < 1`. -/
theorem discontinuity_set (d g : ℝ) (hg : 0 < g) (hd : d ∈ Dom g) :
    ¬ ContinuousWithinAt (fun y => h y g) (Dom g) d ↔
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
        IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d := by
  rw [continuousWithinAt_iff hg hd, not_not]
  rfl

/-- At the right endpoint of a plateau `p/q < 1` the value of `h` is positive,
the left limit equals it and the right limit is zero. -/
theorem endpoint_jumps (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hd : IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d) :
    0 < h d g ∧ Tendsto (fun y => h y g) (𝓝[<] d) (𝓝 (h d g)) ∧
      Tendsto (fun y => h y g) (𝓝[>] d) (𝓝 0) :=
  endpoint_jump hg ⟨p, q, hp, hpq, hc, hd⟩

/-- At the right endpoint of a plateau `p/q < 1` with `d + d^q < 1`,
`h = log 2 / q` and `P_{mq} = q (2^m - 1)`. -/
theorem endpoint_dimension (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hd : IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d)
    (hcase : d + d ^ q < 1) :
    h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := by
  have hdD : d ∈ Dom g := hd.1.1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hdD.1
  exact endpoint_value hg hdD hp hpq hc
    ((isGreatest_level_iff hg hp hpq.le hc hd0 hdD.2).1 hd) hcase

/-- The example `(T, R, P, S) = (8, 7, 1, -6)` at `d = 1/2`. -/
theorem example_half :
    f (1 / 2) exampleStage.gain = 1 / 2 ∧
    pathDim (minimizers (1 / 2) exampleStage.gain) = 1 / 2 ∧
    (∀ m, 0 < m → P (1 / 2) exampleStage.gain (2 * m) = 2 * (2 ^ m - 1)) ∧
    Tendsto (fun d => h d exampleStage.gain) (𝓝[>] (1 / 2)) (𝓝 0) := by
  have e : exampleStage.gain = 1 / 6 := by norm_num [Stage.gain, exampleStage]
  rw [e]
  have hg : (0 : ℝ) < 1 / 6 := by norm_num
  have hD : (1 / 2 : ℝ) ∈ Dom (1 / 6) := by unfold Dom; constructor <;> norm_num
  have hc : Nat.Coprime 1 2 := by norm_num
  have hU : U (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) = 1 / 3 := by
    rw [U_rat (by norm_num) (by norm_num) one_pos one_le_two]
    have : ⌈((1 * 2 : ℕ) : ℝ) / (1 : ℕ)⌉₊ = 2 := by
      rw [show ((1 * 2 : ℕ) : ℝ) / (1 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    rw [Finset.Icc_self, Finset.sum_singleton, this]
    norm_num
  have hL : L (((1 : ℕ) : ℝ) / (2 : ℕ)) (1 / 2) = 1 / 6 := by
    rw [L_rat (by norm_num) (by norm_num) one_pos one_le_two hc, hU]
    norm_num
  have hG := (isGreatest_level_iff hg one_pos one_le_two hc (by norm_num) (by norm_num)).2 hL
  obtain ⟨h1, h2⟩ := endpoint_value hg hD one_pos one_lt_two hc hL (by norm_num)
  refine ⟨by simpa using hG.1.2, ?_, fun m hm => ?_,
    (endpoint_jump hg ⟨1, 2, one_pos, one_lt_two, hc, hG⟩).2.2⟩
  · rw [(dimension_limiting_frequency _ _ hg hD).1, h1]
    have : Real.log 2 / (2 : ℕ) / Real.log 2 = 1 / 2 := by
      have := (Real.log_pos one_lt_two).ne'
      field_simp
      norm_num
    rw [this, ENNReal.ofReal_div_of_pos two_pos]
    simp
  · rw [mul_comm 2 m]
    exact h2 m hm

/-- On a compact subset of `D_g` all sufficiently large denominators have this
exact jump whenever their right endpoint lies in the subset. -/
theorem large_denominator_jumps (g : ℝ) (hg : 0 < g) (K : Set ℝ) (hK : IsCompact K)
    (hKD : K ⊆ Dom g) :
    ∃ N : ℕ, ∀ p q : ℕ, N ≤ q → 0 < p → p < q → p.Coprime q →
      ∀ d ∈ K, IsGreatest {y | y ∈ Dom g ∧ f y g = (p : ℝ) / q} d →
        h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) :=
  large_denominators hg hK hKD

/-- On a compact interval in `D_g` on which `f` is nonconstant, the
`s`-variation of `h` is finite if and only if `s > 2`. -/
theorem variation_dichotomy (g s α β : ℝ) (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g)
    (hne : ∃ x ∈ Icc α β, ∃ y ∈ Icc α β, f x g ≠ f y g) :
    powVar s (fun d => h d g) (Icc α β) < ⊤ ↔ 2 < s :=
  powVar_lt_top_iff hg hαβ hID hne

/-! ### Four outcomes -/

/-- If `T + S ≤ 2P`, sustainable paths over the four outcomes other than
perpetual `DD` exist exactly on `D_g`. -/
theorem four_outcome_domain (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P) (hd0 : 0 < d)
    (hd1 : d < 1) : (∃ ω, Admissible₄ G d ω) ↔ d ∈ Dom G.gain :=
  exists_admissible₄_iff hs hd0 hd1

/-- If `T + S ≤ 2P`, the componentwise least pair of individual lower
cooperation frequencies is `(f, f)`. -/
theorem least_frequency_pair (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) :
    IsLeast ((fun ω => (lowFreq₁ ω, lowFreq₂ ω)) '' {ω | Admissible₄ G d ω})
      (f d G.gain, f d G.gain) :=
  isLeast_pair hs hd

/-- If `T + S ≤ 2P`, the minimum lower average cost is `f`. -/
theorem least_cost (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    IsLeast (lowCost '' {ω | Admissible₄ G d ω}) (f d G.gain) :=
  isLeast_cost hs hd

/-- If `T + S ≤ 2P`, the cost minimizers and the cost minimizers with an
actual limiting average both have Hausdorff dimension `h / log 2`. -/
theorem cost_minimizer_dimension (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) :
    pathDim (costMinimizers G d) = ENNReal.ofReal (h d G.gain / Real.log 2) ∧
    pathDim (costMinimizers₀ G d) = ENNReal.ofReal (h d G.gain / Real.log 2) :=
  dim_costMinimizers hs hd

/-- If `T + S ≤ 2P`, the periodic cost minimizers are exactly the periodic
binary minimizers. -/
theorem periodic_cost_minimizers (G : Stage) (d : ℝ) (hs : G.T + G.S ≤ 2 * G.P)
    (hd : d ∈ Dom G.gain) (n : ℕ) (hn : 0 < n) (ω : ℕ → Profile)
    (hper : ∀ t, ω (t + n) = ω t) :
    ω ∈ costMinimizers G d ↔
      ∃ x ∈ minimizers d G.gain, (∀ t, x (t + n) = x t) ∧ ω = enc x :=
  periodic_costMinimizers hs hd hn hper

/-- The `CC` indicator of every nontrivial sustainable path is a nonzero
sustainable binary schedule, for every discount, if and only if
`T + S ≤ 2P`. -/
theorem cc_indicator_criterion (G : Stage) :
    (∀ d : ℝ, 0 < d → d < 1 → ∀ ω, Admissible₄ G d ω →
      Sustainable G d (enc (ccInd ω)) ∧ ∃ t, ccInd ω t = true) ↔
      G.T + G.S ≤ 2 * G.P :=
  cc_universal_iff G

/-- If `T + S > 2P`, the alternation of `CD` and `DC` is a nontrivial
sustainable path at every discount factor from `(P - S)/(T - P)` on, and this
number lies in `(0,1)`. -/
theorem alternating_play (G : Stage) (hs : 2 * G.P < G.T + G.S) :
    0 < (G.P - G.S) / (G.T - G.P) ∧ (G.P - G.S) / (G.T - G.P) < 1 ∧
    ∀ d : ℝ, (G.P - G.S) / (G.T - G.P) ≤ d → d < 1 →
      Admissible₄ G d fun t => (decide (t % 2 = 0), decide (t % 2 = 1)) :=
  ⟨(alt_discount hs).1, (alt_discount hs).2, fun _ h0 h1 => alt_admissible h0 h1⟩

/-! ### Stretches below the line of least slope -/

/-- If the count after the date `t` is at most `⌊l a⌋` at length `l` and the
test holds at `t`, the deficits `⌊j a⌋ - (x_{t+1} + ⋯ + x_{t+j})`, weighted by
`d^j` and summed over `1 ≤ j ≤ l`, are at most `B + d^(l+1)/(1-d)²`. -/
theorem deficit_bound (a d g : ℝ) (x : ℕ → Bool) (t l : ℕ) (hd0 : 0 < d) (hd1 : d < 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hV : g ≤ V d x t) (hl : cnt x t l ≤ ⌊(l : ℝ) * a⌋₊) :
    ∑ j ∈ Finset.range l,
        d ^ (j + 1) * ((⌊((j + 1 : ℕ) : ℝ) * a⌋₊ : ℝ) - (cnt x t (j + 1) : ℝ)) ≤
      budget a d g + d ^ (l + 1) / (1 - d) ^ 2 :=
  deficit_sum_le hd0.le hd1 ha0 ha1 hV hl

/-- With one `H` for all lengths: a stretch of length `l` after a one at `t`
that satisfies `x_{t+1} + ⋯ + x_{t+j} ≤ ⌊j f⌋` for `j ≤ l` and passes at its
ones contains at least `l f - (H + 2)` ones, where `f = f(d,g)`. -/
theorem uniform_discrepancy (d g : ℝ) (H : ℕ) (hg : 0 < g) (hd : d ∈ Dom g)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (x : ℕ → Bool) (t l : ℕ)
    (hx : x t = true) (hp : ∀ s, t ≤ s → s ≤ t + l → x s = true → g ≤ V d x s)
    (h : ∀ j ≤ l, cnt x t j ≤ ⌊(j : ℝ) * f d g⌋₊) :
    (l : ℝ) * f d g - (H + 2) ≤ cnt x t l := by
  obtain ⟨ha0, ha1, hL, -⟩ := f_spec hg hd
  have hd0 := Dom_pos hg hd
  exact discrepancy hd0 hd.2 ha0 ha1 (pow_lt_sq hd0 hd.2 hH)
    hL hx hp fun j hj => (le_fl_iff ha0.le).1 (h j hj)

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
        ∀ k, (∀ t, rep w (t + k) = rep w t) ↔ q ∣ k :=
  rigidity hg hd hp hpq hc hf hB hm

/-- On the plateau `p/q < 1` with `B > r = d^q` there is `k ≥ 2` with
`r/(1-r^k) ≤ B`, and for every such `k` and every positive multiple `m` of `k`
at least `2^(m/k)` words of length `m q` are counted by `P_{mq}`. -/
theorem periodic_family (d g : ℝ) (p q : ℕ) (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p)
    (hpq : p < q) (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hB : d ^ q < budget ((p : ℝ) / q) d g) :
    (∃ k, 2 ≤ k ∧ d ^ q / (1 - (d ^ q) ^ k) ≤ budget ((p : ℝ) / q) d g) ∧
    ∀ k m, 2 ≤ k → d ^ q / (1 - (d ^ q) ^ k) ≤ budget ((p : ℝ) / q) d g → 0 < m → k ∣ m →
      2 ^ (m / k) ≤ P d g (m * q) := by
  have hd0 := Dom_pos hg hd
  refine ⟨exists_spacing (pow_pos hd0 q) (pow_lt_one₀ hd0.le hd.2 (hp.trans hpq).ne') hB, ?_⟩
  rintro k m hk hkB hm ⟨c, rfl⟩
  rw [Nat.mul_div_cancel_left _ (by omega)]
  exact independent_swaps hg hd hp hpq hc hf hk hkB (Nat.pos_of_mul_pos_left hm)

end SparseCooperationStaircase

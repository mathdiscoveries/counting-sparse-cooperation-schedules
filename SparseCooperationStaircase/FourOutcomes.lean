/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Game
public import SparseCooperationStaircase.Variation

/-!
# All four outcomes
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {G : Stage} {d g : ℝ} {ω : ℕ → Profile} {n : ℕ}

/-! ### The indicator of `CC` -/

lemma surplus_le (hs : G.T + G.S ≤ 2 * G.P) (a b : Bool) :
    (G.pay a b - G.P) + (G.pay b a - G.P) ≤ 2 * (G.pay (a && b) (a && b) - G.P) := by
  cases a <;> cases b <;> simp [Stage.pay] <;> linarith

lemma W_add_le (hs : G.T + G.S ≤ 2 * G.P) (hd0 : 0 ≤ d) (hd1 : d < 1) (ω : ℕ → Profile) (t : ℕ) :
    W G d (fun t => (ω t).1) (fun t => (ω t).2) t + W G d (fun t => (ω t).2) (fun t => (ω t).1) t ≤
      2 * ((G.R - G.P) * ((ccInd ω t).toNat + V d (ccInd ω) t)) := by
  rw [← W_enc hd0 hd1]
  have s1 := summable_disc hd0 hd1 (p := fun s => G.pay (ω (t + s)).1 (ω (t + s)).2 - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  have s2 := summable_disc hd0 hd1 (p := fun s => G.pay (ω (t + s)).2 (ω (t + s)).1 - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  have s3 := summable_disc hd0 hd1
    (p := fun s => G.pay (ccInd ω (t + s)) (ccInd ω (t + s)) - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  unfold W
  rw [← s1.tsum_add s2, ← tsum_mul_left]
  refine (s1.add s2).tsum_le_tsum (fun s => ?_) (s3.mul_left 2)
  have h1 := mul_le_mul_of_nonneg_left (surplus_le hs (ω (t + s)).1 (ω (t + s)).2)
    (pow_nonneg hd0 s)
  unfold ccInd
  linarith

/-- The `CC` indicator of a nontrivial sustainable path is an admissible schedule. -/
lemma cc_admissible (hs : G.T + G.S ≤ 2 * G.P) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (h : Admissible₄ G d ω) : Admissible d G.gain (ccInd ω) := by
  obtain ⟨h1, t₀, ht₀⟩ := h
  rw [sustainable_iff hd0 hd1] at h1
  have hRP : 0 < G.R - G.P := sub_pos.2 G.hRP
  have hTP : 0 < G.T - G.P := by linarith [G.hTR]
  refine ⟨fun t ht => ?_, ?_⟩
  · have h2 := W_add_le hs hd0 hd1 ω t
    obtain ⟨h3, h4⟩ := h1 t
    obtain ⟨e1, e2⟩ : (ω t).1 = true ∧ (ω t).2 = true := by simpa [ccInd] using ht
    rw [e2] at h3
    rw [e1] at h4
    rw [ht] at h2
    simp only [dev, Stage.pay, Bool.toNat_true, Nat.cast_one] at h2 h3 h4
    rw [Stage.gain, div_le_iff₀ hRP]
    nlinarith
  · by_contra hcon
    push Not at hcon
    have hcon : ∀ t, ccInd ω t = false := fun t => by simpa using hcon t
    have h2 := W_add_le hs hd0 hd1 ω t₀
    have hV : V d (ccInd ω) t₀ = 0 := by simp [V, hcon]
    rw [hV, hcon t₀] at h2
    obtain ⟨h3, h4⟩ := h1 t₀
    have h5 := dev_nonneg (G := G) (ω t₀).1
    have h6 := dev_nonneg (G := G) (ω t₀).2
    have h7 : G.T - G.P ≤ dev G (ω t₀).1 + dev G (ω t₀).2 := by
      rcases h8 : ω t₀ with ⟨a, b⟩
      rw [h8] at ht₀ h5 h6
      cases a <;> cases b
      · exact absurd rfl ht₀
      · have : dev G true = G.T - G.P := rfl
        dsimp only at h5 ⊢; linarith
      · have : dev G true = G.T - G.P := rfl
        dsimp only at h6 ⊢; linarith
      · have : dev G true = G.T - G.P := rfl
        dsimp only at h6 ⊢; linarith
    simp only [Bool.toNat_false, Nat.cast_zero, add_zero, mul_zero] at h2
    linarith

lemma enc_admissible (hd0 : 0 ≤ d) (hd1 : d < 1) {x : ℕ → Bool} :
    Admissible₄ G d (enc x) ↔ Admissible d G.gain x := by
  unfold Admissible₄ Admissible
  rw [sustainable_enc_iff hd0 hd1]
  refine and_congr_right fun _ => exists_congr fun t => ?_
  cases h : x t <;> simp [enc, h]

/-- **The domain with four outcomes.** -/
theorem exists_admissible₄_iff (hs : G.T + G.S ≤ 2 * G.P) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ ω, Admissible₄ G d ω) ↔ d ∈ Dom G.gain := by
  rw [← exists_admissible_iff (gain_pos G) hd0 hd1]
  exact ⟨fun ⟨ω, h⟩ => ⟨_, cc_admissible hs hd0.le hd1 h⟩,
    fun ⟨x, h⟩ => ⟨_, (enc_admissible hd0.le hd1).2 h⟩⟩

/-- Alternation of `CD` and `DC`. -/
def alt (t : ℕ) : Profile := (decide (t % 2 = 0), decide (t % 2 = 1))

/-- Alternation is sustainable at every discount from `(P - S)/(T - P)` on. -/
lemma alt_admissible (h0 : (G.P - G.S) / (G.T - G.P) ≤ d)
    (hd1 : d < 1) : Admissible₄ G d alt := by
  have h1 := G.hTR
  have h2 := G.hRP
  have h3 := G.hPS
  have hTP : 0 < G.T - G.P := by linarith
  have hd0 : 0 < d := (div_pos (by linarith) hTP).trans_le h0
  have hd : G.P - G.S ≤ d * (G.T - G.P) := (div_le_iff₀ hTP).1 h0
  refine ⟨?_, 0, by simp [alt]⟩
  rw [sustainable_iff hd0.le hd1]
  have e : ∀ t, alt (t + 2) = alt t := fun t => by simp [alt]
  have per : ∀ a b : ℕ → Bool, (∀ t, a (t + 2) = a t) → (∀ t, b (t + 2) = b t) →
      ∀ t, W G d a b (t + 2) = W G d a b t := fun a b ha hb t => by
    unfold W
    refine tsum_congr fun s => ?_
    rw [show t + 2 + s = t + s + 2 by ring, ha, hb]
  have key : ∀ (a b : ℕ → Bool), (∀ t, a (t + 2) = a t) → (∀ t, b (t + 2) = b t) →
      ∀ t, a t = true → b t = false → a (t + 1) = false → b (t + 1) = true →
      0 ≤ W G d a b t ∧ G.T - G.P ≤ W G d a b (t + 1) := by
    intro a b ha hb t h4 h5 h6 h7
    have w1 := W_succ (G := G) hd0.le hd1 a b t
    have w2 := W_succ (G := G) hd0.le hd1 a b (t + 1)
    rw [show t + 1 + 1 = t + 2 from rfl, per a b ha hb] at w2
    rw [h4, h5] at w1
    rw [h6, h7] at w2
    simp only [Stage.pay] at w1 w2
    have h8 : (1 - d * d) * W G d a b t = G.S - G.P + d * (G.T - G.P) := by
      have : W G d a b t = (G.S - G.P) + d * ((G.T - G.P) + d * W G d a b t) := by
        rw [← w2]; exact w1
      linear_combination this
    have h9 : 0 < 1 - d * d := by nlinarith
    have h10 : 0 ≤ W G d a b t := le_of_mul_le_mul_left (by linarith) h9
    exact ⟨h10, by rw [w2]; linarith [mul_nonneg hd0.le h10]⟩
  have k0 := key (fun t => (alt t).1) (fun t => (alt t).2) (fun t => by simp only [e])
    (fun t => by simp only [e])
  have k1 := key (fun t => (alt t).2) (fun t => (alt t).1) (fun t => by simp only [e])
    (fun t => by simp only [e])
  have dt : dev G true = G.T - G.P := rfl
  have df : dev G false = 0 := sub_self _
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have a1 := (k0 t (by simp [alt, ht]) (by simp [alt, ht])
      (by simp [alt]; omega) (by simp [alt]; omega)).1
    have a2 := (k1 (t + 1) (by simp [alt]; omega) (by simp [alt]; omega)
      (by simp [alt]; omega) (by simp [alt]; omega)).2
    rw [show t + 1 + 1 = t + 2 from rfl, per _ _ (fun t => by simp only [e])
      (fun t => by simp only [e])] at a2
    rw [show (alt t).2 = false by simp [alt, ht], show (alt t).1 = true by simp [alt, ht],
      dt, df]
    exact ⟨a1, a2⟩
  · have a1 := (k1 t (by simp [alt, ht]) (by simp [alt, ht])
      (by simp [alt]; omega) (by simp [alt]; omega)).1
    have a2 := (k0 (t + 1) (by simp [alt]; omega) (by simp [alt]; omega)
      (by simp [alt]; omega) (by simp [alt]; omega)).2
    rw [show t + 1 + 1 = t + 2 from rfl, per _ _ (fun t => by simp only [e])
      (fun t => by simp only [e])] at a2
    rw [show (alt t).2 = true by simp [alt, ht], show (alt t).1 = false by simp [alt, ht],
      dt, df]
    exact ⟨a2, a1⟩

/-- The left end of that range is a discount factor. -/
lemma alt_discount (hs : 2 * G.P < G.T + G.S) :
    0 < (G.P - G.S) / (G.T - G.P) ∧ (G.P - G.S) / (G.T - G.P) < 1 := by
  have h1 := G.hTR
  have h2 := G.hRP
  have h3 := G.hPS
  have hTP : 0 < G.T - G.P := by linarith
  exact ⟨div_pos (by linarith) hTP, (div_lt_one hTP).2 (by linarith)⟩

/-- **Universality of the `CC` indicator.** -/
theorem cc_universal_iff (G : Stage) :
    (∀ d : ℝ, 0 < d → d < 1 → ∀ ω, Admissible₄ G d ω →
      Sustainable G d (enc (ccInd ω)) ∧ ∃ t, ccInd ω t = true) ↔ G.T + G.S ≤ 2 * G.P := by
  constructor
  · intro h1
    by_contra hs
    obtain ⟨hd0, hd1⟩ := alt_discount (not_le.1 hs)
    have h2 := alt_admissible le_rfl hd1
    obtain ⟨-, t, ht⟩ := h1 _ hd0 hd1 alt h2
    simp only [ccInd, alt, Bool.and_eq_true, decide_eq_true_eq] at ht
    omega
  · intro hs d hd0 hd1 ω h
    obtain ⟨h1, h2⟩ := cc_admissible hs hd0.le hd1 h
    exact ⟨(sustainable_enc_iff hd0.le hd1 _).2 h1, h2⟩

/-! ### Averages -/

lemma avg_mono {c c' : ℕ → ℝ} (h : ∀ t, c t ≤ c' t) (N : ℕ) : avg c N ≤ avg c' N :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => h t) (Nat.cast_nonneg N)

lemma low_mono {c c' : ℕ → ℝ} (h : ∀ t, c t ≤ c' t) (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c' t ≤ 1) :
    liminf (avg c) atTop ≤ liminf (avg c') atTop :=
  liminf_le_liminf (Eventually.of_forall fun N => avg_mono h N) (isBdd_ge h0) (isCobdd_ge h1)

lemma cc_le_cost (ω : ℕ → Profile) (t : ℕ) : freq (ccInd ω) t ≤ cost ω t := by
  unfold freq cost ccInd
  cases (ω t).1 <;> cases (ω t).2 <;> norm_num

lemma cost_le_one (ω : ℕ → Profile) (t : ℕ) : cost ω t ≤ 1 := by
  unfold cost
  cases (ω t).1 <;> cases (ω t).2 <;> norm_num

lemma cost_nonneg (ω : ℕ → Profile) (t : ℕ) : 0 ≤ cost ω t := by unfold cost; positivity

lemma cost_gap {t : ℕ} (h : ω t ≠ enc (ccInd ω) t) : 1 / 2 ≤ cost ω t - freq (ccInd ω) t := by
  unfold freq cost
  unfold enc at h
  unfold ccInd at h ⊢
  rcases h1 : ω t with ⟨a, b⟩
  rw [h1] at h
  cases a <;> cases b <;> simp at h ⊢

lemma cost_enc (x : ℕ → Bool) : cost (enc x) = freq x := by
  funext t
  unfold cost freq enc
  push_cast; ring

lemma lowCost_enc (x : ℕ → Bool) : lowCost (enc x) = lowFreq x := by
  unfold lowCost lowFreq; rw [cost_enc]

lemma lowFreq_cc_le (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) (h : Admissible₄ G d ω) :
    f d G.gain ≤ lowFreq (ccInd ω) := by
  have hg := gain_pos G
  obtain ⟨h0, h1, hL, -⟩ := f_spec hg hd
  exact le_lowFreq (Dom_pos hg hd) hd.2 h0 h1 hL (cc_admissible hs (Dom_pos hg hd).le hd.2 h)

lemma f_le_lowCost (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) (h : Admissible₄ G d ω) :
    f d G.gain ≤ lowCost ω :=
  (lowFreq_cc_le hs hd h).trans (low_mono (cc_le_cost ω) (freq_nonneg _) (cost_le_one ω))

/-- The floor schedule attains the minimum. -/
lemma floor_min (hd : d ∈ Dom G.gain) :
    Admissible₄ G d (enc (floorWord (f d G.gain))) ∧
      lowFreq (floorWord (f d G.gain)) = f d G.gain := by
  have hg := gain_pos G
  obtain ⟨h0, h1, -, hU⟩ := f_spec hg hd
  exact ⟨(enc_admissible (Dom_pos hg hd).le hd.2).2
    (floorWord_admissible (Dom_pos hg hd) hd.2 h0 h1 hU), lowFreq_floorWord h0 h1⟩

/-- **The least pair of individual lower frequencies.** -/
theorem isLeast_pair (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    IsLeast ((fun ω => (lowFreq₁ ω, lowFreq₂ ω)) '' {ω | Admissible₄ G d ω})
      (f d G.gain, f d G.gain) := by
  obtain ⟨h1, h2⟩ := floor_min hd
  refine ⟨⟨_, h1, Prod.ext h2 h2⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  have h3 := lowFreq_cc_le hs hd hω
  refine ⟨h3.trans (low_mono (fun t => ?_) (freq_nonneg _) (freq_le_one _)),
    h3.trans (low_mono (fun t => ?_) (freq_nonneg _) (freq_le_one _))⟩
  · simp only [freq, ccInd]
    rcases ω t with ⟨a, b⟩
    cases a <;> cases b <;> norm_num
  · simp only [freq, ccInd]
    rcases ω t with ⟨a, b⟩
    cases a <;> cases b <;> norm_num

/-- **The least lower average cost.** -/
theorem isLeast_cost (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    IsLeast (lowCost '' {ω | Admissible₄ G d ω}) (f d G.gain) := by
  obtain ⟨h1, h2⟩ := floor_min hd
  refine ⟨⟨_, h1, (lowCost_enc _).trans h2⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact f_le_lowCost hs hd hω

lemma mem_costMinimizers_iff (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    ω ∈ costMinimizers G d ↔ Admissible₄ G d ω ∧ lowCost ω = f d G.gain := by
  obtain ⟨h1, h2⟩ := floor_min hd
  refine and_congr_right fun h => ⟨fun h3 => le_antisymm ?_ (f_le_lowCost hs hd h),
    fun h3 ω' h' => h3.le.trans (f_le_lowCost hs hd h')⟩
  exact (h3 _ h1).trans (((lowCost_enc _).trans h2).le)

lemma enc_mem_iff (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) {x : ℕ → Bool} :
    enc x ∈ costMinimizers G d ↔ x ∈ minimizers d G.gain := by
  rw [mem_costMinimizers_iff hs hd, enc_admissible (Dom_pos (gain_pos G) hd).le hd.2, lowCost_enc]
  rfl

lemma enc_mem₀_iff (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) {x : ℕ → Bool} :
    enc x ∈ costMinimizers₀ G d ↔ x ∈ minimizers₀ d G.gain := by
  unfold costMinimizers₀ minimizers₀
  rw [mem_ofPred_eq, mem_ofPred_eq, enc_mem_iff hs hd, cost_enc]

/-- Along a subsequence of blocks the cost and the `CC` count are both near `f`. -/
lemma frequently_single (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain)
    (h : ω ∈ costMinimizers G d) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ K : ℕ in atTop, ∑ i ∈ Finset.range (K * n), cost ω i ≤ (f d G.gain + δ) * (K * n : ℕ) ∧
      ∑ i ∈ Finset.range (K * n), (cost ω i - freq (ccInd ω) i) ≤ 2 * δ * (K * n : ℕ) := by
  obtain ⟨h1, h2⟩ := (mem_costMinimizers_iff hs hd).1 h
  have h3 := frequently_block (cost_nonneg ω) (cost_le_one ω) (f_spec (gain_pos G) hd).1 h2.le hn hδ
  have h4 : f d G.gain - δ < liminf (avg (freq (ccInd ω))) atTop :=
    lt_of_lt_of_le (by linarith) (lowFreq_cc_le hs hd h1)
  have h5 := (tendsto_mul_q hn).eventually
    (eventually_lt_of_lt_liminf h4 (isBdd_ge (freq_nonneg _)))
  refine (h3.and_eventually (h5.and (eventually_gt_atTop 0))).mono fun K ⟨h6, h7, hK⟩ => ⟨h6, ?_⟩
  have hN : (0 : ℝ) < (K * n : ℕ) := by exact_mod_cast Nat.mul_pos hK hn
  unfold avg at h7
  rw [lt_div_iff₀ hN] at h7
  rw [Finset.sum_sub_distrib]
  linarith

/-! ### Periodic minimizers -/

/-- Blocks containing a single cooperator are paid for by the cost gap. -/
lemma block_gap (ω : ℕ → Profile) (n K : ℕ)
    (h : ∃ i < n, ω (K * n + i) ≠ enc (ccInd ω) (K * n + i)) :
    1 / 2 ≤ ∑ i ∈ Finset.range n, (cost ω (K * n + i) - freq (ccInd ω) (K * n + i)) := by
  obtain ⟨i, hi, h1⟩ := h
  exact (cost_gap h1).trans (Finset.single_le_sum
    (f := fun i => cost ω (K * n + i) - freq (ccInd ω) (K * n + i))
    (fun j _ => sub_nonneg.2 (cc_le_cost ω _)) (Finset.mem_range.2 hi))

/-- **Periodic cost minimizers are binary.** -/
theorem periodic_costMinimizers (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) (hn : 0 < n)
    (hper : ∀ t, ω (t + n) = ω t) :
    ω ∈ costMinimizers G d ↔ ∃ x ∈ minimizers d G.gain, (∀ t, x (t + n) = x t) ∧ ω = enc x := by
  constructor
  · intro h
    have hb : ω = enc (ccInd ω) := by
      by_contra hcon
      obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hcon
      have hp : ∀ K t, ω (K * n + t) = ω t := fun K t => by
        induction K with
        | zero => simp
        | succ K ih => rw [show (K + 1) * n + t = K * n + t + n by ring, hper, ih]
      have hsum : ∀ K : ℕ, (K : ℝ) / 2 ≤
          ∑ i ∈ Finset.range (K * n), (cost ω i - freq (ccInd ω) i) := fun K => by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Nat.succ_mul, Finset.sum_range_add]
          have := block_gap ω n K ⟨t₀ % n, Nat.mod_lt _ hn, by
            have e1 : ω (K * n + t₀ % n) = ω t₀ := by
              rw [hp K, ← hp (t₀ / n) (t₀ % n), mul_comm, Nat.div_add_mod]
            simp only [enc, ccInd, e1] at ht₀ ⊢
            exact ht₀⟩
          push_cast; linarith
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨K, ⟨-, h2⟩, hK⟩ := ((frequently_single hs hd h hn (δ := 1 / (8 * n))
        (by positivity)).and_eventually (eventually_gt_atTop 0)).exists
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h3 := (hsum K).trans h2
      push_cast at h3
      have h4 : 2 * (1 / (8 * (n : ℝ))) * (K * n) = K / 4 := by field_simp; norm_num
      rw [h4] at h3
      linarith
    refine ⟨ccInd ω, ?_, fun t => by simp only [ccInd, hper], hb⟩
    rw [hb] at h
    exact (enc_mem_iff hs hd).1 h
  · rintro ⟨x, hx, -, rfl⟩
    exact (enc_mem_iff hs hd).2 hx

/-! ### Dimension -/

/-- A constant below all fragment rates is at most `h`. -/
lemma rate_le (hg : 0 < g) (hd : d ∈ Dom g) {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ((FragF d g (f d g) n).card : ℝ) ≤ M →
      c ≤ Real.log M / n) : c ≤ h d g := by
  have hd0 := Dom_pos hg hd
  have hd1 := hd.2
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  have rat : ∀ p q : ℕ, 0 < p → p ≤ q → p.Coprime q → f d g = (p : ℝ) / q → c ≤ h d g := by
    intro p q hp hpq hco hf
    have hq := hp.trans_le hpq
    obtain ⟨H, hqH, hH⟩ := exists_H' hd0 hd1 q
    have h1 := (h_limit hg hd hp hpq hco hf).add
      (((tendsto_log_C q H).comp (tendsto_mul_q hq)).const_mul 2)
    rw [mul_zero, add_zero] at h1
    refine ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun m hm => ?_)
    have hn : 0 < m * q := Nat.mul_pos hm hq
    obtain ⟨h2, -, -, -⟩ := log_bounds hg hd hp hpq hco hf hH hqH (dvd_mul_left q m) hn
    rw [hf] at ha0 ha1 hL hU
    have h3 := card_FragF_le (n := m * q) (g := g) hd0 hd1 hp hpq hco hH hqH hL hU
      (dvd_mul_left q m) hn
    have hA := A_pos (n := m * q) (g := g) hd0 hd1 hp hpq hU (dvd_mul_left q m)
    have hC := C_pos (q := q) (H := H) (n := m * q)
    have hP : 0 < P d g (m * q) := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h2; omega
    have h4 := h3.trans (Nat.mul_le_mul_left _ h2)
    rw [← hf] at h4
    have h5 := hc _ hn ((C q H (m * q) * (C q H (m * q) * P d g (m * q)) : ℕ) : ℝ)
      (by exact_mod_cast Nat.mul_pos hC (Nat.mul_pos hC hP)) (by exact_mod_cast h4)
    refine h5.trans (le_of_eq ?_)
    have hC' : (C q H (m * q) : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    have hP' : (P d g (m * q) : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    simp only [Function.comp]
    push_cast
    rw [Real.log_mul hC' (mul_ne_zero hC' hP'), Real.log_mul hC' hP']
    ring
  rcases slope_cases ha0 ha1 with hi | hi | ⟨p, q, hp, hpq, hco, hf⟩
  · refine le_trans ?_ h_nonneg
    obtain ⟨H, -, hH⟩ := exists_H' hd0 hd1 0
    refine ge_of_tendsto (tendsto_log_lin 1 (Real.log (2 ^ H)))
      ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have h2 := card_FragF_irr (n := n) hd0 hd1 ha0 ha1 hi hH hL
    have h1 : ((FragF d g (f d g) n).card : ℝ) ≤ ((n : ℝ) + 2) * 2 ^ H := by
      have h3 : ((FragF d g (f d g) n).card : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ H := by exact_mod_cast h2
      exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine (hc n hn _ (one_le_mul_of_one_le_of_one_le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) (one_le_pow₀ one_le_two)) h1).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), one_mul]
  · exact rat 1 1 one_pos le_rfl (Nat.coprime_one_right 1) (by simpa using hi)
  · exact rat p q hp hpq.le hco hf

lemma bad_enc_le {F : Finset (Fin n → Bool)} (ω : ℕ → Profile) (K : ℕ) :
    (bad (F.image fun w i => ((w i, w i) : Profile)) ω K : ℝ) ≤ bad F (ccInd ω) K +
      2 * ∑ i ∈ Finset.range (K * n), (cost ω i - freq (ccInd ω) i) := by
  induction K with
  | zero =>
    have := bad_le_self (G := F.image fun w i => ((w i, w i) : Profile)) (y := ω) 0
    have : bad (F.image fun w i => ((w i, w i) : Profile)) ω 0 = 0 := by omega
    rw [this]; simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have h0 : 0 ≤ ∑ i ∈ Finset.range n, (cost ω (K * n + i) - freq (ccInd ω) (K * n + i)) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.2 (cc_le_cost ω _)
    have hle : (bad (F.image fun w i => ((w i, w i) : Profile)) ω (K + 1) : ℝ) ≤
        bad (F.image fun w i => ((w i, w i) : Profile)) ω K + 1 := by
      by_cases hb : blk n ω K ∈ F.image fun w i => ((w i, w i) : Profile)
      · rw [(bad_succ K).1 hb]; linarith
      · rw [(bad_succ K).2 hb]; push_cast; linarith
    have hmono : (bad F (ccInd ω) K : ℝ) ≤ bad F (ccInd ω) (K + 1) := by
      by_cases hb : blk n (ccInd ω) K ∈ F
      · rw [(bad_succ K).1 hb]
      · rw [(bad_succ K).2 hb]; push_cast; linarith
    by_cases hsing : ∃ i < n, ω (K * n + i) ≠ enc (ccInd ω) (K * n + i)
    · have := block_gap ω n K hsing
      linarith
    · push Not at hsing
      by_cases hb : blk n (ccInd ω) K ∈ F
      · have h1 : blk n ω K ∈ F.image fun w i => ((w i, w i) : Profile) :=
          Finset.mem_image.2 ⟨_, hb, funext fun i => (hsing i i.2).symm⟩
        rw [(bad_succ K).1 h1]
        linarith
      · rw [(bad_succ K).2 hb]
        push_cast; linarith

lemma pathDim_cost_le (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    pathDim (costMinimizers G d) ≤ pathDim (minimizers d G.gain) := by
  have hg := gain_pos G
  have hd0 := Dom_pos hg hd
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : Real.log 2 * (pathDim (costMinimizers G d)).toReal ≤ h d G.gain := by
    refine rate_le hg hd fun n hn M hM hF => ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := pathDim_le hn (S := costMinimizers G d)
      ((FragF d G.gain (f d G.gain) n).image fun w i => ((w i, w i) : Profile)) hM
      (le_trans (by exact_mod_cast Finset.card_image_le) hF) fun ω hω η hη => by
        obtain ⟨δ, hδ, h1⟩ := bad_small hd0 hd.2 ha0 ha1 hL hn (half_pos hη)
        obtain ⟨K₀, h2⟩ := h1 _ (cc_admissible hs hd0.le hd.2 hω.1)
        have hδ' : 0 < min δ (η / (8 * n)) := lt_min hδ (by positivity)
        refine ((frequently_single hs hd hω hn hδ').and_eventually
          (eventually_ge_atTop K₀)).mono fun K ⟨⟨h3, h4⟩, hK⟩ => ?_
        have hN : (0 : ℝ) ≤ (K * n : ℕ) := Nat.cast_nonneg _
        have h5 := h2 K hK (((Finset.sum_le_sum fun i _ => cc_le_cost ω i).trans h3).trans
          (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (η / (8 * n))]) hN))
        have h6 : 2 * min δ (η / (8 * n)) * (K * n : ℕ) ≤ η / 4 * K := by
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (min_le_right δ (η / (8 * n))) two_pos.le) hN).trans (le_of_eq ?_)
          push_cast; field_simp; ring
        refine (bad_enc_le ω K).trans ?_
        linarith
    have h2 : (pathDim (costMinimizers G d)).toReal ≤ Real.log M / (n * Real.log 2) :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (Real.log_nonneg hM) (by positivity)) h1
    refine (mul_le_mul_of_nonneg_left h2 hl.le).trans (le_of_eq ?_)
    field_simp
  exact (ENNReal.toReal_le_toReal (pathDim_ne_top _) (pathDim_ne_top _)).1
    (le_of_mul_le_mul_left key hl)

/-- **The dimension with four outcomes.** -/
theorem dim_costMinimizers (hs : G.T + G.S ≤ 2 * G.P) (hd : d ∈ Dom G.gain) :
    pathDim (costMinimizers G d) = ENNReal.ofReal (h d G.gain / Real.log 2) ∧
      pathDim (costMinimizers₀ G d) = ENNReal.ofReal (h d G.gain / Real.log 2) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : ENNReal.ofReal (h d G.gain / Real.log 2) = pathDim (minimizers d G.gain) := by
    rw [h, mul_div_cancel_left₀ _ hl, ENNReal.ofReal_toReal (pathDim_ne_top _)]
  have h1 : pathDim (minimizers d G.gain) ≤ pathDim (costMinimizers₀ G d) := by
    rw [← dim_minimizers₀ (gain_pos G) hd,
      ← pathDim_image (e := fun b : Bool => ((b, b) : Profile)) (fun a b hab => (Prod.ext_iff.1 hab).1)]
    refine pathDim_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (enc_mem₀_iff hs hd).2 hx
  have h2 : pathDim (costMinimizers₀ G d) ≤ pathDim (costMinimizers G d) :=
    pathDim_mono fun _ h => h.1
  have h3 := pathDim_cost_le hs hd
  rw [e]
  exact ⟨le_antisymm h3 (h1.trans h2), le_antisymm (h2.trans h3) h1⟩

end SparseCooperationStaircase

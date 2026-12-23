/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Slope

/-!
# The least cooperation frequency

The lower bound for lower frequencies, the floor word, and the identification
of `f d g` with the slope `a` satisfying `L a d ≤ g ≤ U a d`.
-/

@[expose] public section

open Filter Topology

namespace SparseCooperationStaircase

variable {d a g u v : ℝ} {x : ℕ → Bool}

lemma Dom_iff (hg : 0 < g) : d ∈ Dom g ↔ d < 1 ∧ g ≤ d / (1 - d) := by
  unfold Dom
  rw [Set.mem_Ico, and_comm]
  refine and_congr_right fun h1 => ?_
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

lemma Dom_pos (hg : 0 < g) (hd : d ∈ Dom g) : 0 < d :=
  (div_pos hg (by linarith)).trans_le hd.1

lemma Dom_lt (hd : d ∈ Dom g) : d < 1 := hd.2

lemma exists_slope (hg : 0 < g) (hd : d ∈ Dom g) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ L a d ≤ g ∧ g ≤ U a d := by
  have hd0 := Dom_pos hg hd
  obtain ⟨hd1, hU⟩ := (Dom_iff hg).1 hd
  let S : Set ℝ := {u | 0 < u ∧ u ≤ 1 ∧ g ≤ U u d}
  have h1 : (1 : ℝ) ∈ S := ⟨one_pos, le_rfl, by rwa [U_one hd0.le hd1]⟩
  obtain ⟨v, hv0, hv1, hv⟩ := exists_U_lt hd0.le hd1 hg
  have hb : ∀ u ∈ S, v ≤ u := fun u hu => by
    by_contra hc
    exact absurd (hu.2.2.trans (U_mono hd0 hd1 hu.1 (not_le.1 hc).le hv1)) (not_le.2 hv)
  have hbdd : BddBelow S := ⟨v, hb⟩
  have ha0 : 0 < sInf S := hv0.trans_le (le_csInf ⟨1, h1⟩ hb)
  have ha1 : sInf S ≤ 1 := csInf_le hbdd h1
  refine ⟨sInf S, ha0, ha1, ?_, ?_⟩
  · refine le_of_tendsto (tendsto_L hd0.le hd1 ha0 ha1) ?_
    filter_upwards [Ioo_mem_nhdsLT ha0] with u hu
    by_contra hc
    exact absurd (csInf_le hbdd (show u ∈ S from
      ⟨hu.1, hu.2.le.trans ha1, (not_le.1 hc).le⟩)) (not_le.2 hu.2)
  · rcases ha1.eq_or_lt with h | h
    · rw [h]; exact h1.2.2
    · refine ge_of_tendsto (tendsto_U_right hd0.le hd1 ha0 h) ?_
      filter_upwards [Ioo_mem_nhdsGT h] with u hu
      obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ hu.1
      exact hs.2.2.trans (U_mono hd0 hd1 hs.1 hsu.le hu.2.le)

/-! ### Averages -/

lemma freq_nonneg (x : ℕ → Bool) (t : ℕ) : 0 ≤ freq x t := Nat.cast_nonneg _

lemma freq_le_one (x : ℕ → Bool) (t : ℕ) : freq x t ≤ 1 := by
  unfold freq; exact_mod_cast toNat_le_one _

lemma avg_nonneg {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (N : ℕ) : 0 ≤ avg c N :=
  div_nonneg (Finset.sum_nonneg fun t _ => hc t) (Nat.cast_nonneg _)

lemma avg_le_one {c : ℕ → ℝ} (hc : ∀ t, c t ≤ 1) (N : ℕ) : avg c N ≤ 1 := by
  unfold avg
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc _ ≤ ∑ t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun t _ => hc t
    _ = N := by simp

lemma isBdd_ge {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) :
    IsBoundedUnder (· ≥ ·) atTop (avg c) :=
  isBoundedUnder_of ⟨0, fun N => avg_nonneg hc N⟩

lemma isCobdd_ge {c : ℕ → ℝ} (hc : ∀ t, c t ≤ 1) :
    IsCoboundedUnder (· ≥ ·) atTop (avg c) :=
  (isBoundedUnder_of ⟨1, fun N => avg_le_one hc N⟩ :
    IsBoundedUnder (· ≤ ·) atTop (avg c)).isCoboundedUnder_ge

/-- A linear lower bound on partial sums bounds the lower average. -/
lemma le_liminf_avg {c : ℕ → ℝ} (h1 : ∀ t, c t ≤ 1) {K : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, v * N - K ≤ ∑ t ∈ Finset.range N, c t) :
    v ≤ liminf (avg c) atTop := by
  refine le_of_forall_sub_le fun e he => ?_
  have ht : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  refine le_liminf_of_le (isCobdd_ge h1) ?_
  filter_upwards [h, ht.eventually_lt_const he, eventually_gt_atTop 0] with N hN h2 h3
  have h3' : (0 : ℝ) < N := by exact_mod_cast h3
  unfold avg
  rw [le_div_iff₀ h3']
  rw [div_lt_iff₀ h3'] at h2
  linarith

lemma frequently_avg_lt {c : ℕ → ℝ} (h1 : ∀ t, c t ≤ 1) {b : ℝ}
    (h : liminf (avg c) atTop < b) : ∃ᶠ N in atTop, avg c N < b :=
  frequently_lt_of_liminf_lt (isCobdd_ge h1) h

lemma sum_freq_split (x : ℕ → Bool) (t l : ℕ) :
    ∑ i ∈ Finset.range (t + 1 + l), freq x i =
      ∑ i ∈ Finset.range (t + 1), freq x i + cnt x t l := by
  rw [Finset.sum_range_add, cnt]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [freq, show t + 1 + i = t + (i + 1) by ring]

/-! ### The lower bound -/

/-- After a one with tail at least `g > U v d`, the slope `v` is exceeded
within a bounded time, and the first such crossing ends at a one. -/
lemma exists_crossing (hd0 : 0 < d) (hd1 : d < 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hU : U v d < g) :
    ∃ m : ℕ, ∀ (x : ℕ → Bool) (t : ℕ), g ≤ V d x t →
      ∃ j, 1 ≤ j ∧ j ≤ m ∧ (j : ℝ) * v < cnt x t j ∧ x (t + j) = true := by
  have ht : Tendsto (fun n : ℕ => d ^ n * (1 / (1 - d))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd1).mul_const (1 / (1 - d))
  obtain ⟨m, hm⟩ := (((tendsto_add_atTop_iff_nat 1).2 ht).eventually_lt_const
    (sub_pos.2 hU)).exists
  refine ⟨m, fun x t hV => ?_⟩
  have hex : ∃ j, j ≤ m ∧ fl v j < cnt x t j := by
    by_contra hc
    push Not at hc
    have h := Phi_lower (e := fun j => (fl v j : ℝ) - cnt x t j) (K := 2) (l := m + 1)
      (j₀ := 0) hd0.le hd1 (fun j => by
        have h1 := abs_fl hv0.le hv1 j
        have h2 := abs_cnt (x := x) (t := t) j
        exact (abs_sub _ _).trans (by linarith)) (fun j hj => by
        have := hc j (by omega)
        have : (cnt x t j : ℝ) ≤ fl v j := by exact_mod_cast this
        linarith) (fun i => by
        have h1 := hc m le_rfl
        have h2 := cnt_add_le (x := x) (t := t) m (i + 1)
        have h3 := fl_mono hv0.le (show m ≤ i + (m + 1) by omega)
        rw [show m + (i + 1) = i + (m + 1) by ring] at h2
        have : cnt x t (i + (m + 1)) ≤ fl v (i + (m + 1)) + (i + 1) := by omega
        have : (cnt x t (i + (m + 1)) : ℝ) ≤ fl v (i + (m + 1)) + ((i : ℝ) + 1) := by
          exact_mod_cast this
        linarith) (Nat.succ_pos m)
    rw [Phi_sub hd0.le hd1 (abs_fl hv0.le hv1) abs_cnt, ← U_eq_Phi hd0.le hd1 hv0 hv1,
      ← V_eq_Phi hd0.le hd1] at h
    simp only [fl_zero, cnt_zero, Nat.cast_zero, sub_self, mul_zero, zero_sub] at h
    rw [mul_one_div] at hm
    linarith
  classical
  have hj := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ¬(i ≤ m ∧ fl v i < cnt x t i) := fun i hi =>
    Nat.find_min hex hi
  generalize Nat.find hex = j at hj hmin
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp at hj
    · exact h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  refine ⟨i + 1, hj1, hj.1, ?_, ?_⟩
  · by_contra hc
    exact absurd ((le_fl_iff hv0.le).2 (not_lt.1 hc)) (not_le.2 hj.2)
  · by_contra hc
    simp only [Bool.not_eq_true] at hc
    have h1 := hmin i (Nat.lt_succ_self i)
    have h2 := hj.2
    rw [cnt_succ, hc] at h2
    have h3 := fl_mono hv0.le (Nat.le_succ i)
    simp only [Bool.toNat_false, Nat.succ_eq_add_one] at h2 h3
    exact h1 ⟨by omega, by omega⟩

lemma cnt_lower (hd0 : 0 < d) (hd1 : d < 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hU : U v d < g) :
    ∃ m : ℕ, ∀ x : ℕ → Bool, Passes d g x → ∀ l t, x t = true →
      v * l - m ≤ cnt x t l := by
  obtain ⟨m, hm⟩ := exists_crossing hd0 hd1 hv0 hv1 hU
  refine ⟨m, fun x hx l => ?_⟩
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro t ht
    have hc0 : (0 : ℝ) ≤ cnt x t l := Nat.cast_nonneg _
    rcases lt_or_ge l m with hl | hl
    · have : (l : ℝ) ≤ m := by exact_mod_cast hl.le
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨j, hj1, hjm, hj, hxj⟩ := hm x t (hx t ht)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hjm.trans hl)
      have := ih k (by omega) (t + j) hxj
      rw [cnt_add]; push_cast
      nlinarith

lemma le_lowFreq (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hL : L a d ≤ g) (hx : Admissible d g x) : a ≤ lowFreq x := by
  refine le_of_forall_lt fun v' hv' => ?_
  obtain ⟨v, hv, hva⟩ := exists_between (max_lt hv' ha0)
  have hv0 : 0 < v := (le_max_right _ _).trans_lt hv
  refine lt_of_lt_of_le ((le_max_left _ _).trans_lt hv) ?_
  have hv1 := hva.le.trans ha1
  obtain ⟨m, hm⟩ := cnt_lower hd0 hd1 hv0 hv1 ((U_lt_L hd0 hd1 hv0 hva ha1).trans_le hL)
  obtain ⟨t, ht⟩ := hx.2
  refine le_liminf_avg (K := (m : ℝ) + (t + 1)) (freq_le_one x) ?_
  filter_upwards [eventually_ge_atTop (t + 1)] with N hN
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sum_freq_split]
  have h1 := hm x hx.1 l t ht
  have h2 : 0 ≤ ∑ i ∈ Finset.range (t + 1), freq x i :=
    Finset.sum_nonneg fun i _ => freq_nonneg x i
  push_cast
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  nlinarith

/-! ### The floor word -/

lemma floorWord_zero (ha0 : 0 < a) (ha1 : a ≤ 1) : floorWord a 0 = true := by
  have : ⌊-a⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  simp [floorWord, this]

lemma cnt_floorWord (ha0 : 0 < a) (ha1 : a ≤ 1) (t j : ℕ) :
    (cnt (floorWord a) t j : ℤ) = ⌊((t + j : ℕ) : ℝ) * a⌋ - ⌊(t : ℝ) * a⌋ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cnt_succ]; push_cast at ih ⊢
    rw [ih]
    have e : (((t : ℝ) + ((j : ℝ) + 1)) - 1) * a = ((t : ℝ) + j) * a := by ring
    have h1 : ⌊((t : ℝ) + j) * a⌋ ≤ ⌊((t : ℝ) + ((j : ℝ) + 1)) * a⌋ :=
      Int.floor_mono (by nlinarith)
    have h2 : ⌊((t : ℝ) + ((j : ℝ) + 1)) * a⌋ ≤ ⌊((t : ℝ) + j) * a⌋ + 1 := by
      rw [← Int.floor_add_one]; exact Int.floor_mono (by nlinarith)
    unfold floorWord
    push_cast
    rw [e]
    by_cases h : ⌊((t : ℝ) + ((j : ℝ) + 1)) * a⌋ - ⌊((t : ℝ) + j) * a⌋ = 1
    · simp only [h, decide_true, Bool.toNat_true]; push_cast; linarith
    · simp only [h, decide_false, Bool.toNat_false]; push_cast; omega

lemma fl_le_cnt_floorWord (ha0 : 0 < a) (ha1 : a ≤ 1) (t j : ℕ) :
    fl a j ≤ cnt (floorWord a) t j := by
  have h := cnt_floorWord ha0 ha1 t j
  have h1 : (fl a j : ℤ) + ⌊(t : ℝ) * a⌋ ≤ ⌊((t + j : ℕ) : ℝ) * a⌋ := by
    rw [Int.le_floor]; push_cast
    have := fl_le ha0.le j
    have := Int.floor_le ((t : ℝ) * a)
    nlinarith
  omega

lemma cnt_floorWord_zero (ha0 : 0 < a) (ha1 : a ≤ 1) (j : ℕ) :
    cnt (floorWord a) 0 j = fl a j := by
  refine le_antisymm ((le_fl_iff ha0.le).2 ?_) (fl_le_cnt_floorWord ha0 ha1 0 j)
  have h := cnt_floorWord ha0 ha1 0 j
  have h2 := Int.floor_le (((0 + j : ℕ) : ℝ) * a)
  simp only [Nat.cast_zero, zero_mul, Int.floor_zero, sub_zero] at h
  rw [← h] at h2
  push_cast at h2
  linarith

lemma U_le_V_floorWord (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (t : ℕ) :
    U a d ≤ V d (floorWord a) t := by
  rw [U_eq_Phi hd0.le hd1 ha0 ha1, V_eq_Phi hd0.le hd1]
  exact Phi_mono hd0.le hd1 (abs_fl ha0.le ha1) abs_cnt fun j => by
    exact_mod_cast fl_le_cnt_floorWord ha0 ha1 t j

lemma floorWord_admissible (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hU : g ≤ U a d) : Admissible d g (floorWord a) :=
  ⟨fun t _ => hU.trans (U_le_V_floorWord hd0 hd1 ha0 ha1 t), 0, floorWord_zero ha0 ha1⟩

/-- Bounded discrepancy gives a limiting average. -/
lemma tendsto_avg_of_bdd {c : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, |∑ t ∈ Finset.range N, c t - a * N| ≤ K) :
    Tendsto (avg c) atTop (𝓝 a) := by
  have ht : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg) ?_ ht
  filter_upwards [h, eventually_gt_atTop 0] with N hN h3
  have h3' : (0 : ℝ) < N := by exact_mod_cast h3
  have e : |avg c N - a| * N = |∑ t ∈ Finset.range N, c t - a * N| := by
    rw [← abs_of_pos h3', ← abs_mul, abs_of_pos h3']
    congr 1; unfold avg; field_simp
  rwa [Real.dist_eq, le_div_iff₀ h3', e]

lemma tendsto_floorWord (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (avg (freq (floorWord a))) atTop (𝓝 a) := by
  refine tendsto_avg_of_bdd (K := 2) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hN
  have := sum_freq_split (floorWord a) 0 l
  rw [zero_add] at this
  rw [this, cnt_floorWord_zero ha0 ha1]
  simp only [Finset.sum_range_one, freq, floorWord_zero ha0 ha1, Bool.toNat_true, Nat.cast_one]
  have h1 := fl_le ha0.le l
  have h2 := lt_fl a l
  rw [abs_le]; push_cast; constructor <;> nlinarith

lemma lowFreq_floorWord (ha0 : 0 < a) (ha1 : a ≤ 1) : lowFreq (floorWord a) = a :=
  (tendsto_floorWord ha0 ha1).liminf_eq

/-! ### Identification of `f` -/

lemma f_eq (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hL : L a d ≤ g) (hU : g ≤ U a d) : f d g = a := by
  refine IsLeast.csInf_eq ⟨⟨_, floorWord_admissible hd0 hd1 ha0 ha1 hU,
    lowFreq_floorWord ha0 ha1⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact le_lowFreq hd0 hd1 ha0 ha1 hL hx

lemma f_spec (hg : 0 < g) (hd : d ∈ Dom g) :
    0 < f d g ∧ f d g ≤ 1 ∧ L (f d g) d ≤ g ∧ g ≤ U (f d g) d := by
  obtain ⟨a, h0, h1, hL, hU⟩ := exists_slope hg hd
  rw [f_eq (Dom_pos hg hd) hd.2 h0 h1 hL hU]
  exact ⟨h0, h1, hL, hU⟩

theorem f_eq_iff (hg : 0 < g) (hd : d ∈ Dom g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    f d g = a ↔ L a d ≤ g ∧ g ≤ U a d := by
  constructor
  · rintro rfl; exact (f_spec hg hd).2.2
  · exact fun h => f_eq (Dom_pos hg hd) hd.2 ha0 ha1 h.1 h.2

/-- `f d g` is the least slope in `(0,1]` with `U ≥ g`. -/
theorem f_isLeast (hg : 0 < g) (hd : d ∈ Dom g) :
    IsLeast {a | 0 < a ∧ a ≤ 1 ∧ g ≤ U a d} (f d g) := by
  obtain ⟨h0, h1, hL, hU⟩ := f_spec hg hd
  refine ⟨⟨h0, h1, hU⟩, fun u hu => ?_⟩
  by_contra hc
  exact absurd (hu.2.2.trans_lt (U_lt_L (Dom_pos hg hd) hd.2 hu.1 (not_le.1 hc) h1))
    (not_lt.2 hL)

lemma f_le_iff (hg : 0 < g) (hd : d ∈ Dom g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    f d g ≤ a ↔ g ≤ U a d := by
  obtain ⟨h0, h1, -, hU⟩ := f_spec hg hd
  exact ⟨fun h => hU.trans (U_mono (Dom_pos hg hd) hd.2 h0 h ha1),
    fun h => (f_isLeast hg hd).2 ⟨ha0, ha1, h⟩⟩

lemma le_f_iff (hg : 0 < g) (hd : d ∈ Dom g) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a ≤ f d g ↔ L a d ≤ g := by
  obtain ⟨h0, h1, hL, hU⟩ := f_spec hg hd
  constructor
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [h]; exact hL
    · exact (L_le_U (Dom_pos hg hd).le hd.2 ha0 ha1).trans
        ((U_lt_L (Dom_pos hg hd) hd.2 ha0 h h1).le.trans hL)
  · intro h
    by_contra hc
    exact absurd (hU.trans_lt (U_lt_L (Dom_pos hg hd) hd.2 h0 (not_le.1 hc) ha1))
      (not_lt.2 h)

lemma mem_minimizers_iff (hg : 0 < g) (hd : d ∈ Dom g) :
    x ∈ minimizers d g ↔ Admissible d g x ∧ lowFreq x ≤ f d g := by
  obtain ⟨h0, h1, hL, hU⟩ := f_spec hg hd
  refine and_congr_right fun h => ⟨le_of_eq, fun h' => le_antisymm h' ?_⟩
  exact le_lowFreq (Dom_pos hg hd) hd.2 h0 h1 hL h

end SparseCooperationStaircase

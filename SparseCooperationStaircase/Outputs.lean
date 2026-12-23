/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Fragments

/-!
# Freely concatenable words

A string counted by `A n` is cut at its last defective return and continued by
the reference word. The outputs can be concatenated in any order, and at most
`C q H n` strings share an output.
-/

@[expose] public section

open Filter Topology Set

namespace SparseCooperationStaircase

variable {d g : ℝ} {X : ℕ → Bool} {n H p q : ℕ}

/-- The date `i` is a return to the target line. -/
def Ret (p q : ℕ) (X : ℕ → Bool) (i : ℕ) : Prop := cnt X 0 i * q = i * p

/-- A return `s ≤ n - q - H` followed by a deficit within the next `q` letters. -/
def Dfct (p q H n : ℕ) (X : ℕ → Bool) (s : ℕ) : Prop :=
  s + q + H ≤ n ∧ Ret p q X s ∧ ∃ j ≤ q, cnt X s j ≠ fl ((p : ℝ) / q) j

open Classical in
/-- The last date with `Dfct`, or `0` if there is none. -/
noncomputable def sel (p q H n : ℕ) (X : ℕ → Bool) : ℕ :=
  Nat.findGreatest (Dfct p q H n X) n

lemma sel_spec (X : ℕ → Bool) : sel p q H n X = 0 ∨ Dfct p q H n X (sel p q H n X) := by
  classical
  by_cases h : ∃ s ≤ n, Dfct p q H n X s
  · obtain ⟨s, h1, h2⟩ := h
    exact Or.inr (Nat.findGreatest_spec h1 h2)
  · left
    refine Nat.findGreatest_eq_zero_iff.2 fun s _ h2 h3 => h ⟨s, h2, h3⟩

lemma not_Dfct {s : ℕ} (h : sel p q H n X < s) : ¬ Dfct p q H n X s := fun hs => by
  classical
  exact Nat.findGreatest_is_greatest h (by have := hs.1; omega) hs

/-- The output word. -/
noncomputable def out (p q H : ℕ) (x : Fin n → Bool) : Fin n → Bool := fun i =>
  if (i : ℕ) + 1 ≤ sel p q H n (padOnes x) then x i else floorWord ((p : ℝ) / q) (i + 1)

lemma padOnes_out (x : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    padOnes (out p q H x) i = if i ≤ sel p q H n (padOnes x) then padOnes x i
      else floorWord ((p : ℝ) / q) i := by
  cases i with
  | zero => rw [ite_eq_left (Nat.zero_le _)]; rfl
  | succ i => simp only [padOnes, out]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]

lemma Ret.dvd (hq : 0 < q) (hc : p.Coprime q) {s : ℕ} (h : Ret p q X s) :
    ∃ k, s = q * k ∧ cnt X 0 s = p * k := by
  have h1 : q ∣ s * p := ⟨cnt X 0 s, by rw [← h, mul_comm]⟩
  obtain ⟨k, rfl⟩ := hc.symm.dvd_of_dvd_mul_right h1
  refine ⟨k, rfl, ?_⟩
  unfold Ret at h
  have : cnt X 0 (q * k) * q = (p * k) * q := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hq this

/-- Counts after a return stay below the floor counts. -/
lemma Ret.cnt_le (hq : 0 < q) (hc : p.Coprime q) {s j N : ℕ} (h : Ret p q X s)
    (hX : ∀ j ≤ N, cnt X 0 j ≤ fl ((p : ℝ) / q) j) (hj : s + j ≤ N) :
    cnt X s j ≤ fl ((p : ℝ) / q) j := by
  obtain ⟨k, hk, h1⟩ := h.dvd hq hc
  have h2 := hX _ hj
  rw [cnt_add, zero_add, h1, hk, add_comm (q * k) j, fl_add_mul hq] at h2
  rw [hk]; omega

lemma Ret.add (h : Ret p q X n) {j : ℕ} (hj : cnt X n j * q = j * p) : Ret p q X (n + j) := by
  unfold Ret at *
  rw [cnt_add, zero_add, add_mul, h, hj, add_mul]

lemma Ret.sub (h : Ret p q X n) {j : ℕ} (hj : Ret p q X (n + j)) : cnt X n j * q = j * p := by
  unfold Ret at *
  rw [cnt_add, zero_add, add_mul, h, add_mul] at hj
  omega

lemma Ret_zero : Ret p q X 0 := by simp [Ret]

lemma real_ret (hq : 0 < q) {t j : ℕ} :
    (cnt X t j : ℝ) = j * ((p : ℝ) / q) ↔ cnt X t j * q = j * p := by
  have : (q : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff this]
  exact_mod_cast Iff.rfl

lemma ASet_cnt {a : ℝ} {x : Fin n → Bool} (hx : x ∈ ASet a d g n) :
    ∀ j ≤ n, cnt (padOnes x) 0 j ≤ fl a j := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  · exact hx.1 j h hj

/-! ### The margin of one block -/

/-- The gain at a defective return. -/
noncomputable def kap (d : ℝ) (q H : ℕ) : ℝ := d ^ q * ((1 - d) - d ^ H / (1 - d))

lemma kap_pos (hd0 : 0 < d) (hd1 : d < 1) (hH : d ^ H < (1 - d) ^ 2) : 0 < kap d q H := by
  have h : 0 < 1 - d := sub_pos.2 hd1
  refine mul_pos (pow_pos hd0 _) (sub_pos.2 ?_)
  rw [div_lt_iff₀ h, ← sq]; exact hH

lemma block_tail (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hqn : q ∣ n) {x : Fin n → Bool}
    (hx : x ∈ ASet ((p : ℝ) / q) d g n) {Z : ℕ → Bool}
    (hZ : ∀ i ≤ n, Z i = padOnes (out p q H x) i) {t : ℕ} (ht : t < n) (hZt : Z t = true) :
    g + d ^ n * kap d q H ≤ V d Z t ∨
      U ((p : ℝ) / q) d - d ^ (n - t) * (U ((p : ℝ) / q) d - V d Z n) ≤ V d Z t := by
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  set s := sel p q H n (padOnes x) with hs
  have hZ' : ∀ i ≤ n, Z i = if i ≤ s then padOnes x i else floorWord ((p : ℝ) / q) i :=
    fun i hi => by rw [hZ i hi, padOnes_out x hi]
  rcases le_or_gt s t with h | h
  · right
    have h1 := ref_tail (X := Z) (t := t) (j := n - t) (v := V d Z n) hd0 hd1 hp hpq
      (fun i hi hin => by rw [hZ' i (by omega), ite_eq_right (by omega)])
      (by rwa [Nat.add_sub_cancel' ht.le]) (by rw [Nat.add_sub_cancel' ht.le])
    exact h1
  · left
    have hD : Dfct p q H n (padOnes x) s := by
      rcases sel_spec (p := p) (q := q) (H := H) (n := n) (padOnes x) with h0 | h0
      · omega
      · exact h0
    obtain ⟨hsn, hR, j₀, hj₀, hne⟩ := hD
    obtain ⟨k, hk, -⟩ := hR.dvd hq hc
    have hle : ∀ j, s + j ≤ n → cnt (padOnes x) s j ≤ fl ((p : ℝ) / q) j :=
      fun j hj => hR.cnt_le hq hc (ASet_cnt hx) hj
    have hcZ : ∀ j, s + j ≤ n → cnt Z s j = fl ((p : ℝ) / q) j := fun j hj => by
      rw [← cnt_floorWord_mul hp hpq (t := s) ⟨k, hk⟩ j]
      exact cnt_congr fun i h1 h2 => by rw [hZ' i (by omega), ite_eq_right (by omega)]
    have h1 := V_agree (x := Z) (y := padOnes x) hd0.le hd1 (s - t) t fun i h1 h2 => by
      rw [hZ' i (by omega), ite_eq_left (by omega)]
    rw [Nat.add_sub_cancel' h.le] at h1
    have h2 : g ≤ V d (padOnes x) t := hx.2 t ht.le (by
      rw [← hZt, hZ' t ht.le, ite_eq_left h.le])
    have h3 := Phi_lower (d := d) (e := fun j => (cnt Z s j : ℝ) - cnt (padOnes x) s j) (K := 2)
      (l := n - s + 1) (j₀ := j₀) hd0.le hd1 (fun j => by
        have e1 := abs_cnt (x := Z) (t := s) j
        have e2 := abs_cnt (x := padOnes x) (t := s) j
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2])
      (fun j hj => by
        rw [hcZ j (by omega), sub_nonneg]; exact_mod_cast hle j (by omega))
      (fun i => by
        have e1 : cnt Z s (n - s) ≤ cnt Z s (i + (n - s + 1)) := cnt_mono (by omega)
        have e2 : cnt (padOnes x) s (i + (n - s + 1)) ≤ cnt (padOnes x) s (n - s) + (i + 1) := by
          rw [show i + (n - s + 1) = n - s + (i + 1) by omega]; exact cnt_add_le _ _
        have e3 := hle (n - s) (by omega)
        rw [← hcZ (n - s) (by omega)] at e3
        have e4 : cnt (padOnes x) s (i + (n - s + 1)) ≤ cnt Z s (i + (n - s + 1)) + (i + 1) := by
          omega
        have e5 : (cnt (padOnes x) s (i + (n - s + 1)) : ℝ) ≤
          cnt Z s (i + (n - s + 1)) + (i + 1) := by exact_mod_cast e4
        linarith) (by omega)
    rw [Phi_sub hd0.le hd1 abs_cnt abs_cnt, ← V_eq_Phi hd0.le hd1, ← V_eq_Phi hd0.le hd1] at h3
    have h4 : (1 : ℝ) ≤ cnt Z s j₀ - cnt (padOnes x) s j₀ := by
      have e1 := hle j₀ (by omega)
      have e2 : cnt (padOnes x) s j₀ + 1 ≤ cnt Z s j₀ := by rw [hcZ j₀ (by omega)]; omega
      have e3 : (cnt (padOnes x) s j₀ : ℝ) + 1 ≤ cnt Z s j₀ := by exact_mod_cast e2
      linarith
    have h1d : 0 < 1 - d := sub_pos.2 hd1
    have h5 : d ^ q ≤ d ^ j₀ * (cnt Z s j₀ - cnt (padOnes x) s j₀) :=
      calc d ^ q ≤ d ^ j₀ := pow_le_pow_of_le_one hd0.le hd1.le hj₀
        _ ≤ _ := le_mul_of_one_le_right (pow_nonneg hd0.le _) h4
    have h6 : d ^ (n - s + 1) ≤ d ^ q * d ^ H := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hd0.le hd1.le (by omega)
    have h7 : kap d q H ≤ V d Z s - V d (padOnes x) s := by
      refine le_trans ?_ h3
      have e1 := mul_le_mul_of_nonneg_left h5 h1d.le
      have e2 := div_le_div_of_nonneg_right h6 h1d.le
      unfold kap
      rw [mul_sub, ← mul_div_assoc]
      linarith
    have h8 : d ^ n * kap d q H ≤ d ^ (s - t) * (V d Z s - V d (padOnes x) s) :=
      mul_le_mul (pow_le_pow_of_le_one hd0.le hd1.le (by omega)) h7 (kap_pos hd0 hd1 hH).le
        (pow_nonneg hd0.le _)
    linarith

/-! ### Outputs as words -/

/-- The set of outputs. -/
noncomputable def outF (d g : ℝ) (p q H n : ℕ) : Finset (Fin n → Bool) :=
  (Set.toFinite (out p q H '' ASet ((p : ℝ) / q) d g n)).toFinset

lemma mem_outF {w : Fin n → Bool} : w ∈ outF d g p q H n ↔
    ∃ x ∈ ASet ((p : ℝ) / q) d g n, out p q H x = w := by
  simp [outF]

lemma out_end (hp : 0 < p) (hpq : p ≤ q) (hqn : q ∣ n) (x : Fin n → Bool) :
    padOnes (out p q H x) n = true := by
  have hq : 0 < q := hp.trans_le hpq
  rw [padOnes_out x le_rfl]
  split_ifs with h
  · rcases sel_spec (p := p) (q := q) (H := H) (n := n) (padOnes x) with h0 | h0
    · obtain rfl : n = 0 := by omega
      rfl
    · have := h0.1; omega
  · exact floorWord_mul hp hpq hqn

lemma out_cnt (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q) (hqn : q ∣ n) (x : Fin n → Bool) :
    cnt (padOnes (out p q H x)) 0 n * q = n * p := by
  have hq : 0 < q := hp.trans_le hpq
  set s := sel p q H n (padOnes x) with hs
  have hR : Ret p q (padOnes x) s ∧ s ≤ n := by
    rcases sel_spec (p := p) (q := q) (H := H) (n := n) (padOnes x) with h0 | h0
    · rw [hs, h0]; exact ⟨Ret_zero, Nat.zero_le _⟩
    · exact ⟨h0.2.1, by have := h0.1; omega⟩
  obtain ⟨k, hk, h1⟩ := hR.1.dvd hq hc
  obtain ⟨m, hm⟩ : q ∣ n - s := Nat.dvd_sub hqn ⟨k, hk⟩
  have e1 : cnt (padOnes (out p q H x)) 0 s = p * k := by
    rw [← h1]
    exact cnt_congr fun i _ hi => by rw [padOnes_out x (by omega), ite_eq_left (by omega)]
  have e2 : cnt (padOnes (out p q H x)) s (n - s) = p * m := by
    rw [cnt_congr (y := floorWord ((p : ℝ) / q)) fun i h1 hi => by
      rw [padOnes_out x (by omega), ite_eq_right (by omega)],
      cnt_floorWord_mul hp hpq ⟨k, hk⟩, hm, fl_mul hq]
  have e3 : n = s + (n - s) := by omega
  have e4 : cnt (padOnes (out p q H x)) 0 (s + (n - s)) = p * k + p * m := by
    rw [cnt_add, zero_add, e1, e2]
  rw [← e3] at e4
  have e5 : n = q * k + q * m := by omega
  rw [e4, e5]; ring

/-! ### Concatenation -/

/-- A concatenation with a one in front. -/
def front (W : ℕ → Fin n → Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => concat W t

lemma front_block (hn : 0 < n) {W : ℕ → Fin n → Bool} (hW : ∀ k, padOnes (W k) n = true) (k : ℕ) :
    ∀ i ≤ n, front W (i + k * n) = padOnes (W k) i := by
  have h1 : ∀ k i, i < n → front W (i + 1 + k * n) = padOnes (W k) (i + 1) := fun k i hi => by
    rw [show i + 1 + k * n = i + k * n + 1 by ring]
    simp only [front, concat, padOnes]
    rw [dite_eq_left hn, dite_eq_left hi]
    have e1 : (i + k * n) / n = k := by
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, zero_add]
    have e2 : (i + k * n) % n = i := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [e1, e2]
  intro i hi
  cases i with
  | succ i => exact h1 k i hi
  | zero =>
    cases k with
    | zero => simp [front, padOnes]
    | succ k =>
      have := h1 k (n - 1) (by omega)
      rw [Nat.sub_add_cancel hn, hW k] at this
      rw [show 0 + (k + 1) * n = n + k * n by ring, this]; rfl

/-- **Free concatenation.** -/
theorem concat_pass (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hg : 0 < g) (hU : g ≤ U ((p : ℝ) / q) d) (hqn : q ∣ n)
    (hn : 0 < n) {W : ℕ → Fin n → Bool} (hW : ∀ k, W k ∈ outF d g p q H n) {t : ℕ}
    (ht : concat W t = true) :
    g + min (d ^ n * kap d q H) ((1 - d) * (U ((p : ℝ) / q) d - g)) ≤ V d (concat W) t := by
  choose x hx hxW using fun k => mem_outF.1 (hW k)
  have hend : ∀ k, padOnes (W k) n = true := fun k => by rw [← hxW k]; exact out_end hp hpq hqn _
  have hb : ∀ k, ∀ i ≤ n, front W (i + k * n) = padOnes (out p q H (x k)) i := fun k i hi => by
    rw [hxW k]; exact front_block hn hend k i hi
  have hκ := mul_pos (pow_pos hd0 n) (kap_pos (q := q) hd0 hd1 hH)
  have key : ∀ k, ∀ t < n, front W (t + k * n) = true →
      g + d ^ n * kap d q H ≤ V d (front W) (t + k * n) ∨
      U ((p : ℝ) / q) d - d ^ (n - t) * (U ((p : ℝ) / q) d - V d (front W) ((k + 1) * n)) ≤
        V d (front W) (t + k * n) := fun k t ht h => by
    have := block_tail (Z := fun i => front W (i + k * n)) hd0 hd1 hp hpq hc hH hqn (hx k)
      (hb k) ht h
    rwa [V_shift, V_shift, show n + k * n = (k + 1) * n by ring] at this
  have h0 : ∀ k, front W (0 + k * n) = true := fun k => by rw [hb k 0 (Nat.zero_le _)]; rfl
  have hiter : ∀ m k, g - V d (front W) (k * n) ≤ (d ^ n) ^ m * g := by
    intro m
    induction m with
    | zero => intro k; have := V_nonneg hd0.le (front W) (k * n); rw [pow_zero]; linarith
    | succ m ih =>
      intro k
      have h2 : 0 ≤ (d ^ n) ^ (m + 1) * g := by positivity
      rcases key k 0 hn (h0 k) with h1 | h1
      · rw [zero_add] at h1; linarith
      · rw [zero_add, Nat.sub_zero] at h1
        have h3 := mul_le_mul_of_nonneg_left (ih (k + 1)) (pow_nonneg hd0.le n)
        have h4 : d ^ n ≤ 1 := pow_le_one₀ hd0.le hd1.le
        have h5 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hU)
        rw [pow_succ]
        nlinarith
  have hv : ∀ k, g ≤ V d (front W) (k * n) := fun k => by
    have h1 : Tendsto (fun m => (d ^ n) ^ m * g) atTop (𝓝 (0 * g)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hd0.le _)
        (pow_lt_one₀ hd0.le hd1 hn.ne')).mul_const g
    have := ge_of_tendsto' h1 fun m => hiter m k
    linarith
  have hs : V d (concat W) t = V d (front W) (t + 1) := by
    rw [← V_shift 1]; rfl
  have hdm : t + 1 = (t + 1) % n + (t + 1) / n * n := by
    have := Nat.mod_add_div (t + 1) n; rw [mul_comm n] at this; omega
  have hmod := Nat.mod_lt (t + 1) hn
  rw [hs, hdm]
  have h1 : front W ((t + 1) % n + (t + 1) / n * n) = true := by rw [← hdm]; exact ht
  generalize (t + 1) % n = i at *
  generalize (t + 1) / n = k at *
  rcases key k i hmod h1 with h2 | h2
  · linarith [min_le_left (d ^ n * kap d q H) ((1 - d) * (U ((p : ℝ) / q) d - g))]
  · have h3 := mul_le_mul_of_nonneg_left (hv (k + 1)) (pow_nonneg hd0.le (n - i))
    have h4 : d ^ (n - i) ≤ d := by
      calc d ^ (n - i) ≤ d ^ 1 := pow_le_pow_of_le_one hd0.le hd1.le (by omega)
        _ = d := pow_one d
    have h5 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hU)
    have h6 := min_le_right (d ^ n * kap d q H) ((1 - d) * (U ((p : ℝ) / q) d - g))
    nlinarith

lemma sum_concat (W : ℕ → Fin n → Bool) (N : ℕ) :
    ∑ i ∈ Finset.range N, freq (concat W) i = cnt (front W) 0 N := by
  unfold cnt freq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add]; rfl

/-- The frequency of a concatenation of words with `n p / q` ones. -/
theorem concat_tendsto (hq : 0 < q) (hpq : p ≤ q) (hn : 0 < n) {W : ℕ → Fin n → Bool}
    (hend : ∀ k, padOnes (W k) n = true) (hW : ∀ k, cnt (padOnes (W k)) 0 n * q = n * p) :
    Tendsto (avg (freq (concat W))) atTop (𝓝 ((p : ℝ) / q)) := by
  have h1 : ∀ k, cnt (front W) 0 (k * n) * q = k * n * p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : cnt (front W) (k * n) n = cnt (padOnes (W k)) 0 n := by
        rw [← zero_add (k * n), ← cnt_shift]
        exact cnt_congr fun i _ hi => front_block hn hend k i (by omega)
      rw [add_mul, one_mul, cnt_add, zero_add, add_mul, ih, h2, hW]; ring
  refine tendsto_avg_of_bdd (K := n) (Eventually.of_forall fun N => ?_)
  rw [sum_concat]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hdm : N = N / n * n + N % n := by
    have := Nat.div_add_mod N n; rw [mul_comm n] at this; omega
  have hmod := Nat.mod_lt N hn
  have h2 := cnt_le (x := front W) (t := N / n * n) (N % n)
  have h3 : (cnt (front W) 0 (N / n * n) : ℝ) = p / q * (N / n * n : ℕ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hq'.ne']
    exact_mod_cast (h1 (N / n)).trans (by ring)
  have h4 : (cnt (front W) 0 N : ℝ) - p / q * N =
      cnt (front W) (N / n * n) (N % n) - p / q * (N % n : ℕ) := by
    conv_lhs => rw [hdm]
    rw [cnt_add, zero_add]; push_cast at h3 ⊢; rw [h3]; ring
  have h5 : (cnt (front W) (N / n * n) (N % n) : ℝ) ≤ (N % n : ℕ) := by exact_mod_cast h2
  have h6 : ((N % n : ℕ) : ℝ) ≤ n := by exact_mod_cast hmod.le
  have h7 : (p : ℝ) / q * (N % n : ℕ) ≤ (N % n : ℕ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (slope_le_one hpq)
  have h8 : (0 : ℝ) ≤ p / q * (N % n : ℕ) := by positivity
  have h9 : (0 : ℝ) ≤ cnt (front W) (N / n * n) (N % n) := Nat.cast_nonneg _
  rw [h4, abs_le]
  constructor <;> linarith

/-! ### Decoding -/

/-- Rebuild a string from its output and bounded data. -/
noncomputable def decO (a : ℝ) (H k n s e : ℕ) (b₁ : Fin H → Bool) (b₂ : Fin k → Bool)
    (y : Fin n → Bool) : Fin n → Bool := fun i =>
  if (i : ℕ) + 1 ≤ s then y i
  else if i + 1 + H ≤ e then clW a (i + 1 - s)
  else if (i : ℕ) + 1 ≤ e then rd b₁ (e - (i + 1))
  else if i + 1 + k ≤ n then floorWord a (i + 1)
  else rd b₂ (n - (i + 1))

lemma floorWord_step {t j : ℕ} (hp : 0 < p) (hpq : p ≤ q) (ht : q ∣ t) (hj : 1 ≤ j)
    (h : cnt X t j = fl ((p : ℝ) / q) j) (h' : cnt X t (j - 1) = fl ((p : ℝ) / q) (j - 1)) :
    X (t + j) = floorWord ((p : ℝ) / q) (t + j) := by
  rw [letter_of_cnt hj h h', letter_of_cnt (x := floorWord ((p : ℝ) / q)) hj
    (cnt_floorWord_mul hp hpq ht j) (cnt_floorWord_mul hp hpq ht (j - 1))]

lemma out_decode (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L ((p : ℝ) / q) d ≤ g) {x : Fin n → Bool}
    (hx : x ∈ ASet ((p : ℝ) / q) d g n) :
    ∃ s < n + 1, ∃ e < n + 1, ∃ b₁ b₂,
      x = decO ((p : ℝ) / q) H (H + q) n s e b₁ b₂ (out p q H x) := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  have hH0 := pow_lt_imp_pos hd0 hd1 hH
  set X := padOnes x with hX
  have hXi : ∀ i : Fin n, x i = X (i + 1) := fun i => by
    simp only [hX, padOnes]; rw [dite_eq_left i.2]
  have hcX := ASet_cnt hx
  -- after a return, letters agree with the reference while no return is defective
  have hafter : ∀ e, Ret p q X e → (∀ s, e ≤ s → ¬ Dfct p q H n X s) → ∀ i, e < i →
      i + (H + q) ≤ n → X i = floorWord ((p : ℝ) / q) i := fun e he hnd i hi hin => by
    have hex : ∃ o, e ≤ o ∧ o < i ∧ Ret p q X o ∧ ∀ o', o < o' → o' < i → ¬ Ret p q X o' := by
      let R : ℕ → Prop := fun j => Ret p q X (e + j)
      have hs : R (Nat.findGreatest R (i - 1 - e)) := Nat.findGreatest_spec (Nat.zero_le _) he
      have hle := Nat.findGreatest_le (P := R) (i - 1 - e)
      refine ⟨_, Nat.le_add_right _ _, by omega, hs, fun o' h1 h2 h3 => ?_⟩
      refine Nat.findGreatest_is_greatest (P := R) (n := i - 1 - e) (k := o' - e) (by omega)
        (by omega) ?_
      change Ret p q X (e + (o' - e))
      rwa [Nat.add_sub_cancel' (by omega)]
    obtain ⟨o, h1, h2, h3, h4⟩ := hex
    have h5 : ∀ j ≤ q, cnt X o j = fl ((p : ℝ) / q) j := by
      by_contra hcon
      push Not at hcon
      exact hnd o h1 ⟨by omega, h3, hcon⟩
    have h6 : i ≤ o + q := by
      by_contra hcon
      refine h4 (o + q) (by omega) (by omega) (h3.add ?_)
      rw [h5 q le_rfl]
      have := fl_mul (p := p) hq 1
      rw [mul_one, mul_one] at this
      rw [this, mul_comm]
    obtain ⟨k, hk, -⟩ := h3.dvd hq hc
    have := floorWord_step (X := X) (t := o) (j := i - o) hp hpq ⟨k, hk⟩ (by omega)
      (h5 _ (by omega)) (h5 _ (by omega))
    rwa [Nat.add_sub_cancel' h2.le] at this
  by_cases hD : ∃ s, Dfct p q H n X s
  · have hDs : Dfct p q H n X (sel p q H n X) := by
      obtain ⟨s, hs⟩ := hD
      rcases sel_spec (p := p) (q := q) (H := H) (n := n) X with h0 | h0
      · rcases Nat.eq_zero_or_pos s with rfl | h1
        · rw [h0]; exact hs
        · exact absurd hs (not_Dfct (by omega))
      · exact h0
    have hnd : ∀ s, sel p q H n X < s → ¬ Dfct p q H n X s := fun s h => not_Dfct h
    have hsel : ∀ i : Fin n, (i : ℕ) + 1 ≤ sel p q H n X → out p q H x i = x i := fun i hi => by
      unfold out; rw [ite_eq_left hi]
    generalize sel p q H n X = s at *
    have hsn := hDs.1
    have hR := hDs.2.1
    obtain ⟨k, hk, -⟩ := hR.dvd hq hc
    have hXs : X s = true := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · rw [h0]; rfl
      have := one_of_return (x := X) (t := 0) ha0 h0 ((real_ret hq).2 hR)
        ((le_fl_iff ha0.le).1 (hcX _ (by omega)))
      rwa [zero_add] at this
    -- the end of the piece
    obtain ⟨e, h1, h2, h3, h4⟩ : ∃ e, s < e ∧ e ≤ n ∧ (∀ i, s < i → i < e → ¬ Ret p q X i) ∧
        (Ret p q X e ∨ e = n) := by
      by_cases h : ∃ i, s < i ∧ i ≤ n ∧ Ret p q X i
      · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
        exact ⟨Nat.find h, h1, h2, fun i hi hie hr =>
          Nat.find_min h hie ⟨hi, by omega, hr⟩, Or.inl h3⟩
      · exact ⟨n, by omega, le_rfl, fun i hi hie hr => h ⟨i, hi, hie.le, hr⟩, Or.inr rfl⟩
    refine ⟨s, by omega, e, by omega, fun j => X (e - j), fun j => X (n - j), ?_⟩
    funext i
    have hi := i.2
    unfold decO
    split_ifs with c1 c2 c3 c4
    · exact (hsel i c1).symm
    · rw [hXi]
      have := forced_letter (x := X) (t := s) (l := e - s) (j := i + 1 - s) hd0 hd1 ha0 ha1 hH hL
        (hx.2 s (by omega) hXs) (fun j hj hjl => by
          refine lt_of_le_of_ne ((le_fl_iff ha0.le).1 (hR.cnt_le hq hc hcX (by omega)))
            fun he => h3 (s + j) (by omega) (by omega) (hR.add ((real_ret hq).1 he)))
        ((le_fl_iff ha0.le).1 (hR.cnt_le hq hc hcX (by omega))) (by omega) (by omega) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · rw [rd_mk (fun j => X (e - j)) (by omega), hXi]; congr 1; omega
    · rw [hXi]
      rcases h4 with h4 | h4
      · exact hafter e h4 (fun s' hs' => hnd s' (by omega)) _ (by omega) c4
      · omega
    · rw [rd_mk (fun j => X (n - j)) (by omega), hXi]; congr 1; omega
  · refine ⟨0, by omega, 0, by omega, fun j => X (0 - j), fun j => X (n - j), ?_⟩
    funext i
    have hi := i.2
    unfold decO
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs with c4
    · rw [hXi]
      exact hafter 0 Ret_zero (fun s _ hs => hD ⟨s, hs⟩) _ (by omega) c4
    · rw [rd_mk (fun j => X (n - j)) (by omega), hXi]; congr 1; omega

/-- **Few strings share an output.** -/
theorem A_le_outF (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L ((p : ℝ) / q) d ≤ g) :
    A ((p : ℝ) / q) d g n ≤ C q H n * (outF d g p q H n).card := by
  classical
  let D : Finset (((ℕ × ℕ) × ((Fin H → Bool) × (Fin (H + q) → Bool))) × (Fin n → Bool)) :=
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.univ) ×ˢ outF d g p q H n
  have h1 : A ((p : ℝ) / q) d g n ≤ D.card := by
    rw [A, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_le_card_of_surjOn
      (fun u => decO ((p : ℝ) / q) H (H + q) n u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2) fun x hx => ?_
    have hx' : x ∈ ASet ((p : ℝ) / q) d g n := by simpa using hx
    obtain ⟨s, h1, e, h2, b₁, b₂, h3⟩ := out_decode hd0 hd1 hp hpq hc hH hL hx'
    exact ⟨(((s, e), (b₁, b₂)), out p q H x), by
      simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        Finset.mem_univ, and_true]
      exact ⟨⟨h1, h2⟩, mem_outF.2 ⟨x, hx', rfl⟩⟩, h3.symm⟩
  refine h1.trans ?_
  have h2 : D.card = (n + 1) * (n + 1) * (2 ^ H * 2 ^ (H + q)) * (outF d g p q H n).card := by
    simp only [D, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [h2]
  refine Nat.mul_le_mul_right _ ?_
  calc (n + 1) * (n + 1) * (2 ^ H * 2 ^ (H + q))
      ≤ (n + 2) * (n + 2) * (2 ^ H * 2 ^ (H + q) * 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = C q H n := by unfold C; ring

/-- The reference string is counted. -/
lemma ASet_nonempty (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hU : g ≤ U ((p : ℝ) / q) d) (hqn : q ∣ n) : (ASet ((p : ℝ) / q) d g n).Nonempty := by
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  exact ⟨_, mem_ASet_of_tail (m := 0) (t := 0) hd0 hd1 hp hpq hU
    (floorWord_admissible hd0 hd1 ha0 ha1 hU).1 (floorWord_zero ha0 ha1) (Nat.zero_le _) hqn
    (dvd_zero q) fun j hj => by obtain rfl : j = 0 := by omega
                                simp⟩

lemma A_pos (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hU : g ≤ U ((p : ℝ) / q) d) (hqn : q ∣ n) : 0 < A ((p : ℝ) / q) d g n :=
  (Set.ncard_pos (Set.toFinite _)).2 (ASet_nonempty hd0 hd1 hp hpq hU hqn)

end SparseCooperationStaircase

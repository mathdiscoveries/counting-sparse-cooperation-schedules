/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Excursion

/-!
# Counting fragments

A fragment of length `n` of a stretch without crossings is determined by a
bounded amount of data and one string counted by `A n`.
-/

@[expose] public section

open Filter Topology Set

namespace SparseCooperationStaircase

variable {d a g : ℝ} {x X : ℕ → Bool} {t l n H p q : ℕ}

/-! ### Reading words -/

/-- Read a finite word at a natural index, with `false` outside. -/
def rd {k : ℕ} (b : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then b ⟨i, h⟩ else false

lemma rd_mk {k i : ℕ} (F : ℕ → Bool) (h : i < k) : rd (fun j : Fin k => F j) i = F i := by
  simp [rd, h]

lemma letter_of_cnt {S : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j) (h : cnt x t j = S j)
    (h' : cnt x t (j - 1) = S (j - 1)) : x (t + j) = incWord S j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h'
  rw [cnt_succ, h'] at h
  unfold incWord
  rw [Nat.add_sub_cancel]
  cases hv : x (t + (i + 1)) <;> rw [hv] at h <;> simp at h <;> simp [← h]

/-- The forced letters of an excursion. -/
lemma forced_letter (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L a d ≤ g) (hV : g ≤ V d x t)
    (h : ∀ j, 1 ≤ j → j < l → (cnt x t j : ℝ) < j * a) (hl : (cnt x t l : ℝ) ≤ l * a)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < l) (hjH : j + H ≤ l) : x (t + j) = clW a j :=
  letter_of_cnt hj1 (forced hd0 hd1 ha0 ha1 hH hL hV h hl hj hjH)
    (forced hd0 hd1 ha0 ha1 hH hL hV h hl (by omega) (by omega))

lemma pow_lt_imp_pos (hd0 : 0 < d) (hd1 : d < 1) (hH : d ^ H < (1 - d) ^ 2) : 0 < H := by
  rcases Nat.eq_zero_or_pos H with rfl | h
  · rw [pow_zero] at hH; nlinarith
  · exact h

/-- A return to the line happens at a one. -/
lemma one_of_return (ha0 : 0 < a) {j : ℕ} (hj : 1 ≤ j) (h : (cnt x t j : ℝ) = j * a)
    (h' : (cnt x t (j - 1) : ℝ) ≤ (j - 1 : ℕ) * a) : x (t + j) = true := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h'
  rw [cnt_succ] at h
  cases hv : x (t + (i + 1)) with
  | true => rfl
  | false => rw [hv] at h; push_cast at h; simp at h; nlinarith

/-- Move the origin to the last return before `i`. -/
lemma last_return (ha0 : 0 < a) {o i N : ℕ} (hi : o < i) (hiN : i ≤ N) (hx : x o = true)
    (h : ∀ j, o + j < N → (cnt x o j : ℝ) ≤ j * a) :
    ∃ o', o ≤ o' ∧ o' < i ∧ x o' = true ∧ (∃ j, o' = o + j ∧ (cnt x o j : ℝ) = j * a) ∧
      (∀ j, o' + j < N → (cnt x o' j : ℝ) ≤ j * a) ∧
      ∀ j, 1 ≤ j → o' + j < i → (cnt x o' j : ℝ) < j * a := by
  classical
  let R : ℕ → Prop := fun j => (cnt x o j : ℝ) = j * a
  have h0 : R 0 := by simp [R]
  have hs : R (Nat.findGreatest R (i - 1 - o)) := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hle := Nat.findGreatest_le (P := R) (i - 1 - o)
  have hgr : ∀ j, Nat.findGreatest R (i - 1 - o) < j → j ≤ i - 1 - o → ¬ R j :=
    fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest R (i - 1 - o) = m at *
  have hb : ∀ j, o + m + j < N → (cnt x (o + m) j : ℝ) ≤ j * a := fun j hj => by
    have h1 := h (m + j) (by omega)
    rw [cnt_add] at h1
    have h2 : (cnt x o m : ℝ) = m * a := hs
    push_cast at h1; linarith
  refine ⟨o + m, by omega, by omega, ?_, ⟨m, rfl, hs⟩, hb, fun j hj hji => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hx
    · exact one_of_return ha0 hm hs (h _ (by omega))
  · refine lt_of_le_of_ne (hb j (by omega)) fun he => hgr (m + j) (by omega) (by omega) ?_
    have h2 : (cnt x o m : ℝ) = m * a := hs
    change (cnt x o (m + j) : ℝ) = _
    rw [cnt_add]; push_cast; rw [he, h2]; ring

/-- A stretch that stays below the line of slope `a` and passes at its ones
ends at most `H + 2` below the line. -/
lemma discrepancy (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L a d ≤ g) {t l : ℕ} (hx : x t = true)
    (hp : ∀ s, t ≤ s → s ≤ t + l → x s = true → g ≤ V d x s)
    (h : ∀ j ≤ l, (cnt x t j : ℝ) ≤ j * a) :
    (l : ℝ) * a - (H + 2) ≤ cnt x t l := by
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp; linarith
  obtain ⟨o, h1, h2, h3, ⟨m, rfl, h4⟩, h5, h6⟩ :=
    last_return (o := t) (i := t + l) (N := t + l + 1) ha0 (by omega) (by omega) hx
      fun j hj => h j (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, l = m + u := ⟨l - m, by omega⟩
  rw [cnt_add]
  push_cast
  rcases le_or_gt u H with hu | hu
  · have h7 : (u : ℝ) ≤ H := by exact_mod_cast hu
    have h8 : (0 : ℝ) ≤ cnt x (t + m) u := Nat.cast_nonneg _
    have h9 : (u : ℝ) * a ≤ u := mul_le_of_le_one_right (Nat.cast_nonneg u) ha1
    linarith
  · have hHpos : 0 < H := by
      rcases Nat.eq_zero_or_pos H with rfl | h
      · rw [pow_zero] at hH; nlinarith
      · exact h
    obtain ⟨v, rfl⟩ : ∃ v, u = v + H := ⟨u - H, by omega⟩
    have h7 := forced (l := v + H) (j := v) hd0 hd1 ha0 ha1 hH hL
      (hp _ h1 (by omega) h3) (fun j hj hj' => h6 j hj (by omega)) (h5 _ (by omega))
      (by omega) le_rfl
    have h8 : (cnt x (t + m) v : ℝ) ≤ cnt x (t + m) (v + H) := by
      exact_mod_cast cnt_mono (Nat.le_add_right v H)
    have h9 := le_cl ha0 v
    rw [h7] at h8
    have h10 : (H : ℝ) * a ≤ H := mul_le_of_le_one_right hH0 ha1
    push_cast
    linarith

/-! ### The rational reference -/

lemma fl_add_mul (hq : 0 < q) (j k : ℕ) :
    fl ((p : ℝ) / q) (j + q * k) = fl ((p : ℝ) / q) j + p * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, ← add_assoc, fl_add_q hq, ih]; ring

lemma fl_mul (hq : 0 < q) (k : ℕ) : fl ((p : ℝ) / q) (q * k) = p * k := by
  have := fl_add_mul (p := p) hq 0 k
  simpa using this

lemma cl_add_q (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) {j : ℕ} (hj : 1 ≤ j) :
    cl ((p : ℝ) / q) (j + q) = cl ((p : ℝ) / q) j + p := by
  have h1 := cl_rat hp hq hc hj
  have h2 := cl_rat hp hq hc (by omega : 1 ≤ j + q)
  rw [fl_add_q hq, ← h1] at h2
  have h3 : q ∣ j + q ↔ q ∣ j := (Nat.dvd_add_iff_left (dvd_refl q)).symm
  simp only [h3] at h2
  omega

lemma clW_add_mul (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    clW ((p : ℝ) / q) (j + q * k) = clW ((p : ℝ) / q) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, ← add_assoc, ← ih]
    unfold clW incWord
    have e : j + q * k + q - 1 = j + q * k - 1 + q := by omega
    rw [e, cl_add_q hp hq hc (by omega), cl_add_q hp hq hc (by omega)]
    simp

/-- A bounded index carrying the same forced letters. -/
def red (q δ : ℕ) : ℕ := if δ ≤ 1 then δ else 2 + (δ - 2) % q

lemma red_lt (hq : 0 < q) (δ : ℕ) : red q δ < q + 2 := by
  unfold red
  have := Nat.mod_lt (δ - 2) hq
  split_ifs <;> omega

lemma clW_red (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (δ s : ℕ) :
    clW ((p : ℝ) / q) (red q δ + s) = clW ((p : ℝ) / q) (δ + s) := by
  unfold red
  split_ifs with h
  · rfl
  · rw [← clW_add_mul hp hq hc (by omega : 2 ≤ 2 + (δ - 2) % q + s) ((δ - 2) / q)]
    congr 1
    have := Nat.mod_add_div (δ - 2) q
    omega

lemma cnt_floorWord_mul (hp : 0 < p) (hpq : p ≤ q) {t : ℕ} (ht : q ∣ t) (j : ℕ) :
    cnt (floorWord ((p : ℝ) / q)) t j = fl ((p : ℝ) / q) j := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨k, rfl⟩ := ht
  have h1 := cnt_floorWord_zero (slope_pos hp hq) (slope_le_one hpq) (q * k + j)
  rw [cnt_add, zero_add, cnt_floorWord_zero (slope_pos hp hq) (slope_le_one hpq), add_comm _ j,
    fl_add_mul hq, fl_mul hq] at h1
  omega

lemma V_floorWord_mul (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) {t : ℕ}
    (ht : q ∣ t) : V d (floorWord ((p : ℝ) / q)) t = U ((p : ℝ) / q) d := by
  have hq : 0 < q := hp.trans_le hpq
  rw [V_eq_Phi hd0.le hd1, U_eq_Phi hd0.le hd1 (slope_pos hp hq) (slope_le_one hpq)]
  simp only [cnt_floorWord_mul hp hpq ht]

lemma floorWord_mul (hp : 0 < p) (hpq : p ≤ q) {t : ℕ} (ht : q ∣ t) :
    floorWord ((p : ℝ) / q) t = true := by
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · exact floorWord_zero ha0 ha1
  have h := one_of_return (x := floorWord ((p : ℝ) / q)) (t := 0) ha0 h0 ?_ ?_
  · simpa using h
  · obtain ⟨k, rfl⟩ := ht
    rw [cnt_floorWord_zero ha0 ha1, fl_mul hq]
    have : (q : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  · rw [cnt_floorWord_zero ha0 ha1]; exact fl_le ha0.le _

/-- The test along a stretch of the reference ending at a multiple of `q`. -/
lemma ref_tail (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) {j : ℕ}
    (h : ∀ i, t < i → i ≤ t + j → X i = floorWord ((p : ℝ) / q) i) (hq : q ∣ t + j) {v : ℝ}
    (hV : v ≤ V d X (t + j)) :
    U ((p : ℝ) / q) d - d ^ j * (U ((p : ℝ) / q) d - v) ≤ V d X t := by
  have hq0 : 0 < q := hp.trans_le hpq
  have h1 := V_agree hd0.le hd1 j t h
  rw [V_floorWord_mul hd0 hd1 hp hpq hq] at h1
  have h2 := U_le_V_floorWord hd0 hd1 (slope_pos hp hq0) (slope_le_one hpq) t
  have h3 := mul_le_mul_of_nonneg_left hV (pow_nonneg hd0.le j)
  linarith

/-- Prepending whole reference periods to a passing stretch. -/
lemma mem_ASet_of_tail (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hU : g ≤ U ((p : ℝ) / q) d) (hx : Passes d g x) (hxt : x t = true) {m : ℕ} (hmn : m ≤ n)
    (hqn : q ∣ n) (hqm : q ∣ m) (h : ∀ j ≤ m, (cnt x t j : ℝ) ≤ j * ((p : ℝ) / q)) :
    (fun i : Fin n => if (i : ℕ) + 1 ≤ n - m then floorWord ((p : ℝ) / q) (i + 1)
      else x (t + (i + 1 - (n - m)))) ∈ ASet ((p : ℝ) / q) d g n := by
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  set z : Fin n → Bool := fun i => if (i : ℕ) + 1 ≤ n - m then floorWord ((p : ℝ) / q) (i + 1)
      else x (t + (i + 1 - (n - m))) with hz
  have hqk : q ∣ n - m := Nat.dvd_sub hqn hqm
  have z1 : ∀ i ≤ n - m, padOnes z i = floorWord ((p : ℝ) / q) i := fun i hi => by
    cases i with
    | zero => rw [floorWord_zero ha0 ha1]; rfl
    | succ i => simp only [padOnes, hz]; rw [dite_eq_left (by omega), ite_eq_left (by omega)]
  have z2 : ∀ j ≤ m, padOnes z (n - m + j) = x (t + j) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [add_zero, z1 _ le_rfl, floorWord_mul hp hpq hqk, add_zero, hxt]
    · obtain ⟨i, hi⟩ : ∃ i, n - m + j = i + 1 := ⟨n - m + j - 1, by omega⟩
      rw [hi]
      simp only [padOnes, hz]
      rw [dite_eq_left (by omega), ite_eq_right (by omega)]
      congr 1; omega
  have z3 : ∀ i, n < i → padOnes z i = true := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => simp only [padOnes]; rw [dite_eq_right (by omega)]
  have zV : ∀ j ≤ m, V d x (t + j) ≤ V d (padOnes z) (n - m + j) := fun j hj => by
    have e1 : V d x (t + j) = V d (fun i => x (i + (t + j))) 0 := by rw [V_shift, zero_add]
    have e2 : V d (padOnes z) (n - m + j) = V d (fun i => padOnes z (i + (n - m + j))) 0 := by
      rw [V_shift, zero_add]
    rw [e1, e2]
    refine V_mono_word hd0.le hd1 fun i _ hi => ?_
    rcases le_or_gt (j + i) m with h1 | h1
    · have := z2 (j + i) h1
      rw [show i + (n - m + j) = n - m + (j + i) by omega, this,
        show t + (j + i) = i + (t + j) by omega]
      exact hi
    · exact z3 _ (by omega)
  refine ⟨fun j _ hjn => ?_, fun s hs hs1 => ?_⟩
  · change cnt (padOnes z) 0 j ≤ fl ((p : ℝ) / q) j
    rcases le_or_gt j (n - m) with h1 | h1
    · rw [cnt_congr (y := floorWord ((p : ℝ) / q)) fun i _ hi => z1 i (by omega),
        cnt_floorWord_zero ha0 ha1]
    · obtain ⟨j', rfl⟩ : ∃ j', j = n - m + j' := ⟨j - (n - m), by omega⟩
      have e1 : cnt (padOnes z) 0 (n - m) = fl ((p : ℝ) / q) (n - m) := by
        rw [cnt_congr (y := floorWord ((p : ℝ) / q)) fun i _ hi => z1 i (by omega),
          cnt_floorWord_zero ha0 ha1]
      have e2 : cnt (padOnes z) (n - m) j' = cnt x t j' := by
        unfold cnt
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [z2 (i + 1) (by omega)]
      rw [cnt_add, zero_add, e1, e2]
      obtain ⟨k, hk⟩ := hqk
      rw [hk, add_comm (q * k) j', fl_add_mul hq, fl_mul hq]
      have := (le_fl_iff ha0.le).2 (h j' (by omega))
      omega
  · rcases le_or_gt (n - m) s with h1 | h1
    · obtain ⟨j', rfl⟩ : ∃ j', s = n - m + j' := ⟨s - (n - m), by omega⟩
      rw [z2 _ (by omega)] at hs1
      exact (hx _ hs1).trans (zV _ (by omega))
    · obtain ⟨j', hj'⟩ : ∃ j', n - m = s + j' := ⟨n - m - s, by omega⟩
      have h2 := ref_tail (X := padOnes z) (t := s) (j := j') (v := g) hd0 hd1 hp hpq
        (fun i _ hi => z1 i (by omega)) (hj' ▸ hqk) (by
          rw [← hj']
          have := zV 0 (Nat.zero_le _)
          rw [add_zero, add_zero] at this
          exact (hx _ hxt).trans this)
      have h3 : d ^ j' ≤ 1 := pow_le_one₀ hd0.le hd1.le
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hU)]

/-! ### Decoding fragments -/

/-- Rebuild a fragment from its code. -/
noncomputable def decF (a : ℝ) (q H n c δ : ℕ) (b₁ : Fin H → Bool) (b₂ : Fin q → Bool)
    (z : Fin n → Bool) : Fin n → Bool := fun s =>
  if s + H ≤ c then clW a (δ + s)
  else if s ≤ c then rd b₁ (c - s)
  else if n - 1 - s < (n - 1 - c) % q then rd b₂ (n - 1 - s)
  else rd z (s + (n - 1 - c) % q)

lemma Frag_decode (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L ((p : ℝ) / q) d ≤ g) (hU : g ≤ U ((p : ℝ) / q) d)
    (hqn : q ∣ n) (hn : 0 < n) {w : Fin n → Bool} (hw : w ∈ Frag d g ((p : ℝ) / q) n) :
    ∃ c < n, ∃ δ < q + 2, ∃ b₁ b₂, ∃ z ∈ ASet ((p : ℝ) / q) d g n,
      w = decF ((p : ℝ) / q) q H n c δ b₁ b₂ z := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  have ha0 := slope_pos hp hq
  have ha1 := slope_le_one hpq
  have hH0 := pow_lt_imp_pos hd0 hd1 hH
  obtain ⟨x, o₀, i, hx, hx0, ho, hcnt, rfl⟩ := hw
  obtain ⟨o, -, hoi, hxo, -, hle, hlt⟩ := last_return ha0 ho (Nat.le_add_right i n) hx0 hcnt
  -- the end of the first piece and the origin of the rest
  obtain ⟨c, hcn, h1, h2, t'', ht1, ht2, ht3⟩ : ∃ c < n,
      (∀ j, 1 ≤ j → j < i + c - o → (cnt x o j : ℝ) < j * ((p : ℝ) / q)) ∧
      (cnt x o (i + c - o) : ℝ) ≤ (i + c - o : ℕ) * ((p : ℝ) / q) ∧
      ∃ t'', x t'' = true ∧ (∀ j ≤ n - 1 - c, (cnt x t'' j : ℝ) ≤ j * ((p : ℝ) / q)) ∧
        ∀ s, c < s → s < n → x (i + s) = x (t'' + (s - c)) := by
    by_cases h : ∃ s, s < n ∧ (cnt x o (i + s - o) : ℝ) = (i + s - o : ℕ) * ((p : ℝ) / q)
    · obtain ⟨h1, h2⟩ := Nat.find_spec h
      have h3 : ∀ s < Nat.find h, ¬ (s < n ∧ (cnt x o (i + s - o) : ℝ) =
        (i + s - o : ℕ) * ((p : ℝ) / q)) := fun s hs => Nat.find_min h hs
      generalize Nat.find h = c at *
      refine ⟨c, h1, fun j hj hjl => ?_, h2.le, i + c, ?_, fun j hj => ?_, fun s hs _ => ?_⟩
      · rcases lt_or_ge (o + j) i with h4 | h4
        · exact hlt j hj h4
        · refine lt_of_le_of_ne (hle j (by omega)) fun he => ?_
          have e : i + (o + j - i) - o = j := by omega
          exact h3 (o + j - i) (by omega) ⟨by omega, by rw [e]; exact he⟩
      · have := one_of_return (x := x) (t := o) ha0 (by omega : 1 ≤ i + c - o) h2
          (hle _ (by omega))
        rwa [show o + (i + c - o) = i + c by omega] at this
      · have h4 := hle (i + c - o + j) (by omega)
        rw [cnt_add, show o + (i + c - o) = i + c by omega] at h4
        push_cast at h4 h2 ⊢
        push_cast [h2] at h4
        linarith
      · congr 1; omega
    · refine ⟨n - 1, by omega, fun j hj hjl => ?_, hle _ (by omega), o, hxo, fun j hj => ?_,
        fun s hs hsn => by omega⟩
      · rcases lt_or_ge (o + j) i with h4 | h4
        · exact hlt j hj h4
        · refine lt_of_le_of_ne (hle j (by omega)) fun he => h ⟨o + j - i, by omega, ?_⟩
          have e : i + (o + j - i) - o = j := by omega
          rw [e]; exact he
      · obtain rfl : j = 0 := by omega
        simp
  have hmod := Nat.mod_lt (n - 1 - c) hq
  have hmle := Nat.mod_le (n - 1 - c) q
  have hz := mem_ASet_of_tail (m := n - 1 - c - (n - 1 - c) % q) (n := n) hd0 hd1 hp hpq hU hx ht1
    (by omega) hqn (Nat.dvd_sub_mod _) (fun j hj => ht2 j (by omega))
  refine ⟨c, hcn, red q (i - o), red_lt hq _, fun k => x (i + (c - k)),
    fun k => x (i + (n - 1 - k)), _, hz, ?_⟩
  funext s
  have hs := s.2
  unfold decF
  split_ifs with c1 c2 c3
  · rw [clW_red hp hq hc]
    have := forced_letter (x := x) (t := o) (j := i - o + s) hd0 hd1 ha0 ha1 hH hL (hx _ hxo) h1 h2
      (by omega) (by omega) (by omega)
    rw [← this]; congr 1; omega
  · rw [rd_mk (fun k => x (i + (c - k))) (by omega)]; congr 1; omega
  · rw [rd_mk (fun k => x (i + (n - 1 - k))) (by omega)]; congr 1; omega
  · rw [rd, dite_eq_left (by omega)]
    dsimp only
    rw [ite_eq_right (by omega), ht3 s (by omega) hs]
    congr 1; omega

/-- **Fragments of a rational slope.** -/
theorem card_FragF_le (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hH : d ^ H < (1 - d) ^ 2) (hqH : q ≤ H) (hL : L ((p : ℝ) / q) d ≤ g)
    (hU : g ≤ U ((p : ℝ) / q) d) (hqn : q ∣ n) (hn : 0 < n) :
    (FragF d g ((p : ℝ) / q) n).card ≤ C q H n * A ((p : ℝ) / q) d g n := by
  classical
  let D : Finset (((ℕ × ℕ) × ((Fin H → Bool) × (Fin q → Bool))) × (Fin n → Bool)) :=
    ((Finset.range n ×ˢ Finset.range (q + 2)) ×ˢ Finset.univ) ×ˢ
      (Set.toFinite (ASet ((p : ℝ) / q) d g n)).toFinset
  have h1 : (FragF d g ((p : ℝ) / q) n).card ≤ D.card := by
    refine Finset.card_le_card_of_surjOn
      (fun u => decF ((p : ℝ) / q) q H n u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2) fun w hw => ?_
    obtain ⟨c, h1, δ, h2, b₁, b₂, z, h3, rfl⟩ :=
      Frag_decode hd0 hd1 hp hpq hc hH hL hU hqn hn (mem_FragF.1 hw)
    exact ⟨(((c, δ), (b₁, b₂)), z), by simp [D, h1, h2, h3], rfl⟩
  refine h1.trans ?_
  have h2 : D.card = n * (q + 2) * (2 ^ H * 2 ^ q) * A ((p : ℝ) / q) d g n := by
    simp only [D, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [A, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  rw [h2]
  refine Nat.mul_le_mul_right _ ?_
  have h3 : q + 2 ≤ 4 * 2 ^ H := by have := Nat.lt_two_pow_self (n := H); omega
  have h4 : n ≤ (n + 2) ^ 2 := by nlinarith
  calc n * (q + 2) * (2 ^ H * 2 ^ q) ≤ (n + 2) ^ 2 * (4 * 2 ^ H) * (2 ^ H * 2 ^ q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h3)
    _ = C q H n := by unfold C; ring

/-! ### Irrational slopes -/

/-- Increments of the shifted floor counts. -/
noncomputable def shW (a : ℝ) (δ : ℕ) (s : ℕ) : Bool := clW a (δ + s)

lemma shW_count (ha0 : 0 < a) (ha : Irrational a) :
    ∃ F : ℕ → ℕ → Bool, ∀ δ, 1 ≤ δ → ∃ k ≤ n, ∀ s < n, shW a δ s = F k s := by
  classical
  -- counts after `δ - 1`, compared with the counts from the origin
  let N : ℕ → ℕ → ℕ := fun δ j => fl a (δ - 1 + j) - fl a (δ - 1)
  have hN : ∀ δ j, N δ j = fl a j ∨ N δ j = fl a j + 1 := fun δ j => by
    have h1 := fl_le ha0.le (δ - 1)
    have h2 := lt_fl a (δ - 1)
    have h3 := fl_le ha0.le j
    have h4 := lt_fl a j
    have h5 := fl_le ha0.le (δ - 1 + j)
    have h6 := lt_fl a (δ - 1 + j)
    push_cast at h5 h6
    have h7 : fl a (δ - 1) + fl a j < fl a (δ - 1 + j) + 1 := by
      have : ((fl a (δ - 1) + fl a j : ℕ) : ℝ) < ((fl a (δ - 1 + j) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have h8 : fl a (δ - 1 + j) < fl a (δ - 1) + fl a j + 2 := by
      have : ((fl a (δ - 1 + j) : ℕ) : ℝ) < ((fl a (δ - 1) + fl a j + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    simp only [N]; omega
  have hmono : ∀ δ δ', (∀ j, N δ j ≤ N δ' j) ∨ ∀ j, N δ' j ≤ N δ j := by
    have key : ∀ δ δ', ((δ - 1 : ℕ) : ℝ) * a - fl a (δ - 1) ≤ ((δ' - 1 : ℕ) : ℝ) * a - fl a (δ' - 1)
        → ∀ j, N δ j ≤ N δ' j := fun δ δ' h j => by
      have h5 := fl_le ha0.le (δ - 1 + j)
      have h6 : fl a (δ - 1) ≤ fl a (δ - 1 + j) := fl_mono ha0.le (Nat.le_add_right _ _)
      have h7 : N δ j + fl a (δ' - 1) ≤ fl a (δ' - 1 + j) := by
        refine (le_fl_iff ha0.le).2 ?_
        simp only [N]
        push_cast [Nat.cast_sub h6] at h5 ⊢
        linarith
      simp only [N] at h7 ⊢; omega
    intro δ δ'
    rcases le_total (((δ - 1 : ℕ) : ℝ) * a - fl a (δ - 1))
      (((δ' - 1 : ℕ) : ℝ) * a - fl a (δ' - 1)) with h | h
    · exact Or.inl (key _ _ h)
    · exact Or.inr (key _ _ h)
  let T : ℕ → ℕ := fun δ => ∑ j ∈ Finset.range n, (N δ (j + 1) - fl a (j + 1))
  have hT : ∀ δ, T δ ≤ n := fun δ => by
    calc T δ ≤ ∑ j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ => by
          rcases hN δ (j + 1) with h | h <;> omega
      _ = n := by simp
  have hinj : ∀ δ δ', T δ = T δ' → ∀ j ≤ n, N δ j = N δ' j := by
    have key : ∀ δ δ', T δ = T δ' → (∀ j, N δ j ≤ N δ' j) → ∀ j ≤ n, N δ j = N δ' j :=
      fun δ δ' h hle j hj => by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [N]
        have h1 := (Finset.sum_eq_sum_iff_of_le (s := Finset.range n)
          (f := fun j => N δ (j + 1) - fl a (j + 1)) (g := fun j => N δ' (j + 1) - fl a (j + 1))
          fun j _ => Nat.sub_le_sub_right (hle _) _).1 h (j - 1) (Finset.mem_range.2 (by omega))
        rw [Nat.sub_add_cancel hj0] at h1
        have h2 := hN δ j
        have h3 := hN δ' j
        omega
    intro δ δ' h
    rcases hmono δ δ' with h1 | h1
    · exact key _ _ h h1
    · exact fun j hj => (key _ _ h.symm h1 j hj).symm
  refine ⟨fun k s => if h : ∃ δ, 1 ≤ δ ∧ T δ = k then shW a h.choose s else false,
    fun δ hδ => ⟨T δ, hT δ, fun s hs => ?_⟩⟩
  have hex : ∃ δ', 1 ≤ δ' ∧ T δ' = T δ := ⟨δ, hδ, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  generalize hex.choose = δ' at *
  have key : ∀ δ, 1 ≤ δ → ∀ s, shW a δ s = decide (N δ (s + 1) ≠ N δ s) := fun δ hδ s => by
    unfold shW clW incWord
    rw [cl_irr ha0 ha, cl_irr ha0 ha]
    have e1 : δ - 1 + (s + 1) = δ + s := by omega
    have e2 : δ - 1 + s = δ + s - 1 := by omega
    have h1 : fl a (δ - 1) ≤ fl a (δ + s - 1) := fl_mono ha0.le (by omega)
    have h2 : fl a (δ - 1) ≤ fl a (δ + s) := fl_mono ha0.le (by omega)
    simp only [N, e1, e2]
    rw [decide_eq_decide]
    omega
  rw [key δ hδ, key δ' h1, hinj δ δ' h2.symm _ (by omega), hinj δ δ' h2.symm _ (by omega)]

/-- **Fragments of an irrational slope.** -/
theorem card_FragF_irr (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha : Irrational a) (hH : d ^ H < (1 - d) ^ 2) (hL : L a d ≤ g) :
    (FragF d g a n).card ≤ (n + 1) * 2 ^ H := by
  classical
  have hH0 := pow_lt_imp_pos hd0 hd1 hH
  obtain ⟨F, hF⟩ := shW_count (n := n) ha0 ha
  let D : Finset (ℕ × (Fin H → Bool)) := Finset.range (n + 1) ×ˢ Finset.univ
  have h1 : (FragF d g a n).card ≤ D.card := by
    refine Finset.card_le_card_of_surjOn
      (fun u => fun s : Fin n => if s + H ≤ n - 1 then F u.1 s else rd u.2 (n - 1 - s))
      fun w hw => ?_
    obtain ⟨x, o, i, hx, hx0, ho, hcnt, rfl⟩ := mem_FragF.1 hw
    obtain ⟨k, hk, hkF⟩ := hF (i - o) (by omega)
    refine ⟨(k, fun j => x (i + (n - 1 - j))), by simp [D]; omega, ?_⟩
    funext s
    have hs := s.2
    dsimp only
    split_ifs with h
    · rw [← hkF s hs, shW]
      have := forced_letter (x := x) (t := o) (l := i + (n - 1) - o) (j := i - o + s) hd0 hd1 ha0
        ha1 hH hL (hx _ hx0) (fun j hj hjl => ?_) (hcnt _ (by omega)) (by omega) (by omega)
        (by omega)
      · rw [← this]; congr 1; omega
      · refine lt_of_le_of_ne (hcnt j (by omega)) fun he => ?_
        have h1 : Irrational ((j : ℝ) * a) := by
          simpa using ha.natCast_mul (by omega : j ≠ 0)
        exact h1.ne_nat (cnt x o j) he.symm
    · rw [rd_mk (fun k => x (i + (n - 1 - k))) (by omega)]; congr 1; omega
  refine h1.trans (le_of_eq ?_)
  simp [D]

end SparseCooperationStaircase

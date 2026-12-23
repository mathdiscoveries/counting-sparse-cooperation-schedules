/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Outputs

/-!
# Dimension and periodic counting

Two-sided bounds for `P n` and `exp (n h)` by `A n`, and the limits.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d a g : ℝ} {x : ℕ → Bool} {n H p q : ℕ}

/-! ### Periodic words -/

lemma rep_add_mul (w : Fin n → Bool) (t k : ℕ) : rep w (t + k * n) = rep w t := by
  unfold rep
  split_ifs with hn
  · congr 1; exact Fin.ext (Nat.add_mul_mod_self_right _ _ _)
  · rfl

lemma rep_lt (hn : 0 < n) (w : Fin n → Bool) (i : Fin n) : rep w i = w i := by
  unfold rep
  rw [dite_eq_left hn]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)

lemma cnt_rep_mul (w : Fin n → Bool) (k : ℕ) : cnt (rep w) 0 (k * n) = k * cnt (rep w) 0 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : cnt (rep w) (k * n) n = cnt (rep w) 0 n := by
      rw [← zero_add (k * n), ← cnt_shift]
      exact cnt_congr fun i _ _ => rep_add_mul w i k
    rw [add_mul, one_mul, cnt_add, zero_add, ih, this]; ring

lemma cnt_rep_add (w : Fin n → Bool) (j : ℕ) :
    cnt (rep w) 0 (j + n) = cnt (rep w) 0 j + cnt (rep w) 0 n := by
  rw [add_comm j n, cnt_add, zero_add]
  have : cnt (rep w) n j = cnt (rep w) 0 j := by
    have h0 := cnt_shift (x := rep w) (t := 0) n j
    rw [zero_add] at h0
    rw [← h0]
    refine cnt_congr fun i _ _ => ?_
    have := rep_add_mul w i 1
    rwa [one_mul] at this
  omega

lemma sum_freq_cnt (x : ℕ → Bool) (N : ℕ) :
    |∑ i ∈ Finset.range N, freq x i - cnt x 0 N| ≤ 1 := by
  have h1 := Finset.sum_range_succ (freq x) N
  have h2 : ∑ i ∈ Finset.range (N + 1), freq x i = freq x 0 + cnt x 0 N := by
    have := sum_freq_split x 0 N
    simpa [add_comm] using this
  have e1 := freq_nonneg x 0
  have e2 := freq_le_one x 0
  have e3 := freq_nonneg x N
  have e4 := freq_le_one x N
  rw [abs_le]; constructor <;> linarith

lemma tendsto_rep (hn : 0 < n) (w : Fin n → Bool) :
    Tendsto (avg (freq (rep w))) atTop (𝓝 ((cnt (rep w) 0 n : ℝ) / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine tendsto_avg_of_bdd (K := n + 1) (Eventually.of_forall fun N => ?_)
  have h1 := sum_freq_cnt (rep w) N
  have hdm : N = N / n * n + N % n := by
    have := Nat.div_add_mod N n; rw [mul_comm n] at this; omega
  have hmod := Nat.mod_lt N hn
  have h2 := cnt_le (x := rep w) (t := N / n * n) (N % n)
  have h4 : (cnt (rep w) 0 N : ℝ) - cnt (rep w) 0 n / n * N =
      cnt (rep w) (N / n * n) (N % n) - cnt (rep w) 0 n / n * (N % n : ℕ) := by
    conv_lhs => rw [hdm]
    rw [cnt_add, zero_add, cnt_rep_mul]; push_cast; field_simp; ring
  have h5 : (cnt (rep w) (N / n * n) (N % n) : ℝ) ≤ (N % n : ℕ) := by exact_mod_cast h2
  have h6 : ((N % n : ℕ) : ℝ) ≤ n := by exact_mod_cast hmod.le
  have h7 : (cnt (rep w) 0 n : ℝ) / n * (N % n : ℕ) ≤ (N % n : ℕ) := by
    refine mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hn').2 ?_)
    exact_mod_cast cnt_le (x := rep w) (t := 0) n
  have h8 : (0 : ℝ) ≤ cnt (rep w) 0 n / n * (N % n : ℕ) := by positivity
  have h9 : (0 : ℝ) ≤ cnt (rep w) (N / n * n) (N % n) := Nat.cast_nonneg _
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma lowFreq_rep (hn : 0 < n) (w : Fin n → Bool) :
    lowFreq (rep w) = (cnt (rep w) 0 n : ℝ) / n := (tendsto_rep hn w).liminf_eq

/-- A date of maximal discrepancy in one period. -/
lemma exists_max_date (hn : 0 < n) (ha0 : 0 < a) (w : Fin n → Bool)
    (hw : (cnt (rep w) 0 n : ℝ) = n * a) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ rep w t = true ∧ ∀ j, (cnt (rep w) t j : ℝ) ≤ j * a := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n)
    (fun t => (cnt (rep w) 0 t : ℝ) - t * a) ⟨1, by simp; omega⟩
  rw [Finset.mem_Icc] at ht
  have hper : ∀ j k, (cnt (rep w) 0 (j + k * n) : ℝ) - (j + k * n : ℕ) * a =
      cnt (rep w) 0 j - j * a := fun j k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show j + (k + 1) * n = j + k * n + n by ring, cnt_rep_add, ← ih]
      push_cast [hw]; ring
  have hall : ∀ j, (cnt (rep w) 0 j : ℝ) - j * a ≤ cnt (rep w) 0 t - t * a := fun j => by
    have h1 := hmax (j % n + (if j % n = 0 then n else 0)) (by
      have := Nat.mod_lt j hn
      rw [Finset.mem_Icc]; split_ifs <;> omega)
    refine le_trans (le_of_eq ?_) h1
    have h2 := hper (j % n) (j / n)
    rw [show j % n + j / n * n = j by rw [mul_comm]; exact Nat.mod_add_div j n] at h2
    rw [h2]
    split_ifs with h0
    · have := hper (j % n) 1
      rw [one_mul] at this
      exact this.symm
    · rfl
  refine ⟨t, ht.1, ht.2, ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have h1 := hall i
    rw [cnt_succ, zero_add] at h1
    cases hv : rep w (i + 1) with
    | true => rfl
    | false => rw [hv] at h1; push_cast at h1; simp at h1; linarith
  · have h1 := hall (t + j)
    rw [cnt_add, zero_add] at h1
    push_cast at h1; linarith

/-- `P n ≤ n A n`. -/
theorem P_le_A (hd0 : 0 < d) (hd1 : d < 1) (hn : 0 < n)
    (hf : f d g = a) (ha0 : 0 < a) : P d g n ≤ n * A a d g n := by
  classical
  -- the string read from the date `t`
  let R : (Fin n → Bool) → ℕ → Fin n → Bool := fun w t i => rep w (t + 1 + i)
  have key : ∀ w : Fin n → Bool, rep w ∈ minimizers d g →
      ∃ t, 1 ≤ t ∧ t ≤ n ∧ R w t ∈ ASet a d g n := fun w hw => by
    have h1 : (cnt (rep w) 0 n : ℝ) = n * a := by
      have h2 := hw.2
      rw [lowFreq_rep hn, hf, div_eq_iff (by positivity)] at h2
      rw [h2, mul_comm]
    obtain ⟨t, h2, h3, h4, h5⟩ := exists_max_date hn ha0 w h1
    refine ⟨t, h2, h3, ?_⟩
    have z1 : ∀ i ≤ n, padOnes (R w t) i = rep w (t + i) := fun i hi => by
      cases i with
      | zero => rw [add_zero, h4]; rfl
      | succ i =>
        simp only [padOnes, R]; rw [dite_eq_left (by omega)]; congr 1; ring
    refine ⟨fun j _ hj => (le_fl_iff ha0.le).2 ?_, fun s hs hs1 => ?_⟩
    · refine le_trans (le_of_eq ?_) (h5 j)
      congr 1
      unfold cnt
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [zero_add, z1 _ (by omega)]
    · rw [z1 s hs] at hs1
      refine (hw.1.1 _ hs1).trans ?_
      have e1 : V d (rep w) (t + s) = V d (fun i => rep w (i + t)) s := by rw [V_shift, add_comm]
      rw [e1]
      refine V_mono_word hd0.le hd1 fun i _ hi => ?_
      rcases le_or_gt i n with h | h
      · rw [z1 i h, add_comm]; exact hi
      · cases i with
        | zero => rfl
        | succ i => simp only [padOnes]; rw [dite_eq_right (by omega)]
  have h1 : P d g n ≤ (Finset.Icc 1 n ×ˢ (Set.toFinite (ASet a d g n)).toFinset).card := by
    rw [P, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    choose! τ h1 h2 h3 using key
    refine Finset.card_le_card_of_injOn (fun w => (τ w, R w (τ w))) (fun w hw => ?_)
      fun w hw w' hw' he => ?_
    · have hw' : rep w ∈ minimizers d g := by simpa using hw
      simp [h1 w hw', h2 w hw', h3 w hw']
    · have e1 : τ w = τ w' := congrArg Prod.fst he
      have e2 : R w (τ w) = R w' (τ w) := by
        have := congrArg Prod.snd he
        dsimp only at this; rw [this, e1]
      generalize τ w = t at *
      have e3 : ∀ i, rep w (t + 1 + i) = rep w' (t + 1 + i) := fun i => by
        have h4 := congrFun e2 ⟨i % n, Nat.mod_lt i hn⟩
        simp only [R] at h4
        have h5 : t + 1 + i = t + 1 + i % n + i / n * n := by
          have := Nat.mod_add_div i n; rw [mul_comm n] at this; omega
        rw [h5, rep_add_mul, rep_add_mul]; exact h4
      funext i
      rw [← rep_lt hn w, ← rep_lt hn w', ← rep_add_mul w i (t + 1), ← rep_add_mul w' i (t + 1)]
      have h6 : (i : ℕ) + (t + 1) * n = t + 1 + (i + (t + 1) * (n - 1)) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [h6]; exact e3 _
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, A,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-! ### Concatenations are minimizers -/

lemma mem_minimizers₀_of (hx : Admissible d g x) (h : Tendsto (avg (freq x)) atTop (𝓝 a))
    (hf : f d g = a) : x ∈ minimizers₀ d g :=
  ⟨⟨hx, by rw [hf]; exact h.liminf_eq⟩, a, h⟩

/-- The common margin of concatenations. -/
noncomputable def marg (d g : ℝ) (p q H n : ℕ) : ℝ :=
  min (d ^ n * kap d q H) ((1 - d) * (U ((p : ℝ) / q) d - g))

lemma marg_nonneg (hd0 : 0 < d) (hd1 : d < 1) (hH : d ^ H < (1 - d) ^ 2)
    (hU : g ≤ U ((p : ℝ) / q) d) : 0 ≤ marg d g p q H n :=
  le_min (mul_pos (pow_pos hd0 n) (kap_pos hd0 hd1 hH)).le
    (mul_nonneg (sub_pos.2 hd1).le (sub_nonneg.2 hU))

lemma marg_pos (hd0 : 0 < d) (hd1 : d < 1) (hH : d ^ H < (1 - d) ^ 2)
    (hU : g < U ((p : ℝ) / q) d) : 0 < marg d g p q H n :=
  lt_min (mul_pos (pow_pos hd0 n) (kap_pos hd0 hd1 hH))
    (mul_pos (sub_pos.2 hd1) (sub_pos.2 hU))

lemma concat_admissible {d' : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) (hH : d ^ H < (1 - d) ^ 2) (hg : 0 < g) (hU : g ≤ U ((p : ℝ) / q) d)
    (hqn : q ∣ n) (hn : 0 < n)
    (hdd : ∀ x t, V d x t ≤ V d' x t + marg d g p q H n)
    {W : ℕ → Fin n → Bool} (hW : ∀ k, W k ∈ outF d g p q H n) : Admissible d' g (concat W) := by
  have hend : ∀ k, padOnes (W k) n = true := fun k => by
    obtain ⟨x, -, hx⟩ := mem_outF.1 (hW k)
    rw [← hx]; exact out_end hp hpq hqn _
  refine ⟨fun t ht => ?_, n - 1, ?_⟩
  · have h1 : g + marg d g p q H n ≤ _ := concat_pass hd0 hd1 hp hpq hc hH hg hU hqn hn hW ht
    linarith [hdd (concat W) t]
  · have := front_block hn hend 0 n le_rfl
    rw [hend 0, zero_mul, add_zero] at this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact this

lemma concat_freq (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q) (hqn : q ∣ n) (hn : 0 < n)
    {W : ℕ → Fin n → Bool} (hW : ∀ k, W k ∈ outF d g p q H n) :
    Tendsto (avg (freq (concat W))) atTop (𝓝 ((p : ℝ) / q)) := by
  refine concat_tendsto (hp.trans_le hpq) hpq hn (fun k => ?_) fun k => ?_
  · obtain ⟨x, -, hx⟩ := mem_outF.1 (hW k)
    rw [← hx]; exact out_end hp hpq hqn _
  · obtain ⟨x, -, hx⟩ := mem_outF.1 (hW k)
    rw [← hx]; exact out_cnt hp hpq hc hqn _

lemma eq_concat_blk {α : Type} [TopologicalSpace α] [DiscreteTopology α] (hn : 0 < n)
    (y : ℕ → α) (t : ℕ) : y t = blk n y (t / n) ⟨t % n, Nat.mod_lt t hn⟩ := by
  unfold blk
  simp only [mul_comm (t / n) n, Nat.div_add_mod]

lemma pathDim_ne_top {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    [Nonempty α] (S : Set (ℕ → α)) : pathDim S ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pathDim_le (n := 1) one_pos
    (Finset.univ : Finset (Fin 1 → α)) (M := Fintype.card (Fin 1 → α)) ?_ le_rfl
    fun x _ η hη => Eventually.frequently (Eventually.of_forall fun K => ?_))
  · exact_mod_cast Fintype.card_pos
  · have : bad (Finset.univ : Finset (Fin 1 → α)) x K = 0 := by
      induction K with
      | zero => have := bad_le_self (G := (Finset.univ : Finset (Fin 1 → α))) (y := x) 0; omega
      | succ K ih => rw [(bad_succ K).1 (Finset.mem_univ _), ih]
    rw [this]; push_cast; positivity

/-- `(log 2) dim 𝓜₀`. -/
noncomputable def h₀ (d g : ℝ) : ℝ := Real.log 2 * (pathDim (minimizers₀ d g)).toReal

lemma h_nonneg : 0 ≤ h d g :=
  mul_nonneg (Real.log_nonneg one_le_two) ENNReal.toReal_nonneg

lemma h₀_le : h₀ d g ≤ h d g :=
  mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (pathDim_ne_top _)
    (pathDim_mono fun _ hx => hx.1)) (Real.log_nonneg one_le_two)

lemma outF_pos (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hU : g ≤ U ((p : ℝ) / q) d) (hqn : q ∣ n) : (outF d g p q H n).Nonempty := by
  obtain ⟨x, hx⟩ := ASet_nonempty hd0 hd1 hp hpq hU hqn
  exact ⟨_, mem_outF.2 ⟨x, hx, rfl⟩⟩

/-- The outputs bound both counts from below, also at nearby discounts. -/
theorem outF_lower {d' : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hc : p.Coprime q) (hH : d ^ H < (1 - d) ^ 2) (hg : 0 < g) (hU : g ≤ U ((p : ℝ) / q) d)
    (hqn : q ∣ n) (hn : 0 < n)
    (hdd : ∀ x t, V d x t ≤ V d' x t + marg d g p q H n) (hf : f d' g = (p : ℝ) / q) :
    (outF d g p q H n).card ≤ P d' g n ∧
      Real.log (outF d g p q H n).card / n ≤ h₀ d' g := by
  classical
  have key : ∀ W : ℕ → Fin n → Bool, (∀ k, W k ∈ outF d g p q H n) →
      concat W ∈ minimizers₀ d' g := fun W hW =>
    mem_minimizers₀_of (concat_admissible hd0 hd1 hp hpq hc hH hg hU hqn hn hdd hW)
      (concat_freq hp hpq hc hqn hn hW) hf
  constructor
  · rw [P, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_le_card fun w hw => ?_
    have := (key (fun _ => w) fun _ => hw).1
    have e : concat (fun _ => w) = rep w := rfl
    rw [e] at this
    exact (Set.Finite.mem_toFinset _).2 this
  · have h1 := le_pathDim hn _ (outF_pos (H := H) hd0 hd1 hp hpq hU hqn)
    have h2 : {x : ℕ → Bool | ∀ k, blk n x k ∈ outF d g p q H n} ⊆ minimizers₀ d' g :=
      fun x hx => by
        have h3 := key (fun k => blk n x k) hx
        have h4 : concat (fun k => blk n x k) = x := by
          funext t
          unfold concat
          rw [dite_eq_left hn]; exact (eq_concat_blk hn x t).symm
        rwa [h4] at h3
    have h3 := (ENNReal.ofReal_le_iff_le_toReal (pathDim_ne_top _)).1 (h1.trans (pathDim_mono h2))
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := mul_le_mul_of_nonneg_left h3 hl.le
    refine le_trans (le_of_eq ?_) h4
    field_simp

/-- An upper bound for the dimension from a fragment count. -/
lemma h_le_of_card (hg : 0 < g) (hd : d ∈ Dom g) (hn : 0 < n) {M : ℝ} (hM : 1 ≤ M)
    (hF : ((FragF d g (f d g) n).card : ℝ) ≤ M) : h d g ≤ Real.log M / n := by
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  have h1 := pathDim_le hn (S := minimizers d g) (FragF d g (f d g) n) hM hF fun x hx η hη => by
    obtain ⟨δ, hδ, h1⟩ := bad_small hd0 hd1 ha0 ha1 hL hn hη
    obtain ⟨K₀, h2⟩ := h1 x hx.1
    exact ((frequently_block (freq_nonneg x) (freq_le_one x) ha0 hx.2.le hn hδ).and_eventually
      (eventually_ge_atTop K₀)).mono fun K hK => h2 K hK.2 hK.1
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (pathDim (minimizers d g)).toReal ≤ Real.log M / (n * Real.log 2) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (Real.log_nonneg hM) (by positivity)) h1
  have h3 := mul_le_mul_of_nonneg_left h2 hl.le
  refine h3.trans (le_of_eq ?_)
  field_simp

lemma C_pos : 0 < C q H n := by unfold C; positivity

/-- **Two-sided bounds, logarithmic form.** -/
theorem log_bounds (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hf : f d g = (p : ℝ) / q) (hH : d ^ H < (1 - d) ^ 2) (hqH : q ≤ H) (hqn : q ∣ n)
    (hn : 0 < n) :
    A ((p : ℝ) / q) d g n ≤ C q H n * P d g n ∧
    P d g n ≤ C q H n * A ((p : ℝ) / q) d g n ∧
    Real.log (A ((p : ℝ) / q) d g n) - Real.log (C q H n) ≤ n * h₀ d g ∧
    n * h d g ≤ Real.log (A ((p : ℝ) / q) d g n) + Real.log (C q H n) := by
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  rw [hf] at ha0 ha1 hL hU
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := marg_nonneg (n := n) (p := p) (q := q) hd0 hd1 hH hU
  obtain ⟨h1, h2⟩ := outF_lower (d' := d) hd0 hd1 hp hpq hc hH hg hU hqn hn
    (fun x t => by linarith) hf
  have h3 := A_le_outF (n := n) (g := g) hd0 hd1 hp hpq hc hH hL
  have hA := A_pos (n := n) (g := g) hd0 hd1 hp hpq hU hqn
  have hC := C_pos (q := q) (H := H) (n := n)
  have hJ : 0 < (outF d g p q H n).card := (outF_pos hd0 hd1 hp hpq hU hqn).card_pos
  have hA' : (0 : ℝ) < A ((p : ℝ) / q) d g n := by exact_mod_cast hA
  have hC' : (0 : ℝ) < C q H n := by exact_mod_cast hC
  have hJ' : (0 : ℝ) < (outF d g p q H n).card := by exact_mod_cast hJ
  refine ⟨h3.trans (Nat.mul_le_mul_left _ h1), ?_, ?_, ?_⟩
  · refine (P_le_A hd0 hd1 hn hf ha0).trans (Nat.mul_le_mul_right _ ?_)
    unfold C
    calc n ≤ (n + 2) ^ 2 * 1 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  · rw [div_le_iff₀ hn'] at h2
    have h4 : Real.log (A ((p : ℝ) / q) d g n) ≤
        Real.log (C q H n * (outF d g p q H n).card) :=
      Real.log_le_log hA' (by exact_mod_cast h3)
    rw [Real.log_mul hC'.ne' hJ'.ne'] at h4
    linarith
  · have h5 := card_FragF_le (n := n) (g := g) hd0 hd1 hp hpq hc hH hqH hL hU hqn hn
    rw [← hf] at h5
    have h6 := h_le_of_card hg hd hn (M := (C q H n * A (f d g) d g n : ℕ))
      (by rw [hf]; exact_mod_cast Nat.mul_pos hC hA) (by exact_mod_cast h5)
    rw [le_div_iff₀ hn', hf] at h6
    push_cast at h6
    rw [Real.log_mul hC'.ne' hA'.ne'] at h6
    linarith

/-! ### Limits -/

lemma exists_H (hd0 : 0 < d) (hd1 : d < 1) (q : ℕ) (K : ℝ) : ∃ H ≥ q, d ^ H * K < 1 := by
  have h1 : Tendsto (fun H : ℕ => d ^ H * K) atTop (𝓝 (0 * K)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd1).mul_const K
  rw [zero_mul] at h1
  obtain ⟨H, h2, h3⟩ := ((eventually_ge_atTop q).and (h1.eventually_lt_const one_pos)).exists
  exact ⟨H, h2, h3⟩

lemma exists_H' (hd0 : 0 < d) (hd1 : d < 1) (q : ℕ) : ∃ H ≥ q, d ^ H < (1 - d) ^ 2 := by
  obtain ⟨H, h1, h2⟩ := exists_H hd0 hd1 q ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹)
  exact ⟨H, h1, pow_lt_sq hd0 hd1 h2⟩

lemma tendsto_log_lin (c K : ℝ) :
    Tendsto (fun n : ℕ => (c * Real.log ((n : ℝ) + 2) + K) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := h1.comp h2
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / n) atTop (𝓝 (1 + 0)) := by
    have : Tendsto (fun n : ℕ => 1 + (2 : ℝ) / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    refine this.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h5 := ((h3.mul h4).const_mul c).add (tendsto_const_div_atTop_nhds_zero_nat K)
  simp only [zero_mul, mul_zero, add_zero] at h5
  refine h5.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have : (n : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

lemma tendsto_mul_q (hq : 0 < q) : Tendsto (fun m : ℕ => m * q) atTop atTop :=
  tendsto_id.atTop_mul_const' hq

lemma tendsto_log_C (q H : ℕ) : Tendsto (fun n : ℕ => Real.log (C q H n) / n) atTop (𝓝 0) := by
  refine (tendsto_log_lin 2 (Real.log (2 ^ (2 * H + q + 2)))).congr fun n => ?_
  unfold C
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow ((n : ℝ) + 2)]
  push_cast; ring

lemma h_bounds (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hf : f d g = (p : ℝ) / q) (hH : d ^ H < (1 - d) ^ 2) (hqH : q ≤ H) {m : ℕ} (hm : 0 < m) :
    h d g ≤ h₀ d g + 2 * (Real.log (C q H (m * q)) / (m * q : ℕ)) ∧
    |Real.log (P d g (m * q)) / (m * q : ℕ) - h d g| ≤
      2 * (Real.log (C q H (m * q)) / (m * q : ℕ)) := by
  have hq := hp.trans_le hpq
  have hn : 0 < m * q := Nat.mul_pos hm hq
  obtain ⟨h1, h2, h3, h4⟩ := log_bounds hg hd hp hpq hc hf hH hqH (dvd_mul_left q m) hn
  have hn' : (0 : ℝ) < (m * q : ℕ) := by exact_mod_cast hn
  obtain ⟨-, -, -, hU⟩ := f_spec hg hd
  rw [hf] at hU
  have hA := A_pos (n := m * q) (g := g) (Dom_pos hg hd) (Dom_lt hd) hp hpq hU (dvd_mul_left q m)
  have hC := C_pos (q := q) (H := H) (n := m * q)
  have hP : 0 < P d g (m * q) := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; omega
  have hA' : (0 : ℝ) < A ((p : ℝ) / q) d g (m * q) := by exact_mod_cast hA
  have hC' : (0 : ℝ) < C q H (m * q) := by exact_mod_cast hC
  have hP' : (0 : ℝ) < P d g (m * q) := by exact_mod_cast hP
  have h5 := Real.log_le_log hA' (by exact_mod_cast h1 :
    (A ((p : ℝ) / q) d g (m * q) : ℝ) ≤ C q H (m * q) * P d g (m * q))
  have h6 := Real.log_le_log hP' (by exact_mod_cast h2 :
    (P d g (m * q) : ℝ) ≤ C q H (m * q) * A ((p : ℝ) / q) d g (m * q))
  rw [Real.log_mul hC'.ne' hP'.ne'] at h5
  rw [Real.log_mul hC'.ne' hA'.ne'] at h6
  have h7 := mul_le_mul_of_nonneg_left (h₀_le (d := d) (g := g)) hn'.le
  generalize ((m * q : ℕ) : ℝ) = N at *
  constructor
  · have e : h₀ d g + 2 * (Real.log (C q H (m * q)) / N) =
        (N * h₀ d g + 2 * Real.log (C q H (m * q))) / N := by field_simp
    rw [e, le_div_iff₀ hn']; linarith
  · have e : Real.log (P d g (m * q)) / N - h d g = (Real.log (P d g (m * q)) - N * h d g) / N := by
      field_simp
    rw [e, abs_div, abs_of_pos hn', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [abs_le]; constructor <;> linarith

/-- **The exponential rate of periodic minimizers is `h`**, that is `log 2`
times the dimension. -/
theorem h_limit (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hf : f d g = (p : ℝ) / q) :
    Tendsto (fun m : ℕ => Real.log (P d g (m * q)) / (m * q : ℕ)) atTop (𝓝 (h d g)) := by
  obtain ⟨H, h1, h2⟩ := exists_H' (Dom_pos hg hd) (Dom_lt hd) q
  have h3 := ((tendsto_log_C q H).comp (tendsto_mul_q (hp.trans_le hpq))).const_mul 2
  rw [mul_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun m hm => ?_) h3
  exact (h_bounds hg hd hp hpq hc hf h2 h1 hm).2

lemma h_eq_h₀_rat (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p ≤ q) (hc : p.Coprime q)
    (hf : f d g = (p : ℝ) / q) : h₀ d g = h d g := by
  obtain ⟨H, h1, h2⟩ := exists_H' (Dom_pos hg hd) (Dom_lt hd) q
  have h3 := (((tendsto_log_C q H).comp (tendsto_mul_q (hp.trans_le hpq))).const_mul 2).const_add
    (h₀ d g)
  rw [mul_zero, add_zero] at h3
  refine le_antisymm h₀_le (ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun m hm => ?_))
  exact (h_bounds hg hd hp hpq hc hf h2 h1 hm).1

/-- Irrational levels have dimension zero. -/
theorem h_irr (hg : 0 < g) (hd : d ∈ Dom g) (hf : Irrational (f d g)) : h d g = 0 := by
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  obtain ⟨ha0, ha1, hL, hU⟩ := f_spec hg hd
  obtain ⟨H, -, hH⟩ := exists_H' hd0 hd1 0
  refine le_antisymm ?_ h_nonneg
  refine ge_of_tendsto (tendsto_log_lin 1 (Real.log (2 ^ H)))
    ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have h1 : ((FragF d g (f d g) n).card : ℝ) ≤ ((n : ℝ) + 2) * 2 ^ H := by
    have h2 := card_FragF_irr (n := n) hd0 hd1 ha0 ha1 hf hH hL
    have h3 : ((FragF d g (f d g) n).card : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ H := by exact_mod_cast h2
    refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine (h_le_of_card hg hd hn (one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) (one_le_pow₀ one_le_two)) h1).trans (le_of_eq ?_)
  rw [Real.log_mul (by positivity) (by positivity), one_mul]

/-- The level one has dimension zero. -/
theorem h_one (hf : f d g = 1) : h d g = 0 := by
  classical
  have h1 := pathDim_le (n := 1) one_pos (S := minimizers d g) ({fun _ => true}) (M := 1) le_rfl
    (by simp) fun x hx η hη => by
      have h2 : 1 - η < lowFreq x := by rw [hx.2, hf]; linarith
      refine ((eventually_lt_of_lt_liminf h2 (isBdd_ge (freq_nonneg x))).and
        (eventually_gt_atTop 0)).frequently.mono fun K ⟨hK, hK0⟩ => ?_
      have h3 : ∀ K, (bad ({fun _ => true} : Finset (Fin 1 → Bool)) x K : ℝ) +
          ∑ i ∈ Finset.range K, freq x i = K := by
        intro K
        induction K with
        | zero =>
          have := bad_le_self (G := ({fun _ => true} : Finset (Fin 1 → Bool))) (y := x) 0
          have : bad ({fun _ => true} : Finset (Fin 1 → Bool)) x 0 = 0 := by omega
          simp [this]
        | succ K ih =>
          rw [Finset.sum_range_succ]
          have hb : blk 1 x K ∈ ({fun _ => true} : Finset (Fin 1 → Bool)) ↔ x K = true := by
            rw [Finset.mem_singleton, funext_iff]
            simp [blk]
          cases hv : x K with
          | true =>
            rw [(bad_succ K).1 (hb.2 hv)]
            rw [show freq x K = 1 by simp [freq, hv]]; push_cast; linarith
          | false =>
            rw [(bad_succ K).2 (fun h => by rw [hb.1 h] at hv; cases hv)]
            rw [show freq x K = 0 by simp [freq, hv]]; push_cast; linarith
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
      unfold avg at hK
      rw [lt_div_iff₀ hK'] at hK
      linarith [h3 K]
  simp only [Real.log_one, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h1
  unfold h; rw [h1]; simp

/-- Every slope in `(0,1]` is irrational, one, or a reduced fraction below one. -/
lemma slope_cases (ha0 : 0 < a) (ha1 : a ≤ 1) : Irrational a ∨ a = 1 ∨
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ a = (p : ℝ) / q := by
  by_cases hi : Irrational a
  · exact Or.inl hi
  rcases ha1.eq_or_lt with h1 | h1
  · exact Or.inr (Or.inl h1)
  right; right
  unfold Irrational at hi
  push Not at hi
  obtain ⟨r, rfl⟩ := hi
  have hr0 : 0 < r := by exact_mod_cast ha0
  have hr1 : r < 1 := by exact_mod_cast h1
  have hn : 0 < r.num := Rat.num_pos.2 hr0
  have e : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hn.le
  refine ⟨r.num.toNat, r.den, by omega, ?_, ?_, ?_⟩
  · have := Rat.num_lt_denom_iff.2 hr1
    omega
  · have := r.reduced
    rwa [show r.num.natAbs = r.num.toNat by omega] at this
  · have h2 : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [h2]; exact_mod_cast (Rat.num_div_den r).symm

/-- **The two sets of minimizers have the same dimension.** -/
theorem dim_minimizers₀ (hg : 0 < g) (hd : d ∈ Dom g) :
    pathDim (minimizers₀ d g) = pathDim (minimizers d g) := by
  have h1 : h₀ d g = h d g := by
    obtain ⟨ha0, ha1, -, -⟩ := f_spec hg hd
    have h0 : 0 ≤ h₀ d g := mul_nonneg (Real.log_nonneg one_le_two) ENNReal.toReal_nonneg
    rcases slope_cases ha0 ha1 with h | h | ⟨p, q, hp, hpq, hc, h⟩
    · exact le_antisymm h₀_le (by rw [h_irr hg hd h]; exact h0)
    · exact le_antisymm h₀_le (by rw [h_one h]; exact h0)
    · exact h_eq_h₀_rat hg hd hp hpq.le hc h
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  exact (ENNReal.toReal_eq_toReal_iff' (pathDim_ne_top _) (pathDim_ne_top _)).1
    (mul_left_cancel₀ hl h1)

/-- **Finite two-sided bounds.** -/
theorem counting_bounds (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) (hqH : q ≤ H)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (hqn : q ∣ n) (hn : 0 < n) :
    (A ((p : ℝ) / q) d g n : ℝ) / C q H n ≤ min (P d g n : ℝ) (Real.exp (n * h d g)) ∧
    max (P d g n : ℝ) (Real.exp (n * h d g)) ≤ C q H n * A ((p : ℝ) / q) d g n := by
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  obtain ⟨h1, h2, h3, h4⟩ := log_bounds hg hd hp hpq.le hc hf (pow_lt_sq hd0 hd1 hH) hqH hqn hn
  obtain ⟨-, -, -, hU⟩ := f_spec hg hd
  rw [hf] at hU
  have hA := A_pos (n := n) (g := g) hd0 hd1 hp hpq.le hU hqn
  have hC := C_pos (q := q) (H := H) (n := n)
  have hA' : (0 : ℝ) < A ((p : ℝ) / q) d g n := by exact_mod_cast hA
  have hC' : (0 : ℝ) < C q H n := by exact_mod_cast hC
  have h5 := mul_le_mul_of_nonneg_left (h₀_le (d := d) (g := g)) (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨le_min ?_ ?_, max_le (by exact_mod_cast h2) ?_⟩
  · rw [div_le_iff₀ hC', mul_comm]; exact_mod_cast h1
  · rw [← Real.log_le_iff_le_exp (div_pos hA' hC'), Real.log_div hA'.ne' hC'.ne']; linarith
  · rw [← Real.le_log_iff_exp_le (mul_pos hC' hA'), Real.log_mul hC'.ne' hA'.ne']; linarith

/-- **A freely concatenable family.** -/
theorem concatenation_family (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) (hqn : q ∣ n) (hn : 0 < n) :
    ∃ J : Finset (Fin n → Bool), (A ((p : ℝ) / q) d g n : ℝ) / C q H n ≤ J.card ∧
      (∀ w ∈ J, ((∑ i, (w i).toNat : ℕ) : ℝ) = n * ((p : ℝ) / q)) ∧
      (∀ W : ℕ → Fin n → Bool, (∀ k, W k ∈ J) → concat W ∈ minimizers₀ d g) ∧
      (g < U ((p : ℝ) / q) d → ∃ μ > 0, ∀ W : ℕ → Fin n → Bool, (∀ k, W k ∈ J) →
        ∀ t, concat W t = true → g + μ ≤ V d (concat W) t) := by
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hH' := pow_lt_sq hd0 hd1 hH
  obtain ⟨-, -, hL, hU⟩ := f_spec hg hd
  rw [hf] at hU hL
  have hC' : (0 : ℝ) < C q H n := by exact_mod_cast C_pos
  have hm := marg_nonneg (n := n) (p := p) (q := q) hd0 hd1 hH' hU
  refine ⟨outF d g p q H n, ?_, fun w hw => ?_, fun W hW => ?_, fun hU' =>
    ⟨marg d g p q H n, marg_pos hd0 hd1 hH' hU', fun W hW t ht =>
      concat_pass hd0 hd1 hp hpq.le hc hH' hg hU hqn hn hW ht⟩⟩
  · rw [div_le_iff₀ hC', mul_comm]; exact_mod_cast A_le_outF hd0 hd1 hp hpq.le hc hH' hL
  · obtain ⟨x, -, rfl⟩ := mem_outF.1 hw
    have h1 := (real_ret (hp.trans hpq)).2 (out_cnt (H := H) hp hpq.le hc hqn x)
    rw [← h1, cnt, Finset.sum_range]
    norm_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add]; simp only [padOnes]; rw [dite_eq_left i.2]
  · exact mem_minimizers₀_of (concat_admissible hd0 hd1 hp hpq.le hc hH' hg hU hqn hn
      (fun x t => by linarith) hW) (concat_freq hp hpq.le hc hqn hn hW) hf

end SparseCooperationStaircase

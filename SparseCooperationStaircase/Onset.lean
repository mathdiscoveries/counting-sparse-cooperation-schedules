/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Swap

/-!
# Positivity, the onset rate and the endpoint value

Sparse families of swaps give lower bounds for the periodic counts, and the
exact reduction gives matching upper bounds.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d g r : ℝ} {p q m k K J : ℕ} {y σ : ℕ → Bool}

/-! ### Discounted sums of sparse words -/

/-- The complementary word. -/
def co (y : ℕ → Bool) : ℕ → Bool := fun i => !(y i)

lemma V_add_co (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℕ → Bool) (j : ℕ) :
    V r y j + V r (co y) j = r / (1 - r) := by
  rw [← V_ones hr0 hr1 j]
  unfold V
  rw [← (summable_V hr0 hr1 y j).tsum_add (summable_V hr0 hr1 (co y) j)]
  refine tsum_congr fun k => ?_
  unfold co
  cases y (j + (k + 1)) <;> simp

lemma V_sparse (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 1 ≤ K)
    (hσ : ∀ t t', σ t = true → σ t' = true → t < t' → t + K ≤ t') (j : ℕ) :
    V r σ j ≤ r / (1 - r ^ K) := by
  have hrK : r ^ K ≤ r := pow_le_of_le_one hr0 hr1.le (by omega)
  have h1 : 0 < 1 - r ^ K := by linarith
  have hc0 : 0 ≤ r / (1 - r ^ K) := div_nonneg hr0 h1.le
  have hD : 0 ≤ r / (1 - r) := div_nonneg hr0 (by linarith)
  have hc : r + r ^ K * (r / (1 - r ^ K)) = r / (1 - r ^ K) := by field_simp; ring
  have key : ∀ n j, V r σ j ≤ r / (1 - r ^ K) + r ^ n * (r / (1 - r)) := fun n => by
    induction n with
    | zero => intro j; have := V_le hr0 hr1 σ j; rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      intro j
      have hE : 0 ≤ r ^ n * (r / (1 - r)) := by positivity
      cases hv : σ (j + 1) with
      | false =>
        have h2 := mul_le_mul_of_nonneg_left (ih (j + 1)) hr0
        have h3 : r * (r / (1 - r ^ K)) ≤ r / (1 - r ^ K) := mul_le_of_le_one_left hc0 hr1.le
        rw [V_succ hr0 hr1, hv, pow_succ]
        simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
        linarith
      | true =>
        have h2 : ∑ i ∈ Finset.range K, r ^ (i + 1) * ((σ (j + (i + 1))).toNat : ℝ) = r := by
          rw [Finset.sum_eq_single 0]
          · simp [hv]
          · intro i hi h0
            cases hw : σ (j + (i + 1)) with
            | false => simp
            | true =>
              have := hσ _ _ hv hw (by omega)
              have := Finset.mem_range.1 hi
              omega
          · intro h; exact absurd (Finset.mem_range.2 hK) h
        have h3 := mul_le_mul_of_nonneg_left (ih (j + K)) (pow_nonneg hr0 K)
        have h4 := mul_le_mul_of_nonneg_right hrK hE
        rw [V_split hr0 hr1 σ j K, h2, pow_succ]
        linarith
  have h2 : Tendsto (fun n : ℕ => r / (1 - r ^ K) + r ^ n * (r / (1 - r))) atTop
      (𝓝 (r / (1 - r ^ K) + 0 * (r / (1 - r)))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _).const_add _
  rw [zero_mul, add_zero] at h2
  exact ge_of_tendsto' h2 fun n => key n j

lemma sparse_passes (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 1 ≤ K) {B : ℝ}
    (hB : r / (1 - r ^ K) ≤ B)
    (hσ : ∀ t t', co y t = true → co y t' = true → t < t' → t + K ≤ t') :
    Passes r (r / (1 - r) - B) y := fun j _ => by
  linarith [V_add_co hr0 hr1 y j, V_sparse hr0 hr1 hK hσ j]

lemma V_two (hr0 : 0 ≤ r) (hr1 : r < 1) {j u : ℕ} (hu : 1 ≤ u) (h1 : σ (j + 1) = true)
    (h2 : σ (j + (u + 1)) = true) : r + r ^ (u + 1) ≤ V r σ j := by
  have h := (summable_V hr0 hr1 σ j).sum_le_tsum {0, u} fun s _ => by positivity
  rw [Finset.sum_pair (by omega)] at h
  simp only [zero_add, h1, h2, pow_one, Bool.toNat_true, Nat.cast_one, mul_one] at h
  exact h

/-- Few charges force the zeros of a passing periodic word far apart. -/
lemma zeros_sparse (hr0 : 0 < r) (hr1 : r < 1) {B : ℝ} (hB : B < r + r ^ k) (hm : 0 < m)
    (hy : Passes r (r / (1 - r) - B) y) (hper : ∀ i c, y (i + c * m) = y i)
    (h1 : ∃ j, y j = true) (t t' : ℕ) (ht : co y t = true) (ht' : co y t' = true)
    (htt : t < t') : t + k ≤ t' := by
  by_contra hlt
  obtain ⟨j₀, hj₀⟩ := h1
  have hco : ∀ i c, co y (i + c * m) = co y i := fun i c => by unfold co; rw [hper]
  set s := (j₀ + 1) * m
  have hs : j₀ < s := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hm)
  have hT : co y (t + s) = true := by rw [hco, ht]
  have hT' : co y (t' + s) = true := by rw [hco, ht']
  set j := Nat.findGreatest (fun i => y i = true) (t + s)
  have hj1 : y j = true :=
    Nat.findGreatest_spec (P := fun i => y i = true) (by omega : j₀ ≤ t + s) hj₀
  have hj2 : j ≤ t + s := Nat.findGreatest_le _
  have hj3 : ∀ i, j < i → i ≤ t + s → co y i = true := fun i h2 h3 => by
    have := Nat.findGreatest_is_greatest h2 h3
    unfold co; simpa using this
  have hj4 : j ≠ t + s := fun h => by
    rw [h] at hj1; unfold co at hT; rw [hj1] at hT; cases hT
  have hj5 := hj3 (j + 1) (by omega) (by omega)
  have hV := V_add_co hr0.le hr1 y j
  have hp := hy j hj1
  have fin : ∀ u, 1 ≤ u → u + 1 ≤ k → co y (j + (u + 1)) = true → False := fun u hu1 hu2 hu3 => by
    have h2 := V_two hr0.le hr1 hu1 hj5 hu3
    have h3 : r ^ k ≤ r ^ (u + 1) := pow_le_pow_of_le_one hr0.le hr1.le hu2
    linarith
  by_cases h : j + 1 = t + s
  · refine fin (t' - t) (by omega) (by omega) ?_
    rw [show j + (t' - t + 1) = t' + s by omega]; exact hT'
  · exact fin 1 le_rfl (by omega) (hj3 _ (by omega) (by omega))

/-! ### Growth rates along multiples -/

section growth
variable (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
  (hf : f d g = (p : ℝ) / q)
include hg hd hp hpq hc hf

lemma h_limit_mul (hk : 0 < k) :
    Tendsto (fun c : ℕ => Real.log (P d g (k * c * q)) / (k * c * q : ℕ)) atTop (𝓝 (h d g)) :=
  (h_limit hg hd hp hpq.le hc hf).comp
    (tendsto_atTop_mono (fun c => Nat.le_mul_of_pos_left c hk) tendsto_id)

omit hg hd hc hf in
lemma tendsto_rate (hk : 0 < k) (X C : ℝ) :
    Tendsto (fun c : ℕ => (C + c * X) / (k * c * q : ℕ)) atTop (𝓝 (X / (k * q))) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (hp.trans hpq).ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (C / (k * q))).add_const (X / (k * q))
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast; field_simp

lemma h_le_of_growth (hk : 0 < k) {X : ℕ} (hX : 0 < X) {C : ℝ} (hC : 1 ≤ C)
    (hgr : ∀ c, 0 < c → (P d g (k * c * q) : ℝ) ≤ C * (X : ℝ) ^ c) :
    h d g ≤ Real.log X / (k * q) := by
  refine le_of_tendsto_of_tendsto (h_limit_mul hg hd hp hpq hc hf hk)
    (tendsto_rate hp hpq hk (Real.log X) (Real.log C)) ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  rcases Nat.eq_zero_or_pos (P d g (k * c * q)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have := Real.log_nonneg hC
    have := Real.log_nonneg hX'
    positivity
  · refine (Real.log_le_log (by exact_mod_cast h0) (hgr c hc)).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

lemma le_h_of_growth (hk : 0 < k) {X : ℕ} (hX : 0 < X) {C : ℝ} (hC : 0 < C)
    (hgr : ∀ c, 0 < c → (X : ℝ) ^ c ≤ C * P d g (k * c * q)) :
    Real.log X / (k * q) ≤ h d g := by
  refine le_of_tendsto_of_tendsto (tendsto_rate hp hpq hk (Real.log X) (-Real.log C))
    (h_limit_mul hg hd hp hpq hc hf hk) ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 := hgr c hc
  have h2 : (0 : ℝ) < P d g (k * c * q) :=
    pos_of_mul_pos_right ((pow_pos hX' c).trans_le h1) hC.le
  have h3 := Real.log_le_log (pow_pos hX' c) h1
  rw [Real.log_mul hC.ne' h2.ne', Real.log_pow] at h3
  linarith

/-! ### Sparse families -/

omit hg hd hp hpq hc hf in
/-- The word whose zeros are the dates at offset `e b` in block `b` of length
`l`: one zero in each block with `e b < l`. -/
def blkW (l : ℕ) (e : ℕ → ℕ) (i : ℕ) : Bool := decide (i % l ≠ e (i / l))

omit hg hd hp hpq hc hf in
lemma blkW_sparse {e : ℕ → ℕ} (he : ∀ b, e b < J) (t t' : ℕ)
    (ht : co (blkW (K + J) e) t = true) (ht' : co (blkW (K + J) e) t' = true) (h : t < t') :
    t + K ≤ t' := by
  simp only [co, blkW, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at ht ht'
  have h1 := Nat.mod_add_div t (K + J)
  have h2 := Nat.mod_add_div t' (K + J)
  have h3 := he (t / (K + J))
  rcases (Nat.div_le_div_right (c := K + J) h.le).eq_or_lt with h4 | h4
  · rw [h4] at ht h1; omega
  · have h5 := Nat.mul_le_mul_left (K + J) (Nat.succ_le_of_lt h4)
    rw [Nat.mul_succ] at h5
    omega

omit hg hd hp hpq hc hf in
lemma rep_blkW {l c : ℕ} (hl : 0 < l) (hc0 : 0 < c) (e : Fin c → ℕ) :
    rep (fun i : Fin (l * c) => blkW l (fun b => e ⟨b % c, Nat.mod_lt _ hc0⟩) i) =
      blkW l (fun b => e ⟨b % c, Nat.mod_lt _ hc0⟩) := by
  funext t
  unfold rep
  rw [dite_eq_left (Nat.mul_pos hl hc0)]
  unfold blkW
  dsimp only
  simp only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- One swap in the first `J` sites of every block of `K+J` sites. -/
theorem le_h_sparse (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hB : d ^ q / (1 - (d ^ q) ^ K) ≤ budget ((p : ℝ) / q) d g) :
    Real.log J / ((K + J : ℕ) * q) ≤ h d g := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  obtain ⟨-, -, -, hU⟩ := f_spec hg hd
  rw [hf] at hU
  refine le_h_of_growth hg hd hp hpq hc hf (by omega) hJ one_pos fun c hc0 => ?_
  rw [one_mul]
  have hl : 0 < K + J := by omega
  have hm : 0 < (K + J) * c := Nat.mul_pos hl hc0
  let W : (Fin c → Fin J) → Fin ((K + J) * c) → Bool := fun e i =>
    blkW (K + J) (fun b => ((e ⟨b % c, Nat.mod_lt _ hc0⟩ : Fin J) : ℕ)) i
  have hW : ∀ e, rep (W e) =
      blkW (K + J) fun b => ((e ⟨b % c, Nat.mod_lt _ hc0⟩ : Fin J) : ℕ) := fun e =>
    rep_blkW hl hc0 fun b => ((e b : Fin J) : ℕ)
  have hW1 : ∀ e, ∃ j, W e j = true := fun e => by
    refine ⟨⟨J, by nlinarith⟩, ?_⟩
    simp only [W, blkW, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : J < K + J)]
    exact (Fin.is_lt _).ne'
  have hmem : ∀ e, W e ∈ QSet (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g)
      ((K + J) * c) := fun e =>
    ⟨hW1 e, sparse_passes hr0.le hr1 hK hB (by rw [hW]; exact blkW_sparse fun b => Fin.is_lt _)⟩
  have hinj : Function.Injective W := fun e e' he => funext fun b => by
    have hb : (K + J) * b + e b < (K + J) * c := by
      have h1 := Nat.mul_le_mul_left (K + J) (Nat.succ_le_of_lt b.2)
      rw [Nat.mul_succ] at h1
      have := (e b).2; omega
    have h1 := congrFun he ⟨(K + J) * b + e b, hb⟩
    have h2 : ((K + J) * (b : ℕ) + e b) % (K + J) = e b := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := (e b).2; omega)
    have h3 : ((K + J) * (b : ℕ) + e b) / (K + J) = b := by
      rw [Nat.mul_add_div hl, Nat.div_eq_of_lt (by have := (e b).2; omega), add_zero]
    simp only [W, blkW, h2, h3, Nat.mod_eq_of_lt b.2, Fin.eta, ne_eq, not_true_eq_false,
      decide_false] at h1
    have h4 := of_decide_eq_false h1.symm
    exact Fin.ext (not_not.1 h4)
  have h1 : Function.Injective fun e => swapWord ((p : ℝ) / q) q ((K + J) * c) (W e) ⟨0, hq⟩ :=
    fun e e' he => hinj (congrArg Prod.fst (swapWord_injOn hp hpq hc hm
      (show (W e, (⟨0, hq⟩ : Fin q)) ∈ _ from hW1 e)
      (show (W e', (⟨0, hq⟩ : Fin q)) ∈ _ from hW1 e') he))
  have h2 := Set.ncard_le_ncard (s := (fun e => swapWord ((p : ℝ) / q) q ((K + J) * c) (W e)
      ⟨0, hq⟩) '' univ) (t := {w | rep w ∈ minimizers d g})
    (by rintro _ ⟨e, -, rfl⟩; exact swapWord_mem hd0 hd1 hp hpq hc hU hf hm (hmem e) _)
    (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ h1, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  exact_mod_cast h2

omit hg hd hp hpq hc hf in
lemma Q_le (hr0 : 0 < r) (hr1 : r < 1) {B : ℝ} (hk : 1 ≤ k) (hB : B < r + r ^ k) {c : ℕ}
    (hc0 : 0 < c) : Q r (r / (1 - r) - B) (k * c) ≤ (k + 1) ^ c := by
  have hm : 0 < k * c := Nat.mul_pos hk hc0
  let ψ : (Fin c → Fin (k + 1)) → Fin (k * c) → Bool := fun φ i =>
    decide ((i : ℕ) % k ≠ φ ⟨i / k, Nat.div_lt_of_lt_mul i.2⟩)
  have hsub : QSet r (r / (1 - r) - B) (k * c) ⊆ ψ '' univ := by
    rintro y ⟨⟨j, hj⟩, hy⟩
    have hz := zeros_sparse hr0 hr1 hB hm hy (fun i c' => rep_add_mul y i c')
      ⟨j, by rw [rep_lt hm, hj]⟩
    have hz' : ∀ i i' : Fin (k * c), y i = false → y i' = false → (i : ℕ) / k = i' / k → i = i' :=
      fun i i' h1 h2 h3 => by
        have e1 := Nat.mod_add_div i k
        have e2 := Nat.mod_add_div i' k
        have e3 := Nat.mod_lt i hk
        have e4 := Nat.mod_lt i' hk
        rw [h3] at e1
        have a1 : co (rep y) i = true := by unfold co; rw [rep_lt hm, h1]; rfl
        have a2 : co (rep y) i' = true := by unfold co; rw [rep_lt hm, h2]; rfl
        rcases lt_trichotomy (i : ℕ) i' with h | h | h
        · have := hz _ _ a1 a2 h; omega
        · exact Fin.ext h
        · have := hz _ _ a2 a1 h; omega
    have hex : ∀ b : Fin c, ∃ e : Fin (k + 1), ∀ i : Fin (k * c), (i : ℕ) / k = b →
        (y i = false ↔ (i : ℕ) % k = e) := fun b => by
      by_cases h : ∃ i : Fin (k * c), (i : ℕ) / k = b ∧ y i = false
      · obtain ⟨i, h1, h2⟩ := h
        refine ⟨⟨i % k, (Nat.mod_lt _ hk).trans (Nat.lt_succ_self k)⟩, fun i' h3 => ⟨fun h4 => ?_,
          fun h4 => ?_⟩⟩
        · rw [hz' i' i h4 h2 (h3.trans h1.symm)]
        · have : i' = i := Fin.ext (by
            have e1 := Nat.mod_add_div i k
            have e2 := Nat.mod_add_div i' k
            rw [h1] at e1; rw [h3, h4] at e2; dsimp only at e2; omega)
          rw [this, h2]
      · refine ⟨⟨k, Nat.lt_succ_self k⟩, fun i h3 => ⟨fun h4 => absurd ⟨i, h3, h4⟩ h, fun h4 => ?_⟩⟩
        exact absurd h4 (Nat.mod_lt _ hk).ne
    choose φ hφ using hex
    refine ⟨φ, mem_univ _, funext fun i => ?_⟩
    have h1 := hφ ⟨i / k, Nat.div_lt_of_lt_mul i.2⟩ i rfl
    simp only [ψ]
    cases hv : y i with
    | false => exact decide_eq_false (not_not.2 (h1.1 hv))
    | true => exact decide_eq_true fun h2 => by rw [h1.2 h2] at hv; cases hv
  calc Q r (r / (1 - r) - B) (k * c) ≤ (ψ '' univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (univ : Set (Fin c → Fin (k + 1))).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = (k + 1) ^ c := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]

theorem h_le_sparse (hk : 1 ≤ k)
    (hcase : d + d ^ q < 1 ∨ budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2))
    (hB : budget ((p : ℝ) / q) d g < d ^ q + (d ^ q) ^ k) :
    h d g ≤ Real.log (k + 1 : ℕ) / (k * q) := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le (Dom_lt hd) hq.ne'
  refine h_le_of_growth hg hd hp hpq hc hf hk (Nat.succ_pos k) (C := q)
    (by exact_mod_cast hq) fun c hc0 => ?_
  rw [P_eq_Q hg hd hp hpq hc hf hcase (Nat.mul_pos hk hc0)]
  have := Nat.mul_le_mul_left q (Q_le (pow_pos hd0 q) hr1 hk hB hc0)
  exact_mod_cast this

/-- **Onset of positive dimension.** -/
theorem h_pos_iff : 0 < h d g ↔ d ^ q < budget ((p : ℝ) / q) d g := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · intro hpos
    by_contra hB
    have hB := not_lt.1 hB
    have h1 : d ^ q < d ^ (q - 1) := pow_lt_pow_right_of_lt_one₀ hd0 hd1 (by omega)
    have h2 : 0 < (d ^ q) ^ 2 := by positivity
    have h3 : ∀ᶠ k : ℕ in atTop, h d g ≤ (1 * Real.log ((k : ℝ) + 2) + 0) / k := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      refine (h_le_sparse hg hd hp hpq hc hf hk (Or.inr (lt_min (by linarith) (by linarith)))
        (by have := pow_pos hr0 k; linarith)).trans ?_
      rw [one_mul, add_zero]
      refine div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by positivity) ?_) hk' ?_
      · push_cast; linarith
      · exact le_mul_of_one_le_right hk'.le hq'
    exact absurd (ge_of_tendsto (tendsto_log_lin 1 0) h3) (not_le.2 hpos)
  · intro hB
    have h1 : Tendsto (fun K : ℕ => d ^ q / (1 - (d ^ q) ^ K)) atTop (𝓝 (d ^ q / (1 - 0))) :=
      tendsto_const_nhds.div ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_sub 1)
        (by norm_num)
    rw [sub_zero, div_one] at h1
    obtain ⟨K, h2, h3⟩ := ((h1.eventually_lt_const hB).and (eventually_ge_atTop 1)).exists
    refine lt_of_lt_of_le ?_ (le_h_sparse hg hd hp hpq hc hf h3 (by norm_num : 1 ≤ 2) h2.le)
    have : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
    positivity

/-- When `d + d^q < 1` the entropy on the plateau is at most `log 2 / q`. -/
theorem h_le_log_two (hcase : d + d ^ q < 1) : h d g ≤ Real.log 2 / q := by
  have hq : 0 < q := hp.trans hpq
  have h1 := h_le_of_growth hg hd hp hpq hc hf one_pos (X := 2) two_pos (C := q)
    (by exact_mod_cast hq) fun c hc0 => by
      rw [one_mul, P_eq_Q hg hd hp hpq hc hf (Or.inl hcase) hc0]
      have h2 : Q (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g) c ≤ 2 ^ c := by
        refine (Set.ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans_eq ?_
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool]
      exact_mod_cast Nat.mul_le_mul_left q h2
  simpa using h1

end growth

lemma Q_zero (hr0 : 0 ≤ r) (m : ℕ) : Q r 0 m = 2 ^ m - 1 := by
  have h1 : QSet r 0 m = univ \ {fun _ => false} := by
    ext y
    constructor
    · rintro ⟨⟨j, hj⟩, -⟩
      refine ⟨mem_univ _, fun h => ?_⟩
      rw [mem_singleton_iff.1 h] at hj; cases hj
    · rintro ⟨-, h⟩
      refine ⟨?_, fun j _ => V_nonneg hr0 _ _⟩
      by_contra h2
      push Not at h2
      exact h (funext fun j => by simpa using h2 j)
  rw [Q, h1, Set.ncard_sdiff_singleton_of_mem (mem_univ _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

lemma budget_L (hd0 : 0 < d) (hd1 : d < 1) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    budget ((p : ℝ) / q) d (L ((p : ℝ) / q) d) = d ^ q / (1 - d ^ q) := by
  have : 1 - d ≠ 0 := by linarith
  rw [L_rat hd0.le hd1 hp hpq.le hc, budget]
  field_simp; ring

/-- **Endpoint value.** -/
theorem endpoint_value (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hL : L ((p : ℝ) / q) d = g) (hcase : d + d ^ q < 1) :
    h d g = Real.log 2 / q ∧ ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hf : f d g = (p : ℝ) / q := f_eq hd0 hd1 (slope_pos hp hq) (slope_le_one hpq.le) hL.le
    (hL ▸ L_le_U hd0.le hd1 (slope_pos hp hq) (slope_le_one hpq.le))
  have hP : ∀ m, 0 < m → P d g (m * q) = q * (2 ^ m - 1) := fun m hm => by
    rw [P_eq_Q hg hd hp hpq hc hf (Or.inl hcase) hm, ← hL, budget_L hd0 hd1 hp hpq hc, sub_self,
      Q_zero (pow_pos hd0 q).le]
  refine ⟨le_antisymm (h_le_log_two hg hd hp hpq hc hf hcase) ?_, hP⟩
  have h1 := le_h_of_growth hg hd hp hpq hc hf one_pos (X := 2) two_pos (C := 2) two_pos
    fun c hc0 => by
      rw [one_mul, hP c hc0]
      have h2 : 2 ^ c ≤ 2 * (q * (2 ^ c - 1)) := by
        have h3 : 2 ≤ 2 ^ c := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ c := Nat.pow_le_pow_right two_pos hc0
        have h4 : 2 ^ c - 1 ≤ q * (2 ^ c - 1) := Nat.le_mul_of_pos_left _ hq
        omega
      exact_mod_cast h2
  simpa using h1

/-! ### Rigidity for small budgets -/

lemma rep_ones (hm : 0 < m) : rep (fun _ : Fin m => true) = fun _ => true := by
  funext t
  unfold rep
  rw [dite_eq_left hm]

/-- If `B ≤ r`, only the word of ones passes the tests of `Q_m`. -/
lemma QSet_rigid (hr0 : 0 < r) (hr1 : r < 1) {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ r) (hm : 0 < m) :
    QSet r (r / (1 - r) - B) m = {fun _ => true} := by
  ext y
  constructor
  · rintro ⟨⟨j, hj⟩, hy⟩
    have hz := zeros_sparse (k := m + 1) hr0 hr1
      (by have := pow_pos hr0 (m + 1); linarith) hm hy (fun i c => rep_add_mul y i c)
      ⟨j, by rw [rep_lt hm, hj]⟩
    refine mem_singleton_iff.2 (funext fun i => ?_)
    by_contra h
    have h0 : y i = false := by simpa using h
    have h1 : co (rep y) i = true := by unfold co; rw [rep_lt hm, h0]; rfl
    have h2 : co (rep y) (i + 1 * m) = true := by
      unfold co at h1 ⊢; rw [rep_add_mul]; exact h1
    have := hz _ _ h1 h2 (by omega)
    omega
  · intro h
    rw [mem_singleton_iff.1 h]
    refine ⟨⟨⟨0, hm⟩, rfl⟩, fun j _ => ?_⟩
    rw [rep_ones hm, V_ones hr0.le hr1]
    linarith

lemma swapped_ones (a : ℝ) (q : ℕ) : swapped a q (fun _ => true) = floorWord a := by
  funext i
  simp [swapped]

lemma swapWord_ones (hm : 0 < m) (a : ℝ) (s : Fin q) :
    swapWord a q m (fun _ => true) s = fun t : Fin (m * q) => floorWord a (t + s) := by
  funext t
  unfold swapWord
  rw [rep_ones hm, swapped_ones]

/-- The periods of the floor word of slope `p/q` are the multiples of `q`. -/
lemma floorWord_period (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (k : ℕ) :
    (∀ i, floorWord ((p : ℝ) / q) (i + k) = floorWord ((p : ℝ) / q) i) ↔ q ∣ k := by
  have hq : 0 < q := hp.trans hpq
  constructor
  · intro h
    have h1 : swapWord ((p : ℝ) / q) q 1 (fun _ => true) ⟨k % q, Nat.mod_lt _ hq⟩ =
        swapWord ((p : ℝ) / q) q 1 (fun _ => true) ⟨0, hq⟩ := by
      rw [swapWord_ones one_pos, swapWord_ones one_pos]
      funext t
      dsimp only
      rw [add_zero, ← h t, ← floorWord_add hq (t + k % q) (k / q)]
      congr 1
      rw [add_assoc, Nat.mod_add_div']
    have h2 := congrArg (fun z => (z.2 : ℕ)) (swapWord_injOn hp hpq hc one_pos
      (show ((fun _ => true, ⟨k % q, Nat.mod_lt _ hq⟩) : (Fin 1 → Bool) × Fin q) ∈ _ from
        ⟨0, rfl⟩)
      (show ((fun _ => true, ⟨0, hq⟩) : (Fin 1 → Bool) × Fin q) ∈ _ from ⟨0, rfl⟩) h1)
    exact Nat.dvd_of_mod_eq_zero h2
  · rintro ⟨c, rfl⟩ i
    rw [Nat.mul_comm, floorWord_add hq]

/-- **Rigidity.** If `B ≤ d^q`, the periodic minimizers of length `m q` are the
`q` phases of the floor word, each of least period `q`. -/
theorem rigidity (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
    (hf : f d g = (p : ℝ) / q) (hB : budget ((p : ℝ) / q) d g ≤ d ^ q) (hm : 0 < m) :
    {w : Fin (m * q) → Bool | rep w ∈ minimizers d g} =
        range (fun (s : Fin q) (t : Fin (m * q)) => floorWord ((p : ℝ) / q) (t + s)) ∧
      P d g (m * q) = q ∧
      ∀ w : Fin (m * q) → Bool, rep w ∈ minimizers d g →
        ∀ k, (∀ t, rep w (t + k) = rep w t) ↔ q ∣ k := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  obtain ⟨-, -, -, hU⟩ := f_spec hg hd
  rw [hf] at hU
  have hB0 : 0 ≤ budget ((p : ℝ) / q) d g := div_nonneg (sub_nonneg.2 hU) (by linarith)
  have hcase : d + d ^ q < 1 ∨
      budget ((p : ℝ) / q) d g < min (d ^ (q - 1)) (d ^ q + (d ^ q) ^ 2) := by
    have h1 : d ^ q < d ^ (q - 1) := pow_lt_pow_right_of_lt_one₀ hd0 hd1 (by omega)
    have h2 : 0 < (d ^ q) ^ 2 := by positivity
    exact Or.inr (lt_min (by linarith) (by linarith))
  have hQ := QSet_rigid hr0 hr1 hB0 hB hm
  have hset : {w : Fin (m * q) → Bool | rep w ∈ minimizers d g} =
      range (fun (s : Fin q) (t : Fin (m * q)) => floorWord ((p : ℝ) / q) (t + s)) := by
    rw [← (reduction_bijOn hg hd hp hpq hc hf hcase hm).image_eq, hQ]
    ext w
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, -⟩, rfl⟩
      have hy : y = fun _ => true := hy
      subst hy
      exact ⟨s, (swapWord_ones hm _ s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(fun _ => true, s), ⟨rfl, mem_univ _⟩, swapWord_ones hm _ s⟩
  refine ⟨hset, ?_, fun w hw k => ?_⟩
  · rw [P_eq_Q hg hd hp hpq hc hf hcase hm, Q, hQ, Set.ncard_singleton, mul_one]
  · have hw' : w ∈ {w : Fin (m * q) → Bool | rep w ∈ minimizers d g} := hw
    rw [hset] at hw'
    obtain ⟨s, rfl⟩ := hw'
    have e : rep (fun t : Fin (m * q) => floorWord ((p : ℝ) / q) (t + s)) =
        fun t => floorWord ((p : ℝ) / q) (t + s) := by
      rw [← swapWord_ones hm, rep_swapWord hp hpq hm, rep_ones hm, swapped_ones]
    rw [e, ← floorWord_period hp hpq hc k]
    constructor
    · intro h i
      have h1 := h (i + s * (q - 1))
      have h2 : i + s * (q - 1) + k + s = i + k + s * q := by
        obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      have h3 : i + s * (q - 1) + s = i + s * q := by
        obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      dsimp only at h1
      rwa [h2, h3, floorWord_add hq, floorWord_add hq] at h1
    · intro h t
      dsimp only
      rw [← h (t + s)]
      congr 1
      omega

/-! ### Independent swaps at the multiples of `k` -/

/-- The word with letter `e b` at `k b` and ones elsewhere. -/
def togW (k : ℕ) (e : ℕ → Bool) (i : ℕ) : Bool := if i % k = 0 then e (i / k) else true

lemma togW_sparse {e : ℕ → Bool} (t t' : ℕ) (ht : co (togW k e) t = true)
    (ht' : co (togW k e) t' = true) (h : t < t') : t + k ≤ t' := by
  have aux : ∀ t, co (togW k e) t = true → k ∣ t := fun t ht => by
    by_contra h
    have h1 : t % k ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
    simp [co, togW, h1] at ht
  obtain ⟨a, rfl⟩ := aux t ht
  obtain ⟨b, rfl⟩ := aux t' ht'
  have h1 : a < b := lt_of_mul_lt_mul_left h (Nat.zero_le k)
  have h2 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h1)
  rwa [Nat.mul_succ] at h2

lemma rep_togW {c : ℕ} (hk : 0 < k) (hc0 : 0 < c) (e : Fin c → Bool) :
    rep (fun i : Fin (k * c) => togW k (fun b => e ⟨b % c, Nat.mod_lt _ hc0⟩) i) =
      togW k (fun b => e ⟨b % c, Nat.mod_lt _ hc0⟩) := by
  funext t
  unfold rep
  rw [dite_eq_left (Nat.mul_pos hk hc0)]
  unfold togW
  dsimp only
  simp only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- If `r/(1-r^k) ≤ B` with `k ≥ 2`, swaps may be made independently at the
multiples of `k`. -/
theorem independent_swaps (hg : 0 < g) (hd : d ∈ Dom g) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hf : f d g = (p : ℝ) / q) (hk : 2 ≤ k)
    (hB : d ^ q / (1 - (d ^ q) ^ k) ≤ budget ((p : ℝ) / q) d g) {c : ℕ} (hc0 : 0 < c) :
    2 ^ c ≤ P d g (k * c * q) := by
  have hq : 0 < q := hp.trans hpq
  have hd0 := Dom_pos hg hd
  have hd1 := Dom_lt hd
  have hr0 : 0 < d ^ q := pow_pos hd0 q
  have hr1 : d ^ q < 1 := pow_lt_one₀ hd0.le hd1 hq.ne'
  obtain ⟨-, -, -, hU⟩ := f_spec hg hd
  rw [hf] at hU
  have hk0 : 0 < k := by omega
  have hm : 0 < k * c := Nat.mul_pos hk0 hc0
  let W : (Fin c → Bool) → Fin (k * c) → Bool := fun e i =>
    togW k (fun b => e ⟨b % c, Nat.mod_lt _ hc0⟩) i
  have hW1 : ∀ e, ∃ j, W e j = true := fun e =>
    ⟨⟨1, by nlinarith⟩, by simp [W, togW, Nat.mod_eq_of_lt (by omega : 1 < k)]⟩
  have hmem : ∀ e, W e ∈ QSet (d ^ q) (d ^ q / (1 - d ^ q) - budget ((p : ℝ) / q) d g)
      (k * c) := fun e =>
    ⟨hW1 e, sparse_passes hr0.le hr1 (by omega) hB (by
      rw [show rep (W e) = _ from rep_togW hk0 hc0 e]; exact togW_sparse)⟩
  have hinj : Function.Injective W := fun e e' he => funext fun b => by
    have hb : k * b < k * c := Nat.mul_lt_mul_of_pos_left b.2 hk0
    have h1 := congrFun he ⟨k * b, hb⟩
    simpa only [W, togW, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ hk0,
      Nat.mod_eq_of_lt b.2, Fin.eta] using h1
  have h1 : Function.Injective fun e => swapWord ((p : ℝ) / q) q (k * c) (W e) ⟨0, hq⟩ :=
    fun e e' he => hinj (congrArg Prod.fst (swapWord_injOn hp hpq hc hm
      (show (W e, (⟨0, hq⟩ : Fin q)) ∈ _ from hW1 e)
      (show (W e', (⟨0, hq⟩ : Fin q)) ∈ _ from hW1 e') he))
  have h2 := Set.ncard_le_ncard (s := (fun e => swapWord ((p : ℝ) / q) q (k * c) (W e)
      ⟨0, hq⟩) '' univ) (t := {w | rep w ∈ minimizers d g})
    (by rintro _ ⟨e, -, rfl⟩; exact swapWord_mem hd0 hd1 hp hpq hc hU hf hm (hmem e) _)
    (Set.toFinite _)
  rwa [Set.ncard_image_of_injective _ h1, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h2

lemma exists_spacing (hr0 : 0 < r) (hr1 : r < 1) {B : ℝ} (hB : r < B) :
    ∃ k, 2 ≤ k ∧ r / (1 - r ^ k) ≤ B := by
  have h1 : Tendsto (fun k : ℕ => r / (1 - r ^ k)) atTop (𝓝 (r / (1 - 0))) :=
    tendsto_const_nhds.div ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_sub 1)
      (by norm_num)
  rw [sub_zero, div_one] at h1
  obtain ⟨k, h2, h3⟩ := ((h1.eventually_lt_const hB).and (eventually_ge_atTop 2)).exists
  exact ⟨k, h3, h2.le⟩

end SparseCooperationStaircase

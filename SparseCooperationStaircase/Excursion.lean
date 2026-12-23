/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Discount
public import SparseCooperationStaircase.CoverDim

/-!
# Excursions below the target slope

Before its last `H` letters, an excursion below the line of slope `a` carries
the counts `⌈j a⌉ - 1`. Members of `𝓜` cross the line at a vanishing
proportion of dates along infinitely many scales, so almost all blocks of a
fixed length are fragments of stretches without crossings.
-/

@[expose] public section

open Filter Topology Set

namespace SparseCooperationStaircase

variable {d a g : ℝ} {x : ℕ → Bool} {t l n H : ℕ}

/-- The deficits below the line of slope `a` cost at most the budget, up to
the last date. Only the test at the origin is used. -/
lemma deficit_sum_le (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hV : g ≤ V d x t) (h : cnt x t l ≤ fl a l) :
    ∑ j ∈ Finset.range l, d ^ (j + 1) * ((fl a (j + 1) : ℝ) - cnt x t (j + 1)) ≤
      budget a d g + d ^ (l + 1) / (1 - d) ^ 2 := by
  let e : ℕ → ℝ := fun i => (fl a i : ℝ) - cnt x t i
  have hK : ∀ i, |e i| ≤ 2 * ((i : ℝ) + 1) := fun i => by
    have h1 := abs_fl ha0.le ha1 i
    have h2 := abs_cnt (x := x) (t := t) i
    calc |e i| ≤ |(fl a i : ℝ)| + |(cnt x t i : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hPhi : Phi d e = U a d - V d x t := by
    rw [U_eq_Phi hd0 hd1 ha0 ha1, V_eq_Phi hd0 hd1]
    exact Phi_sub hd0 hd1 (abs_fl ha0.le ha1) abs_cnt
  have hlow := Phi_lower_sum (d := d) (l := l + 1) hd0 hd1 hK fun i => by
    have h2 : fl a l ≤ fl a (i + (l + 1)) := (le_fl_iff ha0.le).2 <| by
      have h3 := fl_le ha0.le l
      have h4 : (l : ℝ) ≤ ((i + (l + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    have h3 := cnt_add_le (x := x) (t := t) l (i + 1)
    rw [show l + (i + 1) = i + (l + 1) by ring] at h3
    have : (cnt x t (i + (l + 1)) : ℝ) ≤ (fl a (i + (l + 1)) : ℝ) + (i + 1) := by
      exact_mod_cast (by omega : cnt x t (i + (l + 1)) ≤ fl a (i + (l + 1)) + (i + 1))
    simp only [e]; linarith
  rw [hPhi, Finset.sum_range_succ'] at hlow
  have e0 : e 0 = 0 := by simp [e, fl]
  rw [e0, mul_zero, add_zero] at hlow
  have hd : 0 < 1 - d := by linarith
  have h5 : budget a d g + d ^ (l + 1) / (1 - d) ^ 2 =
      (U a d - g + d ^ (l + 1) / (1 - d)) / (1 - d) := by
    unfold budget; field_simp
  rw [h5, le_div_iff₀ hd]
  change (∑ j ∈ Finset.range l, d ^ (j + 1) * e (j + 1)) * (1 - d) ≤ _
  linarith

/-- The excursion lemma. -/
lemma forced (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hH : d ^ H < (1 - d) ^ 2) (hL : L a d ≤ g) (hV : g ≤ V d x t)
    (h : ∀ j, 1 ≤ j → j < l → (cnt x t j : ℝ) < j * a) (hl : (cnt x t l : ℝ) ≤ l * a)
    {j : ℕ} (hj : j < l) (hjH : j + H ≤ l) : cnt x t j = cl a j := by
  have hle : ∀ i < l, cnt x t i ≤ cl a i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · exact (le_cl_iff ha0 hi0).2 (h i hi0 hi)
  refine le_antisymm (hle j hj) ?_
  by_contra hc
  rw [not_le] at hc
  let e : ℕ → ℝ := fun i => (cl a i : ℝ) - cnt x t i
  have hK : ∀ i, |e i| ≤ 2 * ((i : ℝ) + 1) := fun i => by
    have h1 := abs_cl ha0 ha1 i
    have h2 := abs_cnt (x := x) (t := t) i
    calc |e i| ≤ |(cl a i : ℝ)| + |(cnt x t i : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hPhi : Phi d e = L a d - V d x t := by
    rw [L_eq_Phi hd0.le hd1 ha0 ha1, V_eq_Phi hd0.le hd1]
    exact Phi_sub hd0.le hd1 (abs_cl ha0 ha1) abs_cnt
  have hlow := Phi_lower (d := d) (j₀ := j) hd0.le hd1 hK
    (fun i hi => sub_nonneg.2 (by exact_mod_cast hle i hi)) (fun i => ?_) hj
  · rw [hPhi] at hlow
    have h1 : (1 : ℝ) ≤ e j := by
      have : (cnt x t j : ℝ) + 1 ≤ cl a j := by exact_mod_cast hc
      simp only [e]; linarith
    have hd : 0 < 1 - d := by linarith
    have h2 : d ^ l ≤ d ^ j * d ^ H := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hd0.le hd1.le hjH
    have h3 : 0 < d ^ j := pow_pos hd0 j
    have h4 : (1 - d) * (d ^ j * e j) ≤ d ^ l / (1 - d) := by linarith
    rw [le_div_iff₀ hd] at h4
    have h5 : d ^ j * (1 - d) ^ 2 ≤ d ^ j * d ^ H := by
      refine le_trans ?_ (h4.trans h2)
      have : d ^ j ≤ d ^ j * e j := le_mul_of_one_le_right h3.le h1
      nlinarith [mul_pos hd hd]
    exact absurd (le_of_mul_le_mul_left h5 h3) (not_le.2 hH)
  · have h1 : cnt x t l ≤ cl a l + 1 := by
      have := le_cl ha0 l
      have : (cnt x t l : ℝ) ≤ ((cl a l + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 := cl_mono ha0 (Nat.le_add_left l i)
    have h3 := cnt_add_le (x := x) (t := t) l i
    rw [add_comm l i] at h3
    have : (cnt x t (i + l) : ℝ) ≤ (cl a (i + l) : ℝ) + 1 + i := by
      exact_mod_cast (by omega : cnt x t (i + l) ≤ cl a (i + l) + 1 + i)
    simp only [e]; linarith

/-- The stated condition on `H` implies the one used in the proofs. -/
lemma pow_lt_sq (hd0 : 0 < d) (hd1 : d < 1)
    (hH : d ^ H * ((1 - d)⁻¹ + ((1 - d) ^ 2)⁻¹) < 1) : d ^ H < (1 - d) ^ 2 := by
  have hd : 0 < 1 - d := by linarith
  have h2 : 0 < (1 - d) ^ 2 := by positivity
  have h3 : d ^ H * ((1 - d) ^ 2)⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (inv_nonneg.2 hd.le))
      (by positivity)) hH
  rwa [← div_eq_mul_inv, div_lt_one h2] at h3

/-! ### Crossing marks -/

section Marks

variable (a) (x) (t₀ : ℕ)

open Classical in
/-- The last origin up to date `N`: the origin moves to a date where the count
strictly crosses the line of slope `a` from the current origin. -/
noncomputable def org : ℕ → ℕ
  | 0 => t₀
  | N + 1 =>
    if ((N + 1 - org N : ℕ) : ℝ) * a < cnt x (org N) (N + 1 - org N) then N + 1 else org N

open Classical in
/-- The number of moves of the origin up to date `N`. -/
noncomputable def marks : ℕ → ℕ
  | 0 => 0
  | N + 1 => marks N + if org a x t₀ (N + 1) = org a x t₀ N then 0 else 1

variable {a x t₀}

lemma marks_le_succ (N : ℕ) : marks a x t₀ N ≤ marks a x t₀ (N + 1) := by
  rw [marks]; omega

lemma org_eq_of_marks {N M : ℕ} (hNM : N ≤ M) (h : marks a x t₀ M ≤ marks a x t₀ N) :
    org a x t₀ M = org a x t₀ N := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have h1 := marks_le_succ (a := a) (x := x) (t₀ := t₀) M
    have h2 : marks a x t₀ N ≤ marks a x t₀ M := monotone_nat_of_le_succ marks_le_succ hM
    have h3 := ih (h1.trans h)
    rw [← h3]
    by_contra hc
    have : marks a x t₀ (M + 1) = marks a x t₀ M + 1 := by rw [marks]; simp [hc]
    omega

lemma org_before {N : ℕ} (hN : N ≤ t₀) : org a x t₀ N = t₀ ∧ marks a x t₀ N = 0 := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : org a x t₀ (N + 1) = t₀ := by
      rw [org, h1, Nat.sub_eq_zero_of_le hN]; simp
    exact ⟨h3, by rw [marks, h2, h1, h3]; simp⟩

lemma exists_eps (a : ℝ) (k : ℕ) :
    ∃ ε > 0, ∀ j ≤ k, (j : ℝ) * a + ε ≤ fl a j + 1 := by
  induction k with
  | zero => exact ⟨1, one_pos, fun j hj => by obtain rfl := Nat.le_zero.1 hj; simp⟩
  | succ k ih =>
    obtain ⟨ε, hε, h⟩ := ih
    have h1 := lt_fl a (k + 1)
    refine ⟨min ε (fl a (k + 1) + 1 - ((k + 1 : ℕ) : ℝ) * a), lt_min hε (by linarith),
      fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · have := h j (by omega)
      have := min_le_left ε (fl a (k + 1) + 1 - ((k + 1 : ℕ) : ℝ) * a)
      linarith
    · obtain rfl : j = k + 1 := by omega
      have := min_le_right ε (fl a (k + 1) + 1 - ((k + 1 : ℕ) : ℝ) * a)
      linarith

lemma org_inv (ha0 : 0 < a) (hx : x t₀ = true) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ j ≤ k, (j : ℝ) * a + ε ≤ fl a j + 1) {N : ℕ} (hN : t₀ ≤ N) :
    t₀ ≤ org a x t₀ N ∧ org a x t₀ N ≤ N ∧ x (org a x t₀ N) = true ∧
      (∀ j ≤ N - org a x t₀ N, (cnt x (org a x t₀ N) j : ℝ) ≤ j * a) ∧
      (marks a x t₀ N : ℝ) ≤
        (cnt x t₀ (org a x t₀ N - t₀) - ((org a x t₀ N - t₀ : ℕ) : ℝ) * a) / ε +
          ((org a x t₀ N - t₀ : ℕ) : ℝ) / k := by
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := org_before (a := a) (x := x) (le_refl t₀)
    rw [h1, h2]
    refine ⟨le_rfl, le_rfl, hx, fun j hj => ?_, by simp⟩
    obtain rfl : j = 0 := by omega
    simp
  | succ N hN ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    by_cases hc : ((N + 1 - org a x t₀ N : ℕ) : ℝ) * a <
        cnt x (org a x t₀ N) (N + 1 - org a x t₀ N)
    · have e1 : org a x t₀ (N + 1) = N + 1 := by rw [org]; simp only [hc, ite_true]
      have e2 : marks a x t₀ (N + 1) = marks a x t₀ N + 1 := by
        rw [marks, e1]; have : N + 1 ≠ org a x t₀ N := by omega
        simp [this]
      rw [e1, e2]
      generalize ho : org a x t₀ N = o at *
      obtain ⟨m, hm⟩ : ∃ m, N = o + m := ⟨N - o, by omega⟩
      have e3 : N + 1 - o = m + 1 := by omega
      rw [e3] at hc
      have h4 := i4 m (by omega)
      have hone : x (N + 1) = true := by
        rw [cnt_succ] at hc
        cases hv : x (o + (m + 1)) with
        | true => rw [hm]; exact hv
        | false => rw [hv] at hc; push_cast at hc; simp at hc; nlinarith
      refine ⟨by omega, le_rfl, hone, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by omega
        simp
      · have e4 : N + 1 - t₀ = (o - t₀) + (m + 1) := by omega
        have e5 : t₀ + (o - t₀) = o := by omega
        rw [e4, cnt_add, e5]
        have hstep : 1 ≤ ((cnt x o (m + 1) : ℝ) - ((m + 1 : ℕ) : ℝ) * a) / ε +
            ((m + 1 : ℕ) : ℝ) / k := by
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk
          have p1 : 0 ≤ ((cnt x o (m + 1) : ℝ) - ((m + 1 : ℕ) : ℝ) * a) / ε :=
            div_nonneg (by linarith) hε.le
          have p2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / k := by positivity
          rcases le_or_gt (m + 1) k with hmk | hmk
          · have q1 := h (m + 1) hmk
            have q2 : fl a (m + 1) + 1 ≤ cnt x o (m + 1) := by
              by_contra hcc
              have : cnt x o (m + 1) ≤ fl a (m + 1) := by omega
              have := (le_fl_iff ha0.le).1 this
              linarith
            have q3 : (fl a (m + 1) : ℝ) + 1 ≤ cnt x o (m + 1) := by exact_mod_cast q2
            have : 1 ≤ ((cnt x o (m + 1) : ℝ) - ((m + 1 : ℕ) : ℝ) * a) / ε := by
              rw [le_div_iff₀ hε]; linarith
            linarith
          · have : 1 ≤ ((m + 1 : ℕ) : ℝ) / k := by
              rw [le_div_iff₀ hk', one_mul]; exact_mod_cast hmk.le
            linarith
        have e6 : (((cnt x t₀ (o - t₀) + cnt x o (m + 1) : ℕ) : ℝ) -
            ((o - t₀ + (m + 1) : ℕ) : ℝ) * a) / ε + ((o - t₀ + (m + 1) : ℕ) : ℝ) / k =
            ((cnt x t₀ (o - t₀) - ((o - t₀ : ℕ) : ℝ) * a) / ε + ((o - t₀ : ℕ) : ℝ) / k) +
            (((cnt x o (m + 1) : ℝ) - ((m + 1 : ℕ) : ℝ) * a) / ε + ((m + 1 : ℕ) : ℝ) / k) := by
          push_cast; ring
        rw [e6]; push_cast at *; linarith
    · have e1 : org a x t₀ (N + 1) = org a x t₀ N := by
        rw [org]; simp only [hc, ite_false]
      have e2 : marks a x t₀ (N + 1) = marks a x t₀ N := by rw [marks, e1]; simp
      rw [e1, e2]
      refine ⟨i1, by omega, i3, fun j hj => ?_, i5⟩
      rcases Nat.lt_or_ge j (N + 1 - org a x t₀ N) with h1 | h1
      · exact i4 j (by omega)
      · obtain rfl : j = N + 1 - org a x t₀ N := by omega
        exact not_lt.1 hc

end Marks

/-- Fragments of length `n` lying strictly after the origin of a stretch
without crossings. -/
def Frag (d g a : ℝ) (n : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ (x : ℕ → Bool) (t i : ℕ), Passes d g x ∧ x t = true ∧ t < i ∧
    (∀ j, t + j < i + n → (cnt x t j : ℝ) ≤ j * a) ∧ w = fun s : Fin n => x (i + s)}

/-- The finite set of fragments. -/
noncomputable def FragF (d g a : ℝ) (n : ℕ) : Finset (Fin n → Bool) :=
  (Set.toFinite (Frag d g a n)).toFinset

lemma mem_FragF {w : Fin n → Bool} : w ∈ FragF d g a n ↔ w ∈ Frag d g a n := by
  simp [FragF]

lemma bad_succ {α : Type} [TopologicalSpace α] [DiscreteTopology α] {G : Finset (Fin n → α)}
    {y : ℕ → α} (K : ℕ) :
    (blk n y K ∈ G → bad G y (K + 1) = bad G y K) ∧
      (blk n y K ∉ G → bad G y (K + 1) = bad G y K + 1) := by
  classical
  unfold bad
  rw [Finset.range_add_one, Finset.filter_insert]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [h]
  · simp [h]

lemma bad_le_self {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    {G : Finset (Fin n → α)} {y : ℕ → α} (K : ℕ) : bad G y K ≤ K := by
  classical
  unfold bad
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bad_le_marks (ha0 : 0 < a) (hn : 0 < n) (hp : Passes d g x) {t₀ : ℕ}
    (hx : x t₀ = true) (K : ℕ) :
    bad (FragF d g a n) x K ≤ t₀ + 1 + marks a x t₀ (K * n - 1) := by
  induction K with
  | zero => simp [bad]
  | succ K ih =>
    obtain ⟨h1, h2⟩ := bad_succ (G := FragF d g a n) (y := x) K
    have e : (K + 1) * n = K * n + n := by ring
    have hm : marks a x t₀ (K * n - 1) ≤ marks a x t₀ ((K + 1) * n - 1) :=
      monotone_nat_of_le_succ marks_le_succ (by omega)
    by_cases hb : blk n x K ∈ FragF d g a n
    · rw [h1 hb]; omega
    · rw [h2 hb]
      rcases le_or_gt (K * n) t₀ with hK | hK
      · have h3 := bad_le_self (G := FragF d g a n) (y := x) K
        have : K ≤ K * n := Nat.le_mul_of_pos_right K hn
        omega
      · by_contra hc
        have h4 := org_eq_of_marks (a := a) (x := x) (t₀ := t₀)
          (by omega : K * n - 1 ≤ (K + 1) * n - 1) (by omega)
        obtain ⟨ε, hε, hεk⟩ := exists_eps a 1
        obtain ⟨-, i2, -, -, -⟩ := org_inv ha0 hx one_pos hε hεk
          (by omega : t₀ ≤ K * n - 1)
        obtain ⟨-, -, i3, i4, -⟩ := org_inv ha0 hx one_pos hε hεk
          (by omega : t₀ ≤ (K + 1) * n - 1)
        refine hb (mem_FragF.2 ⟨x, org a x t₀ ((K + 1) * n - 1), K * n, hp, i3, ?_, ?_, rfl⟩)
        · rw [h4]; omega
        · exact fun j hj => i4 j (by omega)

/-- **Crossings are rare.** Along prefixes with average close to `a`, almost
all blocks are fragments. -/
theorem bad_small (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (hL : L a d ≤ g)
    (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : ℕ → Bool, Admissible d g x → ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∑ i ∈ Finset.range (K * n), freq x i ≤ (a + δ) * (K * n : ℕ) →
        (bad (FragF d g a n) x K : ℝ) ≤ η * K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * n / η)
  have hk0' : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk0'
  obtain ⟨ε, hε, hεk⟩ := exists_eps a k
  let δ : ℝ := η * ε / (8 * n)
  have hδ : 0 < δ := by positivity
  let v : ℝ := max (a / 2) (a - δ)
  have hv0 : 0 < v := lt_max_of_lt_left (by linarith)
  have hva : v < a := max_lt (by linarith) (by linarith)
  have hvd : a - v ≤ δ := by have := le_max_right (a / 2) (a - δ); simp only [v]; linarith
  obtain ⟨m, hm⟩ := cnt_lower hd0 hd1 hv0 (hva.le.trans ha1)
    ((U_lt_L hd0 hd1 hv0 hva ha1).trans_le hL)
  refine ⟨δ, hδ, fun x ⟨hp, t₀, hx⟩ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((((m : ℝ) + 1 + t₀) / ε + t₀ + 1) / (η / 2))
  refine ⟨max K₁ (t₀ + 1), fun K hK hS => ?_⟩
  have hKn : K ≤ K * n := Nat.le_mul_of_pos_right K hn
  have hK1 : (K₁ : ℝ) ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hK2 : t₀ + 1 ≤ K := (le_max_right _ _).trans hK
  have hb := bad_le_marks (d := d) (g := g) ha0 hn hp hx K
  obtain ⟨T, hT⟩ : ∃ T, K * n = T + 1 := ⟨K * n - 1, by omega⟩
  have hT1 : K * n - 1 = T := by omega
  rw [hT1] at hb
  obtain ⟨i1, i2, i3, -, i5⟩ := org_inv ha0 hx hk0 hε hεk (by omega : t₀ ≤ T)
  generalize org a x t₀ T = o at *
  have hlow := hm x hp (T - o) o i3
  have e1 : ∑ i ∈ Finset.range (K * n), freq x i =
      ∑ i ∈ Finset.range (t₀ + 1), freq x i + cnt x t₀ (T - t₀) := by
    rw [← sum_freq_split]; congr 2; omega
  have e2 : cnt x t₀ (T - t₀) = cnt x t₀ (o - t₀) + cnt x o (T - o) := by
    have h1 : T - t₀ = (o - t₀) + (T - o) := by omega
    have h2 : t₀ + (o - t₀) = o := by omega
    rw [h1, cnt_add, h2]
  have h3 : 0 ≤ ∑ i ∈ Finset.range (t₀ + 1), freq x i :=
    Finset.sum_nonneg fun i _ => freq_nonneg x i
  have c1 : ((T - o : ℕ) : ℝ) = T - o := Nat.cast_sub i2
  have c2 : ((o - t₀ : ℕ) : ℝ) = o - t₀ := Nat.cast_sub i1
  have c3 : ((K * n : ℕ) : ℝ) = T + 1 := by exact_mod_cast hT
  have c4 : (K : ℝ) * n = T + 1 := by exact_mod_cast hT
  have ho : (o : ℝ) ≤ T := by exact_mod_cast i2
  have ho1 : (t₀ : ℝ) ≤ o := by exact_mod_cast i1
  have ht : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg _
  rw [e1, e2, c3] at hS
  push_cast at hS
  rw [c1] at hlow
  rw [c2] at i5
  have h4 : (cnt x t₀ (o - t₀) : ℝ) - (o - t₀) * a ≤ 2 * δ * (K * n) + (m + 1 + t₀) := by
    rw [c4]
    have q1 : (a - v) * (T - o) ≤ δ * (T + 1) := by
      refine (mul_le_mul_of_nonneg_right hvd (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
    have q2 : a * (1 + t₀) ≤ 1 + t₀ := mul_le_of_le_one_left (by linarith) ha1
    linarith
  have h5 : ((o : ℝ) - t₀) / k ≤ η / 4 * K := by
    rw [div_le_iff₀ hk0']
    have q1 : 4 * n < η * k := by rwa [div_lt_iff₀ hη, mul_comm (k : ℝ)] at hk
    have q2 : (o : ℝ) - t₀ ≤ K * n := by rw [c4]; linarith
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have h6 : ((cnt x t₀ (o - t₀) : ℝ) - (o - t₀) * a) / ε ≤
      η / 4 * K + (m + 1 + t₀) / ε := by
    refine (div_le_div_of_nonneg_right h4 hε.le).trans (le_of_eq ?_)
    simp only [δ]; field_simp; ring
  have h7 : ((m : ℝ) + 1 + t₀) / ε + t₀ + 1 ≤ η / 2 * K := by
    rw [div_lt_iff₀ (by positivity)] at hK₁
    nlinarith
  have hb' : (bad (FragF d g a n) x K : ℝ) ≤ t₀ + 1 + marks a x t₀ T := by exact_mod_cast hb
  linarith

/-- The form used for a liminf: prefixes along multiples of `n`. -/
lemma frequently_block {c : ℕ → ℝ} (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c t ≤ 1) (ha0 : 0 < a)
    (h : liminf (avg c) atTop ≤ a) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ K : ℕ in atTop, ∑ i ∈ Finset.range (K * n), c i ≤ (a + δ) * (K * n : ℕ) := by
  have h2 := frequently_avg_lt h1 (h.trans_lt (by linarith : a < a + δ / 2))
  rw [frequently_atTop] at h2 ⊢
  intro K₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((a + δ / 2) / (δ / 2))
  obtain ⟨N, hN, hNa⟩ := h2 ((max K₀ K₁ + 1) * n)
  have hK : max K₀ K₁ + 1 ≤ N / n := (Nat.le_div_iff_mul_le hn).2 hN
  refine ⟨N / n, by omega, ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hn) hN
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold avg at hNa
  rw [div_lt_iff₀ hN0'] at hNa
  have h3 : ∑ i ∈ Finset.range (N / n * n), c i ≤ ∑ i ∈ Finset.range N, c i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_mul_le_self N n)) fun i _ _ => h0 i
  have h4 : (N : ℝ) ≤ (N / n * n : ℕ) + n := by
    exact_mod_cast (Nat.lt_div_mul_add hn).le
  have h5 : (K₁ : ℝ) ≤ (N / n : ℕ) := by exact_mod_cast (by omega : K₁ ≤ N / n)
  rw [div_lt_iff₀ (by positivity)] at hK₁
  have h6 : (a + δ / 2) * n ≤ δ / 2 * ((N / n * n : ℕ) : ℝ) := by
    push_cast at h5 ⊢
    have : (a + δ / 2) ≤ δ / 2 * ((N / n : ℕ) : ℝ) := by nlinarith
    nlinarith
  nlinarith

end SparseCooperationStaircase

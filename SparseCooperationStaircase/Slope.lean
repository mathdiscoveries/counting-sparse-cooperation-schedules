/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Series
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The staircase functions as discounted tails

`U a d` is the tail at date `0` of the floor word of slope `a`, and `L a d`
is the tail at date `0` of the word with counts `⌈j a⌉ - 1`.
-/

@[expose] public section

open Filter Topology

namespace SparseCooperationStaircase

variable {d a u v : ℝ}

/-- The counts `⌊j a⌋`. -/
noncomputable def fl (a : ℝ) (j : ℕ) : ℕ := ⌊(j : ℝ) * a⌋₊

/-- The counts `⌈j a⌉ - 1` (and `0` at `j = 0`). -/
noncomputable def cl (a : ℝ) (j : ℕ) : ℕ := ⌈(j : ℝ) * a⌉₊ - 1

@[simp] lemma fl_zero : fl a 0 = 0 := by simp [fl]
@[simp] lemma cl_zero : cl a 0 = 0 := by simp [cl]

lemma fl_le (ha0 : 0 ≤ a) (j : ℕ) : (fl a j : ℝ) ≤ j * a :=
  Nat.floor_le (by positivity)

lemma lt_fl (a : ℝ) (j : ℕ) : (j : ℝ) * a < fl a j + 1 := Nat.lt_floor_add_one _

lemma le_fl_iff (ha0 : 0 ≤ a) {j n : ℕ} : n ≤ fl a j ↔ (n : ℝ) ≤ j * a :=
  Nat.le_floor_iff (by positivity)

lemma cl_lt (ha0 : 0 < a) {j : ℕ} (hj : 1 ≤ j) : (cl a j : ℝ) < j * a := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h : 0 < (j : ℝ) * a := by positivity
  have h1 : 1 ≤ ⌈(j : ℝ) * a⌉₊ := Nat.one_le_ceil_iff.2 h
  unfold cl
  rw [Nat.cast_sub h1]
  have := Nat.ceil_lt_add_one h.le
  push_cast; linarith

lemma le_cl (_ha0 : 0 < a) (j : ℕ) : (j : ℝ) * a ≤ cl a j + 1 := by
  have h2 := Nat.le_ceil ((j : ℝ) * a)
  have : ((⌈(j : ℝ) * a⌉₊ : ℕ) : ℝ) ≤ (cl a j : ℝ) + 1 := by
    unfold cl; exact_mod_cast (by omega : ⌈(j : ℝ) * a⌉₊ ≤ ⌈(j : ℝ) * a⌉₊ - 1 + 1)
  linarith

lemma le_cl_iff (ha0 : 0 < a) {j n : ℕ} (hj : 1 ≤ j) :
    n ≤ cl a j ↔ (n : ℝ) < j * a := by
  constructor
  · intro h
    exact lt_of_le_of_lt (by exact_mod_cast h) (cl_lt ha0 hj)
  · intro h
    have := le_cl ha0 j
    have h3 : (n : ℝ) < ((cl a j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : n < cl a j + 1 := by exact_mod_cast h3
    omega

lemma cl_le_fl (ha0 : 0 < a) (j : ℕ) : cl a j ≤ fl a j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (le_fl_iff ha0.le).2 (cl_lt ha0 hj).le

lemma fl_succ_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : fl a (j + 1) ≤ fl a j + 1 := by
  have h1 := fl_le ha0 (j + 1)
  have h2 := lt_fl a j
  have : (fl a (j + 1) : ℝ) < ((fl a j + 1 + 1 : ℕ) : ℝ) := by push_cast at *; nlinarith
  have : fl a (j + 1) < fl a j + 1 + 1 := by exact_mod_cast this
  omega

lemma fl_mono (ha0 : 0 ≤ a) {i j : ℕ} (hij : i ≤ j) : fl a i ≤ fl a j := by
  refine (le_fl_iff ha0).2 ((fl_le ha0 i).trans ?_)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right this ha0

lemma cl_succ_le (ha0 : 0 < a) (ha1 : a ≤ 1) (j : ℕ) : cl a (j + 1) ≤ cl a j + 1 := by
  have h1 := cl_lt ha0 (Nat.succ_le_succ (Nat.zero_le j))
  have h2 := le_cl ha0 j
  have : (cl a (j + 1) : ℝ) < ((cl a j + 1 + 1 : ℕ) : ℝ) := by push_cast at *; nlinarith
  have : cl a (j + 1) < cl a j + 1 + 1 := by exact_mod_cast this
  omega

lemma cl_mono (ha0 : 0 < a) {i j : ℕ} (hij : i ≤ j) : cl a i ≤ cl a j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · refine (le_cl_iff ha0 (hi.trans_le hij)).2 ((cl_lt ha0 hi).trans_le ?_)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this ha0.le

lemma abs_fl (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : |(fl a j : ℝ)| ≤ 1 * ((j : ℝ) + 1) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have := fl_le ha0 j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith

lemma abs_cl (ha0 : 0 < a) (ha1 : a ≤ 1) (j : ℕ) : |(cl a j : ℝ)| ≤ 1 * ((j : ℝ) + 1) := by
  refine le_trans ?_ (abs_fl ha0.le ha1 j)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast cl_le_fl ha0 j

/-! ### Words with given counts -/

/-- The word with increments of `S`. -/
def incWord (S : ℕ → ℕ) (i : ℕ) : Bool := decide (S i ≠ S (i - 1))

lemma cnt_incWord {S : ℕ → ℕ} (h0 : S 0 = 0) (hm : ∀ j, S j ≤ S (j + 1))
    (hs : ∀ j, S (j + 1) ≤ S j + 1) (j : ℕ) : cnt (incWord S) 0 j = S j := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [cnt_succ, ih]
    have h1 := hm j
    have h2 := hs j
    simp only [incWord, zero_add, Nat.add_sub_cancel]
    by_cases h : S (j + 1) = S j
    · simp [h]
    · simp [h]; omega

/-- The word with counts `⌊j a⌋`. -/
noncomputable def flW (a : ℝ) : ℕ → Bool := incWord (fl a)

/-- The word with counts `⌈j a⌉ - 1`. -/
noncomputable def clW (a : ℝ) : ℕ → Bool := incWord (cl a)

lemma cnt_flW (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : cnt (flW a) 0 j = fl a j :=
  cnt_incWord fl_zero (fun _ => fl_mono ha0 (Nat.le_succ _)) (fl_succ_le ha0 ha1) j

lemma cnt_clW (ha0 : 0 < a) (ha1 : a ≤ 1) (j : ℕ) : cnt (clW a) 0 j = cl a j :=
  cnt_incWord cl_zero (fun _ => cl_mono ha0 (Nat.le_succ _)) (cl_succ_le ha0 ha1) j

lemma U_eq_V (ha0 : 0 < a) (ha1 : a ≤ 1) : U a d = V d (flW a) 0 := by
  have key : ∀ k : ℕ, 1 ≤ ⌈((k + 1 : ℕ) : ℝ) / a⌉₊ := fun k =>
    Nat.one_le_ceil_iff.2 (by positivity)
  let e : ℕ → ℕ := fun k => ⌈((k + 1 : ℕ) : ℝ) / a⌉₊ - 1
  have he : ∀ k, e k + 1 = ⌈((k + 1 : ℕ) : ℝ) / a⌉₊ := fun k => by
    have := key k; simp only [e]; omega
  have hup : ∀ k, ((k + 1 : ℕ) : ℝ) ≤ ((e k + 1 : ℕ) : ℝ) * a := fun k => by
    rw [he]; exact (div_le_iff₀ ha0).1 (Nat.le_ceil _)
  have hlo : ∀ k, (e k : ℝ) * a < ((k + 1 : ℕ) : ℝ) := fun k => by
    have h := Nat.ceil_lt_add_one (a := ((k + 1 : ℕ) : ℝ) / a) (by positivity)
    rw [← he] at h
    rw [← lt_div_iff₀ ha0]; push_cast at *; linarith
  have h1 : ∀ k, fl a (e k) = k ∧ fl a (e k + 1) = k + 1 := fun k => by
    have a1 : k + 1 ≤ fl a (e k + 1) := (le_fl_iff ha0.le).2 (hup k)
    have a2 : fl a (e k) < k + 1 := by
      by_contra hc
      exact absurd ((le_fl_iff ha0.le).1 (not_lt.1 hc)) (not_le.2 (hlo k))
    have a3 := fl_succ_le ha0.le ha1 (e k)
    omega
  have hinj : Function.Injective e := fun k k' h => by
    have := (h1 k).1; rw [h, (h1 k').1] at this; exact this.symm
  unfold V
  rw [← hinj.tsum_eq (f := fun s => d ^ (s + 1) * (((flW a) (0 + (s + 1))).toNat : ℝ))]
  · unfold U
    refine tsum_congr fun k => ?_
    have : flW a (0 + (e k + 1)) = true := by
      simp [flW, incWord, h1 k]
    rw [this, he]; simp
  · intro s hs
    have hne : flW a (0 + (s + 1)) = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      exact hs (by simp only [hc]; simp)
    simp only [flW, incWord, zero_add, Nat.add_sub_cancel, decide_eq_true_eq] at hne
    have b1 := fl_mono ha0.le (Nat.le_succ s)
    have b2 := fl_succ_le ha0.le ha1 s
    refine ⟨fl a s, ?_⟩
    have b3 : fl a (s + 1) = fl a s + 1 := by simp only [Nat.succ_eq_add_one] at b1; omega
    have c1 := h1 (fl a s)
    -- monotonicity pins the index
    rcases lt_trichotomy (e (fl a s)) s with h | h | h
    · have := fl_mono ha0.le (show e (fl a s) + 1 ≤ s from h); omega
    · exact h
    · have := fl_mono ha0.le (show s + 1 ≤ e (fl a s) from h); omega

lemma U_eq_Phi (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    U a d = Phi d fun j => (fl a j : ℝ) := by
  rw [U_eq_V ha0 ha1, V_eq_Phi hd0 hd1]
  simp only [cnt_flW ha0.le ha1]

lemma tendsto_fl_left (ha0 : 0 < a) (j : ℕ) :
    Tendsto (fun u => (fl u j : ℝ)) (𝓝[<] a) (𝓝 (cl a j : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (cl a j : ℝ) / j < a := by
    rw [div_lt_iff₀ hj', mul_comm]; exact cl_lt ha0 hj
  have hz : 0 ≤ (cl a j : ℝ) / j := by positivity
  filter_upwards [Ioo_mem_nhdsLT h1] with u hu
  have hu0 : 0 < u := hz.trans_lt hu.1
  have h2 : cl a j ≤ fl u j := (le_fl_iff hu0.le).2 (by
    have := (div_lt_iff₀ hj').1 hu.1; linarith)
  have h3 : fl u j ≤ cl a j := (le_cl_iff ha0 hj).2
    ((fl_le hu0.le j).trans_lt (mul_lt_mul_of_pos_left hu.2 hj'))
  exact_mod_cast le_antisymm h2 h3

lemma tendsto_fl_right (ha0 : 0 < a) (j : ℕ) :
    Tendsto (fun u => (fl u j : ℝ)) (𝓝[>] a) (𝓝 (fl a j : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : a < ((fl a j : ℝ) + 1) / j := by
    rw [lt_div_iff₀ hj', mul_comm]; exact lt_fl a j
  filter_upwards [Ioo_mem_nhdsGT h1] with u hu
  have hu0 : 0 < u := ha0.trans hu.1
  have h2 : fl a j ≤ fl u j := (le_fl_iff hu0.le).2
    ((fl_le ha0.le j).trans (mul_le_mul_of_nonneg_left hu.1.le hj'.le))
  have h3 : (fl u j : ℝ) < ((fl a j + 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hj').1 hu.2
    have := fl_le hu0.le j
    push_cast; linarith
  have h3 : fl u j < fl a j + 1 := by exact_mod_cast h3
  exact_mod_cast le_antisymm h2 (by omega)

lemma tendsto_Phi_fl (hd0 : 0 ≤ d) (hd1 : d < 1) {l : Filter ℝ} {S : ℕ → ℝ}
    (hl : ∀ᶠ u in l, 0 ≤ u ∧ u ≤ 1)
    (h : ∀ j, Tendsto (fun u => (fl u j : ℝ)) l (𝓝 (S j))) :
    Tendsto (fun u => Phi d fun j => (fl u j : ℝ)) l (𝓝 (Phi d S)) := by
  unfold Phi
  refine Tendsto.const_mul _ ?_
  have hb : Summable fun j : ℕ => d ^ j * ((j : ℝ) + 1) :=
    summable_lin (K := 1) hd0 hd1 fun j => by
      rw [abs_of_nonneg (by positivity)]; simp
  refine tendsto_tsum_of_dominated_convergence hb (fun j => (h j).const_mul _) ?_
  filter_upwards [hl] with u hu j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 j)]
  have := abs_fl hu.1 hu.2 j
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hd0 j)

lemma tendsto_U_left (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun u => U u d) (𝓝[<] a) (𝓝 (Phi d fun j => (cl a j : ℝ))) := by
  have hm : ∀ᶠ u in 𝓝[<] a, 0 < u ∧ u ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT ha0] with u hu using ⟨hu.1, hu.2.le.trans ha1⟩
  refine (tendsto_Phi_fl hd0 hd1 (hm.mono fun u hu => ⟨hu.1.le, hu.2⟩)
    (tendsto_fl_left ha0)).congr' ?_
  filter_upwards [hm] with u hu using (U_eq_Phi hd0 hd1 hu.1 hu.2).symm

lemma tendsto_U_right (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun u => U u d) (𝓝[>] a) (𝓝 (U a d)) := by
  have hm : ∀ᶠ u in 𝓝[>] a, 0 < u ∧ u ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT ha1] with u hu using ⟨ha0.trans hu.1, hu.2.le⟩
  rw [U_eq_Phi hd0 hd1 ha0 ha1.le]
  refine (tendsto_Phi_fl hd0 hd1 (hm.mono fun u hu => ⟨hu.1.le, hu.2⟩)
    (tendsto_fl_right ha0)).congr' ?_
  filter_upwards [hm] with u hu using (U_eq_Phi hd0 hd1 hu.1 hu.2).symm

lemma L_eq_Phi (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    L a d = Phi d fun j => (cl a j : ℝ) :=
  leftLim_eq_of_tendsto (tendsto_U_left hd0 hd1 ha0 ha1)

lemma L_eq_V (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    L a d = V d (clW a) 0 := by
  rw [L_eq_Phi hd0 hd1 ha0 ha1, V_eq_Phi hd0 hd1]
  simp only [cnt_clW ha0 ha1]

lemma tendsto_L (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun u => U u d) (𝓝[<] a) (𝓝 (L a d)) := by
  rw [L_eq_Phi hd0 hd1 ha0 ha1]; exact tendsto_U_left hd0 hd1 ha0 ha1

lemma L_le_U (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    L a d ≤ U a d := by
  rw [L_eq_Phi hd0 hd1 ha0 ha1, U_eq_Phi hd0 hd1 ha0 ha1]
  exact Phi_mono hd0 hd1 (abs_cl ha0 ha1) (abs_fl ha0.le ha1) fun j => by
    exact_mod_cast cl_le_fl ha0 j

/-- Strict increase across slopes. -/
lemma U_lt_L (hd0 : 0 < d) (hd1 : d < 1) (hv : 0 < v) (hvu : v < u) (hu : u ≤ 1) :
    U v d < L u d := by
  have hu0 := hv.trans hvu
  rw [U_eq_Phi hd0.le hd1 hv (hvu.le.trans hu), L_eq_Phi hd0.le hd1 hu0 hu]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (u - v))
  have huv : 0 < u - v := by linarith
  have hn' : 1 < n * (u - v) := by rwa [div_lt_iff₀ huv] at hn
  refine Phi_lt (i := n) hd0 hd1 (abs_fl hv.le (hvu.le.trans hu)) (abs_cl hu0 hu)
    (fun j => ?_) ?_
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      exact_mod_cast (le_cl_iff hu0 hj).2
        ((fl_le hv.le j).trans_lt (mul_lt_mul_of_pos_left hvu hj'))
  · have h1 := fl_le hv.le n
    have h2 := le_cl hu0 n
    nlinarith

lemma U_strictMono (hd0 : 0 < d) (hd1 : d < 1) (hv : 0 < v) (hvu : v < u) (hu : u ≤ 1) :
    U v d < U u d :=
  (U_lt_L hd0 hd1 hv hvu hu).trans_le (L_le_U hd0.le hd1 (hv.trans hvu) hu)

lemma U_mono (hd0 : 0 < d) (hd1 : d < 1) (hv : 0 < v) (hvu : v ≤ u) (hu : u ≤ 1) :
    U v d ≤ U u d := by
  rcases hvu.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (U_strictMono hd0 hd1 hv h hu).le

lemma U_le (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    U a d ≤ d / (1 - d) := by
  rw [U_eq_V ha0 ha1]; exact V_le hd0 hd1 _ _

lemma fl_one (j : ℕ) : fl 1 j = j := by simp [fl]

lemma U_one (hd0 : 0 ≤ d) (hd1 : d < 1) : U 1 d = d / (1 - d) := by
  rw [U_eq_Phi hd0 hd1 one_pos le_rfl, ← V_ones hd0 hd1 0, V_eq_Phi hd0 hd1]
  congr 1; funext j; rw [fl_one]
  simp [cnt]

/-- Small slopes give small values. -/
lemma exists_U_lt (hd0 : 0 ≤ d) (hd1 : d < 1) {g : ℝ} (hg : 0 < g) :
    ∃ v, 0 < v ∧ v ≤ 1 ∧ U v d < g := by
  have ht : Tendsto (fun n : ℕ => d ^ n * (d / (1 - d))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (d / (1 - d))
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hg).exists
  have hv0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hv1 : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨1 / (n + 1), hv0, hv1, lt_of_le_of_lt ?_ hn⟩
  rw [U_eq_V hv0 hv1]
  have h := V_agree (x := flW (1 / (n + 1))) (y := fun _ => false) hd0 hd1 n 0
    fun i h1 h2 => by
      have hz : ∀ k ≤ n, fl (1 / ((n : ℝ) + 1)) k = 0 := fun k hk => by
        have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
        refine Nat.floor_eq_zero.2 ?_
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      simp only [flW, incWord]
      rw [hz i (by omega), hz (i - 1) (by omega)]; simp
  have h0 : ∀ t, V d (fun _ => false) t = 0 := fun t => by simp [V]
  rw [h0, h0, sub_zero, sub_zero] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (V_le hd0 hd1 _ _) (pow_nonneg hd0 _)

lemma lin_le_L (hd0 : 0 ≤ d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a * (d / (1 - d)) - 1 ≤ L a d := by
  have e1 : Phi d (fun j => (j : ℝ)) = d / (1 - d) := by
    rw [← V_ones hd0 hd1 0, V_eq_Phi hd0 hd1]; simp [cnt]
  have e2 : Phi d (fun _ => 1) = 1 := by
    unfold Phi; simp only [mul_one]; rw [tsum_geometric_of_lt_one hd0 hd1]
    have : 1 - d ≠ 0 := by linarith
    field_simp
  have b1 : ∀ j : ℕ, |a * (j : ℝ)| ≤ 1 * ((j : ℝ) + 1) := fun j => by
    rw [abs_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have b2 : ∀ j : ℕ, |(1 : ℝ)| ≤ 1 * ((j : ℝ) + 1) := fun j => by simp
  have e3 : Phi d (fun j => a * (j : ℝ) - 1) = a * (d / (1 - d)) - 1 := by
    rw [Phi_sub hd0 hd1 b1 b2, e2, ← e1]; unfold Phi
    rw [show (fun j : ℕ => d ^ j * (a * (j : ℝ))) = fun j : ℕ => a * (d ^ j * j) from
      funext fun j => by ring, tsum_mul_left]; ring
  rw [← e3, L_eq_Phi hd0 hd1 ha0 ha1]
  refine Phi_mono (K := 2) hd0 hd1 (fun j => ?_) (abs_cl ha0 ha1) fun j => ?_
  · refine (abs_sub _ _).trans ?_
    linarith [b1 j, b2 j]
  · linarith [le_cl ha0 j]

end SparseCooperationStaircase

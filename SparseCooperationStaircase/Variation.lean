/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import SparseCooperationStaircase.Regularity

/-!
# The power variation of the dimension
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace SparseCooperationStaircase

variable {d g s : ℝ} {p q : ℕ} {φ : ℝ → ℝ} {I : Set ℝ}

/-! ### Samples -/

/-- The power sum of one step. -/
noncomputable def stp (s : ℝ) (φ : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|φ y - φ x| ^ s)

/-- There is a finite increasing sample in `I` ending at `m` with power sum `T`. -/
def Reach (φ : ℝ → ℝ) (I : Set ℝ) (s m : ℝ) (T : ℝ≥0∞) : Prop :=
  ∃ (k : ℕ) (u : ℕ → ℝ), (∀ i < k, u i < u (i + 1)) ∧ (∀ i ≤ k, u i ∈ I) ∧ u k = m ∧
    ∑ i ∈ Finset.range k, stp s φ (u i) (u (i + 1)) = T

lemma Reach.single {m : ℝ} (hm : m ∈ I) : Reach φ I s m 0 :=
  ⟨0, fun _ => m, by simp, fun _ _ => hm, rfl, by simp⟩

lemma Reach.step {m y : ℝ} {T : ℝ≥0∞} (h : Reach φ I s m T) (hy : y ∈ I) (hmy : m < y) :
    Reach φ I s y (T + stp s φ m y) := by
  obtain ⟨k, u, h1, h2, h3, h4⟩ := h
  refine ⟨k + 1, fun i => if i ≤ k then u i else y, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simp only [h.le, Nat.succ_le_iff.2 h, ite_true]; exact h1 i h
    · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, h3]; exact hmy
  · dsimp only
    split_ifs with h
    · exact h2 i h
    · exact hy
  · simp
  · rw [Finset.sum_range_succ]
    congr 1
    · rw [← h4]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      simp only [hi.le, Nat.succ_le_iff.2 hi, ite_true]
    · simp [h3]

lemma Reach.le {m : ℝ} {T : ℝ≥0∞} (h : Reach φ I s m T) : T ≤ powVar s φ I := by
  obtain ⟨k, u, h1, h2, -, h4⟩ := h
  have hu : StrictMono fun i : Fin (k + 1) => u i := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    simpa using h1 i i.2
  unfold powVar
  refine le_iSup_of_le k (le_iSup_of_le (fun i : Fin (k + 1) => u i) (le_iSup_of_le hu
    (le_iSup_of_le (fun i => h2 i (Nat.lt_succ_iff.1 i.2)) ?_)))
  rw [← h4, ← Fin.sum_univ_eq_sum_range (fun i => stp s φ (u i) (u (i + 1))) k]
  simp [stp]

/-! ### Finite variation -/

/-- An abstract potential bound. Values on a level `z` obey the bound `B z`, levels decrease,
and the function is nondecreasing on each level. -/
lemma powVar_le_of_levels {ι : Type} [Countable ι] (hs : 1 ≤ s) (lev : ℝ → ℝ) (v : ι → ℝ)
    (B : ι → ℝ≥0∞) (h0 : ∀ y ∈ I, 0 ≤ φ y) (hanti : AntitoneOn lev I)
    (hmono : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → lev x = lev y → φ x ≤ φ y)
    (hB : ∀ y ∈ I, φ y = 0 ∨ ∃ z, v z = lev y ∧ ENNReal.ofReal (φ y ^ s) ≤ B z) :
    powVar s φ I ≤ 3 * ∑' z, B z := by
  classical
  have hs0 : 0 < s := by linarith
  let S : ℝ → ℝ≥0∞ := fun c => ∑' z, if c < v z then 2 * B z else 0
  have hSle : ∀ c, S c ≤ 2 * ∑' z, B z := fun c => by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    split_ifs
    · exact le_rfl
    · exact zero_le
  have key : ∀ (k : ℕ) (u : Fin (k + 1) → ℝ), StrictMono u → (∀ i, u i ∈ I) →
      ∑ i : Fin k, ENNReal.ofReal (|φ (u i.succ) - φ (u i.castSucc)| ^ s) ≤
        S (lev (u (Fin.last k))) + ENNReal.ofReal (φ (u (Fin.last k)) ^ s) := by
    intro k
    induction k with
    | zero => intro u _ _; simp
    | succ k ih =>
      intro u hu hI
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => u i.castSucc) (fun i j hij => hu (Fin.castSucc_lt_castSucc_iff.2 hij))
        (fun i => hI _)
      simp only [Fin.succ_last, ← Fin.succ_castSucc] at h1 ⊢
      have hxy : u (Fin.last k).castSucc < u (Fin.last (k + 1)) := hu (Fin.castSucc_lt_last _)
      have hx := hI (Fin.last k).castSucc
      have hy := hI (Fin.last (k + 1))
      refine (add_le_add_left h1 _).trans ?_
      generalize u (Fin.last k).castSucc = x at *
      generalize u (Fin.last (k + 1)) = y at *
      have px := h0 x hx
      have py := h0 y hy
      by_cases hl : lev x = lev y
      · have h2 := hmono x hx y hy hxy.le hl
        rw [hl, add_assoc]
        refine add_le_add le_rfl ?_
        rw [abs_of_nonneg (by linarith), ← ENNReal.ofReal_add (Real.rpow_nonneg px s)
          (Real.rpow_nonneg (by linarith) s)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Real.add_rpow_le_rpow_add px (by linarith : 0 ≤ φ y - φ x) hs
        rwa [add_sub_cancel] at this
      · have hlt : lev y < lev x := lt_of_le_of_ne (hanti hx hy hxy.le) (Ne.symm hl)
        have h3 : ENNReal.ofReal (|φ y - φ x| ^ s) ≤
            ENNReal.ofReal (φ x ^ s) + ENNReal.ofReal (φ y ^ s) := by
          have h4 : |φ y - φ x| ≤ max (φ x) (φ y) := abs_le.2
            ⟨by linarith [le_max_left (φ x) (φ y)], by linarith [le_max_right (φ x) (φ y)]⟩
          have h5 := Real.rpow_le_rpow (abs_nonneg _) h4 hs0.le
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg px s) (Real.rpow_nonneg py s)]
          refine ENNReal.ofReal_le_ofReal (h5.trans ?_)
          rcases max_choice (φ x) (φ y) with h | h <;> rw [h]
          · linarith [Real.rpow_nonneg py s]
          · linarith [Real.rpow_nonneg px s]
        have h6 : S (lev x) + 2 * ENNReal.ofReal (φ x ^ s) ≤ S (lev y) := by
          rcases hB x hx with hz | ⟨z, hz, hBz⟩
          · rw [hz, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero, mul_zero, add_zero]
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases hw : lev x < v w
            · rw [ite_eq_left hw, ite_eq_left (hlt.trans hw)]
            · rw [ite_eq_right hw]; exact zero_le
          · refine (add_le_add le_rfl (mul_le_mul_right hBz 2)).trans ?_
            rw [← tsum_ite_eq z (fun _ => 2 * B z), ← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases hw : w = z
            · subst hw
              rw [ite_eq_right (by rw [hz]; exact lt_irrefl _), ite_eq_left rfl, zero_add,
                ite_eq_left (by rw [hz]; exact hlt)]
            · rw [ite_eq_right hw, add_zero]
              by_cases hw' : lev x < v w
              · rw [ite_eq_left hw', ite_eq_left (hlt.trans hw')]
              · rw [ite_eq_right hw']; exact zero_le
        calc S (lev x) + ENNReal.ofReal (φ x ^ s) + ENNReal.ofReal (|φ y - φ x| ^ s)
            ≤ S (lev x) + ENNReal.ofReal (φ x ^ s) +
              (ENNReal.ofReal (φ x ^ s) + ENNReal.ofReal (φ y ^ s)) := add_le_add le_rfl h3
          _ = S (lev x) + 2 * ENNReal.ofReal (φ x ^ s) + ENNReal.ofReal (φ y ^ s) := by ring
          _ ≤ _ := add_le_add h6 le_rfl
  unfold powVar
  refine iSup_le fun k => iSup_le fun u => iSup_le fun hu => iSup_le fun hI => ?_
  refine (key k u hu hI).trans ?_
  have h7 : ENNReal.ofReal (φ (u (Fin.last k)) ^ s) ≤ ∑' z, B z := by
    rcases hB _ (hI (Fin.last k)) with hz | ⟨z, -, hBz⟩
    · rw [hz, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero]; exact zero_le
    · exact hBz.trans (ENNReal.le_tsum z)
  calc _ ≤ 2 * ∑' z, B z + ∑' z, B z := add_le_add (hSle _) h7
    _ = 3 * ∑' z, B z := by ring

lemma h_le_log_two' (hg : 0 < g) (hd : d ∈ Dom g) : h d g ≤ Real.log 2 := by
  have h1 := h_le_of_card hg hd one_pos (M := 2) one_le_two (by
    have : (FragF d g (f d g) 1).card ≤ Fintype.card (Fin 1 → Bool) := Finset.card_le_univ _
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_one] at this
    exact_mod_cast this)
  simpa using h1

lemma summable_levels (hs : 2 < s) {K : ℝ} (hK : 0 ≤ K) :
    ∑' z : (Σ q : ℕ, Fin q), ENNReal.ofReal ((K / (z.1 : ℝ)) ^ s) ≠ ⊤ := by
  rw [ENNReal.tsum_sigma']
  have h1 : Summable fun q : ℕ => K ^ s * (q : ℝ) ^ (1 - s) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have h2 : ∀ q : ℕ, ∑' _ : Fin q, ENNReal.ofReal ((K / (q : ℝ)) ^ s) =
      ENNReal.ofReal (K ^ s * (q : ℝ) ^ (1 - s)) := fun q => by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [Real.zero_rpow (by linarith : 1 - s ≠ 0)]
    · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq'.le, Real.div_rpow hK hq'.le,
        Real.rpow_sub hq', Real.rpow_one]
      congr 1; ring
  simp only [h2]
  exact h1.tsum_ofReal_ne_top

lemma exists_bound {K : Set ℝ} (hK : IsCompact K) (hKD : K ⊆ Dom g) (hg : 0 < g) :
    ∃ N : ℕ, 0 < N ∧ ∀ d ∈ K, ∀ q : ℕ, N ≤ q → d + d ^ q < 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun d hd => absurd hd (notMem_empty d)⟩
  obtain ⟨ρ, hρ, hmax⟩ := hK.exists_isGreatest hne
  obtain ⟨N, hN0, -, hN⟩ := exists_denominator (Dom_pos hg (hKD hρ)) (hKD hρ).2 one_pos
  exact ⟨N, hN0, fun d hd q hq => hN d (Dom_pos hg (hKD hd)) (hmax hd) q hq⟩

/-- Finite variation above exponent two. -/
lemma powVar_ne_top (hg : 0 < g) (hI : IsCompact I) (hID : I ⊆ Dom g) (hs : 2 < s) :
    powVar s (fun d => h d g) I ≠ ⊤ := by
  obtain ⟨N, hN0, hN⟩ := exists_bound hI hID hg
  have hN0' : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hl2 := Real.log_pos one_lt_two
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    (summable_levels hs (K := N * Real.log 2) (by positivity)))
    (powVar_le_of_levels (by linarith) (fun d => f d g)
      (fun z : (Σ q : ℕ, Fin q) => ((z.2 : ℕ) : ℝ) / z.1) _ (fun _ _ => h_nonneg)
      ((f_antitoneOn hg).mono hID) ?_ ?_)
  · intro x hx y hy hxy hl
    have hx := hID hx
    have hy := hID hy
    obtain ⟨a0, a1, -, -⟩ := f_spec hg hx
    rcases slope_cases a0 a1 with hi | hi | ⟨p, q, -, -, -, hf⟩
    · rw [h_irr hg hx hi]; exact h_nonneg
    · rw [h_one hi]; exact h_nonneg
    · exact h_monotoneOn hg p q ⟨hx, hf⟩ ⟨hy, hl.symm.trans hf⟩ hxy
  · intro y hyI
    have hy := hID hyI
    obtain ⟨a0, a1, -, -⟩ := f_spec hg hy
    rcases slope_cases a0 a1 with hi | hi | ⟨p, q, hp, hpq, hc, hf⟩
    · exact Or.inl (h_irr hg hy hi)
    · exact Or.inl (h_one hi)
    · refine Or.inr ⟨⟨q, ⟨p, hpq⟩⟩, hf.symm, ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow h_nonneg ?_ (by linarith))⟩
      have hq' : (0 : ℝ) < q := by exact_mod_cast hp.trans hpq
      rcases le_or_gt N q with h1 | h1
      · refine (h_le_log_two hg hy hp hpq hc hf (hN y hyI q h1)).trans ?_
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hl2.le hN0') hq'.le
      · refine (h_le_log_two' hg hy).trans ?_
        rw [le_div_iff₀ hq', mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1.le) hl2.le

/-! ### Infinite variation -/

/-- One plateau inside a compact interval. -/
lemma plateau_sample {α β : ℝ} (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g) {N : ℕ}
    (hN : ∀ d ∈ Icc α β, ∀ q : ℕ, N ≤ q → d + d ^ q < 1) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hq : N ≤ q) (h1 : f β g < (p : ℝ) / q) (h2 : (p : ℝ) / q < f α g) :
    ∃ l r, l < r ∧ α < l ∧ l ∈ Icc α β ∧ r ∈ Icc α β ∧ f l g = (p : ℝ) / q ∧
      f r g = (p : ℝ) / q ∧ h l g = 0 ∧ h r g = Real.log 2 / q := by
  have hα := hID (left_mem_Icc.2 hαβ)
  have hβ := hID (right_mem_Icc.2 hαβ)
  obtain ⟨l, r, hl, hr, hlr, hUl, hLr, he⟩ := plateau hg hp hpq.le hc
  have hl' : l ∈ {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} := by rw [he]; exact left_mem_Icc.2 hlr.le
  have hr' : r ∈ {d | d ∈ Dom g ∧ f d g = (p : ℝ) / q} := by rw [he]; exact right_mem_Icc.2 hlr.le
  have a1 : α < l := by
    by_contra hcon
    have := f_antitoneOn hg hl hα (not_lt.1 hcon)
    dsimp only at this
    rw [hl'.2] at this; linarith
  have a2 : r < β := by
    by_contra hcon
    have := f_antitoneOn hg hβ hr (not_lt.1 hcon)
    dsimp only at this
    rw [hr'.2] at this; linarith
  have hrI : r ∈ Icc α β := ⟨(a1.trans hlr).le, a2.le⟩
  refine ⟨l, r, hlr, a1, ⟨a1.le, (hlr.trans a2).le⟩, hrI, hl'.2, hr'.2, ?_,
    (endpoint_value hg hr hp hpq hc hLr (hN r hrI q hq)).1⟩
  have h3 := (h_pos_iff hg hl hp hpq hc hl'.2).not.2 (by
    rw [budget, hUl, sub_self, zero_div]
    exact not_lt.2 (pow_nonneg (Dom_pos hg hl).le q))
  exact le_antisymm (not_lt.1 h3) h_nonneg

lemma sum_le_powVar {α β : ℝ} (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g) {N : ℕ}
    (hN : ∀ d ∈ Icc α β, ∀ q : ℕ, N ≤ q → d + d ^ q < 1) (F : Finset ℚ)
    (hF : ∀ z ∈ F, f β g < (z : ℝ) ∧ (z : ℝ) < f α g ∧ N ≤ z.den) :
    ∑ z ∈ F, ENNReal.ofReal ((Real.log 2 / (z.den : ℝ)) ^ s) ≤
      powVar s (fun d => h d g) (Icc α β) := by
  have hβ := hID (right_mem_Icc.2 hαβ)
  have hα := hID (left_mem_Icc.2 hαβ)
  have hb0 := (f_spec hg hβ).1
  have ha1 := (f_spec hg hα).2.1
  suffices hmain : ∃ m T, Reach (fun d => h d g) (Icc α β) s m T ∧
      ∑ z ∈ F, ENNReal.ofReal ((Real.log 2 / (z.den : ℝ)) ^ s) ≤ T ∧
      (m = α ∨ ∃ z ∈ F, m ∈ Dom g ∧ f m g = (z : ℝ)) by
    obtain ⟨m, T, h1, h2, -⟩ := hmain
    exact h2.trans h1.le
  induction F using Finset.induction_on_min with
  | empty => exact ⟨α, 0, Reach.single (left_mem_Icc.2 hαβ), by simp, Or.inl rfl⟩
  | insert z F hz ih =>
    obtain ⟨m, T, h1, h2, h3⟩ := ih fun w hw => hF w (Finset.mem_insert_of_mem hw)
    obtain ⟨z1, z2, z3⟩ := hF z (Finset.mem_insert_self z F)
    have z0 : (0 : ℚ) < z := by exact_mod_cast hb0.trans z1
    have zn : 0 < z.num := Rat.num_pos.2 z0
    have zd : (z.num.natAbs : ℤ) = z.num := Int.natAbs_of_nonneg zn.le
    have ze : (z : ℝ) = (z.num.natAbs : ℝ) / z.den := by
      have h4 : ((z.num.natAbs : ℤ) : ℝ) = (z.num : ℝ) := by rw [zd]
      rw [Int.cast_natCast] at h4
      rw [h4, ← Rat.cast_def]
    have hlt : z.num.natAbs < z.den := by
      have h4 : z < 1 := by exact_mod_cast z2.trans_le ha1
      have := Rat.num_lt_denom_iff.2 h4
      omega
    rw [ze] at z1 z2
    obtain ⟨l, r, hlr, hαl, hl, hr, fl', fr, hl0, hr0⟩ :=
      plateau_sample hg hαβ hID hN (by omega) hlt z.reduced z3 z1 z2
    have hml : m < l := by
      rcases h3 with rfl | ⟨w, hw, hmD, hfm⟩
      · exact hαl
      · by_contra hcon
        have h5 := f_antitoneOn hg (hID hl) hmD (not_lt.1 hcon)
        dsimp only at h5
        rw [hfm, fl', ← ze] at h5
        have h6 : (z : ℝ) < w := by exact_mod_cast hz w hw
        linarith
    refine ⟨r, _, (h1.step hl hml).step hr hlr, ?_, Or.inr ⟨z, Finset.mem_insert_self z F,
      hID hr, by rw [fr, ze]⟩⟩
    rw [Finset.sum_insert (fun h => lt_irrefl z (hz z h)), add_comm]
    refine add_le_add (h2.trans le_self_add) ?_
    simp only [stp]
    rw [hl0, hr0, sub_zero, abs_of_nonneg (by positivity)]

/-- Infinite variation up to exponent two. -/
lemma powVar_eq_top {α β : ℝ} (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g)
    (hne : f α g ≠ f β g) (hs : s ≤ 2) :
    powVar s (fun d => h d g) (Icc α β) = ⊤ := by
  by_contra hV
  have hα := hID (left_mem_Icc.2 hαβ)
  have hβ := hID (right_mem_Icc.2 hαβ)
  have hlt : f β g < f α g := lt_of_le_of_ne (f_antitoneOn hg hα hβ hαβ) hne.symm
  have hb0 := (f_spec hg hβ).1
  have ha1 := (f_spec hg hα).2.1
  obtain ⟨N, hN0, hN⟩ := exists_bound isCompact_Icc hID hg
  set u := f β g
  set v := f α g
  have huv : 0 < v - u := by linarith
  have hl2 := Real.log_pos one_lt_two
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
  obtain ⟨N', hN'⟩ := exists_nat_ge (2 / (v - u))
  let N₀ := max N N'
  let c : ℝ := (v - u) / 2 * Real.log 2 ^ 2
  have hc0 : 0 < c := by positivity
  -- fractions with prime denominator `q`
  let D : ℕ → Finset ℚ := fun q => (Finset.Ioo ⌊u * q⌋₊ ⌈v * q⌉₊).image fun p : ℕ => (p : ℚ) / q
  have hD : ∀ q : ℕ, q.Prime → N₀ ≤ q →
      (∀ z ∈ D q, u < (z : ℝ) ∧ (z : ℝ) < v ∧ z.den = q) ∧
      ENNReal.ofReal (c * (1 / q)) ≤
        ∑ z ∈ D q, ENNReal.ofReal ((Real.log 2 / (z.den : ℝ)) ^ s) := by
    intro q hq hqN
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hden : ∀ z ∈ D q, u < (z : ℝ) ∧ (z : ℝ) < v ∧ z.den = q := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hp
      rw [Nat.floor_lt (by positivity)] at h1
      rw [Nat.lt_ceil] at h2
      have hpq : p < q := by
        have : (p : ℝ) < q := h2.trans_le (mul_le_of_le_one_left hq0.le ha1)
        exact_mod_cast this
      have hp0 : 0 < p := by
        have : (0 : ℝ) < p := (mul_pos hb0 hq0).trans h1
        exact_mod_cast this
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rwa [lt_div_iff₀ hq0]
      · push_cast; rwa [div_lt_iff₀ hq0]
      · have h3 := Rat.den_div_eq_of_coprime (a := p) (b := q) (by exact_mod_cast hq.pos)
          (by simpa using (Nat.coprime_of_lt_prime hp0.ne' hpq hq).symm)
        rw [Int.cast_natCast, Int.cast_natCast] at h3
        exact Int.natCast_inj.1 h3
    refine ⟨hden, ?_⟩
    have hinj : Function.Injective fun p : ℕ => (p : ℚ) / q := fun a b hab => by
      have h0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have := (div_left_inj' h0).1 hab
      exact_mod_cast this
    rw [Finset.sum_congr rfl fun z hz => by rw [(hden z hz).2.2], Finset.sum_const,
      Finset.card_image_of_injective _ hinj, Nat.card_Ioo, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (v - u) / 2 * q ≤ ((⌈v * q⌉₊ - ⌊u * q⌋₊ - 1 : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (v * q)
      have h2 := Nat.floor_le (by positivity : 0 ≤ u * q)
      have h3 : 2 / (v - u) ≤ q :=
        hN'.trans (by exact_mod_cast (le_max_right N N').trans hqN)
      rw [div_le_iff₀ huv] at h3
      have h4 : (⌈v * q⌉₊ : ℝ) ≤ ((⌈v * q⌉₊ - ⌊u * q⌋₊ - 1 : ℕ) : ℝ) + ⌊u * q⌋₊ + 1 := by
        exact_mod_cast (by omega : ⌈v * q⌉₊ ≤ (⌈v * q⌉₊ - ⌊u * q⌋₊ - 1) + ⌊u * q⌋₊ + 1)
      nlinarith
    have hpow : (Real.log 2 / q) ^ 2 ≤ (Real.log 2 / q) ^ s := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge (by positivity) ?_ (by exact_mod_cast hs)
      rw [div_le_one hq0]
      exact hl21.trans (by exact_mod_cast hq.one_lt.le)
    calc c * (1 / q) = (v - u) / 2 * q * (Real.log 2 / q) ^ 2 := by
          simp only [c]; field_simp
      _ ≤ _ := mul_le_mul hcard hpow (by positivity) (Nat.cast_nonneg _)
  -- the reciprocal primes would be summable
  let F : ℕ → ℝ := fun q => if q.Prime ∧ N₀ ≤ q then c * (1 / q) else 0
  have hF0 : 0 ≤ F := fun q => by
    simp only [F]; split_ifs
    · positivity
    · exact le_rfl
  have hsum : Summable F := by
    refine summable_of_sum_le (c := (powVar s (fun d => h d g) (Icc α β)).toReal) hF0 fun Q => ?_
    have h1 : ∑ q ∈ Q, F q = ∑ q ∈ Q with (q.Prime ∧ N₀ ≤ q), c * (1 / (q : ℝ)) := by
      rw [Finset.sum_filter]
    rw [h1, ← ENNReal.ofReal_le_iff_le_toReal hV, ENNReal.ofReal_sum_of_nonneg fun q _ => by
      positivity]
    refine (Finset.sum_le_sum fun q hq => (hD q (Finset.mem_filter.1 hq).2.1
      (Finset.mem_filter.1 hq).2.2).2).trans ?_
    rw [← Finset.sum_biUnion]
    · refine sum_le_powVar hg hαβ hID hN _ fun z hz => ?_
      obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.1 hz
      have hq := (Finset.mem_filter.1 hq).2
      obtain ⟨h1, h2, h3⟩ := (hD q hq.1 hq.2).1 z hz
      exact ⟨h1, h2, by rw [h3]; exact (le_max_left N N').trans hq.2⟩
    · intro a ha b hb hab
      refine Finset.disjoint_left.2 fun z hza hzb => hab ?_
      have ha := (Finset.mem_filter.1 ha).2
      have hb := (Finset.mem_filter.1 hb).2
      rw [← ((hD a ha.1 ha.2).1 z hza).2.2, ((hD b hb.1 hb.2).1 z hzb).2.2]
  refine not_summable_one_div_on_primes ?_
  refine ((summable_congr_cofinite ?_).1 (hsum.mul_left c⁻¹))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N₀] with q hq
  by_cases hp : q.Prime
  · rw [indicator_of_mem (show q ∈ {p | Nat.Prime p} from hp)]
    simp only [F, hp, hq, and_self, ite_true]
    rw [inv_mul_cancel_left₀ hc0.ne']
  · rw [indicator_of_notMem (show q ∉ {p | Nat.Prime p} from hp)]
    simp only [F, hp, false_and, ite_false, mul_zero]

/-- **The variation dichotomy.** -/
theorem powVar_lt_top_iff {α β : ℝ} (hg : 0 < g) (hαβ : α ≤ β) (hID : Icc α β ⊆ Dom g)
    (hne : ∃ x ∈ Icc α β, ∃ y ∈ Icc α β, f x g ≠ f y g) :
    powVar s (fun d => h d g) (Icc α β) < ⊤ ↔ 2 < s := by
  constructor
  · intro h1
    by_contra hs
    refine h1.ne (powVar_eq_top hg hαβ hID (fun he => ?_) (not_lt.1 hs))
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    have hc : ∀ z ∈ Icc α β, f z g = f α g := fun z hz =>
      le_antisymm (f_antitoneOn hg (hID (left_mem_Icc.2 hαβ)) (hID hz) hz.1)
        (he.le.trans (f_antitoneOn hg (hID hz) (hID (right_mem_Icc.2 hαβ)) hz.2))
    exact hxy ((hc x hx).trans (hc y hy).symm)
  · intro hs
    exact (powVar_ne_top hg isCompact_Icc hID hs).lt_top

end SparseCooperationStaircase

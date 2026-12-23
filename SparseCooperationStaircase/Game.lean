/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Series

/-!
# Sustainability in the repeated game

A path is sustainable exactly when each player's normalized continuation
value is at least the current surplus from defection. For binary paths this
is the test `V_t ≥ g` at ones.
-/

@[expose] public section

open Filter Topology

namespace SparseCooperationStaircase

/-- Discounted surplus over permanent `DD` from date `t` on, for the player
whose actions are `own`. -/
noncomputable def W (G : Stage) (d : ℝ) (own opp : ℕ → Bool) (t : ℕ) : ℝ :=
  ∑' s : ℕ, d ^ s * (G.pay (own (t + s)) (opp (t + s)) - G.P)

/-- Current surplus from defection against an action. -/
noncomputable def dev (G : Stage) (b : Bool) : ℝ := G.pay false b - G.P

variable {G : Stage} {d : ℝ}

/-- A bound for the absolute stage surplus. -/
noncomputable def payB (G : Stage) : ℝ := |G.T - G.P| + |G.R - G.P| + |G.S - G.P|

lemma abs_pay_le (a b : Bool) : |G.pay a b - G.P| ≤ payB G := by
  have h1 := abs_nonneg (G.T - G.P)
  have h2 := abs_nonneg (G.R - G.P)
  have h3 := abs_nonneg (G.S - G.P)
  unfold payB
  cases a <;> cases b <;> simp [Stage.pay] <;> linarith

lemma dev_nonneg (b : Bool) : 0 ≤ dev G b := by
  have := G.hTR; have := G.hRP
  cases b <;> simp [dev, Stage.pay]; linarith

lemma pay_le_dev (a b : Bool) : G.pay a b - G.P ≤ dev G b := by
  have := G.hTR; have := G.hRP; have := G.hPS
  cases a <;> cases b <;> simp [dev, Stage.pay] <;> linarith

lemma summable_disc (hd0 : 0 ≤ d) (hd1 : d < 1) {p : ℕ → ℝ} {K : ℝ}
    (hp : ∀ n, |p n| ≤ K) : Summable fun n => d ^ n * p n := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hd0 hd1).mul_right K) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 n)]
  exact mul_le_mul_of_nonneg_left (hp n) (pow_nonneg hd0 n)

/-- Discounted payoffs in terms of surpluses. -/
lemma disc_pay (hd0 : 0 ≤ d) (hd1 : d < 1) (a b : ℕ → Bool) :
    ∑' n, d ^ n * G.pay (a n) (b n) = W G d a b 0 + G.P / (1 - d) := by
  have s1 := summable_disc hd0 hd1 (p := fun n => G.pay (a n) (b n) - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  have s2 := (summable_geometric_of_lt_one hd0 hd1).mul_right G.P
  unfold W
  simp only [zero_add]
  rw [div_eq_inv_mul, ← tsum_geometric_of_lt_one hd0 hd1, ← tsum_mul_right,
    ← s1.tsum_add s2]
  exact tsum_congr fun n => by ring

lemma W_succ (hd0 : 0 ≤ d) (hd1 : d < 1) (a b : ℕ → Bool) (t : ℕ) :
    W G d a b t = (G.pay (a t) (b t) - G.P) + d * W G d a b (t + 1) := by
  have s1 := summable_disc hd0 hd1 (p := fun s => G.pay (a (t + s)) (b (t + s)) - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  have := s1.tsum_eq_zero_add
  unfold W
  rw [this, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun s => ?_
    have : t + (s + 1) = t + 1 + s := by ring
    rw [this]; ring

/-- A verification lemma: a bounded function satisfying the one-step
inequality bounds the discounted sum. -/
lemma disc_le_of_step (hd0 : 0 ≤ d) (hd1 : d < 1) {p b : ℕ → ℝ} {K : ℝ}
    (hp : ∀ n, |p n| ≤ K) (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ n, p n + d * b (n + 1) ≤ b n) : ∑' n, d ^ n * p n ≤ b 0 := by
  have h1 : ∀ N, ∑ n ∈ Finset.range N, d ^ n * p n + d ^ N * b N ≤ b 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_left (hs N) (pow_nonneg hd0 N)
      calc _ = ∑ n ∈ Finset.range N, d ^ n * p n +
            d ^ N * (p N + d * b (N + 1)) := by ring
        _ ≤ _ := by linarith
  refine (summable_disc hd0 hd1 hp).tsum_le_of_sum_range_le fun N => ?_
  have := h1 N
  have := mul_nonneg (pow_nonneg hd0 N) (hb N)
  linarith

/-! ### The trigger profile -/

/-- The list of the first `n` outcomes of `ω`. -/
def pre (ω : ℕ → Profile) (n : ℕ) : List Profile := (List.range n).map ω

@[simp] lemma pre_length (ω : ℕ → Profile) (n : ℕ) : (pre ω n).length = n := by
  simp [pre]

lemma pre_succ (ω : ℕ → Profile) (n : ℕ) : pre ω (n + 1) = pre ω n ++ [ω n] := by
  simp [pre, List.range_succ]

open Classical in
/-- Follow `ω` as long as the history agrees with it, then defect forever.
The argument `i` selects the player. -/
noncomputable def trig (ω : ℕ → Profile) (i : Profile → Bool) : Strategy := fun h =>
  if h = pre ω h.length then i (ω h.length) else false

lemma hist_length (σ : Strategy × Strategy) (h : List Profile) (n : ℕ) :
    (hist σ h n).length = h.length + n := by
  induction n with
  | zero => simp [hist]
  | succ n ih => simp [hist, ih]; ring

lemma on_step {ω : ℕ → Profile} {h : List Profile} {a : Profile}
    (hh : h = pre ω h.length) (ha : a = ω h.length) :
    h ++ [a] = pre ω (h ++ [a]).length := by
  have : (h ++ [a]).length = h.length + 1 := by simp
  rw [this, pre_succ, ← hh, ha]

lemma on_of_step {ω : ℕ → Profile} {h : List Profile} {a : Profile}
    (hh : h ++ [a] = pre ω (h ++ [a]).length) :
    h = pre ω h.length ∧ a = ω h.length := by
  have : (h ++ [a]).length = h.length + 1 := by simp
  rw [this, pre_succ] at hh
  have := List.append_inj' hh rfl
  exact ⟨this.1, by simpa using this.2⟩

open Classical in
/-- The value bound after a history: the continuation surplus of `ω` while
on path and `0` afterwards. -/
noncomputable def bnd (G : Stage) (d : ℝ) (ω : ℕ → Profile) (i j : Profile → Bool)
    (h : List Profile) : ℝ :=
  if h = pre ω h.length then
    W G d (fun t => i (ω t)) (fun t => j (ω t)) h.length else 0

/-- One step of the verification for the trigger profile. The action of the
player under consideration is arbitrary. -/
lemma trig_step (hd0 : 0 ≤ d) (hd1 : d < 1) {ω : ℕ → Profile}
    {i j : Profile → Bool} (hij : ∀ a b : Profile, i a = i b → j a = j b → a = b)
    (htest : ∀ t, dev G (j (ω t)) ≤ W G d (fun t => i (ω t)) (fun t => j (ω t)) t)
    (h : List Profile) (a : Profile) (ha : j a = trig ω j h) :
    G.pay (i a) (j a) - G.P + d * bnd G d ω i j (h ++ [a]) ≤ bnd G d ω i j h := by
  classical
  by_cases hh : h = pre ω h.length
  · have hj : j a = j (ω h.length) := by rw [ha, trig, ite_eq_left hh]
    by_cases hi : i a = i (ω h.length)
    · have hae := hij _ _ hi hj
      have hs := on_step hh hae
      rw [bnd, ite_eq_left hs, bnd, ite_eq_left hh, W_succ hd0 hd1 _ _ h.length]
      have : (h ++ [a]).length = h.length + 1 := by simp
      rw [this, hi, hj]
    · have hs : ¬ (h ++ [a] = pre ω (h ++ [a]).length) := fun hc =>
        hi (by rw [(on_of_step hc).2])
      rw [bnd, ite_eq_right hs, bnd, ite_eq_left hh, mul_zero, add_zero, hj]
      exact (pay_le_dev _ _).trans (htest _)
  · have hs : ¬ (h ++ [a] = pre ω (h ++ [a]).length) := fun hc =>
      hh (on_of_step hc).1
    have hj : j a = false := by rw [ha, trig, ite_eq_right hh]
    rw [bnd, ite_eq_right hs, bnd, ite_eq_right hh, mul_zero, add_zero, hj]
    have := pay_le_dev (G := G) (i a) false
    simpa [dev, Stage.pay] using this

lemma bnd_nonneg {ω : ℕ → Profile} {i j : Profile → Bool}
    (htest : ∀ t, dev G (j (ω t)) ≤ W G d (fun t => i (ω t)) (fun t => j (ω t)) t)
    (h : List Profile) : 0 ≤ bnd G d ω i j h := by
  unfold bnd
  split_ifs
  · exact (dev_nonneg _).trans (htest _)
  · exact le_rfl

/-- Along compliant play the bound is attained. -/
lemma trig_play {ω : ℕ → Profile} (h : List Profile) (n : ℕ) :
    (h = pre ω h.length →
      hist (trig ω Prod.fst, trig ω Prod.snd) h n = pre ω (h.length + n) ∧
      play (trig ω Prod.fst, trig ω Prod.snd) h n = ω (h.length + n)) ∧
    (h ≠ pre ω h.length →
      hist (trig ω Prod.fst, trig ω Prod.snd) h n ≠ pre ω (h.length + n) ∧
      play (trig ω Prod.fst, trig ω Prod.snd) h n = (false, false)) := by
  classical
  have key : ∀ n, (hist (trig ω Prod.fst, trig ω Prod.snd) h n = pre ω (h.length + n) →
      play (trig ω Prod.fst, trig ω Prod.snd) h n = ω (h.length + n)) ∧
      (hist (trig ω Prod.fst, trig ω Prod.snd) h n ≠ pre ω (h.length + n) →
      play (trig ω Prod.fst, trig ω Prod.snd) h n = (false, false)) := by
    intro n
    constructor
    · intro hh
      simp only [play, trig, hist_length]
      rw [ite_eq_left hh, ite_eq_left hh]
    · intro hh
      simp only [play, trig, hist_length]
      rw [ite_eq_right hh, ite_eq_right hh]
  constructor
  · intro hh
    have h1 : hist (trig ω Prod.fst, trig ω Prod.snd) h n = pre ω (h.length + n) := by
      induction n with
      | zero => simpa [hist] using hh
      | succ n ih =>
        have := (key n).1 ih
        have e : hist (trig ω Prod.fst, trig ω Prod.snd) h (n + 1) =
          hist (trig ω Prod.fst, trig ω Prod.snd) h n ++
            [play (trig ω Prod.fst, trig ω Prod.snd) h n] := rfl
        rw [e, this, ih, ← add_assoc, pre_succ]
    exact ⟨h1, (key n).1 h1⟩
  · intro hh
    have h1 : hist (trig ω Prod.fst, trig ω Prod.snd) h n ≠ pre ω (h.length + n) := by
      induction n with
      | zero => simpa [hist] using hh
      | succ n ih =>
        intro hc
        have e : hist (trig ω Prod.fst, trig ω Prod.snd) h (n + 1) =
          hist (trig ω Prod.fst, trig ω Prod.snd) h n ++
            [play (trig ω Prod.fst, trig ω Prod.snd) h n] := rfl
        rw [e, ← add_assoc, pre_succ] at hc
        exact ih (List.append_inj' hc rfl).1
    exact ⟨h1, (key n).2 h1⟩

lemma W_shift (own opp : ℕ → Bool) (k : ℕ) :
    W G d (fun n => own (k + n)) (fun n => opp (k + n)) 0 = W G d own opp k := by
  simp [W]

lemma W_dd : W G d (fun _ => false) (fun _ => false) 0 = 0 := by
  simp [W, Stage.pay]

/-- The surplus of compliance after any history. -/
lemma trig_value (ω : ℕ → Profile) (i j : Profile → Bool)
    (hi : i (false, false) = false) (hj : j (false, false) = false)
    (h : List Profile) :
    W G d (fun n => i (play (trig ω Prod.fst, trig ω Prod.snd) h n))
      (fun n => j (play (trig ω Prod.fst, trig ω Prod.snd) h n)) 0 =
      bnd G d ω i j h := by
  classical
  unfold bnd
  split_ifs with hh
  · have e : ∀ n, play (trig ω Prod.fst, trig ω Prod.snd) h n = ω (h.length + n) :=
      fun n => ((trig_play h n).1 hh).2
    simp only [e]
    exact W_shift (fun t => i (ω t)) (fun t => j (ω t)) h.length
  · have e : ∀ n, play (trig ω Prod.fst, trig ω Prod.snd) h n = (false, false) :=
      fun n => ((trig_play h n).2 hh).2
    simp only [e, hi, hj]
    exact W_dd

/-- Any deviation is bounded. -/
lemma trig_dev (hd0 : 0 ≤ d) (hd1 : d < 1) {ω : ℕ → Profile}
    {i j : Profile → Bool} (hij : ∀ a b : Profile, i a = i b → j a = j b → a = b)
    (htest : ∀ t, dev G (j (ω t)) ≤ W G d (fun t => i (ω t)) (fun t => j (ω t)) t)
    (σ : Strategy × Strategy) (hσ : ∀ h, j (σ.1 h, σ.2 h) = trig ω j h)
    (h : List Profile) :
    W G d (fun n => i (play σ h n)) (fun n => j (play σ h n)) 0 ≤ bnd G d ω i j h := by
  have := disc_le_of_step (d := d) hd0 hd1
    (p := fun n => G.pay (i (play σ h n)) (j (play σ h n)) - G.P)
    (b := fun n => bnd G d ω i j (hist σ h n)) (K := payB G)
    (fun n => abs_pay_le _ _) (fun n => bnd_nonneg htest _)
    (fun n => trig_step hd0 hd1 hij htest (hist σ h n) (play σ h n) (hσ _))
  simpa [W, hist] using this

lemma value₁_eq (hd0 : 0 ≤ d) (hd1 : d < 1) (ω : ℕ → Profile) :
    value₁ G d ω = W G d (fun t => (ω t).1) (fun t => (ω t).2) 0 + G.P / (1 - d) :=
  disc_pay hd0 hd1 _ _

lemma value₂_eq (hd0 : 0 ≤ d) (hd1 : d < 1) (ω : ℕ → Profile) :
    value₂ G d ω = W G d (fun t => (ω t).2) (fun t => (ω t).1) 0 + G.P / (1 - d) :=
  disc_pay hd0 hd1 _ _

lemma hist_add (σ : Strategy × Strategy) (h : List Profile) (m n : ℕ) :
    hist σ (hist σ h m) n = hist σ h (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc]; simp only [hist, ih]

lemma play_add (σ : Strategy × Strategy) (h : List Profile) (m n : ℕ) :
    play σ (hist σ h m) n = play σ h (m + n) := by
  simp only [play, hist_add]

/-- Permanent defection gives at least the current surplus from defection. -/
lemma dev_le_W (hd0 : 0 ≤ d) (hd1 : d < 1) (opp : ℕ → Bool) :
    dev G (opp 0) ≤ W G d (fun _ => false) opp 0 := by
  have s1 := summable_disc hd0 hd1 (p := fun s => G.pay false (opp (0 + s)) - G.P)
    (K := payB G) fun n => abs_pay_le _ _
  have := s1.le_tsum 0 fun n _ =>
    mul_nonneg (pow_nonneg hd0 n) (dev_nonneg (G := G) (opp (0 + n)))
  simpa [W, dev] using this

/-- **Characterization of sustainable paths.** -/
theorem sustainable_iff (hd0 : 0 ≤ d) (hd1 : d < 1) (ω : ℕ → Profile) :
    Sustainable G d ω ↔ ∀ t,
      dev G (ω t).2 ≤ W G d (fun t => (ω t).1) (fun t => (ω t).2) t ∧
      dev G (ω t).1 ≤ W G d (fun t => (ω t).2) (fun t => (ω t).1) t := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩ t
    obtain ⟨h1, h2⟩ := hσ (hist σ [] t)
    have k1 := h1 fun _ => false
    have k2 := h2 fun _ => false
    rw [value₁_eq hd0 hd1, value₁_eq hd0 hd1] at k1
    rw [value₂_eq hd0 hd1, value₂_eq hd0 hd1] at k2
    simp only [play_add] at k1 k2
    rw [W_shift (fun n => (play σ [] n).1) (fun n => (play σ [] n).2) t] at k1
    rw [W_shift (fun n => (play σ [] n).2) (fun n => (play σ [] n).1) t] at k2
    have m1 := dev_le_W (G := G) hd0 hd1
      (fun n => (play ((fun _ => false : Strategy), σ.2) (hist σ [] t) n).2)
    have m2 := dev_le_W (G := G) hd0 hd1
      (fun n => (play (σ.1, (fun _ => false : Strategy)) (hist σ [] t) n).1)
    constructor
    · refine le_trans ?_ ((add_le_add_iff_right _).1 k1)
      exact m1
    · refine le_trans ?_ ((add_le_add_iff_right _).1 k2)
      exact m2
  · intro ht
    refine ⟨(trig ω Prod.fst, trig ω Prod.snd), fun h => ⟨fun τ => ?_, fun τ => ?_⟩, ?_⟩
    · rw [value₁_eq hd0 hd1, value₁_eq hd0 hd1]
      have a := trig_dev (G := G) hd0 hd1 (ω := ω) (i := Prod.fst) (j := Prod.snd)
        (fun a b h1 h2 => Prod.ext h1 h2) (fun t => (ht t).1)
        (τ, trig ω Prod.snd) (fun _ => rfl) h
      have b := trig_value (G := G) (d := d) ω Prod.fst Prod.snd rfl rfl h
      exact add_le_add (a.trans b.ge) le_rfl
    · rw [value₂_eq hd0 hd1, value₂_eq hd0 hd1]
      have a := trig_dev (G := G) hd0 hd1 (ω := ω) (i := Prod.snd) (j := Prod.fst)
        (fun a b h1 h2 => Prod.ext h2 h1) (fun t => (ht t).2)
        (trig ω Prod.fst, τ) (fun _ => rfl) h
      have b := trig_value (G := G) (d := d) ω Prod.snd Prod.fst rfl rfl h
      exact add_le_add (a.trans b.ge) le_rfl
    · funext n
      have := ((trig_play (ω := ω) [] n).1 (by simp [pre])).2
      simpa using this

lemma gain_pos (G : Stage) : 0 < G.gain :=
  div_pos (sub_pos.2 G.hTR) (sub_pos.2 G.hRP)

lemma W_enc (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) (t : ℕ) :
    W G d x x t = (G.R - G.P) * ((x t).toNat + V d x t) := by
  have e : ∀ b : Bool, G.pay b b - G.P = (G.R - G.P) * (b.toNat : ℝ) := by
    intro b; cases b <;> simp [Stage.pay]
  have h1 : W G d x x (t + 1) * d = (G.R - G.P) * V d x t := by
    unfold W V
    rw [← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun s => ?_
    have : t + 1 + s = t + (s + 1) := by ring
    rw [this, e]; ring
  rw [W_succ hd0 hd1, e, mul_comm d, h1]; ring

/-- **Binary schedules.** Sustainability is the test `V_t ≥ g` at ones. -/
theorem sustainable_enc_iff (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℕ → Bool) :
    Sustainable G d (enc x) ↔ Passes d G.gain x := by
  have hRP : 0 < G.R - G.P := sub_pos.2 G.hRP
  rw [sustainable_iff hd0 hd1]
  have key : ∀ t, dev G (x t) ≤ W G d x x t ↔ (x t = true → G.gain ≤ V d x t) := by
    intro t
    rw [W_enc hd0 hd1]
    cases hx : x t
    · have := mul_nonneg hRP.le (V_nonneg hd0 x t)
      simpa [dev, Stage.pay] using this
    · simp only [dev, Stage.pay, Bool.toNat_true, Nat.cast_one, true_imp_iff, Stage.gain]
      rw [div_le_iff₀ hRP]
      constructor <;> intro h <;> linarith
  constructor
  · intro h t
    exact (key t).1 (h t).1
  · intro h t
    exact ⟨(key t).2 (h t), (key t).2 (h t)⟩

end SparseCooperationStaircase

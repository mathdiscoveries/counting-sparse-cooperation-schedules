/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Game

/-!
# Behaviour strategies

A path is realized with probability one by a subgame-perfect equilibrium in
behaviour strategies exactly when it is the path of a pure one.
-/

@[expose] public section

open Filter Topology

namespace SparseCooperationStaircase

variable {G : Stage} {d M K : ℝ} {u : Profile → ℝ} {σ : BStrategy × BStrategy}
  {b : List Profile → ℝ} {ω : ℕ → Profile} {i j : Profile → Bool}

lemma chance_nonneg (p : Set.Icc (0 : ℝ) 1) (a : Bool) : 0 ≤ chance p a := by
  cases a <;> simp [chance, p.2.1, p.2.2]

lemma chance_add (p : ℝ) : chance p true + chance p false = 1 := by simp [chance]

lemma chance_le_one (p : Set.Icc (0 : ℝ) 1) (a : Bool) : chance p a ≤ 1 := by
  have := p.2.1; have := p.2.2
  cases a <;> simp only [chance] <;> linarith

lemma prob_nonneg (h : List Profile) (a : Profile) : 0 ≤ prob σ h a :=
  mul_nonneg (chance_nonneg _ _) (chance_nonneg _ _)

lemma sum_prob (h : List Profile) : ∑ a, prob σ h a = 1 := by
  simp only [prob, Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 := chance_add (σ.1 h)
  have h2 := chance_add (σ.2 h)
  linear_combination (chance (σ.1 h) true + chance (σ.1 h) false) * h2 + h1

lemma avg_le (h : List Profile) {c : Profile → ℝ} {x : ℝ}
    (hc : ∀ a, prob σ h a ≠ 0 → c a ≤ x) : ∑ a, prob σ h a * c a ≤ x := by
  calc _ ≤ ∑ a, prob σ h a * x := Finset.sum_le_sum fun a _ => by
        rcases eq_or_ne (prob σ h a) 0 with h0 | h0
        · rw [h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hc a h0) (prob_nonneg h a)
    _ = x := by rw [← Finset.sum_mul, sum_prob, one_mul]

lemma le_avg (h : List Profile) {c : Profile → ℝ} {x : ℝ}
    (hc : ∀ a, prob σ h a ≠ 0 → x ≤ c a) : x ≤ ∑ a, prob σ h a * c a := by
  have := avg_le (σ := σ) h (c := fun a => -c a) (x := -x) fun a ha => neg_le_neg (hc a ha)
  simp only [mul_neg, Finset.sum_neg_distrib] at this
  linarith

lemma expSum_step (hd0 : 0 ≤ d) (hu : ∀ a, |u a| ≤ M) (n : ℕ) :
    ∀ h, |expSum d u σ (n + 1) h - expSum d u σ n h| ≤ M * d ^ n := by
  induction n with
  | zero =>
    intro h
    simp only [expSum, mul_zero, add_zero, sub_zero, pow_zero, mul_one]
    exact abs_le.2 ⟨le_avg h fun a _ => (abs_le.1 (hu a)).1, avg_le h fun a _ => (abs_le.1 (hu a)).2⟩
  | succ n ih =>
    intro h
    have e : expSum d u σ (n + 1 + 1) h - expSum d u σ (n + 1) h =
        ∑ a, prob σ h a * (d * (expSum d u σ (n + 1) (h ++ [a]) - expSum d u σ n (h ++ [a]))) := by
      rw [expSum, expSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have k : ∀ a, |d * (expSum d u σ (n + 1) (h ++ [a]) - expSum d u σ n (h ++ [a]))| ≤
        M * d ^ (n + 1) := fun a => by
      rw [abs_mul, abs_of_nonneg hd0]
      calc _ ≤ d * (M * d ^ n) := mul_le_mul_of_nonneg_left (ih _) hd0
        _ = _ := by ring
    rw [e]
    exact abs_le.2 ⟨le_avg h fun a _ => (abs_le.1 (k a)).1, avg_le h fun a _ => (abs_le.1 (k a)).2⟩

/-- The expected sums converge. -/
lemma tendsto_expSum (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ∀ a, |u a| ≤ M) (h : List Profile) :
    Tendsto (fun n => expSum d u σ n h) atTop (𝓝 (expValue d u σ h)) := by
  refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric d M hd1 fun n => ?_)
  rw [dist_comm, Real.dist_eq]
  exact expSum_step hd0 hu n h

lemma expValue_eq (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ∀ a, |u a| ≤ M) (h : List Profile) :
    expValue d u σ h = ∑ a, prob σ h a * (u a + d * expValue d u σ (h ++ [a])) := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (tendsto_expSum hd0 hd1 hu h)) ?_
  simp only [expSum]
  exact tendsto_finsetSum _ fun a _ =>
    (((tendsto_expSum hd0 hd1 hu (h ++ [a])).const_mul d).const_add (u a)).const_mul _

lemma expSum_le (hd0 : 0 ≤ d) (hb : ∀ h, |b h| ≤ K)
    (hs : ∀ h a, prob σ h a ≠ 0 → u a + d * b (h ++ [a]) ≤ b h) (n : ℕ) :
    ∀ h, expSum d u σ n h ≤ b h + d ^ n * K := by
  induction n with
  | zero => intro h; simp only [expSum, pow_zero, one_mul]; linarith [(abs_le.1 (hb h)).1]
  | succ n ih =>
    intro h
    refine avg_le h fun a ha => ?_
    have h1 := mul_le_mul_of_nonneg_left (ih (h ++ [a])) hd0
    have h2 := hs h a ha
    have : d ^ (n + 1) * K = d * (d ^ n * K) := by ring
    linarith

/-- A bounded function satisfying the one-step inequality along the profiles
of positive probability bounds the expected payoff. -/
lemma expValue_le (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ∀ a, |u a| ≤ M) (hb : ∀ h, |b h| ≤ K)
    (hs : ∀ h a, prob σ h a ≠ 0 → u a + d * b (h ++ [a]) ≤ b h) (h : List Profile) :
    expValue d u σ h ≤ b h := by
  have h1 : Tendsto (fun n => b h + d ^ n * K) atTop (𝓝 (b h)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const K).const_add (b h)
  exact le_of_tendsto_of_tendsto' (tendsto_expSum hd0 hd1 hu h) h1
    fun n => expSum_le hd0 hb hs n h

lemma expSum_neg (n : ℕ) :
    ∀ h, expSum d (fun a => -u a) σ n h = -expSum d u σ n h := by
  induction n with
  | zero => intro h; simp [expSum]
  | succ n ih =>
    intro h
    simp only [expSum, ih, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

lemma le_expValue (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ∀ a, |u a| ≤ M) (hb : ∀ h, |b h| ≤ K)
    (hs : ∀ h a, prob σ h a ≠ 0 → b h ≤ u a + d * b (h ++ [a])) (h : List Profile) :
    b h ≤ expValue d u σ h := by
  have h1 := expSum_le (σ := σ) (u := fun a => -u a) (b := fun h => -b h) hd0
    (fun h => by rw [abs_neg]; exact hb h) (fun h a ha => by linarith [hs h a ha])
  have h2 : Tendsto (fun n => b h - d ^ n * K) atTop (𝓝 (b h)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const K).const_sub (b h)
  refine le_of_tendsto_of_tendsto' h2 (tendsto_expSum hd0 hd1 hu h) fun n => ?_
  have := h1 n h
  rw [expSum_neg] at this
  linarith

lemma abs_expValue_le (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ∀ a, |u a| ≤ M) (h : List Profile) :
    |expValue d u σ h| ≤ M / (1 - d) := by
  have h1 : 0 < 1 - d := by linarith
  have e : M + d * (M / (1 - d)) = M / (1 - d) := by field_simp; ring
  refine abs_le.2 ⟨?_, ?_⟩
  · exact le_expValue (b := fun _ => -(M / (1 - d))) hd0 hd1 hu (fun _ => le_rfl)
      (fun _ a _ => by linarith [(abs_le.1 (hu a)).1]) h
  · exact expValue_le (b := fun _ => M / (1 - d)) hd0 hd1 hu (fun _ => le_rfl)
      (fun _ a _ => by linarith [(abs_le.1 (hu a)).2]) h

/-! ### Necessity -/

lemma eq_of_prob {h : List Profile} {a c : Profile} (h1 : prob σ h a = 1)
    (h2 : prob σ h c ≠ 0) : c = a := by
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, c})
    fun e _ _ => prob_nonneg (σ := σ) h e
  rw [sum_prob, Finset.sum_pair (Ne.symm hne), h1] at this
  exact h2 (le_antisymm (by linarith) (prob_nonneg h c))

lemma abs_payoff_le (a b : Bool) : |G.pay a b| ≤ payB G + |G.P| := by
  have := abs_add_le (G.pay a b - G.P) G.P
  rw [sub_add_cancel] at this
  linarith [abs_pay_le (G := G) a b]

/-- The payoff along a path of probability one. -/
lemma expValue_path (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hω : ∀ n, prob σ (pre ω n) (ω n) = 1) (t : ℕ) :
    expValue d (fun a => G.pay (i a) (j a)) σ (pre ω t) =
      W G d (fun t => i (ω t)) (fun t => j (ω t)) t + G.P / (1 - d) := by
  have h1d : 1 - d ≠ 0 := by linarith
  set M := payB G + |G.P|
  have hu : ∀ a : Profile, |G.pay (i a) (j a)| ≤ M := fun a => abs_payoff_le _ _
  set v := fun t => expValue d (fun a => G.pay (i a) (j a)) σ (pre ω t) with hv
  have hv1 : ∀ t, v t = G.pay (i (ω t)) (j (ω t)) + d * v (t + 1) := fun t => by
    simp only [hv, pre_succ]
    rw [expValue_eq hd0 hd1 hu]
    refine le_antisymm (avg_le _ fun a ha => ?_) (le_avg _ fun a ha => ?_) <;>
      rw [eq_of_prob (hω t) ha]
  have hsum : ∀ t, v t = ∑' n, d ^ n * G.pay (i (ω (t + n))) (j (ω (t + n))) := fun t => by
    have h1 : ∀ n, v t = ∑ s ∈ Finset.range n, d ^ s * G.pay (i (ω (t + s))) (j (ω (t + s))) +
        d ^ n * v (t + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hv1 (t + n), ← add_assoc t n 1, pow_succ]
        ring
    have h2 := (summable_disc hd0 hd1 (p := fun n => G.pay (i (ω (t + n))) (j (ω (t + n))))
      fun n => hu (ω (t + n))).hasSum.tendsto_sum_nat
    have h3 : Tendsto (fun n => d ^ n * v (t + n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => d ^ n * (M / (1 - d))) (fun n => ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (M / (1 - d)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 n)]
      exact mul_le_mul_of_nonneg_left (abs_expValue_le hd0 hd1 hu _) (pow_nonneg hd0 n)
    have h4 := h2.add h3
    simp only [← h1, add_zero] at h4
    exact tendsto_nhds_unique tendsto_const_nhds h4
  have := disc_pay (G := G) hd0 hd1 (fun n => i (ω (t + n))) (fun n => j (ω (t + n)))
  rw [W_shift (fun t => i (ω t)) (fun t => j (ω t)) t] at this
  exact (hsum t).trans this

/-- Permanent defection secures the current surplus from defection. -/
lemma dev_le_expValue (hd0 : 0 ≤ d) (hd1 : d < 1) {h : List Profile} {c : Bool}
    (h1 : ∀ h a, prob σ h a ≠ 0 → i a = false) (h2 : ∀ a, prob σ h a ≠ 0 → j a = c) :
    dev G c + G.P / (1 - d) ≤ expValue d (fun a => G.pay (i a) (j a)) σ h := by
  have h1d : 0 < 1 - d := by linarith
  have e : G.P + d * (G.P / (1 - d)) = G.P / (1 - d) := by field_simp; ring
  have hu : ∀ a : Profile, |G.pay (i a) (j a)| ≤ payB G + |G.P| := fun a => abs_payoff_le _ _
  have h3 : ∀ h, G.P / (1 - d) ≤ expValue d (fun a => G.pay (i a) (j a)) σ h := fun h =>
    le_expValue (b := fun _ => G.P / (1 - d)) hd0 hd1 hu (fun _ => le_rfl) (fun h a ha => by
      have := dev_nonneg (G := G) (j a)
      rw [h1 h a ha]
      unfold dev at this
      linarith) h
  rw [expValue_eq hd0 hd1 hu]
  refine le_avg h fun a ha => ?_
  have := mul_le_mul_of_nonneg_left (h3 (h ++ [a])) hd0
  rw [h1 h a ha, h2 a ha]
  unfold dev
  linarith

/-! ### Sufficiency -/

/-- A pure strategy as a behaviour strategy. -/
noncomputable def lift (s : Strategy) : BStrategy := fun h =>
  if s h then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

lemma chance_lift {s : Strategy} {h : List Profile} {a : Bool} :
    chance (lift s h) a = if a = s h then 1 else 0 := by
  unfold lift
  cases s h <;> cases a <;> simp [chance]

lemma abs_W_le (hd0 : 0 ≤ d) (hd1 : d < 1) (a b : ℕ → Bool) (t : ℕ) :
    |W G d a b t| ≤ payB G / (1 - d) := by
  have h1 := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hd0 hd1).mul_right (payB G))
    (f := fun s => d ^ s * (G.pay (a (t + s)) (b (t + s)) - G.P)) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 n)]
      exact mul_le_mul_of_nonneg_left (abs_pay_le _ _) (pow_nonneg hd0 n)
  rw [div_eq_inv_mul]
  exact h1

lemma abs_bnd_le (hd0 : 0 ≤ d) (hd1 : d < 1) (h : List Profile) :
    |bnd G d ω i j h + G.P / (1 - d)| ≤ payB G / (1 - d) + |G.P / (1 - d)| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  unfold bnd
  split_ifs
  · exact abs_W_le hd0 hd1 _ _ _
  · rw [abs_zero]
    exact div_nonneg ((abs_nonneg _).trans (abs_pay_le (G := G) true true)) (by linarith)

lemma shift_P (hd1 : d < 1) : G.P + d * (G.P / (1 - d)) = G.P / (1 - d) := by
  have : 1 - d ≠ 0 := by linarith
  field_simp; ring

lemma trig_expValue_le (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hij : ∀ a b : Profile, i a = i b → j a = j b → a = b)
    (htest : ∀ t, dev G (j (ω t)) ≤ W G d (fun t => i (ω t)) (fun t => j (ω t)) t)
    (hσ : ∀ h a, prob σ h a ≠ 0 → j a = trig ω j h) (h : List Profile) :
    expValue d (fun a => G.pay (i a) (j a)) σ h ≤ bnd G d ω i j h + G.P / (1 - d) :=
  expValue_le (b := fun h => bnd G d ω i j h + G.P / (1 - d)) hd0 hd1
    (fun a => abs_payoff_le (i a) (j a)) (abs_bnd_le hd0 hd1) (fun h a ha => by
      have h1 := trig_step hd0 hd1 hij htest h a (hσ h a ha)
      have h2 := shift_P (G := G) hd1
      linarith) h

lemma le_trig_expValue (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hi : ∀ h a, prob σ h a ≠ 0 → i a = trig ω i h)
    (hj : ∀ h a, prob σ h a ≠ 0 → j a = trig ω j h)
    (hij : ∀ a b : Profile, i a = i b → j a = j b → a = b) (h : List Profile) :
    bnd G d ω i j h + G.P / (1 - d) ≤ expValue d (fun a => G.pay (i a) (j a)) σ h :=
  le_expValue (b := fun h => bnd G d ω i j h + G.P / (1 - d)) hd0 hd1
    (fun a => abs_payoff_le (i a) (j a)) (abs_bnd_le hd0 hd1) (fun h a ha => by
      have h2 := shift_P (G := G) hd1
      have h3 := hi h a ha
      have h4 := hj h a ha
      suffices bnd G d ω i j h ≤ G.pay (i a) (j a) - G.P + d * bnd G d ω i j (h ++ [a]) by linarith
      by_cases hh : h = pre ω h.length
      · rw [trig, ite_eq_left hh] at h3 h4
        have hs := on_step hh (hij _ _ h3 h4)
        rw [bnd, ite_eq_left hh, bnd, ite_eq_left hs, W_succ hd0 hd1 _ _ h.length, h3, h4]
        have : (h ++ [a]).length = h.length + 1 := by simp
        rw [this]
      · rw [trig, ite_eq_right hh] at h3 h4
        have hs : ¬ (h ++ [a] = pre ω (h ++ [a]).length) := fun hc => hh (on_of_step hc).1
        rw [bnd, ite_eq_right hh, bnd, ite_eq_right hs, h3, h4]
        simp [Stage.pay]) h

/-- **Randomization does not matter.** A path has probability one in some
subgame-perfect equilibrium in behaviour strategies exactly when it is the
path of a pure one. -/
theorem behaviorSustainable_iff (hd0 : 0 ≤ d) (hd1 : d < 1) (ω : ℕ → Profile) :
    BehaviorSustainable G d ω ↔ Sustainable G d ω := by
  rw [sustainable_iff hd0 hd1]
  constructor
  · rintro ⟨σ, hσ, hω⟩ t
    have hω' : ∀ n, prob σ (pre ω n) (ω n) = 1 := hω
    let z : BStrategy := fun _ => ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨h1, h2⟩ := hσ (pre ω t)
    have c1 : ∀ p : ℝ, ∀ a, chance (z (pre ω t)) a * p ≠ 0 → a = false := fun p a h => by
      cases a
      · rfl
      · simp [z, chance] at h

    have s1 : chance (σ.1 (pre ω t)) (ω t).1 = 1 ∧ chance (σ.2 (pre ω t)) (ω t).2 = 1 := by
      have a1 := chance_le_one (σ.1 (pre ω t)) (ω t).1
      have a2 := chance_le_one (σ.2 (pre ω t)) (ω t).2
      have a3 := chance_nonneg (σ.1 (pre ω t)) (ω t).1
      have a4 := chance_nonneg (σ.2 (pre ω t)) (ω t).2
      have a5 := hω' t
      unfold prob at a5
      constructor <;> nlinarith
    have other : ∀ (p : ℝ) (a c : Bool), chance p c = 1 → chance p a ≠ 0 → a = c := by
      intro p a c h3 h4
      have := chance_add p
      cases a <;> cases c <;> simp_all
    constructor
    · refine (add_le_add_iff_right (G.P / (1 - d))).1
        ((dev_le_expValue (σ := (z, σ.2)) (i := Prod.fst) (j := Prod.snd) hd0 hd1 ?_ ?_).trans
          ((h1 z).trans (expValue_path (i := Prod.fst) (j := Prod.snd) hd0 hd1 hω' t).le))
      · intro h a ha
        exact c1 _ _ ha
      · intro a ha
        exact other _ _ _ s1.2 (right_ne_zero_of_mul ha)
    · refine (add_le_add_iff_right (G.P / (1 - d))).1
        ((dev_le_expValue (σ := (σ.1, z)) (i := Prod.snd) (j := Prod.fst) hd0 hd1 ?_ ?_).trans
          ((h2 z).trans (expValue_path (i := Prod.snd) (j := Prod.fst) hd0 hd1 hω' t).le))
      · intro h a ha
        exact c1 (chance (σ.1 h) a.1) _ (by rw [mul_comm]; exact ha)
      · intro a ha
        exact other _ _ _ s1.1 (left_ne_zero_of_mul ha)
  · intro ht
    have hl : ∀ (s : Strategy) (h : List Profile) (a : Bool), chance (lift s h) a ≠ 0 → a = s h :=
      fun s h a h1 => by
        by_contra h2
        rw [chance_lift, ite_eq_right h2] at h1
        exact h1 rfl
    have e1 : ∀ a b : Profile, a.1 = b.1 → a.2 = b.2 → a = b := fun a b h1 h2 => Prod.ext h1 h2
    have e2 : ∀ a b : Profile, a.2 = b.2 → a.1 = b.1 → a = b := fun a b h1 h2 => Prod.ext h2 h1
    refine ⟨(lift (trig ω Prod.fst), lift (trig ω Prod.snd)),
      fun h => ⟨fun τ => ?_, fun τ => ?_⟩, fun n => ?_⟩
    · exact (trig_expValue_le hd0 hd1 e1 (fun t => (ht t).1)
        (fun h a ha => hl _ _ _ (right_ne_zero_of_mul ha)) h).trans
        (le_trig_expValue hd0 hd1 (fun h a ha => hl _ _ _ (left_ne_zero_of_mul ha))
          (fun h a ha => hl _ _ _ (right_ne_zero_of_mul ha)) e1 h)
    · exact (trig_expValue_le hd0 hd1 e2 (fun t => (ht t).2)
        (fun h a ha => hl _ _ _ (left_ne_zero_of_mul ha)) h).trans
        (le_trig_expValue hd0 hd1 (fun h a ha => hl _ _ _ (right_ne_zero_of_mul ha))
          (fun h a ha => hl _ _ _ (left_ne_zero_of_mul ha)) e2 h)
    · have h1 : pre ω n = pre ω (pre ω n).length := by rw [pre_length]
      have h2 : ∀ i : Profile → Bool, trig ω i (pre ω n) = i (ω n) := fun i => by
        rw [trig, ite_eq_left h1, pre_length]
      change prob _ (pre ω n) (ω n) = 1
      simp only [prob, chance_lift, h2, ite_true, mul_one]

end SparseCooperationStaircase

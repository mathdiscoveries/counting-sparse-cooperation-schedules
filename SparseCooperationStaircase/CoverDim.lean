/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SparseCooperationStaircase.Defs
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dimension bounds in sequence space

An upper bound from counting blocks along infinitely many scales, and a lower
bound for the set of all concatenations of a finite family of words.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace SparseCooperationStaircase

/-! ### General metric spaces -/

section General

variable {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Covers whose weighted sums tend to zero give a null set. -/
lemma hausdorff_zero {S : Set X} {s : ℝ} (ι : ℕ → Type) [∀ n, Countable (ι n)]
    (t : ∀ n, ι n → Set X) (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ n i, Metric.ediam (t n i) ≤ r n) (hst : ∀ n, S ⊆ ⋃ i, t n i)
    (w : ∀ n, ι n → ℝ≥0∞) (hw : ∀ n i, Metric.ediam (t n i) ^ s ≤ w n i)
    (hsum : Tendsto (fun n => ∑' i, w n i) atTop (𝓝 0)) :
    Measure.hausdorffMeasure s S = 0 := by
  have h := Measure.hausdorffMeasure_le_liminf_tsum s S r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hst)
  refine le_antisymm (h.trans ?_) zero_le
  rw [← hsum.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.tsum_le_tsum (hw n))

lemma dimH_le_of_null {S : Set X} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ s : ℝ, D < s → Measure.hausdorffMeasure s S = 0) :
    dimH S ≤ ENNReal.ofReal D := by
  refine dimH_le fun s hs => ?_
  by_contra hc
  rw [not_le, ENNReal.ofReal_lt_coe_iff hD] at hc
  rw [h s hc] at hs
  exact ENNReal.zero_ne_top hs

end General

/-! ### Sequence space -/

variable {α : Type} [TopologicalSpace α] [DiscreteTopology α]

lemma pathDim_mono {A B : Set (ℕ → α)} (h : A ⊆ B) : pathDim A ≤ pathDim B :=
  @dimH_mono _ (@MetricSpace.toEMetricSpace _ PiNat.metricSpace) _ _ h

lemma pathDim_iUnion {ι : Type} [Countable ι] (A : ι → Set (ℕ → α)) :
    pathDim (⋃ i, A i) = ⨆ i, pathDim (A i) :=
  @dimH_iUnion _ (@MetricSpace.toEMetricSpace _ PiNat.metricSpace) _ _ A

/-- The `k`-th block of length `n`. -/
def blk (n : ℕ) (x : ℕ → α) (k : ℕ) : Fin n → α := fun i => x (k * n + i)

omit [TopologicalSpace α] [DiscreteTopology α] in
/-- Sequences whose first `K` blocks agree, agree before `K n`. -/
lemma agree_of_blk {n K : ℕ} (hn : 0 < n) {x y : ℕ → α}
    (h : ∀ k < K, blk n x k = blk n y k) : ∀ i < K * n, x i = y i := by
  intro i hi
  have h1 := congrFun (h (i / n) ((Nat.div_lt_iff_lt_mul hn).2 hi)) ⟨i % n, Nat.mod_lt _ hn⟩
  simp only [blk] at h1
  rwa [Nat.div_add_mod' i n] at h1

section Upper

open Classical in
/-- The number of the first `K` blocks lying outside `G`. -/
noncomputable def bad {n : ℕ} (G : Finset (Fin n → α)) (x : ℕ → α) (K : ℕ) : ℕ :=
  ((Finset.range K).filter fun k => blk n x k ∉ G).card

/-- A purely numerical choice of weights. -/
lemma exists_weights {M T ρ : ℝ} (h : M * ρ < 1) :
    ∃ z η Z : ℝ, 0 < z ∧ z < 1 ∧ 0 < η ∧ 0 < Z ∧ Z = z ^ (-η) ∧
      ρ * Z * (M + z * T) < 1 := by
  have c1 : Tendsto (fun z : ℝ => ρ * (M + z * T)) (𝓝[>] 0) (𝓝 (ρ * (M + 0 * T))) :=
    (((continuous_id.mul continuous_const).const_add M).const_mul ρ).continuousWithinAt
  have h1 : ρ * (M + 0 * T) < 1 := by linarith
  obtain ⟨z, hz, hz2⟩ := ((c1.eventually_lt_const h1).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have c2 : Tendsto (fun η : ℝ => z ^ (-η) * (ρ * (M + z * T))) (𝓝[>] 0)
      (𝓝 (z ^ (-(0 : ℝ)) * (ρ * (M + z * T)))) :=
    ((Real.continuous_const_rpow hz2.1.ne').comp continuous_neg |>.mul_const _).continuousWithinAt
  have h2 : z ^ (-(0 : ℝ)) * (ρ * (M + z * T)) < 1 := by simpa using hz
  obtain ⟨η, hη, hη2⟩ := ((c2.eventually_lt_const h2).and self_mem_nhdsWithin).exists
  exact ⟨z, η, z ^ (-η), hz2.1, hz2.2, hη2, Real.rpow_pos_of_pos hz2.1 _, rfl, by linarith⟩

variable [Fintype α]

/-- **Upper bound.** If for every member of `S` almost all blocks lie in a family
of at most `M` words, along infinitely many scales that may depend on the
member, then
`dim S ≤ log M / (n log 2)`. -/
theorem pathDim_le {n : ℕ} (hn : 0 < n) {S : Set (ℕ → α)} (G : Finset (Fin n → α))
    {M : ℝ} (hM : 1 ≤ M) (hG : (G.card : ℝ) ≤ M)
    (h : ∀ x ∈ S, ∀ η : ℝ, 0 < η → ∃ᶠ K : ℕ in atTop, (bad G x K : ℝ) ≤ η * K) :
    pathDim S ≤ ENNReal.ofReal (Real.log M / (n * Real.log 2)) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let m : MetricSpace (ℕ → α) := PiNat.metricSpace
  let ms : MeasurableSpace (ℕ → α) := @borel _ m.toUniformSpace.toTopologicalSpace
  have bs : @BorelSpace _ m.toUniformSpace.toTopologicalSpace ms := ⟨rfl⟩
  refine @dimH_le_of_null (ℕ → α) (@MetricSpace.toEMetricSpace _ m) ms bs S _
    (div_nonneg (Real.log_nonneg hM) (by positivity)) fun s hs => ?_
  have hs0 : 0 < s := (div_nonneg (Real.log_nonneg hM) (by positivity)).trans_lt hs
  let ρ : ℝ := (1 / 2 : ℝ) ^ ((n : ℝ) * s)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hMρ : M * ρ < 1 := by
    rw [div_lt_iff₀ (by positivity)] at hs
    have hM0 : 0 < M := by linarith
    rw [← Real.log_neg_iff (mul_pos hM0 hρ), Real.log_mul hM0.ne' hρ.ne',
      Real.log_rpow (by norm_num), one_div, Real.log_inv]
    nlinarith
  obtain ⟨z, η, Z, hz0, hz1, hη, hZ, hZe, hlam⟩ :=
    exists_weights (T := (Fintype.card (Fin n → α) : ℝ)) hMρ
  let c : (Fin n → α) → ℝ := fun w => if w ∈ G then 1 else z
  have hc0 : ∀ w, 0 ≤ c w := fun w => by simp only [c]; split_ifs <;> linarith
  let lam : ℝ := ρ * Z * ∑ w, c w
  have hlam0 : 0 ≤ lam := mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hc0 w)
  have hlam1 : lam < 1 := by
    refine lt_of_le_of_lt ?_ hlam
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ∀ w, c w ≤ (if w ∈ G then 1 else 0) + z := fun w => by
      simp only [c]; split_ifs <;> linarith
    refine (Finset.sum_le_sum fun w _ => this w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp only [Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith
  -- the product of the weights over the blocks
  have hprod : ∀ (x : ℕ → α) (K : ℕ),
      ∏ k : Fin K, c (blk n x k) = z ^ bad G x K := fun x K => by
    rw [Fin.prod_univ_eq_prod_range (fun k => c (blk n x k)) K]
    simp only [c]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, bad]
  have hbad : ∀ (x : ℕ → α) (K : ℕ), (bad G x K : ℝ) ≤ η * K →
      1 ≤ Z ^ K * z ^ bad G x K := fun x K hx => by
    rw [hZe, ← Real.rpow_natCast (z ^ (-η)) K, ← Real.rpow_mul hz0.le, ← Real.rpow_natCast z,
      ← Real.rpow_add hz0]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1.le (by linarith)
  let ι : ℕ → Type := fun N => Σ j : ℕ, (Fin (N + j) → Fin n → α)
  let t : ∀ N, ι N → Set (ℕ → α) := fun N p =>
    {x | (∀ k : Fin (N + p.1), blk n x k = p.2 k) ∧ (bad G x (N + p.1) : ℝ) ≤ η * (N + p.1 : ℕ)}
  let w : ∀ N, ι N → ℝ≥0∞ := fun N p =>
    ENNReal.ofReal ((ρ * Z) ^ (N + p.1) * ∏ k, c (p.2 k))
  have hdiam : ∀ N (p : ι N), Metric.ediam (t N p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ ((N + p.1) * n)) := fun N p => by
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (PiNat.mem_cylinder_iff_dist_le (E := fun _ => α)).1 ?_
    rw [PiNat.mem_cylinder_iff]
    refine agree_of_blk hn fun k hk => ?_
    rw [hx.1 ⟨k, hk⟩, hy.1 ⟨k, hk⟩]
  have hhalf : ∀ i j : ℕ, i ≤ j → (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i := fun i j hij =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  refine hausdorff_zero ι t (fun N => ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) ?_ ?_ ?_ w ?_ ?_
  · rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · intro N p
    refine (hdiam N p).trans (ENNReal.ofReal_le_ofReal (hhalf _ _ ?_))
    exact (Nat.le_add_right N p.1).trans (Nat.le_mul_of_pos_right _ hn)
  · intro N x hx
    obtain ⟨K, hK, hKN⟩ := ((h x hx η hη).and_eventually (eventually_ge_atTop N)).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKN
    exact mem_iUnion.2 ⟨⟨j, fun k => blk n x k⟩, fun _ => rfl, hK⟩
  · intro N p
    rcases (t N p).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs0]; exact zero_le
    · refine (ENNReal.rpow_le_rpow (hdiam N p) hs0.le).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : ((1 / 2 : ℝ) ^ ((N + p.1) * n)) ^ s = ρ ^ (N + p.1) := by
        simp only [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have e2 : ∏ k, c (p.2 k) = z ^ bad G x (N + p.1) := by
        rw [← hprod]; exact Finset.prod_congr rfl fun k _ => by rw [hx.1 k]
      rw [e1, e2, mul_pow, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (hbad x _ hx.2)
  · have hterm : ∀ N, ∑' p, w N p = ENNReal.ofReal (lam ^ N * (1 - lam)⁻¹) := fun N => by
      rw [ENNReal.tsum_sigma']
      have : ∀ j : ℕ, ∑' W : Fin (N + j) → Fin n → α, w N ⟨j, W⟩ =
          ENNReal.ofReal (lam ^ N * lam ^ j) := fun j => by
        rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun W _ =>
          mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => hc0 _)]
        congr 1
        dsimp only
        rw [← Finset.mul_sum, ← pow_add]
        simp only [lam]
        rw [mul_pow (ρ * Z) (∑ w, c w), Fintype.sum_pow]
      simp only [this]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        ((summable_geometric_of_lt_one hlam0 hlam1).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one hlam0 hlam1]
    simp only [hterm]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const (1 - lam)⁻¹

end Upper

/-! ### The lower bound for concatenations -/

theorem le_pathDim {n : ℕ} (hn : 0 < n) (J : Finset (Fin n → α)) (hJ : J.Nonempty) :
    ENNReal.ofReal (Real.log J.card / (n * Real.log 2)) ≤
      pathDim {x : ℕ → α | ∀ k, blk n x k ∈ J} := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : 1 ≤ J.card := hJ.card_pos
  rcases hc1.eq_or_lt with h1 | h1
  · rw [← h1]; simp
  let b := J.card
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hJ.card_pos
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h1
  let e : J ≃ Fin b := J.equivFin
  let r : ℝ := Real.log b / (n * Real.log 2)
  have hr : 0 < r := div_pos (Real.log_pos hb1) (by positivity)
  let m : MetricSpace (ℕ → α) := PiNat.metricSpace
  let S : Set (ℕ → α) := {x | ∀ k, blk n x k ∈ J}
  let dig : (ℕ → α) → ℕ → Fin b := fun x k =>
    if hx : blk n x k ∈ J then e ⟨_, hx⟩ else ⟨0, hJ.card_pos⟩
  let φ : (ℕ → α) → ℝ := fun x => Real.ofDigits (dig x)
  have himg : Icc (0 : ℝ) 1 ⊆ φ '' S := by
    intro y hy
    obtain ⟨D, -, hD⟩ := Real.ofDigits_SurjOn (b := b) h1 hy
    let x : ℕ → α := fun t => (e.symm (D (t / n)) : Fin n → α) ⟨t % n, Nat.mod_lt _ hn⟩
    have hblk : ∀ k, blk n x k = (e.symm (D k) : Fin n → α) := fun k => by
      funext i
      have h1 : (k * n + i) / n = k := by
        rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2, add_zero]
      have h2 : (k * n + i) % n = i := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      simp only [blk, x, h1, h2]
    have hxS : ∀ k, blk n x k ∈ J := fun k => by rw [hblk]; exact (e.symm (D k)).2
    refine ⟨x, hxS, ?_⟩
    rw [← hD]
    change Real.ofDigits (dig x) = _
    congr 1
    funext k
    simp only [dig, hxS k, dite_true]
    have : (⟨blk n x k, hxS k⟩ : J) = e.symm (D k) := Subtype.ext (hblk k)
    rw [this, Equiv.apply_symm_apply]
  have hhol : @HolderOnWith _ _ (@MetricSpace.toEMetricSpace _ m).toPseudoEMetricSpace _
      (b : ℝ≥0) (NNReal.mk r hr.le) φ S := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    let N := PiNat.firstDiff (E := fun _ => α) x y
    have hag : ∀ i < N, x i = y i := fun i hi => PiNat.apply_eq_of_lt_firstDiff hi
    have hdig : ∀ k < N / n, dig x k = dig y k := fun k hk => by
      have : blk n x k = blk n y k := funext fun i => hag _ (by
        have h1 : (k + 1) * n ≤ N := (Nat.le_div_iff_mul_le hn).1 hk
        have h2 := i.2
        nlinarith)
      simp only [dig, this]
    have h2 : dist (φ x) (φ y) ≤ ((b : ℝ) ^ (N / n))⁻¹ := by
      rw [Real.dist_eq]; exact Real.abs_ofDigits_sub_ofDigits_le hdig
    have hd : dist x y = (1 / 2 : ℝ) ^ N := PiNat.dist_eq_of_ne (E := fun _ => α) hxy
    have h3 : ((b : ℝ) ^ (N / n))⁻¹ ≤ b * (dist x y) ^ r := by
      have e1 : (dist x y) ^ r = (b : ℝ) ^ (-((N : ℝ) / n)) := by
        rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hb0]
        congr 1
        rw [one_div, Real.log_inv]
        simp only [r]; field_simp
      rw [e1, ← Real.rpow_natCast, ← Real.rpow_neg hb0.le]
      calc (b : ℝ) ^ (-((N / n : ℕ) : ℝ)) ≤ (b : ℝ) ^ (1 + -((N : ℝ) / n)) := by
            refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
            have h4 : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hn']
              exact_mod_cast Nat.lt_div_mul_add hn |>.trans_eq (by ring)
            linarith
        _ = _ := by rw [Real.rpow_add hb0, Real.rpow_one]
    rw [edist_dist, edist_dist]
    refine (ENNReal.ofReal_le_ofReal (h2.trans h3)).trans ?_
    rw [ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr.le,
      ENNReal.ofReal_natCast]
    exact le_rfl
  have h5 := @HolderOnWith.dimH_image_le _ _ (@MetricSpace.toEMetricSpace _ m) _ _ _ _ _ hhol
    (show (0 : ℝ≥0) < NNReal.mk r hr.le from hr)
  have h6 : (1 : ℝ≥0∞) ≤ dimH (φ '' S) := by
    refine le_trans ?_ (dimH_mono himg)
    rw [Real.dimH_of_nonempty_interior (by simp)]
    simp
  have hr' : ((NNReal.mk r hr.le : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hr.le]
  have h7 := h6.trans h5
  rw [hr', ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr).ne')
    (Or.inl ENNReal.ofReal_ne_top), one_mul] at h7
  exact h7

/-! ### Relabelling letters -/

/-- An injective relabelling of letters preserves dimension. -/
lemma pathDim_image {β : Type} [TopologicalSpace β] [DiscreteTopology β] {e : α → β}
    (he : Function.Injective e) (A : Set (ℕ → α)) :
    pathDim ((fun x t => e (x t)) '' A) = pathDim A := by
  let m : MetricSpace (ℕ → α) := PiNat.metricSpace
  let m' : MetricSpace (ℕ → β) := PiNat.metricSpace
  refine Isometry.dimH_image (Isometry.of_dist_eq fun x y => ?_) A
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy' : (fun t => e (x t)) ≠ fun t => e (y t) := fun h =>
    hxy (funext fun t => he (congrFun h t))
  rw [PiNat.dist_eq_of_ne (E := fun _ => α) hxy, PiNat.dist_eq_of_ne (E := fun _ => β) hxy']
  congr 1
  refine le_antisymm ?_ ?_
  · refine (PiNat.mem_cylinder_iff_le_firstDiff (E := fun _ => α) hxy _).1 ?_
    rw [PiNat.mem_cylinder_iff]
    exact fun i hi => he (PiNat.apply_eq_of_lt_firstDiff (E := fun _ => β) hi)
  · refine (PiNat.mem_cylinder_iff_le_firstDiff (E := fun _ => β) hxy' _).1 ?_
    rw [PiNat.mem_cylinder_iff]
    exact fun i hi => congrArg e (PiNat.apply_eq_of_lt_firstDiff (E := fun _ => α) hi)

end SparseCooperationStaircase

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Set Filter MeasureTheory Metric Real
open scoped Topology

/-!
# Counting source balls near every target

The source metric is the graph metric. Exponential rates are in natural units, hence
s and a in this file are the corresponding exponents of the paper times log 2.
The kernel indexed by j is the conditional tail density at level j-1, evaluated at
the required displacement. The argument below uses all eligible levels in one sum.
-/

noncomputable section

namespace UniformInverseImages

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The actual centres counted by Proposition 4.1. They may use different witnesses. -/
def hits (R : Finset X) (r : ℝ) (F : X → Y) (φ : X → ℝ) (y : Y) : Finset X := by
  classical
  exact R.filter fun z => ∃ x, dist x z ≤ 2 * r ∧ 1/2 ≤ φ x ∧ dist (F x) y ≤ r

theorem mem_hits {R : Finset X} {r : ℝ} {F : X → Y} {φ : X → ℝ} {y : Y} {z : X} :
    z ∈ hits R r F φ y ↔ z ∈ R ∧ ∃ x, dist x z ≤ 2 * r ∧ 1/2 ≤ φ x ∧ dist (F x) y ≤ r := by
  classical
  exact Finset.mem_filter

/-- The tube estimate therefore supplies an actual cover, including at density zero. -/
theorem hits_cover {R : Finset X} {r : ℝ} (F : X → Y) (φ : X → ℝ) (y : Y)
    (hnet : ∀ x, ∃ z ∈ R, dist x z ≤ 2 * r) :
    {x | 1/2 ≤ φ x ∧ dist (F x) y ≤ r} ⊆ ⋃ z ∈ hits R r F φ y, closedBall z (2 * r) := by
  intro x hx
  obtain ⟨z, hz, hd⟩ := hnet x
  exact mem_iUnion₂.mpr ⟨z, mem_hits.mpr ⟨hz, x, hd, hx⟩, mem_closedBall.mpr hd⟩

variable [MeasurableSpace X]

/-- Input at one scale n with logarithmic error b. The same collection of earlier
levels works for all points. The witnessing level itself may depend on x and y.
The backwards estimate is needed only when y is within r of a hit. -/
structure Window (μ : Measure X) (F : X → Y) (φ : X → ℝ) (g : Y → ℝ)
    (p : ℕ → Y → X → ℝ) (R : Finset X) (r s a b : ℝ) (n : ℕ) where
  levels : Finset ℕ
  few : (levels.card : ℝ) ≤ exp b
  before : ∀ j ∈ levels, j ≤ n
  near : ∀ j ∈ levels, s * ((n : ℝ) - j) ≤ b
  overlap : ∀ w : X, ((R.filter fun z => dist w z < 3 * r).card : ℝ) ≤ exp b
  mass : ∀ x : X, exp (-s * n - b) ≤ μ.real (ball x r)
  nonneg : ∀ j ∈ levels, ∀ y x, 0 ≤ p j y x
  int : ∀ j ∈ levels, ∀ y, Integrable (fun x => φ x * p j y x) μ
  back : ∀ j ∈ levels, ∀ y, (∃ x, dist (F x) y ≤ r) →
    (∫ x, φ x * p j y x ∂μ) ≤ 2 * g y + exp (-a * j + b)
  point : ∀ x y, 1/2 ≤ φ x → dist (F x) y ≤ r → ∃ j ∈ levels,
    ∀ w ∈ ball x r, exp ((s - a) * j - b) ≤ p j y w

namespace Window

variable {μ : Measure X} {F : X → Y} {φ : X → ℝ} {g : Y → ℝ}
  {p : ℕ → Y → X → ℝ} {R : Finset X} {r s a b : ℝ} {n : ℕ}
  (W : Window μ F φ g p R r s a b n)

/-- A nonnegative sum of the densities, each divided by its pointwise guarantee. -/
def charge (y : Y) (w : X) : ℝ :=
  ∑ j ∈ W.levels, exp (b - (s - a) * j) * (φ w * p j y w)

theorem charge_integrable (y : Y) : Integrable (W.charge y) μ :=
  integrable_finset_sum _ fun j hj => (W.int j hj y).const_mul _

theorem charge_nonneg (hφ : ∀ x, 0 ≤ φ x) (y : Y) (w : X) : 0 ≤ W.charge y w :=
  Finset.sum_nonneg fun j hj =>
    mul_nonneg (exp_pos _).le (mul_nonneg (hφ w) (W.nonneg j hj y w))

theorem charge_lower (hφ : ∀ x, 0 ≤ φ x)
    (hclose : ∀ x w, dist w x < r → 1/2 ≤ φ x → 1/4 ≤ φ w)
    {x : X} {y : Y} (hweight : 1/2 ≤ φ x) (hhit : dist (F x) y ≤ r) :
    ∀ w ∈ ball x r, 1/4 ≤ W.charge y w := by
  obtain ⟨j, hj, hpoint⟩ := W.point x y hweight hhit
  intro w hw
  apply le_trans _ (Finset.single_le_sum (s := W.levels)
    (f := fun k : ℕ => exp (b - (s - a) * k) * (φ w * p k y w))
    (fun k hk => mul_nonneg (exp_pos _).le (mul_nonneg (hφ w) (W.nonneg k hk y w))) hj)
  calc
    (1 : ℝ)/4 ≤ φ w := hclose x w (mem_ball.mp hw) hweight
    _ = exp (b - (s - a) * j) * (φ w * exp ((s - a) * j - b)) := by
      rw [← mul_assoc, mul_right_comm, ← exp_add, sub_add_sub_cancel, sub_self, exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hpoint w hw) (hφ w)) (exp_pos _).le

theorem charge_upper (ha : 0 ≤ a) (hb : 0 ≤ b)
    {y : Y} (hg : 0 ≤ g y) (hhit : ∃ x, dist (F x) y ≤ r) :
    (∫ w, W.charge y w ∂μ) ≤ 2 * exp (-s * n + 4 * b) * (1 + exp (a * n) * g y) := by
  let u : ℕ → X → ℝ := fun j w => exp (b - (s - a) * j) * (φ w * p j y w)
  have h (j : ℕ) (hj : j ∈ W.levels) :
      (∫ w, u j w ∂μ) ≤ 2 * exp (-s * n + 3 * b) * (1 + exp (a * n) * g y) := by
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast W.before j hj
    have h₁ : exp (b - (s - a) * j) ≤ exp (-s * n + 3 * b) * exp (a * n) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith [W.near j hj, mul_le_mul_of_nonneg_left hjn ha]
    have h₂ : exp (b - (s - a) * j) * exp (-a * j + b) ≤ exp (-s * n + 3 * b) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith [W.near j hj]
    dsimp [u]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (W.back j hj y hhit) (exp_pos _).le).trans
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right h₁ hg, exp_pos (-s * n + 3 * b)]
  change (∫ w, ∑ j ∈ W.levels, u j w ∂μ) ≤ _
  rw [integral_finset_sum W.levels (f := u) (fun j hj => (W.int j hj y).const_mul _)]
  apply (Finset.sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right W.few (by positivity :
    0 ≤ 2 * exp (-s * n + 3 * b) * (1 + exp (a * n) * g y))).trans
  rw [show -s * (n : ℝ) + 4 * b = b + (-s * n + 3 * b) by ring, exp_add b (-s * n + 3 * b)]
  exact le_of_eq (by ring)

variable [OpensMeasurableSpace X] [IsFiniteMeasure μ]

theorem centre_lower (hφ : ∀ x, 0 ≤ φ x)
    (hclose : ∀ x w, dist w x < r → 1/2 ≤ φ x → 1/4 ≤ φ w)
    {z : X} {y : Y} (hz : z ∈ hits R r F φ y) :
    exp (-s * n - b) * (1/4) ≤ ∫ w in ball z (3 * r), W.charge y w ∂μ := by
  obtain ⟨_, x, hd, hw, hy⟩ := mem_hits.mp hz
  calc
    _ ≤ μ.real (ball x r) * (1/4) := mul_le_mul_of_nonneg_right (W.mass x) (by positivity)
    _ = ∫ _ in ball x r, (1:ℝ)/4 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ w in ball x r, W.charge y w ∂μ :=
      setIntegral_mono_on (integrable_const _) (W.charge_integrable y).integrableOn
        measurableSet_ball (W.charge_lower hφ hclose hw hy)
    _ ≤ _ := by
      apply setIntegral_mono_set (W.charge_integrable y).integrableOn
        (ae_of_all _ (W.charge_nonneg hφ y))
      refine ae_of_all _ fun w h => mem_ball.mpr ?_
      linarith [dist_triangle w x z, mem_ball.mp h]

omit [IsFiniteMeasure μ] in
theorem overlap_charge (hφ : ∀ x, 0 ≤ φ x) (y : Y) :
    (∑ z ∈ hits R r F φ y, ∫ w in ball z (3 * r), W.charge y w ∂μ)
      ≤ exp b * ∫ w, W.charge y w ∂μ := by
  classical
  let f : X → X → ℝ := fun z => (ball z (3 * r)).indicator (W.charge y)
  let Q := hits R r F φ y
  have hm (z : X) (_ : z ∈ Q) : Integrable (f z) μ :=
    (W.charge_integrable y).indicator measurableSet_ball
  have hQ : Q ⊆ R := fun _ hz => (mem_hits.mp hz).1
  have point (w : X) : (∑ z ∈ Q, f z w) ≤ exp b * W.charge y w := by
    have hsub : Q.filter (fun z => dist w z < 3 * r) ⊆
        R.filter (fun z => dist w z < 3 * r) := Finset.filter_subset_filter _ hQ
    have hc : ((Q.filter (fun z => dist w z < 3 * r)).card : ℝ) ≤ exp b :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (W.overlap w)
    calc
      _ = ∑ _z ∈ Q with dist w _z < 3 * r, W.charge y w := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : w ∈ ball z (3 * r)
        · rw [if_pos (mem_ball.mp hz)]
          exact indicator_of_mem hz _
        · rw [if_neg (mt mem_ball.mpr hz)]
          exact indicator_of_notMem hz _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (W.charge_nonneg hφ y w)
  calc
    _ = ∑ z ∈ Q, ∫ w, f z w ∂μ := by
      apply Finset.sum_congr rfl
      intro z _
      exact (integral_indicator measurableSet_ball).symm
    _ = ∫ w, ∑ z ∈ Q, f z w ∂μ := (integral_finset_sum _ hm).symm
    _ ≤ ∫ w, exp b * W.charge y w ∂μ :=
      integral_mono (integrable_finset_sum Q hm) ((W.charge_integrable y).const_mul _) point
    _ = _ := integral_const_mul _ _

include W in
/-- Exact finite-scale estimate with all errors displayed. There is no choice
of a witnessing level common to all target values or even all source points. -/
theorem tube_count (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : ∀ x, 0 ≤ φ x)
    (hclose : ∀ x w, dist w x < r → 1/2 ≤ φ x → 1/4 ≤ φ w)
    (y : Y) (hg : 0 ≤ g y) :
    ((hits R r F φ y).card : ℝ) ≤ 8 * exp (6 * b) * (1 + exp (a * n) * g y) := by
  by_cases h : (hits R r F φ y).Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨_, x, _, _, hy⟩ := mem_hits.mp hz
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < exp (-s * n - b) * (1/4) by positivity)
    calc
      _ = ∑ _z ∈ hits R r F φ y, exp (-s * n - b) * (1/4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun _ hm => W.centre_lower hφ hclose hm)
      _ ≤ _ := W.overlap_charge hφ y
      _ ≤ exp b * (2 * exp (-s * n + 4 * b) * (1 + exp (a * n) * g y)) :=
        mul_le_mul_of_nonneg_left (W.charge_upper ha hb hg ⟨x, hy⟩) (exp_pos _).le
      _ = _ := by
        have he : exp b * exp (-s * n + 4 * b) = exp (6*b) * exp (-s * n - b) := by
          rw [← exp_add, ← exp_add]
          congr 1
          ring
        linear_combination 2 * (1 + exp (a * n) * g y) * he
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

end Window

open scoped ENNReal NNReal MeasureTheory

/-- The earlier-level estimates are allowed to use different windows at different
accuracies. For each fixed accuracy a single eventual bound serves every target. -/
structure Estimates (μ : Measure X) (F : X → Y) (φ : X → ℝ) (g : Y → ℝ)
    (p : ℕ → Y → X → ℝ) (R : ℕ → Finset X) (h s a : ℝ) : Prop where
  rate : 0 < h
  gap : 0 ≤ a
  weight : ∀ x, 0 ≤ φ x
  density : ∀ y, 0 ≤ g y
  continuity : UniformContinuous φ
  net : ∀ n : ℕ, ∀ x, ∃ z ∈ R n, dist x z ≤ 2 * exp (-h * n)
  available : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    Nonempty (Window μ F φ g p (R n) (exp (-h * n)) s a (e * n) n)

theorem radii_tendsto {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => exp (-h * n)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hh))

variable [BorelSpace X]

theorem uniform_tube_bound {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → Y} {φ : X → ℝ} {g : Y → ℝ} {p : ℕ → Y → X → ℝ}
    {R : ℕ → Finset X} {h s a : ℝ} (D : Estimates μ F φ g p R h s a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Y,
      ((hits (R n) (exp (-h * n)) F φ y).card : ℝ) ≤
        8 * exp (ε * n) * (1 + exp (a * n) * g y) := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp D.continuity (1/4) (by norm_num)
  filter_upwards [D.available (ε / 6) (by positivity),
    (radii_tendsto D.rate).eventually (gt_mem_nhds hδ)] with n hw hr y
  obtain ⟨W⟩ := hw
  have hclose (x w : X) (hw : dist w x < exp (-h * n)) (hx : 1/2 ≤ φ x) : 1/4 ≤ φ w := by
    have hd := hm (hw.trans hr)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hb := W.tube_count D.gap (by positivity) D.weight hclose y (D.density y)
  rw [show 6 * (ε / 6 * (n : ℝ)) = ε * n by ring] at hb
  exact hb

/-- The finite covers are indexed by the actual centres, with cardinality depending
on the scale. This passage is valid for arbitrary subsets of the source. -/
theorem zero_cost_of_covers (S : Set X) (Q : ℕ → Finset X)
    {h A C d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hgap : A < h * d)
    (hcover : ∀ n : ℕ, S ⊆ ⋃ z ∈ Q n, closedBall z (2 * exp (-h * n)))
    (hcard : ∀ᶠ n : ℕ in atTop, ((Q n).card : ℝ) ≤ C * exp (A * n)) :
    μH[d] S = 0 := by
  let t := fun (n : ℕ) (z : ↥(Q n)) => closedBall (z : X) (2 * exp (-h * n))
  let r := fun n : ℕ => ENNReal.ofReal (4 * exp (-h * n))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((radii_tendsto hh).const_mul 4)
  have hdiam (n : ℕ) (z : ↥(Q n)) : ediam (t n z) ≤ r n := by
    apply ediam_le_iff.mpr
    intro x hx w hw
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    linarith [mem_closedBall.mp hx, mem_closedBall.mp hw,
      dist_triangle_right x w (z : X)]
  have hcov (n : ℕ) : S ⊆ ⋃ z, t n z := by
    intro x hx
    obtain ⟨z, hz, hm⟩ := mem_iUnion₂.mp (hcover n hx)
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hm⟩
  let cost := fun n : ℕ => ENNReal.ofReal ((C * (4 : ℝ) ^ d) * exp (-(h * d - A) * n))
  have ht : Tendsto cost atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      ((radii_tendsto (sub_pos.mpr hgap)).const_mul (C * (4 : ℝ) ^ d))
  apply le_antisymm _ (zero_le _)
  refine (Measure.hausdorffMeasure_le_liminf_sum d S r hr t
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans ?_
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hcard] with n hc
  calc
    _ ≤ ∑ _z : ↥(Q n), (r n) ^ d := Finset.sum_le_sum fun z _ =>
      ENNReal.rpow_le_rpow (hdiam n z) hd
    _ = ENNReal.ofReal (((Q n).card : ℝ) * (4 * exp (-h * n)) ^ d) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      unfold r
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((C * exp (A * n)) * (4 * exp (-h * n)) ^ d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = cost n := by
      unfold cost
      congr 1
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (exp_pos _).le, ← Real.exp_mul,
        show -(h * d - A) * (n:ℝ) = A * n + (-h * n) * d by ring,
        exp_add (A * n)]
      ring

/-- Upper Hausdorff dimension of each tested part of a fibre, with the zero-density
case kept separate in the exponent. The test φ = 1 gives the entire fibre. -/
theorem fibre_dimension_bound {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → Y} {φ : X → ℝ} {g : Y → ℝ} {p : ℕ → Y → X → ℝ}
    {R : ℕ → Finset X} {h s a : ℝ} (D : Estimates μ F φ g p R h s a) (y : Y) :
    dimH {x | 1/2 ≤ φ x ∧ F x = y} ≤ ENNReal.ofReal ((if g y = 0 then 0 else a) / h) := by
  let k := if g y = 0 then 0 else a
  let Q := fun n : ℕ => hits (R n) (exp (-h * n)) F φ y
  have hcover (n : ℕ) : {x | 1/2 ≤ φ x ∧ F x = y} ⊆
      ⋃ z ∈ Q n, closedBall z (2 * exp (-h * n)) := by
    intro x hx
    apply hits_cover F φ y (D.net n)
    exact ⟨hx.1, by rw [hx.2, dist_self]; exact (exp_pos _).le⟩
  apply dimH_le
  intro d hd
  by_contra hfail
  have hsmall : k / h < (d : ℝ) := by
    apply lt_of_not_ge
    intro hh
    apply hfail
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hh
  have hgap : k < h * (d : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ D.rate).mp hsmall
  let e := (h * (d : ℝ) - k) / 2
  have he : 0 < e := by unfold e; linarith
  have ht : e + k < h * (d : ℝ) := by unfold e; linarith
  have hcard : ∀ᶠ n : ℕ in atTop, ((Q n).card : ℝ) ≤
      8 * (1 + g y) * exp ((e + k) * n) := by
    filter_upwards [uniform_tube_bound D e he] with n hn
    have hb : 1 + exp (a * n) * g y ≤ (1 + g y) * exp (k * n) := by
      by_cases hg : g y = 0
      · simp [k, hg]
      · simp only [k, if_neg hg]
        linarith [Real.one_le_exp (mul_nonneg D.gap (Nat.cast_nonneg n))]
    apply (hn y).trans
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8 * exp (e * n))).trans
    rw [add_mul e k, exp_add]
    exact le_of_eq (by ring)
  have hz := zero_cost_of_covers _ Q D.rate d.coe_nonneg ht hcover hcard
  exact ENNReal.zero_ne_top (hz.symm.trans hd)

/-- A zero of the weighted density gives dimension zero for the whole tested
part, including points outside the support of a disintegration. -/
theorem zero_fibre {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → Y} {φ : X → ℝ} {g : Y → ℝ} {p : ℕ → Y → X → ℝ}
    {R : ℕ → Finset X} {h s a : ℝ} (D : Estimates μ F φ g p R h s a)
    (y : Y) (hy : g y = 0) :
    dimH {x | 1/2 ≤ φ x ∧ F x = y} = 0 := by
  apply le_antisymm _ (zero_le _)
  simpa only [if_pos hy, zero_div, ENNReal.ofReal_zero] using fibre_dimension_bound D y

/-- Increasing the common logarithmic budget preserves all required inequalities
and the same earlier levels. -/
def Window.relax {μ : Measure X} {F : X → Y} {φ : X → ℝ} {g : Y → ℝ}
    {p : ℕ → Y → X → ℝ} {R : Finset X} {r s a b b' : ℝ} {n : ℕ}
    (W : Window μ F φ g p R r s a b n) (hb : b ≤ b') : Window μ F φ g p R r s a b' n where
  levels := W.levels
  few := W.few.trans (exp_le_exp.mpr hb)
  before := W.before
  near j hj := (W.near j hj).trans hb
  overlap x := (W.overlap x).trans (exp_le_exp.mpr hb)
  mass x := (exp_le_exp.mpr (sub_le_sub_left hb _)).trans (W.mass x)
  nonneg := W.nonneg
  int := W.int
  back j hj y hh := (W.back j hj y hh).trans
    (by gcongr)
  point x y hφ hh := by
    obtain ⟨j, hj, hm⟩ := W.point x y hφ hh
    exact ⟨j, hj, fun w hw => (exp_le_exp.mpr (sub_le_sub_left hb _)).trans (hm w hw)⟩

omit [BorelSpace X] in
/-- Only countable intersections of events are needed. For every fixed test and
accuracy the starting scale can vary with the sample, but never with the target. -/
theorem common_event {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) (μ : Measure X)
    (F : Ω → X → Y) (φ : I → X → ℝ) (g : Ω → I → Y → ℝ)
    (p : Ω → ℕ → Y → X → ℝ) (R : ℕ → Finset X) (h s a : ℝ) (hh : 0 < h) (ha : 0 ≤ a)
    (hφ : ∀ i x, 0 ≤ φ i x) (hcont : ∀ i, UniformContinuous (φ i))
    (hnet : ∀ n : ℕ, ∀ x, ∃ z ∈ R n, dist x z ≤ 2 * exp (-h * n))
    (hg : ∀ i, ∀ᵐ ω ∂P, ∀ y, 0 ≤ g ω i y)
    (hw : ∀ i (k : ℕ), ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Nonempty (Window μ (F ω) (φ i) (g ω i) (p ω) (R n) (exp (-h * n)) s a
        (1 / ((k : ℝ) + 1) * n) n)) :
    ∀ᵐ ω ∂P, ∀ i, Estimates μ (F ω) (φ i) (g ω i) (p ω) R h s a := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [hg i, ae_all_iff.mpr (hw i)] with ω hω hwin
  refine ⟨hh, ha, hφ i, hω, hcont i, hnet, ?_⟩
  intro e he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  filter_upwards [hwin k] with n hn
  obtain ⟨W⟩ := hn
  exact ⟨W.relax (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg n))⟩

end UniformInverseImages

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The expansion obstruction for ultrametric moduli

The input is a small-set dilation at each scale. We build a finite
partition from compactness and the ultrametric inequality, assemble
the dilations, and sum the resulting bounds with their moving radii.
Indices start at zero, so scale `n` is the paper's scale `n+1`.
-/

namespace UltrametricModuli

open MeasureTheory Filter Topology Real

noncomputable section

/-- The dyadic scales, beginning with one half. -/
def scale (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n+1)

/-- The inverse-modulus test distance for the obstruction at distortion D. -/
def cutoff (ω : ℝ ≃o ℝ) (D : ℝ) (n : ℕ) : ℝ :=
  ω.symm (scale n / (16 * D))

/-- Neighbourhood radius, including both truncations. -/
def radius (ω : ℝ ≃o ℝ) (D : ℝ) (n : ℕ) : ℝ :=
  min (scale n / 64) (cutoff ω D n / 4)

/-- Term of Θ_N(16D). -/
def cost (N : ℕ → ℕ) (ω : ℝ ≃o ℝ) (D : ℝ) (n : ℕ) : ℝ :=
  (N n : ℝ) * min 1 (cutoff ω D n / scale n)

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_succ (n : ℕ) : scale (n+1) = scale n / 2 := by
  unfold scale
  rw [pow_succ]
  ring

variable {ω : ℝ ≃o ℝ} {D : ℝ}

private theorem cutoff_pos (hω : ω 0 = 0) (hD : 0 < D) (n : ℕ) :
    0 < cutoff ω D n := by
  rw [← ω.lt_iff_lt, hω, cutoff, OrderIso.apply_symm_apply]
  exact div_pos (scale_pos n) (by positivity)

private theorem radius_pos (hω : ω 0 = 0) (hD : 0 < D) (n : ℕ) :
    0 < radius ω D n :=
  lt_min (div_pos (scale_pos n) (by norm_num)) (div_pos (cutoff_pos hω hD n) (by norm_num))

private theorem radius_anti (ω : ℝ ≃o ℝ) (hD : 0 < D) :
    Antitone (radius ω D) := by
  apply antitone_nat_of_succ_le
  intro n
  have hs : scale (n+1) ≤ scale n := by rw [scale_succ]; linarith [scale_pos n]
  exact min_le_min (div_le_div_of_nonneg_right hs (by norm_num))
    (div_le_div_of_nonneg_right (ω.symm.monotone
      (div_le_div_of_nonneg_right hs (by positivity))) (by norm_num))

private theorem radius_zero (hω : ω 0 = 0) (hD : 0 < D) :
    Tendsto (radius ω D) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    unfold scale
    simpa [pow_succ] using ht.mul_const (1/2:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => scale n / 64) atTop (𝓝 0) from by
      simpa using hs.div_const 64)
    (fun n => (radius_pos hω hD n).le) (fun _ => min_le_left _ _)

section Geometry

variable {X : Type*} [MetricSpace X]

/-- Union of all closed balls with centres in C. -/
def tube (C : Set X) (t : ℝ) : Set X := {x | ∃ y ∈ C, dist x y ≤ t}

/-- A controlled ultrametric on A. The values off A play no role. -/
structure Control (A : Set X) (ρ : X → X → ℝ) (ω : ℝ ≃o ℝ) (D : ℝ) : Prop where
  symm : ∀ x ∈ A, ∀ y ∈ A, ρ x y = ρ y x
  strong : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ρ x z ≤ max (ρ x y) (ρ y z)
  lower : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ρ x y
  upper : ∀ x ∈ A, ∀ y ∈ A, ρ x y ≤ D * ω (dist x y)

variable {ρ : X → X → ℝ} {A : Set X}

private def cell (A : Set X) (ρ : X → X → ℝ) (n : ℕ) (p : A) : Set X :=
  {x | x ∈ A ∧ ρ p x ≤ scale n / 16}

private theorem near (hc : Control A ρ ω D) (hD : 0 < D) (n : ℕ)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hd : dist x y ≤ cutoff ω D n) :
    ρ x y ≤ scale n / 16 := by
  apply (hc.upper x hx y hy).trans
  have hh := ω.monotone hd
  rw [cutoff, OrderIso.apply_symm_apply] at hh
  apply (mul_le_mul_of_nonneg_left hh hD.le).trans
  exact le_of_eq (by field_simp)

private theorem cell_close (hc : Control A ρ ω D) {n : ℕ} {p : A}
    {x y : X} (hx : x ∈ cell A ρ n p) (hy : y ∈ cell A ρ n p) :
    ρ x y ≤ scale n / 16 := by
  apply (hc.strong x hx.1 p p.property y hy.1).trans
  exact max_le ((hc.symm x hx.1 p p.property).trans_le hx.2) hy.2

private theorem cell_extend (hc : Control A ρ ω D) {n : ℕ} {p : A}
    {x y : X} (hx : x ∈ cell A ρ n p) (hy : y ∈ A) (hxy : ρ x y ≤ scale n / 16) :
    y ∈ cell A ρ n p :=
  ⟨hy, (hc.strong p p.property x hx.1 y hy).trans (max_le hx.2 hxy)⟩

private theorem cell_compact (hA : IsCompact A) (hc : Control A ρ ω D)
    (hω : ω 0 = 0) (hD : 0 < D) (n : ℕ) (p : A) :
    IsCompact (cell A ρ n p) := by
  have hs : cell A ρ n p ⊆ A := fun _ hx => hx.1
  refine hA.of_isClosed_subset (isClosed_of_closure_subset ?_) hs
  intro x hx
  have hxa := closure_minimal hs hA.isClosed hx
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ (cutoff_pos hω hD n)
  exact cell_extend hc hy hxa (near hc hD n hy.1 hxa (by rw [dist_comm]; exact hxy.le))

private theorem separated (hc : Control A ρ ω D) (hD : 0 < D) (n : ℕ)
    {p q : A} {x y : X} (hx : x ∈ cell A ρ n p) (hy : y ∈ cell A ρ n q)
    (hne : cell A ρ n p ≠ cell A ρ n q) : cutoff ω D n < dist x y := by
  by_contra! hxy
  have h := near hc hD n hx.1 hy.1 hxy
  have h' := cell_extend hc hx hy.1 h
  have h'' := cell_extend hc hy hx.1 ((hc.symm y hy.1 x hx.1).trans_le h)
  apply hne
  exact Set.Subset.antisymm
    (fun _ hz => cell_extend hc h'' hz.1 (cell_close hc hx hz))
    (fun _ hz => cell_extend hc h' hz.1 (cell_close hc hy hz))

variable [MeasurableSpace X] {μ : Measure X}

/-- A local input on *small* compact sets, without any ultrametric.
A chart dilation has bounded motion and the given volume gain.
The image has to be measurable. No global estimate on A is assumed. -/
def LocalDilation (μ : Measure X) (N : ℕ → ℕ) (ω : ℝ ≃o ℝ) (D : ℝ) : Prop :=
  ∀ (n : ℕ) (C : Set X), IsCompact C → C.Nonempty →
    (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ scale n / 16) →
    ∃ f : X → X,
      (∀ x ∈ tube C (radius ω D (n+1)),
          dist (f x) x ≤ radius ω D n - radius ω D (n+1)) ∧
      MeasurableSet (f '' tube C (radius ω D (n+1))) ∧
      (1 + (radius ω D n - radius ω D (n+1)) / scale n) ^ N n *
        μ.real (tube C (radius ω D (n+1))) ≤ μ.real (f '' tube C (radius ω D (n+1)))

variable [IsProbabilityMeasure μ] {N : ℕ → ℕ}

/-- Assemble the disjoint class expansions into the full neighbourhood inequality. -/
theorem tube_step (hA : IsCompact A) (hc : Control A ρ ω D)
    (hω : ω 0 = 0) (hD : 0 < D) (hdil : LocalDilation μ N ω D) (n : ℕ) :
    (1 + (radius ω D n - radius ω D (n+1)) / scale n) ^ N n *
      μ.real (tube A (radius ω D (n+1))) ≤ μ.real (tube A (radius ω D n)) := by
  classical
  let ball := fun p : A => Metric.ball p.val (cutoff ω D n)
  obtain ⟨s,hs⟩ := hA.elim_finite_subcover ball (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball.mpr
      (by simpa using cutoff_pos hω hD n)⟩)
  let classes := s.image (cell A ρ n)
  have hclass : ∀ C : classes, ∃ p : A, cell A ρ n p = C.val := by
    intro C
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp C.property
    exact ⟨p,hp⟩
  let small := fun C : classes => tube C.val (radius ω D (n+1))
  have cover : tube A (radius ω D (n+1)) ⊆ ⋃ C : classes, small C := by
    rintro x ⟨y,hy,hxy⟩
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hs hy)
    obtain ⟨hp',hd⟩ := Set.mem_iUnion.mp hp
    have hd' : dist y p.val < cutoff ω D n := Metric.mem_ball.mp hd
    have hy' : y ∈ cell A ρ n p :=
      ⟨hy, near hc hD n p.property hy (by rw [dist_comm]; exact hd'.le)⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨cell A ρ n p, Finset.mem_image_of_mem _ hp'⟩, y,hy',hxy⟩
  let gain := (1 + (radius ω D n - radius ω D (n+1)) / scale n) ^ N n
  have hg : 0 ≤ gain := by
    have := sub_nonneg.mpr (radius_anti ω hD (Nat.le_succ n))
    have := scale_pos n
    unfold gain
    positivity
  have transfer : ∀ C : classes, ∃ V : Set X,
      V ⊆ tube C.val (radius ω D n) ∧ MeasurableSet V ∧
      gain * μ.real (small C) ≤ μ.real V := by
    intro C
    obtain ⟨p,hp⟩ := hclass C
    have hn : (cell A ρ n p).Nonempty := by
      refine ⟨p, p.property, ?_⟩
      apply near hc hD n p.property p.property
      simpa using (cutoff_pos hω hD n).le
    obtain ⟨f,hf,hm,he⟩ := hdil n (cell A ρ n p) (cell_compact hA hc hω hD n p) hn
      (fun x hx y hy => (hc.lower x hx.1 y hy.1).trans (cell_close hc hx hy))
    unfold small
    rw [← hp]
    refine ⟨_, ?_, hm, he⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hx
    exact ⟨y,hy, by linarith [dist_triangle (f x) x y, hf x ⟨y,hy,hxy⟩]⟩
  choose V hV hmeas hvol using transfer
  have hdis : Pairwise (Function.onFun Disjoint V) := by
    intro C C' hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,hxy⟩ := hV C hx
    obtain ⟨z,hz,hxz⟩ := hV C' hx'
    obtain ⟨p,hp⟩ := hclass C
    obtain ⟨q,hq⟩ := hclass C'
    rw [← hp] at hy
    rw [← hq] at hz
    have hsep := separated hc hD n hy hz
      (fun he => hne (Subtype.ext (hp.symm.trans (he.trans hq))))
    have hcut : radius ω D n ≤ cutoff ω D n / 4 := min_le_right _ _
    rw [dist_comm] at hxy
    linarith [dist_triangle y x z, cutoff_pos hω hD n]
  have hbig : (⋃ C, V C) ⊆ tube A (radius ω D n) := by
    refine Set.iUnion_subset (fun C x hx => ?_)
    obtain ⟨y,hy,hxy⟩ := hV C hx
    obtain ⟨p,hp⟩ := hclass C
    rw [← hp] at hy
    exact ⟨y,hy.1,hxy⟩
  calc
    _ ≤ gain * ∑ C, μ.real (small C) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono cover).trans
        (measureReal_iUnion_fintype_le small)) hg
    _ = ∑ C, gain * μ.real (small C) := Finset.mul_sum ..
    _ ≤ ∑ C, μ.real (V C) := Finset.sum_le_sum (fun C _ => hvol C)
    _ = μ.real (⋃ C, V C) := (measureReal_iUnion_fintype hdis hmeas).symm
    _ ≤ _ := measureReal_mono hbig

end Geometry

section Summation

variable {N : ℕ → ℕ}

private def weight (N : ℕ → ℕ) (n : ℕ) : ℝ := (N n : ℝ) / scale n

private theorem weight_nonneg (N : ℕ → ℕ) (i : ℕ) : 0 ≤ weight N i :=
  div_nonneg (by positivity) (scale_pos i).le

private theorem sum_weights (hN : Monotone N) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), weight N i ≤ 2 * weight N n := by
  induction n with
  | zero => simpa [two_mul] using weight_nonneg N 0
  | succ n ih =>
    have hw : 2 * weight N n ≤ weight N (n+1) := by
      unfold weight
      rw [scale_succ, div_div_eq_mul_div, ← mul_div_assoc]
      rw [mul_comm (N (n+1) : ℝ)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hN (Nat.le_succ n)) (by norm_num))
        (scale_pos n).le
    rw [Finset.sum_range_succ]
    linarith

private theorem charge_le (hω : ω 0 = 0) (hD : 0 < D) (N : ℕ → ℕ) (n : ℕ) :
    cost N ω D n ≤ 64 * (weight N n * radius ω D n) := by
  have hs := scale_pos n
  have hc := cutoff_pos hω hD n
  have h : min 1 (cutoff ω D n / scale n) ≤ 64 * radius ω D n / scale n := by
    unfold radius
    rcases le_total (scale n / 64) (cutoff ω D n / 4) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_of_eq (by field_simp))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) hs.le)
  unfold cost weight
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (N n))).trans_eq (by ring)

private theorem log_gain {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h ≤ 2 * log (1+h) := by
  have hp : 0 < 1+h := by linarith
  have hinv : (1+h)⁻¹ ≤ 1 - h/2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos hp]

/-- Each partial sum is bounded by the same final mass. The last radius
is subtracted before taking its limit, so divergent weights cause no
uncontrolled boundary term. -/
private theorem weighted_sum {m : ℕ → ℝ} {a : ℝ}
    (hN : Monotone N) (hω : ω 0 = 0) (hD : 0 < D)
    (ha : 0 < a) (hmin : ∀ i, a ≤ m i) (hmax : m 0 ≤ 1)
    (hstep : ∀ i, (1 + (radius ω D i - radius ω D (i+1)) / scale i) ^ N i *
      m (i+1) ≤ m i) (k : ℕ) :
    ∑ i ∈ Finset.range k, weight N i * radius ω D i ≤ -4 * log a := by
  let t := radius ω D
  have mon : Antitone t := radius_anti ω hD
  have hm (i) : 0 < m i := ha.trans_le (hmin i)
  have aux (n : ℕ) :
      ∑ i ∈ Finset.range n, weight N i * (t i - t n) ≤ -4 * log (m n) := by
    induction n with
    | zero =>
      have hh := Real.log_nonpos (hm 0).le hmax
      simpa using mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-4:ℝ) ≤ 0) hh
    | succ n ih =>
      let h := (t n - t (n+1)) / scale n
      have ht : 0 ≤ t n - t (n+1) := sub_nonneg.mpr (mon (Nat.le_succ n))
      have hs := scale_pos n
      have h0 : 0 ≤ h := div_nonneg ht hs.le
      have h1 : h ≤ 1 := by
        apply (div_le_one hs).mpr
        have hc : t n ≤ scale n / 64 := min_le_left _ _
        have hp : 0 < t (n+1) := radius_pos hω hD _
        linarith
      have hlog := log_gain h0 h1
      have hh : log ((1+h) ^ N n * m (n+1)) ≤ log (m n) :=
        Real.log_le_log (mul_pos (by positivity) (hm _)) (hstep n)
      rw [Real.log_mul (by positivity) (hm _).ne', Real.log_pow] at hh
      have charge : (∑ i ∈ Finset.range (n+1), weight N i) * (t n - t (n+1))
          ≤ 4 * (log (m n) - log (m (n+1))) := by
        apply (mul_le_mul_of_nonneg_right (sum_weights hN n) ht).trans
        have he : 2 * weight N n * (t n - t (n+1)) = 2 * (N n : ℝ) * h := by
          unfold weight h
          ring
        rw [he]
        linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (N n))]
      calc
        _ = (∑ i ∈ Finset.range (n+1), weight N i * (t i - t n)) +
            (∑ i ∈ Finset.range (n+1), weight N i) * (t n - t (n+1)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ _ := by
          rw [Finset.sum_range_succ (fun i => weight N i * (t i - t n)), sub_self,
              mul_zero, add_zero]
          linarith
  have hb : ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range k, weight N i * t i) -
        (∑ i ∈ Finset.range k, weight N i) * t n ≤ -4 * log a := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ Finset.range k, weight N i * (t i - t n) :=
        Finset.sum_congr rfl (fun _ _ => (mul_sub ..).symm)
      _ ≤ ∑ i ∈ Finset.range n, weight N i * (t i - t n) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun i hi _ => mul_nonneg (weight_nonneg N i)
            (sub_nonneg.mpr (mon (Finset.mem_range.mp hi).le)))
      _ ≤ _ := (aux n).trans
        (mul_le_mul_of_nonpos_left (Real.log_le_log ha (hmin n)) (by norm_num))
  have ht : Tendsto t atTop (𝓝 0) := radius_zero hω hD
  have hlim := le_of_tendsto ((ht.const_mul
    (∑ i ∈ Finset.range k, weight N i)).const_sub
    (∑ i ∈ Finset.range k, weight N i * t i)) hb
  simpa [t] using hlim

end Summation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X} {ρ : X → X → ℝ}
  {N : ℕ → ℕ}

/-- A controlled compact set of positive mass forces convergence of the
series and the exponential bound with the paper's constant 256. -/
theorem expansion_obstruction (hA : IsCompact A) (hc : Control A ρ ω D)
    (hω : ω 0 = 0) (hD : 0 < D) (hN : Monotone N) (hdil : LocalDilation μ N ω D)
    (ha : 0 < μ.real A) :
    Summable (cost N ω D) ∧
    μ.real A ≤ exp (-(∑' n, cost N ω D n) / 256) := by
  let m := fun i => μ.real (tube A (radius ω D i))
  have hmin (i) : μ.real A ≤ m i := by
    exact measureReal_mono (fun x hx =>
      ⟨x,hx,by simpa using (radius_pos hω hD i).le⟩)
  have hstep := tube_step hA hc hω hD hdil
  have hb (k : ℕ) :
      ∑ i ∈ Finset.range k, cost N ω D i ≤ -256 * log (μ.real A) := by
    have h := weighted_sum (m := m) hN hω hD ha hmin measureReal_le_one hstep k
    calc
      _ ≤ ∑ i ∈ Finset.range k, 64 * (weight N i * radius ω D i) :=
        Finset.sum_le_sum (fun i _ => charge_le hω hD N i)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  have hs : Summable (cost N ω D) :=
    summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _)
      (le_min zero_le_one (div_nonneg (cutoff_pos hω hD n).le (scale_pos n).le))) hb
  have ht := le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hb)
  exact ⟨hs, (Real.log_le_iff_le_exp ha).mp (by linarith)⟩

/-- A divergent series rules out positive measure, with no convention
for a divergent real-valued tsum. -/
theorem null_of_divergence (hA : IsCompact A) (hc : Control A ρ ω D)
    (hω : ω 0 = 0) (hD : 0 < D) (hN : Monotone N) (hdil : LocalDilation μ N ω D)
    (hdiv : ¬Summable (cost N ω D)) :
    μ A = 0 := by
  apply (measureReal_eq_zero_iff (μ := μ) (s := A)).mp
  exact le_antisymm (le_of_not_gt (fun ha =>
    hdiv (expansion_obstruction hA hc hω hD hN hdil ha).1)) measureReal_nonneg

end

end UltrametricModuli

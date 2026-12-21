import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Cutting an orbit at gaps in its source positions

A source is an index, not an atom of its response. Multiple sources may have
the same position. A single source may be responsible for infinitely many
output atoms. The cut in Section 7 of paper 317 keeps or discards all of
one source at once.
-/

namespace ProfileRigidity

variable {Ω G : Type*} {pos : Ω → ℝ} {r : ℝ}

/-- Two open gaps of width greater than twice the propagation radius, on
opposite sides of zero. Bounded intervals contain only finitely many sources. -/
structure SourceGaps (pos : Ω → ℝ) (r : ℝ) where
  finite : ∀ a b : ℝ, {u | a ≤ pos u ∧ pos u ≤ b}.Finite
  nonneg : 0 ≤ r
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  left : b ≤ 0
  right : 0 ≤ c
  leftWidth : 2 * r < b - a
  rightWidth : 2 * r < d - c
  leftGap : ∀ u, pos u ≤ a ∨ b ≤ pos u
  rightGap : ∀ u, pos u ≤ c ∨ d ≤ pos u

namespace SourceGaps

/-- The retained indices are selected before any convolution. -/
noncomputable def retained (g : SourceGaps pos r) : Finset Ω :=
  (g.finite ((g.a + g.b) / 2) ((g.c + g.d) / 2)).toFinset

theorem mem_retained (g : SourceGaps pos r) (u : Ω) :
    u ∈ g.retained ↔ (g.a + g.b) / 2 ≤ pos u ∧ pos u ≤ (g.c + g.d) / 2 :=
  Set.Finite.mem_toFinset _

theorem retain_zero (g : SourceGaps pos r) {u : Ω} (h : pos u = 0) :
    u ∈ g.retained := by
  rw [g.mem_retained, h]
  constructor
  · linarith only [g.left, g.leftWidth, g.nonneg]
  · linarith only [g.right, g.rightWidth, g.nonneg]

/-- A displacement of size at most `r` cannot cross, or even reach,
the midpoint of an empty interval of width greater than `2*r`. -/
private theorem sameSide {a b x y : ℝ} (width : 2 * r < b - a)
    (gap : x ≤ a ∨ b ≤ x) (h : |y - x| ≤ r) :
    ((a + b) / 2 ≤ x ↔ (a + b) / 2 ≤ y) ∧
    (x ≤ (a + b) / 2 ↔ y ≤ (a + b) / 2) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rcases gap with hleft | hright
  · have hx : x < (a + b) / 2 := by linarith
    have hy : y < (a + b) / 2 := by linarith
    exact ⟨iff_of_false hx.not_ge hy.not_ge, iff_of_true hx.le hy.le⟩
  · have hx : (a + b) / 2 < x := by linarith
    have hy : (a + b) / 2 < y := by linarith
    exact ⟨iff_of_true hx.le hy.le, iff_of_false hx.not_ge hy.not_ge⟩

theorem mem_iff_output_between (g : SourceGaps pos r) {u : Ω} {t : ℝ}
    (h : |t - pos u| ≤ r) :
    u ∈ g.retained ↔ (g.a + g.b) / 2 ≤ t ∧ t ≤ (g.c + g.d) / 2 := by
  rw [g.mem_retained]
  exact and_congr (sameSide g.leftWidth (g.leftGap u) h).1
    (sameSide g.rightWidth (g.rightGap u) h).2

variable [AddCommMonoid G]

/-- Each pointwise finite sum below has finite support even before the cut. -/
theorem finiteResponse (g : SourceGaps pos r) (F : Ω → ℝ → G)
    (hF : ∀ u t, F u t ≠ 0 → |t - pos u| ≤ r) (t : ℝ) :
    (Function.support (fun u => F u t)).Finite := by
  apply (g.finite (t - r) (t + r)).subset
  intro u hu
  obtain ⟨hl, hu'⟩ := abs_le.mp (hF u t (Function.mem_support.mp hu))
  exact ⟨by linarith, by linarith⟩

/-- A balance holding on the whole line is preserved after cutting the sources.
Between the cuts all contributors are retained. Elsewhere none are. -/
theorem cut_balance (g : SourceGaps pos r) (F : Ω → ℝ → G)
    (hF : ∀ u t, F u t ≠ 0 → |t - pos u| ≤ r)
    (hfull : ∀ t, ∑ᶠ u, F u t = 0) (t : ℝ) :
    ∑ u ∈ g.retained, F u t = 0 := by
  by_cases h : (g.a + g.b) / 2 ≤ t ∧ t ≤ (g.c + g.d) / 2
  · have hs : Function.support (fun u => F u t) ⊆ (g.retained : Set Ω) := by
      intro u hu
      exact (g.mem_iff_output_between (hF u t (Function.mem_support.mp hu))).mpr h
    exact (finsum_eq_sum_of_support_subset _ hs).symm.trans (hfull t)
  · apply Finset.sum_eq_zero
    intro u hu
    by_contra hn
    exact h ((g.mem_iff_output_between (hF u t hn)).mp hu)

end SourceGaps

variable {ι R K : Type*} [CommRing R] [AddCommGroup K] [Module R K]
  [AddCommGroup G] {L₀ L₁ : ℝ}

/-- Each nonzero output atom comes from an input atom within distance `L`.
In the application this is a property of multiplication by a compactly
supported pure point measure, evaluated by the masses of singletons. -/
def Propagates (ev : K →+ (ℝ → G)) (a : R) (L : ℝ) : Prop :=
  ∀ v t, ev (a • v) t ≠ 0 → ∃ y, ev v y ≠ 0 ∧ |t - y| ≤ L

theorem Propagates.bound {ev : K →+ (ℝ → G)} {a : R} (ha : Propagates ev a L₁)
    {v : K} {z t : ℝ} (hv : ∀ y, ev v y ≠ 0 → |y - z| ≤ L₀)
    (ht : L₀ + L₁ < |t - z|) : ev (a • v) t = 0 := by
  by_contra hn
  obtain ⟨y, hy, hty⟩ := ha v t hn
  exact ht.not_ge ((abs_sub_le t y z).trans
    ((add_le_add hty (hv y hy)).trans_eq (add_comm L₁ L₀)))

/-- Restrict an entire family of equations to a finite family of sources.
The hypotheses give pointwise equations only for the uncut orbit. Evaluation
needs to separate elements of the pure point module `K` alone. -/
theorem SourceGaps.cut_expansion (g : SourceGaps pos (L₀ + L₁))
    (ev : K →+ (ℝ → G)) (hev : Function.Injective ev)
    (I : Finset ι) (d : R) (a : ι → ι → R) (A : Ω → ι → K)
    (hA : ∀ u j y, ev (A u j) y ≠ 0 → |y - pos u| ≤ L₀)
    (hd : Propagates ev d L₁) (ha : ∀ j, ∀ i ∈ I, Propagates ev (a j i) L₁)
    (hfull : ∀ j t, ∑ᶠ u, ev (d • A u j - ∑ i ∈ I, a j i • A u i) t = 0) (j : ι) :
    d • (∑ u ∈ g.retained, A u j) =
      ∑ i ∈ I, a j i • (∑ u ∈ g.retained, A u i) := by
  let residual (u : Ω) := d • A u j - ∑ i ∈ I, a j i • A u i
  have hprop (u : Ω) (t : ℝ) (hn : ev (residual u) t ≠ 0) : |t - pos u| ≤ L₀ + L₁ := by
    by_contra! ht
    apply hn
    simp only [residual, map_sub, Pi.sub_apply, map_sum, Finset.sum_apply]
    rw [hd.bound (hA u j) ht, Finset.sum_eq_zero (fun i hi => (ha j i hi).bound (hA u i) ht),
      sub_zero]
  have hcut : ∑ u ∈ g.retained, residual u = 0 := by
    apply (map_eq_zero_iff ev hev).mp
    funext t
    rw [map_sum, Finset.sum_apply]
    exact g.cut_balance (fun u => ev (residual u)) hprop (hfull j) t
  simp only [residual, Finset.sum_sub_distrib] at hcut
  rw [Finset.sum_comm (s := g.retained) (t := I)] at hcut
  simp only [Finset.smul_sum]
  exact sub_eq_zero.mp hcut

end ProfileRigidity

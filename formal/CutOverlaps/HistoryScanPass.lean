import CutOverlaps.HistoryScanHit

/-! A certificate uses a bounded table on the index of the
point and a lower bound on paths. The table itself is never
chosen as a function of the unread path. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

variable {I K : Set ℂ} {w b : ℂ → ℂ} {c : ℂ → ℝ} {x y a : ℂ} {k : ℕ}

open Step.Plane
variable {P Q : ℂ → ℂ} {e δ : ℝ} {L : ℕ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {z : Y → ℂ}

def Responds (μ : Measure Y) (z : Y → ℂ) (o : ℂ) (L : ℕ)
    (e γ : ℝ) (P Q : ℂ → ℂ) : Prop :=
  ∃ (h : GridPoint → ℝ) (R : Y → ℝ), (∀ j, h j ∈ Icc 0 1) ∧
    Integrable R μ ∧ γ ≤ (∫ x, R x ∂μ) ∧
    ∀ x, ∀ y t : ℂ, dist y (P (z x)) ≤ e → dist t (Q (z x)) ≤ e →
      R x ≤ h (pairDigit L (t+o)) - h (pairDigit L (y+o))

theorem Column.integrable (u : Column I M r ε w c b) (t : Test r g)
    (mz : Measurable z) (loc : ∀ y, z y ∈ I) :
    Integrable (fun x => part g w b c (z x)) μ := by
  let f : I → ℂ := fun x => x.val
  have mr : Measurable (fun y => (⟨z y,loc y⟩ : I)) := mz.subtype_mk
  have hw : Continuous (w ∘ f) := by
    have := t.pos
    apply LipschitzWith.continuous (K := ⟨M*r,by positivity⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => u.direction x x.property y y.property
  have hc : Continuous (c ∘ f) := by
    apply LipschitzWith.continuous (K := ⟨M,Nat.cast_nonneg M⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact u.rate x x.property y y.property
  have hb : Continuous (b ∘ f) := by
    have := t.pos
    apply LipschitzWith.continuous (K := ⟨2*(M:ℝ)^2*r,by positivity⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => u.speed x x.property y y.property
  have h : Continuous (part g w b c ∘ f) := by
    have v : Continuous f := continuous_subtype_val
    exact (t.continuous.comp ((v.add hb).add
      ((Complex.continuous_ofReal.comp hc).mul hw))).sub
        (t.continuous.comp (v.add hb))
  refine Integrable.of_bound (h.measurable.comp mr).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  change ‖part g w b c (z x)‖ ≤ 1
  rw [Real.norm_eq_abs,part]
  have a := t.bound (z x + b (z x) + (c (z x):ℂ)*w (z x))
  have d := t.bound (z x + b (z x))
  exact abs_le.mpr ⟨by linarith only [a.1,d.2],by linarith only [a.2,d.1]⟩

theorem Column.passes (u : Column I M r ε w c b) (t : Test r g) (fit : Fits I K M r e δ P Q w)
    (tiny : ε ≤ 1) (sub : K ⊆ I) (cost : expense M*r+8*ε ≤ δ) (fine : period L ≤ e)
    (o : ℂ) (mz : Measurable z) (loc : ∀ y, z y ∈ K)
    (high : 4*δ ≤ ∫ x, part g w b c (z x) ∂μ) :
    Responds μ z o L e (δ/scale M) P Q := by
  obtain ⟨h,good,hit⟩ := u.hit t fit tiny sub cost fine o
  have it : Integrable (fun x => part g w b c (z x)) μ :=
    u.integrable t mz (fun y => sub (loc y))
  refine ⟨h,fun x => (part g w b c (z x)-3*δ)/scale M,good,
    (it.sub (integrable_const _)).div_const _,?_,fun x => hit _ (loc x)⟩
  rw [integral_div,integral_sub it (integrable_const _),integral_const,probReal_univ,one_smul]
  exact div_le_div_of_nonneg_right (by linarith only [high]) (scale_pos M).le

end Walk

end CutOverlaps.History.Sets.Scan

import JointCap.Law
import JointCap.GridMoment
import JointCap.Tilt

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! The grid of the stopped affine centers supplies all three inputs:
an exact child law, a strictly contracting moment, and a single charge
bound valid for every qualifying target, including perturbations. -/

open scoped Classical

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)}

variable {B : Type*} {X : Set V} {a b : Family V} {Q : V →L[ℝ] Y} {R n H v J : ℝ}

theorem stopped_certificate {k : b.I → B} (ha : a.Valid μ K)
    (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hstop : Family.First a n b) (hH : ∀ i, a.duration i ≤ H) (hstart : -H ≤ n)
    (hJ : 0 < J) (hbound : GridBound b Q R n k J) (hv : 0 ≤ v)
    (hgap : v * (n + H) + log J < gridEntropy b k) :
    b.Valid μ K ∧ b.Preserves X ∧
    (∃ c : b.I → ℝ, (∀ i, 0 < c i) ∧
      (∀ᶠ α : ℝ in 𝓝[>] 0, blockMoment b c (1 + α) v < 1) ∧
      ∀ (F : V → Y) (y : Y) (r : ℝ), Near X Q F (exp (-n)) → r ≤ exp (-n) →
        ∑ i ∈ Finset.univ.filter (Hit b X F y r), c i ≤ 1) := by
  have hb := hstop.valid ha
  have hl := hstop.duration hH hstart
  obtain ⟨hc, hm⟩ := grid_certificate (hstop.pos hp) hb.total hJ hbound
    (fun i => (hl i).2) hv hgap
  refine ⟨hb, hstop.preserves hx, gridCharge b k J, hc.pos, ?_, ?_⟩
  · filter_upwards [tilt hb.total hm] with α hα
    rw [blockMoment, add_sub_cancel_left]
    exact hα
  · intro F y r hf hr
    exact charge hc hf hr hX hb.contract (fun i => (hl i).1)

theorem stopped_pressure {q : ℝ} {k : b.I → B} (ha : a.Valid μ K)
    (hp : ∀ i, 0 < a.p i) (hstop : Family.First a n b)
    (hH : ∀ i, a.duration i ≤ H) (hstart : -H ≤ n)
    (hJ : 0 < J) (hbound : GridBound b Q R n k J) (hv : 0 ≤ v)
    (hgap : v * (n + H) + log J < gridRenyi b k q) :
    ∃ c : b.I → ℝ, Admissible b Q R n c ∧ blockPressure b c q v < 0 :=
  ⟨_, grid_pressure_certificate (hstop.pos hp) (hstop.valid ha).total hJ hbound
    (fun i => (hstop.duration hH hstart i).2) hv hgap⟩

end JointCap

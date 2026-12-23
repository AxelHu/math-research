import CutOverlaps.HistoryRealProjectiveLevels

/-! Compare weights on the actual invariant set by differentiating
on the closed real interval, including both endpoints. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

namespace Bridge
variable (b : Bridge G)

variable {a d : Function.End b.Ω} {g h : LipEnd unitInterval}

open PacketGain Components
variable [Fintype A]

theorem derivative (pair : b.Match a g) (ha : a ∈ level b.F n) {u : ℝ → ℝ}
    (ext : Extends (fun x => g • x) u) (x : unitInterval) :
    slope a (point x) = ‖deriv u x‖ := by
  have lhs := (hol b.F ha _ (b.sub (point_in x))).differentiableAt.hasDerivAt.comp_ofReal
  have rhs := (ext.diff x x.property).hasDerivAt.ofReal_comp
  have law : deriv (act a) (point x) = Complex.ofReal (deriv u x) := by
    apply UniqueDiffWithinAt.eq_deriv (unitInterval : Set ℝ)
      (uniqueDiffOn_Icc_zero_one _ x.property) lhs.hasDerivWithinAt
    apply rhs.hasDerivWithinAt.congr_of_mem _ x.property
    intro z hz
    change act a (point ⟨z,hz⟩) = Complex.ofReal (u z)
    rw [pair,point,ext.agrees]
  rw [slope,law,Complex.norm_real]

variable [Nonempty A]

theorem compare (c : Core b.F (copy K)) (D : Distortion.Data G.map Line.segment)
    (ha : a ∈ level b.F n) (hg : g ∈ G.family.system.maps n) (pair : b.Match a g) :
    scale (copy K) a ≤ G.family.system.scale g ∧
      G.family.system.scale g ≤ D.maximum * scale (copy K) a := by
  let w : Piece G := ⟨n,⟨g,hg⟩⟩
  have bound (x : unitInterval) :
      G.family.system.scale g ≤ D.maximum * slope a (point x) ∧
      slope a (point x) ≤ G.family.system.scale g := by
    rw [b.derivative pair ha w.extends_word x]
    exact w.word_derivative D x
  constructor
  · apply c.scale_le ha
    rintro _ ⟨x,_,rfl⟩
    exact (bound x).2
  obtain ⟨_,⟨x,hx,rfl⟩⟩ := c.live
  exact (bound x).1.trans (mul_le_mul_of_nonneg_left
    (c.slope_le ha (mem_image_of_mem _ hx)) (zero_le_one.trans D.large))

end Bridge

end CutOverlaps.History.Sets.IntervalCase

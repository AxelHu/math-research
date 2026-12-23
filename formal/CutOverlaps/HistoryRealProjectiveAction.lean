import CutOverlaps.HistoryRealProjectiveChart

/-! A nonsingular determinant excludes poles wherever the analytic
cross-identity holds. This is applied before any pressure comparison. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

theorem fraction {a b c d x y : ℂ} (det : a*d-b*c ≠ 0)
    (cross : y * (c*x + d) = a*x + b) : c*x+d ≠ 0 ∧ y = (a*x+b)/(c*x+d) := by
  have clear : c*x + d ≠ 0 := by
    intro z
    rw [z,mul_zero] at cross
    apply det
    calc
      _ = a * (c*x + d) - c * (a*x + b) := by ring
      _ = _ := by rw [z,←cross,mul_zero,mul_zero,sub_zero]
  exact ⟨clear,(eq_div_iff clear).mpr cross⟩

namespace ProjectiveLift
variable [Fintype A] (b : ProjectiveLift G)

theorem action (c : Core b.F (copy K)) {U : Set ℂ} {k : ℂ → ℂ}
    (C : Chart b.Ω U b.H k) : PlaceSelect.Projective.System U (conjugate b.H k b.f) := by
  apply PlaceSelect.Projective.system_of_fraction
  intro i
  obtain ⟨a,p,r,d,det,step⟩ := b.cross i
  refine ⟨a,p,r,d,det,?_⟩
  have all : EqOn (fun z => b.H (b.f i z) * (r * b.H z + d))
      (fun z => a * b.H z + p) b.Ω := by
    apply b.toBridge.identity c _ _ step
    · exact (b.hol.comp (b.F.letter i).hol (b.F.letter i).maps).mul
        ((analyticOnNhd_const.mul b.hol).add analyticOnNhd_const)
    exact (analyticOnNhd_const.mul b.hol).add analyticOnNhd_const
  intro y hy
  have e := all (C.backward hy)
  change b.H (b.f i (k y)) * (r * b.H (k y) + d) = a * b.H (k y) + p at e
  rw [C.right hy] at e
  exact fraction det e

theorem no_gap [Nonempty A] (c : Core b.F (copy K)) (cut : Guard.Arithmetic) :
    ¬ Gap b.F (copy K) 1 := by
  have chart := OpenFamily.chart b.F.op b.hol b.inj
  have eq : ∀ i, ∀ z ∈ b.Ω, conjugate b.H (Function.invFunOn b.H b.Ω) b.f i (b.H z) =
      b.H (b.f i z) := fun i _ hz => b.F.words chart [i] hz
  let Q := Sim.transported b.F chart eq
  have C : Change b.F Q b.H (Function.invFunOn b.H b.Ω) := ⟨chart,eq⟩
  exact fun h => (C.image c).projective_no_gap cut (C.shape b.geo) (b.action c chart)
    ((C.gap c).mpr h)

end ProjectiveLift

end CutOverlaps.History.Sets.IntervalCase

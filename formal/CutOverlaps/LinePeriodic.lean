import CutOverlaps.LinePeriodNecessity
import CutOverlaps.LineAngleBound
import CutOverlaps.LineBernoulli

/-!
A test using one family of words per letter. No candidate coordinate,
limiting eigendata, separation condition or choice of source is needed
for the equivalence. Each family may use a different subsequence.
-/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Line

variable {A : Type*} [Fintype A] {f : A → ℝ → ℝ} {i j : A} {c : ℝ}

/-- Use i as the repeated letter. The letter j must move its fixed point. -/
theorem periodic_iff (sys : Interval f) (hc : c ∈ segment)
    (fixed : f i c = c) (moves : f j c ≠ c) :
    Tests f i j c ↔ Nonempty (Chart f) := by
  haveI : Nonempty A := ⟨i⟩
  constructor
  · intro checks
    obtain ⟨q,_⟩ := checks.straighten sys hc fixed moves
    exact ⟨q⟩
  rintro ⟨q⟩
  obtain ⟨b⟩ := q.frame
  exact b.tests sys hc fixed j

/-- Under the no-common-fixed-point hypothesis the new coordinate
can be chosen analytic with nonzero derivative on the interval. -/
theorem Chart.analytic_replacement (q : Chart f) (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z) (i : A) :
    ∃ u : Chart f, AnalyticOnNhd ℝ u.h segment ∧
      (∀ x ∈ segment, deriv u.h x ≠ 0) ∧ ∀ x ∈ segment, f i x = x → u.h x = 0 := by
  obtain ⟨z,hz,h⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (sys.analytic i).continuousOn zero_le_one (sys.forward i)
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ a, f a z = z from fun e => moves ⟨z,hz,e⟩)
  obtain ⟨u,an,reg,center⟩ :=
    ((periodic_iff sys hz h.eq hj).mpr ⟨q⟩).straighten sys hz h.eq hj
  refine ⟨u,an,reg,?_⟩
  intro x hx fixed
  have one : 1 - u.m i ≠ 0 := sub_ne_zero.mpr
    (lt_of_le_of_lt (le_abs_self _) (u.size i).2).ne'
  have atX := u.affine i x hx
  have atZ := u.affine i z hz
  rw [fixed] at atX
  rw [h.eq,center] at atZ
  apply (mul_eq_zero.mp (show (1 - u.m i) * u.h x = 0 by
    linarith only [atX,atZ])).resolve_left one

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

theorem Tests.formula (checks : Tests f i j c) (sys : Interval f)
    (hc : c ∈ segment) (fixed : f i c = c) (moves : f j c ≠ c)
    (p : Process A) (hp : p.Positive) : Conclusion f p := by
  obtain ⟨q⟩ := (periodic_iff sys hc fixed moves).mp checks
  exact straight sys q p hp

theorem Tests.no_angles (checks : Tests f i j c) (sys : Interval f)
    (hc : c ∈ segment) (fixed : f i c = c) (moves : f j c ≠ c)
    (r : Components.Realized f segment Unit) (p : Process A) :
    ¬ Geometric.FiniteAngles p r.observation (Angles.modulus ℝ) := by
  obtain ⟨q⟩ := (periodic_iff sys hc fixed moves).mp checks
  exact q.no_angles sys r p

end CutOverlaps.Line

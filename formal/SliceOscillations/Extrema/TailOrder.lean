import SliceOscillations.Visits

/-! Every continuous strict angular majorant eventually dominates the
actual normalized counts for an admissible observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.TailOrder

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Visits.LocalControl Orbit.Approximation

variable {x : Torus} {y : ℝ} {g : Torus → ℝ}

def Covers (x : Torus) (y : ℝ) (g : Torus → ℝ) (S : Set Torus) : Prop :=
  ∀ᶠ n in atTop, x+n • Rotation.shift ∈ S → CountLaw.sample (e x) y n ≤ observed x g n

theorem neighbourhood (h : Admissible (e x) y) (c : Continuous g)
    (strict : ∀ z, Angles.phase z < g z) (z : Torus) :
    ∃ S ∈ 𝓝 z, Covers x y g S := by
  obtain ⟨r,p,q⟩ := exists_between (strict z)
  have t := (Statistics.nonneg z).trans_lt p
  have u : volume (N (e z)) < ENNReal.ofReal r := by
    rw [← ofReal_measureReal (ne_top_of_le_ne_top (by norm_num) (N_length (e z)))]
    exact (ENNReal.ofReal_lt_ofReal_iff t).mpr p
  obtain ⟨U,b,m,f⟩ := near t u
  refine ⟨e ⁻¹' U ∩ {w | r < g w},inter_mem
    ((b.preimage e.continuous).mem_nhds m) (c.continuousAt.eventually (lt_mem_nhds q)),?_⟩
  filter_upwards [f h] with n a d
  have w : e x * spin n ∈ U := by rw [← Rotation.step]; exact d.1
  exact ((le_abs_self _).trans (a w).le).trans (le_of_lt d.2)

theorem eventual (h : Admissible (e x) y) (c : Continuous g)
    (strict : ∀ z, Angles.phase z < g z) :
    ∀ᶠ n in atTop, CountLaw.sample (e x) y n ≤ observed x g n := by
  have a : Covers x y g univ := by
    refine (isCompact_univ : IsCompact (univ : Set Torus)).induction_on
      (p := Covers x y g) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ d => False.elim d
    · intro S T sub t
      filter_upwards [t] with n f b
      exact f (sub b)
    · intro S T s t
      filter_upwards [s,t] with n f b u
      exact u.elim f b
    intro z _
    obtain ⟨S,w,t⟩ := neighbourhood h c strict z
    exact ⟨S,mem_nhdsWithin_of_mem_nhds w,t⟩
  exact a.mono fun _ t => t (mem_univ _)

end SliceOscillations.Extrema.TailOrder

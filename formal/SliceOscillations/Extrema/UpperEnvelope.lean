import SliceOscillations.Visits

/-! Projection length has continuous strict majorants with arbitrarily
small mean excess. The construction uses upper semicontinuity at every
angle, including zero-length directions. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.UpperEnvelope

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Angles

theorem near (x : Torus) {a : ℝ} (p : phase x < a) :
    ∀ᶠ z in 𝓝 x, phase z < a := by
  have q := (Statistics.nonneg x).trans_lt p
  let A := {v : Circle | volume (N v) < ENNReal.ofReal a}
  have op : IsOpen (e ⁻¹' A) :=
    (GPExceptionalTopology.thin_open _).preimage e.continuous
  have fin := ne_top_of_le_ne_top (by norm_num) (N_length (e x))
  have mem : x ∈ e ⁻¹' A := by
    change volume (N (e x)) < ENNReal.ofReal a
    rw [← ofReal_measureReal fin]
    exact (ENNReal.ofReal_lt_ofReal_iff q).mpr p
  filter_upwards [op.mem_nhds mem] with z h
  change volume (N (e z)) < ENNReal.ofReal a at h
  have t := (ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.ofReal_ne_top).mpr h
  rw [ENNReal.toReal_ofReal q.le] at t
  exact t

def cone (n : ℕ) (x z : Torus) := phase z - (n:ℝ) * dist x z

def roof (n : ℕ) (x : Torus) := ⨆ z, cone n x z

theorem upper (n : ℕ) (x z : Torus) : cone n x z ≤ phase z :=
  sub_le_self _ (by positivity)

theorem finite (n : ℕ) (x : Torus) : BddAbove (Set.range (cone n x)) := by
  refine ⟨25,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (upper _ _ _).trans (Angles.bound _).2

theorem lower (n : ℕ) (x : Torus) : phase x ≤ roof n x := by
  have b := le_ciSup (finite n x) x
  simpa only [cone,dist_self,mul_zero,sub_zero] using b

theorem cap (n : ℕ) (x : Torus) : roof n x ≤ 25 :=
  ciSup_le fun z => (upper _ _ z).trans (Angles.bound _).2

theorem compare (n : ℕ) (x y : Torus) : roof n x - roof n y ≤ (n:ℝ) * dist x y := by
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro z
  have b : cone n y z ≤ roof n y := le_ciSup (finite n y) z
  have t := mul_le_mul_of_nonneg_left (dist_triangle y x z) (by positivity : 0 ≤ (n:ℝ))
  rw [dist_comm y x,mul_add] at t
  unfold cone at *
  linarith

theorem continuous (n : ℕ) : Continuous (roof n) := by
  apply LipschitzWith.continuous (K := (n:ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_natCast,abs_sub_le_iff]
  exact ⟨compare _ _ _,by rw [dist_comm]; exact compare _ _ _⟩

theorem limit (x : Torus) : Tendsto (fun n => roof n x) atTop (𝓝 (phase x)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (lower n x),?_⟩
  intro b p
  obtain ⟨a,t,u⟩ := exists_between p
  obtain ⟨r,q,g⟩ := Metric.mem_nhds_iff.mp (near x t)
  obtain ⟨m,h⟩ := exists_nat_gt (25/r)
  filter_upwards [eventually_ge_atTop m] with n l
  apply lt_of_le_of_lt _ u
  apply ciSup_le
  intro z
  by_cases c : dist x z < r
  · have w : phase z < a := g (mem_ball.mpr (by rwa [dist_comm]))
    exact (upper _ _ _).trans w.le
  have j : 25 < (n:ℝ) * r := (div_lt_iff₀ q).mp (h.trans_le (by exact_mod_cast l))
  have s := mul_le_mul_of_nonneg_left (le_of_not_gt c) (by positivity : 0 ≤ (n:ℝ))
  have dz : phase z ≤ 25 := (Angles.bound _).2
  unfold cone
  linarith [Statistics.nonneg x]

end SliceOscillations.Extrema.UpperEnvelope

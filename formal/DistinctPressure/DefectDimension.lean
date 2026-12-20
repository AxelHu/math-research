import DistinctPressure.PressureGenerators
import DistinctPressure.DefectScales

/-! Assembly for actual differentiable self-maps of the closed interval.
The remaining analytic hypotheses are the finite packet estimates
in SingleRead or HasScales and the stationary information upper bound.
The numerical value D is Mathlib's Hausdorff dimension of the set. -/

noncomputable section
namespace DistinctPressure.Defect
open Pressure Pressure.Interval Filter
open scoped Topology ENNReal

variable {σ ι : Type*} [Fintype σ] [Nonempty σ]
  (G : Generators σ) (K : Set unitInterval)

/-- The zero-pressure condition in terms of the actual sequence of
partition sums of distinct restricted maps. -/
def ZeroPressure (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
    bits (∑ g ∈ G.family.system.maps n, derivativeNorm g ^ s) / n) atTop (𝓝 0)

theorem zeroPressure_iff {s : ℝ} (hs : 0 ≤ s) :
    ZeroPressure G s ↔ G.family.system.pressure s = 0 := by
  have h := G.family.system.tendsto_pressure hs
  simp_rw [G.sum_derivatives] at h
  constructor
  · intro hzero
    exact tendsto_nhds_unique h hzero
  · intro hzero
    rw [hzero] at h
    exact h

theorem unique_zero : ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s := by
  obtain ⟨s, ⟨hs, hz⟩, hu⟩ := G.family.system.pressure_root
  refine ⟨s, ⟨hs, (zeroPressure_iff G hs).mpr hz⟩, ?_⟩
  rintro t ⟨ht, hz'⟩
  exact hu t ⟨ht, (zeroPressure_iff G ht).mp hz'⟩

theorem interval_dim_le_one : dimH K ≤ 1 := by
  have hm := dimH_mono (Set.subset_univ ((Subtype.val : unitInterval → ℝ) '' K))
  rwa [isometry_subtype_coe.dimH_image, Real.dimH_univ] at hm

/-- Upper bound from the derivative pressure alone. -/
theorem dimension_at_most
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s) :
    dimH K ≤ ENNReal.ofReal (min 1 s) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  exact le_min (interval_dim_le_one K)
    ((G.realizes hinv).dimension_upper hs ((zeroPressure_iff G hs).mp hz))

variable [Nonempty ι] {pack : ι → Packet}

/-- Explicit statement of the outstanding analytic inputs. The law is
fixed by the derivative weights for the dimension under consideration. -/
def PacketInputs (pack : ι → Packet) : Prop :=
  let D := (dimH K).toReal
  let S := G.family.system
  D < 1 → SingleRead S D (S.law D) ∨
    ∃ b > 0, (∀ i, (pack i).information ≤ D * (pack i).lyapunov) ∧
      HasScales S D b pack (S.law D)

/-- Conditional equality for the actual set in the real line. All upper
estimates, the root, and the conversion of the finite tests to a lower
bound are proved in this development. -/
theorem dimension_of_packet_inputs
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s)
    (htest : PacketInputs G K pack) :
    dimH ((Subtype.val : unitInterval → ℝ) '' K) = ENNReal.ofReal (min 1 s) := by
  rw [isometry_subtype_coe.dimH_image]
  refine le_antisymm (dimension_at_most G K hinv hs hz) ?_
  have hlow := lower_bound_of_scales (pack := pack) ((zeroPressure_iff G hs).mp hz)
    (ENNReal.toReal_nonneg (a := dimH K)) htest
  have hfin : dimH K ≠ ⊤ := ne_of_lt ((interval_dim_le_one K).trans_lt ENNReal.one_lt_top)
  exact (ENNReal.ofReal_le_ofReal hlow).trans_eq (ENNReal.ofReal_toReal hfin)

end DistinctPressure.Defect

import DistinctPressure.PressureCovers

/-! Lower and upper box dimensions in the covering-exponent convention.
Packing dimension is taken in its modified upper box formulation,
using countable covers. All three dimensions take values in ℝ≥0∞. -/

noncomputable section
namespace DistinctPressure.Pressure.Covers
open Filter Metric
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] (K : Set X)

def lowerBox : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : Occasional K s), ENNReal.ofReal s

def upperBox : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : Uniform K s), ENNReal.ofReal s

def packing : ℝ≥0∞ :=
  ⨅ (A : ℕ → Set X) (_ : K ⊆ ⋃ n, A n), ⨆ n, upperBox (A n)

theorem dimH_le_lower : dimH K ≤ lowerBox K := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun h => ?_
  exact Occasional.dimH_le h hs

theorem lower_le_upper : lowerBox K ≤ upperBox K := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun h => ?_
  exact iInf_le_of_le s <| iInf_le_of_le hs <| iInf_le _ (Uniform.occasionally h)

theorem dimH_le_packing : dimH K ≤ packing K := by
  refine le_iInf fun A => le_iInf fun h => ?_
  refine (dimH_mono h).trans ?_
  rw [dimH_iUnion]
  exact iSup_mono fun n => (dimH_le_lower (A n)).trans (lower_le_upper (A n))

theorem packing_le_upper : packing K ≤ upperBox K := by
  have h : K ⊆ ⋃ _ : ℕ, K := Set.subset_iUnion (fun _ => K) (0 : ℕ)
  exact iInf_le_of_le (fun _ => K) <| iInf_le_of_le h (iSup_le fun _ => le_rfl)

theorem upper_le {s : ℝ} (hs : 0 ≤ s) (h : Uniform K s) :
    upperBox K ≤ ENNReal.ofReal s :=
  iInf_le_of_le s <| iInf_le_of_le hs <| iInf_le _ h

/-- The stopping estimate controls the upper box dimension, including
the case of zero pressure root. -/
theorem upper_le_root {α : Type*} [Monoid α] [MulAction α X] {S : System α}
    (h : S.Realizes K) (hne : K.Nonempty) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hz : S.pressure s₀ = 0) : upperBox K ≤ ENNReal.ofReal s₀ := by
  let s := fun n : ℕ => s₀ + 1 / ((n : ℝ) + 1)
  have ht : Tendsto s atTop (𝓝 s₀) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s₀
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
  filter_upwards with n
  have hgt : s₀ < s n := lt_add_of_pos_right _ (by positivity)
  refine upper_le K (hs₀.trans hgt.le) ⟨S.letters.card * ∑' j, S.Z (s n) j, ?_⟩
  exact fun _ hr hr' => h.covering_bound hs₀ hz hgt hne hr hr'

end DistinctPressure.Pressure.Covers

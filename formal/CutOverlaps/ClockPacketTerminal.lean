import CutOverlaps.ClockPacketWindow

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c f : X → ℤ)

theorem three_terminal (v : ℕ)
    (near : ∀ x, ∀ (i : ℕ), i < 2^v → ∀ y ∈ Step.window f (2^v) (f x+i), c y ≤ c x+1 ∧ c x ≤ c y+1) :
    Step.level μ f v + price μ c * Real.log 2 ≤ 3 := by
  rw [Step.level,Dictionary.price,entropy,setIntegral_univ,←integral_mul_const,
    ←integral_add Integrable.of_finite Integrable.of_finite]
  refine le_trans ?_ (cost_three μ c)
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [Angles.live_ae μ (Dictionary.label f),Angles.live_ae μ (Dictionary.label c)]
    with x live active
  have h := Finset.sum_le_sum (s := Finset.range (2^v)) (fun i hi =>
    window_three μ c f _ x (near x) live active i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,nsmul_eq_mul] at h
  simp only [Step.potential,Step.average,score,pointCost,pair_unit,blank_at,univ_inter,
    probReal_univ,bits,Real.log_one,neg_zero,zero_div,sub_zero,div_mul_cancel₀ _ log_two_pos.ne']
  change _ + -Real.log (μ.real {y | c y = c x}) ≤ _
  rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity : (0:ℝ) < ↑(2^v:ℕ))]
  linarith only [h]

theorem local_telescope (X₀ : X → ℝ) (u v : ℕ) :
    let f := fun x => digit (u+v) 0 (X₀ x)
    let c := fun x => digit u 0 (X₀ x)
    (v - (price μ f - price μ c)) * Real.log 2 - 3 ≤
      ∑ k ∈ Finset.range v, Step.contrast μ f (2^k) := by
  intro z y
  have a := three_terminal μ y z v (by
    intro x i hi t ht
    have h := adjacent (i := i) (v := v) (u := u) (x := X₀ x) (y := X₀ t) hi ht
    exact ⟨neighbor_le (by rw [abs_sub_comm]; exact h),neighbor_le h⟩)
  have b := Finset.sum_le_sum (s := Finset.range v) fun k _ => Step.doubling μ z k
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub,Step.level_zero] at b
  linarith only [a,b]

end DistinctPressure.PacketGain.Clock

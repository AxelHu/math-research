import CutOverlaps.SliceMean

/-! Choose the fixed block length before the grid precision.
The cost is uniform even when an event selects unusually
inexpensive cells at each different level. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.ProfileArithmetic

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

theorem small_charge {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ exteriorInfo p m + 5 ≤ δ*(m*a) := by
  have v : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have q := (out p).add (v.const_mul 5)
  rw [mul_zero,add_zero] at q
  obtain ⟨m,hm,hmul⟩ := ((eventually_gt_atTop 0).and (q.eventually
    (gt_mem_nhds (mul_pos hd ha)))).exists
  refine ⟨m,hm,?_⟩
  change exteriorInfo p m / m + 5*(m:ℝ)⁻¹ < δ*a at hmul
  rw [←div_eq_mul_inv,←add_div] at hmul
  have h := (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp hmul
  linarith only [h]

omit [Nonempty A] in
theorem spread_charge {a δ : ℝ} (hd : 0 < δ) {m : ℕ}
    (price : exteriorInfo p m + 5 ≤ δ*(m*a)) (C K : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, (k*m:ℕ)*a+C ≤ L →
      k*(exteriorInfo p m + 5) + K ≤ 2*δ*L := by
  have endcost := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((K-δ*C)/δ))
  filter_upwards [endcost] with L h
  intro k hk
  rw [Nat.cast_mul] at hk
  linarith only [(div_le_iff₀ hd).mp h,mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul_of_nonneg_left price (Nat.cast_nonneg k)]

end CutOverlaps.ProfileArithmetic

import ObservedBands.ShiftEnergy.Project

/-! Tail estimates at the scale used by the bulk argument.
Only the correlation integral at one radius is needed. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ρ C D M τ : ℝ} {T : V →L[ℝ] Y}

theorem cancel_scale (d : ℕ) (hM : 0<M) (ρ C D τ : ℝ) :
    C*(ρ*M^2)^d*(D*M^(-2*(d:ℝ)+2*τ))=C*ρ^d*D*M^(2*τ) := by
  have he : (M^2)^d*M^(-2*(d:ℝ)+2*τ)=M^(2*τ) := by
    rw [←pow_mul,←Real.rpow_natCast M (2*d),←Real.rpow_add hM]
    congr 1
    push_cast
    ring
  rw [mul_pow]
  calc
    _ = C*ρ^d*D*((M^2)^d*M^(-2*(d:ℝ)+2*τ)) := by ring
    _ = _ := by rw [he]

def Tail (ν : Measure V) (T : V →L[ℝ] Y) (M τ D : ℝ) :=
  (ν.prod ν).real (closePairs T (M^2)⁻¹)≤D*M^(-2*(Module.finrank ℝ Y:ℝ)+2*τ)

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem tail_cap (hD : 0≤D) (hm : 0<M) (hn : ν.real Set.univ≤1)
    (hc : Cap ν T (M^2)⁻¹ (D*M^(-2*(Module.finrank ℝ Y:ℝ)+2*τ))) :
    Tail ν T M τ D :=
  (pairs_cap hc).trans (mul_le_of_le_one_right (by positivity) hn)

theorem tail_energy (hp : PairConstant.{u} Y C) (hc : 0≤C) (hM : 0<M) (hρ : 1≤ρ)
    (h : Tail ν T M τ D) :
    FixedEstimate ν (volume.restrict (closedBall (0:Y) (ρ*M^2))) T.adjoint
      (C*ρ^Module.finrank ℝ Y*D*M^(2*τ)) := by
  have hρ' : 0<ρ := zero_lt_one.trans_le hρ
  have hr : (ρ*M^2)⁻¹≤(M^2)⁻¹ :=
    inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) hρ)
  have he : closePairs T (ρ*M^2)⁻¹ ⊆ closePairs T (M^2)⁻¹ :=
    fun _ hz => le_trans hz hr
  intro f hf
  rw [←cancel_scale _ hM]
  exact (hp V ν T _ (by positivity) f hf).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono he).trans h) (by positivity))

end ShiftEnergy

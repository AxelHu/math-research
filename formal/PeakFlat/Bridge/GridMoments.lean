import PeakFlat.Bridge.GridOffsets
import PeakFlat.MeshRenyiCollision

/-! One mesh of a translated probability meets at most 2^d boxes of
the other grid in either direction. This bounds all positive moments
of the actual cell masses, without restrictions on the location of atoms. -/

noncomputable section
namespace PeakBridge.Grid
open MeasureTheory Measure Finset PeakFlat.EuclideanGrid PeakFlat.FourierGaugeTranslation
  PeakFlat.MeshMaxMass PeakFlat.MeshRenyiCollision PeakFlat.FiniteRenyiOrders

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def moment (ν : Measure V) (R r q : ℝ) : ℝ :=
  ∑ z∈occupied ν R r, (ν.real (mesh r z))^q

theorem moment_pos (ν : Measure V) [IsProbabilityMeasure ν] {R r : ℝ} (hr : 0<r)
    (hBound : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (q : ℝ) : 0 < moment ν R r q :=
  positive_power_mass _ (fun z => ν.real (mesh r z)) q
    (fun _ hz => occupied_positive ν hz) (occupied_probability_sum ν hr hBound)

omit [BorelSpace V] in
theorem shifted_sum (μ : Measure V) {R r : ℝ} (hr : 0<r) (hBound : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (c : V) (F : Finset (Addr V)) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → 0 ≤ f t) (hf₀ : f 0=0) :
    ∑ z∈F, ∑ e : Carry V, f (μ.real (mesh r (shift r c e z))) ≤
      count V * ∑ z∈occupied μ R r, f (μ.real (mesh r z)) := by
  classical
  let g (z : Addr V) := f (μ.real (mesh r z))
  have h (e : Carry V) : ∑ z∈F, g (shift r c e z) ≤ ∑ z∈occupied μ R r, g z := by
    let U := F.image (shift r c e)
    rw [← sum_image (shift_injective r c e).injOn]
    calc
      _ ≤ ∑ z∈occupied μ R r ∪ U, g z :=
        sum_le_sum_of_subset_of_nonneg subset_union_right (fun z _ _ => hf _ measureReal_nonneg)
      _ = _ := by
        symm
        apply sum_subset subset_union_left
        intro z _ hz
        have he := mt (occupied_complete μ hr hBound z).mpr hz
        have hz₀ : μ (mesh r z)=0 := nonpos_iff_eq_zero.mp (not_lt.mp he)
        simp only [g,measureReal_def,hz₀,ENNReal.toReal_zero,hf₀]
  rw [Finset.sum_comm]
  simpa only [card_univ,nsmul_eq_mul,count,g] using
    sum_le_card_nsmul univ (fun e => ∑ z∈F, g (shift r c e z)) _ (fun e _ => h e)

theorem moment_bound (ν : Measure V) [IsProbabilityMeasure ν] (c : V)
    (R : ℝ) {S r q : ℝ} (hr : 0<r) (hq : 0<q)
    (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    moment ν R r q ≤ (count V)^q * count V * moment (translate ν c) S r q := by
  let μ := translate ν c
  have hK := count_pos V
  have hcell (z : Addr V) : (ν.real (mesh r z))^q ≤ (count V)^q *
      ∑ e : Carry V, (μ.real (mesh r (shift r c e z)))^q := by
    let g (e : Carry V) := μ.real (mesh r (shift r c e z))
    obtain ⟨e,he,H⟩ := exists_max_image univ g univ_nonempty
    have hm : ν.real (mesh r z) ≤ count V*g e := by
      refine (mass_le_neighbors ν c hr z).trans ?_
      simpa only [card_univ,nsmul_eq_mul,count,g,μ] using sum_le_card_nsmul univ g _ H
    refine (Real.rpow_le_rpow measureReal_nonneg hm hq.le).trans ?_
    rw [Real.mul_rpow hK.le (show 0≤g e from measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f:=fun t => (g t)^q) (fun _ _ => Real.rpow_nonneg measureReal_nonneg _) he)
      (Real.rpow_nonneg hK.le _)
  refine (sum_le_sum (fun z (_ : z ∈ occupied ν R r) => hcell z)).trans ?_
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK.le _)
  exact shifted_sum μ hr hS c _ (fun x => x^q) (fun _ hx => Real.rpow_nonneg hx _)
    (Real.zero_rpow hq.ne')

theorem log_moment_bound (ν : Measure V) [IsProbabilityMeasure ν] (c : V)
    {R S r q : ℝ} (hr : 0<r) (hq : 0<q)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    Real.log (moment ν R r q) ≤ Real.log ((count V)^q * count V) +
      Real.log (moment (translate ν c) S r q) := by
  letI := translate_probability ν c
  have hK := count_pos V
  rw [← Real.log_mul (by positivity) (moment_pos _ hr hS q).ne']
  exact Real.log_le_log (moment_pos _ hr hR q) (moment_bound ν c R hr hq hS)

theorem renyi_error (ν : Measure V) [IsProbabilityMeasure ν] (c : V)
    {R S r q : ℝ} (hr : 0<r) (hq : 0<q)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    |meshRenyi ν R r q - meshRenyi (translate ν c) S r q| ≤
      Real.log ((count V)^q * count V) / |q-1| := by
  letI := translate_probability ν c
  have ha := log_moment_bound ν c hr hq hR hS
  have hb := log_moment_bound (translate ν c) (-c) hr hq hS (R:=S) (S:=R) (by
    rw [translate_cancel]
    exact hR)
  rw [translate_cancel] at hb
  change |-Real.log (moment ν R r q)/(q-1) - -Real.log (moment (translate ν c) S r q)/(q-1)| ≤ _
  rw [← sub_div,abs_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

end PeakBridge.Grid

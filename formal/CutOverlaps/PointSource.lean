import CutOverlaps.SourceBounds

/-! Countably many strict slopes suffice for almost sure
convergence. In particular this gives the ordinary pointwise
entropy theorem on the original path space. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Information

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {a : ℝ}

theorem almost_limit
    (low : ∀ t < a, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, n*t ≤ F n x)
    (high : ∀ t > a, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x ≤ n*t) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => F n x / n) atTop (𝓝 a) := by
  let ε := fun k : ℕ => 1 / ((k:ℝ)+1)
  have pos (k : ℕ) : 0 < ε k := by unfold ε; positivity
  filter_upwards [ae_all_iff.mpr (fun k => low _ (sub_lt_self a (pos k))),
    ae_all_iff.mpr (fun k => high _ (lt_add_of_pos_right a (pos k)))] with x lower upper
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
    filter_upwards [lower k,eventually_gt_atTop 0] with n hn live
    apply (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    have q : t < a - ε k := by unfold ε; linarith only [hk]
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left q (by positivity)).trans_le hn
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
  filter_upwards [upper k,eventually_gt_atTop 0] with n hn live
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  have q : a + ε k < t := by unfold ε; linarith only [hk]
  rw [mul_comm t]
  exact hn.trans_lt (mul_lt_mul_of_pos_left q (by positivity))

theorem spelling {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => information p n x / n) atTop (𝓝 (sourceRate p)) :=
  almost_limit (fun _ => source_lower p) (fun _ => source_upper p)

end CutOverlaps.Information

module

public import PriceGeo.Interpolate

/-! The contribution of a joint layer of singular subspaces. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry




/-- Decompose a chosen layer by types of the full common label. A separate
inequality is only needed for terms with nonzero contribution. -/
theorem layer_amplitude {ι : Type*} {m : ℕ} (hm : 1 ≤ m)
    (s : Finset ι) (f : ι → ℂ) {x y q : ℝ}
    (hv : exp x ≤ ‖∑ i ∈ s, f i‖)
    (hr : ∀ i ∈ s, 0 < ‖f i‖ → ∃ p u : ℝ, 0 < p ∧ 0 < u ∧
      ‖f i‖ = √p * u ∧ u ≤ exp (-q) ∧ p ^ m * u ^ (2*(m-1)) ≤ y) :
    m * x ≤ m * log s.card - q + log y / 2 := by
  obtain ⟨i,hi,hf,hg⟩ := large_term s f hv
  obtain ⟨p,u,hp,hu,he,hb,hj⟩ := hr i hi hf
  have ha := log_interpolate hm hp hu hb hj
  rw [log_exp] at ha
  rw [he] at hg
  linarith only [ha,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg m)]

/-- Combine the energy bounds on the rectangular operators. The number c
is the logarithm of a singular value and y the relative rank of its layer.
The quantity E is half the sum of the external cut defects. -/
theorem energy_layers {m : ℕ} (y c e : Fin m → ℝ) (x : ℝ)
    (hy : ∀ i, 0 < y i)
    (hc : ∀ i, y i * (exp (c i))^2 ≤ exp (e i - 2*x)) :
    log (∏ i, y i) / 2 ≤ -(m * x) + (∑ i, e i)/2 - ∑ i, c i := by
  rw [log_prod (fun i _ => (hy i).ne')]
  have hl (i : Fin m) : log (y i) ≤ e i - 2*x - 2*c i := by
    have h := log_le_log (mul_pos (hy i) (by positivity)) (hc i)
    rw [log_mul (hy i).ne' (by positivity),log_pow,log_exp,log_exp,Nat.cast_ofNat] at h
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hh
  linarith

/-- A projection with squared norm at most each y i. -/
theorem projected_layer {m : ℕ} (y : Fin m → ℝ) (x : ℝ)
    (hy : ∀ i, exp (2*x) ≤ y i) :
    m * x ≤ log (∏ i, y i) / 2 := by
  have hp (i : Fin m) : 0 < y i := (exp_pos _).trans_le (hy i)
  rw [log_prod (fun i _ => (hp i).ne')]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => (le_log_iff_exp_le (hp i)).mpr (hy i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

/-- This linear combination loses the two logarithmic counting errors
but no multiple of the negative log-overlap t. -/
theorem layer_charge {m q E t C Y r u : ℝ} (hm : 1 ≤ m)
    (henergy : Y ≤ -(m*t) + E - C)
    (hproj : m * (-t-r) ≤ Y)
    (htype : m * (-t-r-C) ≤ m * u - q + Y) :
    q ≤ m * E + m^2 * r + m * u := by
  have hh : C ≤ E + m * r := by linarith only [henergy,hproj]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm),htype,henergy]

end Geometry
end PhasePrices

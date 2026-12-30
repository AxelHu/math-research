module

public import PriceGeo.Layers

/-! Combining all singular layers and all types at the critical scale. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry




/-- A finite table of complex overlap contributions. Rows correspond to
singular subspaces, columns to types of the letters common to all external
groups. Tables may be padded with zero rows and columns. The conditions on
a nonzero row are the target projection estimate, the local energy bounds,
a decomposition of that row and the two bounds on each conditional test. -/
def Sliced (m : ℕ) (e : Fin m → ℝ) (t q : ℝ) (r s : ℕ) : Prop :=
  ∃ L : Fin r → ℂ, exp (-t) ≤ ‖∑ i, L i‖ ∧
    ∀ i, 0 < ‖L i‖ → ∃ (y c : Fin m → ℝ) (f : Fin s → ℂ),
      (∀ k, ‖L i‖^2 ≤ y k) ∧
      (∀ k, y k * (exp (c k))^2 ≤ exp (e k - 2*t)) ∧
      ‖L i‖ ≤ exp (∑ k, c k) * ‖∑ j, f j‖ ∧
      ∀ j, 0 < ‖f j‖ → ∃ p u : ℝ, 0 < p ∧ 0 < u ∧
        ‖f j‖ = √p * u ∧ u ≤ exp (-q) ∧ p ^ m * u ^ (2*(m-1)) ≤ ∏ k, y k

variable {m r s : ℕ} {e : Fin m → ℝ} {t q : ℝ}

/-- The estimate is independent of t. -/
theorem Sliced.finite (hm : 1 ≤ m) (h : Sliced m e t q r s) :
    q ≤ m * ((∑ i, e i)/2) + (m:ℝ)^2 * log r + m * log s := by
  obtain ⟨L,hl,he⟩ := h
  obtain ⟨i,_,hi,hb⟩ := large_term _ L hl
  rw [Finset.card_univ,Fintype.card_fin] at hb
  obtain ⟨y,c,f,hp,hc,hf,ht⟩ := he i hi
  have hv : exp (-t - log r) ≤ ‖L i‖ :=
    (le_log_iff_exp_le hi).mp (by linarith)
  have hy (k) : 0 < y k := (sq_pos_of_pos hi).trans_le (hp k)
  have hp' := projected_layer y (-t - log r) (fun k => by
    rw [two_mul,exp_add,← sq]
    exact (pow_le_pow_left₀ (exp_pos _).le hv 2).trans (hp k))
  have hf' : exp (-t - log r - ∑ k, c k) ≤ ‖∑ j, f j‖ := by
    rw [exp_sub, div_le_iff₀ (exp_pos _),mul_comm]
    exact hv.trans hf
  have hu := layer_amplitude hm _ f hf' (fun j _ => ht j)
  rw [Finset.card_univ,Fintype.card_fin] at hu
  exact layer_charge (by exact_mod_cast hm) (energy_layers y c e t hy hc) hp' hu

/-- A polynomial number of entries costs o(n) on n copies. -/
theorem log_power_limit (d : ℕ) :
    Tendsto (fun n : ℕ => log ((n : ℝ)^d) / n) atTop (𝓝 0) := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (d:ℝ)
  simpa only [Function.comp_def,id_eq,log_pow,mul_div_assoc,mul_zero] using h

/-- Tensoring the circuit eliminates the logarithmic counting terms.
If at most (n+1)^a rows and (n+1)^b types occur, n^(2a) and n^(2b)
are valid padding sizes as soon as n ≥ 2. -/
theorem critical (hm : 1 ≤ m) (a b : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, Sliced m (fun i => n * e i) (n*t) (n*q)
      (n ^ a) (n ^ b)) :
    q ≤ m * ((∑ i, e i)/2) := by
  let B : ℝ := m * ((∑ i, e i)/2)
  have ht : Tendsto (fun n : ℕ => B + (m:ℝ)^2 * (log ((n:ℝ)^a) / n) +
      m * (log ((n:ℝ)^b) / n)) atTop (𝓝 B) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x := B)).add ((log_power_limit a).const_mul ((m:ℝ)^2))).add
      ((log_power_limit b).const_mul (m:ℝ))
  apply ge_of_tendsto ht
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  have hh := hn.finite hm
  rw [Nat.cast_pow,Nat.cast_pow,← Finset.mul_sum] at hh
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  apply le_of_mul_le_mul_left _ hp
  unfold B
  rw [mul_add,mul_add, mul_left_comm (n:ℝ) ((m:ℝ)^2),mul_div_cancel₀ _ hp.ne',
    mul_left_comm (n:ℝ) (m:ℝ) (log _ / _),mul_div_cancel₀ _ hp.ne']
  linarith only [hh]

end Geometry
end PhasePrices

import ObservedBands.Visible.Translate

/-! Simultaneously tune the number of integration nodes, the loss
of Fourier smallness and the budget for exceptional frequencies. -/

noncomputable section
namespace Visible
open Real Filter Topology

structure Budget (d : ℕ) (ε α β : ℝ) : Prop where
  positive : 0<β
  growth : 6*β ≤ 1
  centres : 12*β*d ≤ ε/2
  tail : 6*β*d + 2*β ≤ 2*α

theorem choose_budget (d : ℕ) {ε α : ℝ} (hε : 0<ε) (ha : 0<α) :
    ∃ β, Budget d ε α β := by
  let β := min (1/6) (min (ε/(24*((d:ℝ)+1))) (α/(6*((d:ℝ)+1))))
  have hp : 0<β := by unfold β; positivity
  have h₁ : β≤1/6 := min_le_left _ _
  have h₂ : β≤ε/(24*((d:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : β≤α/(6*((d:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₂ h₃
  exact ⟨β,hp,by linarith only [h₁],by linarith only [h₂,hp],by linarith only [h₃,hp,ha]⟩

def resolution (M β : ℝ) := ⌈(M^β)^4⌉₊

theorem resolution_bounds {M β : ℝ} (h : 2≤M^β) :
    0<resolution M β ∧ (M^β)^4 ≤ (resolution M β:ℝ) ∧ (resolution M β:ℝ)≤(M^β)^6 := by
  have hh : 0<M^β := by linarith only [h]
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,?_⟩
  apply (Nat.ceil_lt_add_one (by positivity : 0≤(M^β)^4)).le.trans
  have hw : 1≤M^β := one_le_two.trans h
  have h₄ := one_le_pow₀ hw (n:=4)
  have h₂ : 2≤(M^β)^2 := by nlinarith only [h]
  rw [show 6=4+2 from rfl,pow_add]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(M^β)^4)]

theorem rescale_pow {M : ℝ} (h : 0≤M) (x : ℝ) (k : ℕ) :
    (M^x)^k = M^((k:ℝ)*x) := by rw [mul_comm,Real.rpow_mul_natCast h]

variable {d N : ℕ} {M ε α β τ : ℝ}

theorem resolution_le (h : Budget d ε α β) (hm : 1≤M) (hN : (N:ℝ)≤(M^β)^6) :
    (N:ℝ)≤M := by
  rw [rescale_pow (zero_le_one.trans hm)] at hN
  norm_num at hN
  exact hN.trans ((Real.rpow_le_rpow_of_exponent_le hm h.growth).trans_eq (Real.rpow_one _))

theorem node_count (hm : 1≤M) (hN : (N:ℝ)≤(M^β)^6) (d : ℕ) :
    (N:ℝ)^d ≤ M^(6*β*d) := by
  have hp := zero_le_one.trans hm
  rw [Real.rpow_mul_natCast hp]
  rw [rescale_pow hp] at hN
  norm_num at hN
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN d

theorem enlarged_count (h : Budget d ε α β) (hm : 1≤M) (hN : (N:ℝ)≤(M^β)^6)
    {a : ℝ} (ha : a≤(M^2)^(ε/4)) :
    a*(N:ℝ)^d*(N:ℝ)^d ≤ M^ε := by
  have hp : 0<M := zero_lt_one.trans_le hm
  have hn := node_count hm hN d
  have h₁ := mul_le_mul ha hn (by positivity) (by positivity)
  refine (mul_le_mul h₁ hn (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_natCast_mul hp.le 2,←Real.rpow_add hp,←Real.rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hm
  push_cast
  linarith only [h.centres]

theorem tail_error (h : Budget d ε α β) (hm : 1≤M) (hN : (N:ℝ)≤(M^β)^6) :
    (N:ℝ)^d*(M^2)^(-α) ≤ ((M^β)^2)⁻¹ := by
  have hp : 0<M := zero_lt_one.trans_le hm
  refine (mul_le_mul_of_nonneg_right (node_count hm hN d) (by positivity)).trans ?_
  rw [←Real.rpow_natCast_mul hp.le 2,←Real.rpow_add hp,rescale_pow hp.le,←Real.rpow_neg hp.le]
  apply rpow_le_rpow_of_exponent_le hm
  push_cast
  linarith only [h.tail]

end Visible

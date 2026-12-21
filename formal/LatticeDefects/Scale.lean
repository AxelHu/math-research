import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Choose the exponent of the square-law error before fixing the packing
depth. The resulting depth is independent of both the scale and the orbit.
-/

noncomputable section

namespace LatticeDefects

open Filter Real
open scoped Topology

variable {B P σ γ A C : ℝ}

theorem choose_exponent (hB : 0 < B) (hP : B < P) (hs : σ < 1) :
    ∃ γ : ℝ, σ ≤ γ ∧ γ < 1 ∧ B^2 < P * B^γ := by
  have lim : Tendsto (fun x : ℝ => P * B^x) (𝓝[<] 1) (𝓝 (P * B^(1 : ℝ))) :=
    ((continuous_const.mul (Real.continuous_const_rpow hB.ne')).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have gap : B^2 < P * B^(1 : ℝ) := by
    rw [Real.rpow_one, sq]
    exact mul_lt_mul_of_pos_right hP hB
  have ev : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), σ ≤ x ∧ x < 1 ∧ B^2 < P * B^x := by
    have lo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), σ < x :=
      (eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds
    have hi : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
    filter_upwards [lo, hi, lim.eventually (eventually_gt_nhds gap)] with x hx hy hz
    exact ⟨hx.le, hy, hz⟩
  exact ev.exists

theorem fixed_generation (hB : 0 < B) (hP : 0 < P) (hA : 0 < A)
    (gap : B^2 < P * B^γ) :
    ∃ j : ℕ, C * (A / B^j)^γ ≤ P^j / (18 * (B^j)^2) := by
  have hr : 0 ≤ B^2 / (P * B^γ) := by positivity
  have hr' : B^2 / (P * B^γ) < 1 := (div_lt_one (by positivity)).mpr gap
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (18*C*A^γ)
  rw [mul_zero] at lim
  obtain ⟨j,hj⟩ := (lim.eventually (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  change 18*C*A^γ * (B^2 / (P * B^γ))^j < 1 at hj
  rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 j, pow_mul,
    ← Real.rpow_mul_natCast hB.le γ j, mul_comm γ (j : ℝ),
    Real.rpow_natCast_mul hB.le] at hj
  refine ⟨j, ?_⟩
  rw [Real.div_rpow hA.le (by positivity)]
  have pos : 0 < (B^j)^γ := by positivity
  field_simp at hj ⊢
  linarith

/-- In the actual square S = 2 M K + 1. The lower bound is normalized
by S squared and has no residual dependence on the small radius K. -/
theorem packed_fraction {X M S K : ℝ} (hx : 0 ≤ X) (hm : 0 < M)
    (hs : 0 < S) (size : S ≤ 3*M*K) :
    2 * (X / (18 * M^2)) ≤ X * (K+1)^2 / S^2 := by
  have bound : S^2 ≤ 9 * M^2 * (K+1)^2 := by
    have h : S ≤ 3*M*(K+1) := by linarith
    have b := pow_le_pow_left₀ hs.le h 2
    nlinarith
  have h := mul_le_mul_of_nonneg_left bound hx
  field_simp
  linarith

theorem absorb_square {K M N S E X d : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hs : 0 ≤ σ) (hg : 0 ≤ γ)
    (hM : 0 < M) (hK : 0 < K) (hd : 0 < d)
    (hE : 0 ≤ E) (hKN : K ≤ N) (hNS : N ≤ S)
    (hMS : M*K ≤ S) (hSN : S ≤ 3*N)
    (small : C * (A/M)^γ ≤ d)
    (estimate : 2*d ≤ C * (A*K)^σ * (E/S^2) + C * (A*K/S)^γ)
    (row : E ≤ X + S) :
    d / (C*A^σ) * N^(2-σ) ≤ X + 3*N := by
  have hN := hK.trans_le hKN
  have hS := hN.trans_le hNS
  have err : C * (A*K/S)^γ ≤ d := by
    refine le_trans ?_ small
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (by positivity) _ hg
    rw [div_le_div_iff₀ hS hM]
    nlinarith
  have main : d ≤ C * (A*K)^σ * (E/S^2) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at main
  have target : d * N^2 ≤ C * (A*N)^σ * (X + 3*N) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hNS 2) hd.le).trans
      (main.trans ?_)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hKN hA.le) hs) hC.le)
      (by linarith) hE (by positivity)
  rw [Real.mul_rpow hA.le hN.le] at target
  rw [Real.rpow_sub hN, Real.rpow_two]
  have pa : 0 < A^σ := by positivity
  have pn : 0 < N^σ := by positivity
  field_simp
  linarith

/-- The additive column is uniformly negligible for large radii.
At smaller radii the marked center itself gives a lower bound. -/
theorem drop_edge {a : ℝ} (ha : 0 < a) (hs : σ < 1) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N X : ℝ, 0 < N → 1 ≤ X →
      (M ≤ N → a * N^(2-σ) ≤ X + 3*N) → c * N^(2-σ) ≤ X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hs)).eventually (eventually_ge_atTop (6/a)))
  let L := max 1 (max T M)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨min (a/2) (L^(2-σ))⁻¹, by positivity, ?_⟩
  intro N X hN hX estimate
  by_cases h : N ≤ L
  · refine le_trans ?_ hX
    calc
      _ ≤ (L^(2-σ))⁻¹ * L^(2-σ) :=
        mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow hN.le h (by linarith))
          (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · have hlt := (lt_of_not_ge h).le
    have hTM : max T M ≤ N := (le_max_right _ _).trans hlt
    have ht : 6 / a ≤ N^(1-σ) := hT N ((le_max_left _ _).trans hTM)
    rw [div_le_iff₀ ha] at ht
    have ht' : 6*N ≤ a * N^(2-σ) := by
      rw [show (2:ℝ)-σ = (1-σ)+1 by ring, Real.rpow_add hN, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_right ht hN.le]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ N^(2-σ))).trans ?_
    linarith [estimate ((le_max_right _ _).trans hTM)]

end LatticeDefects

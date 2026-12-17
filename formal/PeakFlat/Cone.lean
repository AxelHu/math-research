import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A complex cone controlling cancellation in arbitrary finite products
of near rank-one transfers. The input norm bound may vary with each vector. -/

namespace PeakFlat
variable {I : Type*}

def cone (η : ℝ) (π : (I → ℂ) → ℂ) (z : I → ℂ) : Prop :=
  ∀ i, ‖z i - π z‖ ≤ η*‖π z‖

structure Transfer (π : (I → ℂ) → ℂ) (θ δ : ℝ)
    (M : (I → ℂ) → I → ℂ) : Prop where
  approx : ∀ (z : I → ℂ) (r : ℝ), 0 ≤ r → (∀ i, ‖z i‖ ≤ r) →
    ∀ i, ‖M z i - (θ:ℂ)*π z‖ ≤ δ*r

theorem modulus (x y : ℂ) : ‖x‖ - ‖x-y‖ ≤ ‖y‖ := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

theorem step {π : (I → ℂ) → ℂ} {θ η δ t : ℝ}
    (mean : ∀ (z : I → ℂ) (c : ℂ) (r : ℝ),
      (∀ i, ‖z i - c‖ ≤ r) → ‖π z - c‖ ≤ r)
    (he : 0 ≤ η)
    (h1 : t+δ*(1+η) ≤ θ) (h2 : 2*δ*(1+η) ≤ η*t)
    {M : (I → ℂ) → I → ℂ} (hM : Transfer π θ δ M)
    {z : I → ℂ} (hz : cone η π z) :
    cone η π (M z) ∧ t*‖π z‖ ≤ ‖π (M z)‖ := by
  have h0 := norm_nonneg (π z)
  have b (i : I) : ‖z i‖ ≤ (1+η)*‖π z‖ := by
    have hx := norm_add_le (z i-π z) (π z)
    rw [sub_add_cancel] at hx
    linarith only [hx,hz i]
  have hu := hM.approx z _ (mul_nonneg (show 0 ≤ 1+η by linarith) h0) b
  have hv := mean _ _ _ hu
  have grow : t*‖π z‖ ≤ ‖π (M z)‖ := by
    have h := modulus ((θ:ℂ)*π z) (π (M z))
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,norm_sub_rev] at h
    linarith only [h,hv,mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_right (le_abs_self θ) h0]
  refine ⟨fun i => ?_,grow⟩
  have h := norm_sub_le (M z i - (θ:ℂ)*π z) (π (M z) - (θ:ℂ)*π z)
  rw [sub_sub_sub_cancel_right] at h
  linarith only [h,hu i,hv,mul_le_mul_of_nonneg_left grow he,
    mul_le_mul_of_nonneg_right h2 h0]

theorem packing {π : (I → ℂ) → ℂ} {θ η δ t : ℝ}
    (mean : ∀ (z : I → ℂ) (c : ℂ) (r : ℝ),
      (∀ i, ‖z i - c‖ ≤ r) → ‖π z - c‖ ≤ r)
    (hone : π (fun _ => 1) = 1)
    (ht : 0 ≤ t) (he : 0 ≤ η) (he' : η ≤ 1)
    (h1 : t+δ*(1+η) ≤ θ) (h2 : 2*δ*(1+η) ≤ η*t)
    (ms : List ((I → ℂ) → I → ℂ)) (hm : ∀ M ∈ ms, Transfer π θ δ M)
    (i : I) : (1-η)*t^ms.length ≤
      ‖(ms.foldr (fun M z => M z) (fun _ => 1)) i‖ := by
  have aux : ∀ l : List ((I → ℂ) → I → ℂ), (∀ M ∈ l, Transfer π θ δ M) →
      let z := l.foldr (fun M u => M u) (fun _ => 1)
      cone η π z ∧ t^l.length ≤ ‖π z‖ := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil,List.length_nil,pow_zero,hone,norm_one,le_refl,and_true]
      intro j
      rw [hone,sub_self,norm_zero,norm_one,mul_one]
      exact he
    | cons M l ih =>
      intro h
      have hx := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
      have hy := step mean he h1 h2 (h M (by simp)) hx.1
      refine ⟨hy.1,?_⟩
      rw [List.length_cons,pow_succ',List.foldr_cons]
      exact le_trans (mul_le_mul_of_nonneg_left hx.2 ht) hy.2
  let z := ms.foldr (fun M u => M u) (fun _ => 1)
  have h := aux ms hm
  have hh : (1-η)*t^ms.length ≤ (1-η)*‖π z‖ :=
    mul_le_mul_of_nonneg_left h.2 (by linarith)
  have hu := modulus (π z) (z i)
  rw [norm_sub_rev] at hu
  change _ ≤ ‖z i‖
  have hv : ‖z i - π z‖ ≤ η*‖π z‖ := h.1 i
  linarith only [hu,hv,hh]

end PeakFlat

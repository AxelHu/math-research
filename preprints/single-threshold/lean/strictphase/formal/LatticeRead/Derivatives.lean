import LatticeRead.Secants

/-! # Right derivatives at every phase and Lipschitz corrections -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section SlopeRails

variable {C H : ℝ → ℝ} (s : Secants C H)
include s

theorem rails {x y : ℝ} (h : x < y) :
    slope exp x y / exp y * H y ≤ slope C x y ∧
    slope C x y ≤ slope exp x y / exp x * H x := by
  have hl := s.lower x (y-x) (sub_nonneg.mpr h.le)
  have hu := s.upper x (y-x) (sub_nonneg.mpr h.le)
  rw [exp_sub,add_sub_cancel] at hl hu
  rw [slope_def_field,slope_def_field]
  have ha := exp_pos x
  have hb := exp_pos y
  have hc := sub_pos.mpr h
  constructor
  · field_simp at hl ⊢
    linarith only [hl]
  · field_simp at hu ⊢
    linarith only [hu]

theorem right_derivative {x : ℝ} (hc : ContinuousWithinAt H (Ici x) x) :
    HasDerivWithinAt C (H x) (Ici x) x := by
  let l := 𝓝[Ici x \ {x}] x
  have ht : Tendsto (slope exp x) l (𝓝 (exp x)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp ((hasDerivAt_exp x).hasDerivWithinAt)
  have hp : Tendsto exp l (𝓝 (exp x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_exp.tendsto _)
  have hh : Tendsto H l (𝓝 (H x)) := hc.tendsto.mono_left
    (nhdsWithin_mono x Set.diff_subset)
  have hlo := (ht.div hp (exp_pos x).ne').mul hh
  have hhi := (ht.div_const (exp x)).mul_const (H x)
  rw [div_self (exp_pos x).ne',one_mul] at hlo hhi
  have he : ∀ᶠ y in l, x < y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lt_of_le_of_ne hy.1 (Ne.symm hy.2)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (he.mono fun _ hy ↦ (rails s hy).1) (he.mono fun _ hy ↦ (rails s hy).2)

end SlopeRails

section Width

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}
namespace Data
variable (A : Data p m h C H B)
include A

theorem limits (x : ℝ) :
    h / (exp h - 1) ≤ coefficient h C B x ∧
    coefficient h C B x ≤ h / (1 - exp (-h)) := by
  have hh := A.span
  have h₁ : 0 < exp h - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  have h₂ : 0 < 1 - exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh))
  have hu := A.inherited.upper x h hh.le
  have hl := A.inherited.lower x h hh.le
  rw [A.cap.shifted A.walk,add_sub_cancel_left] at hu hl
  rw [A.periodic x] at hl
  constructor
  · rw [div_le_iff₀ h₁,mul_comm]
    exact hu
  rw [le_div_iff₀ h₂,exp_neg,← div_self (exp_pos h).ne',← one_div,
    ← sub_div,← mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm,mul_comm h]
  exact hl

theorem derivative (x : ℝ) :
    HasDerivWithinAt (fun y ↦ limitAt h C y - y) (coefficient h C B x - 1) (Ici x) x :=
  (right_derivative A.inherited (A.right x)).sub (hasDerivWithinAt_id _ _)

end Data

end Width

section Linear

namespace Secants
variable {C H : ℝ → ℝ} {K : ℝ} (S : Secants C H) (b : ∀ x, H x ≤ K)
include S b

lemma one_step (x s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    C (x+s) - C x ≤ exp 1 * K * s := by
  have ha : exp s - 1 ≤ exp s * s := by
    have he := add_one_le_exp (-s)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    linarith only [he]
  have hh : exp s - 1 ≤ exp 1 * s :=
    ha.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) hs)
  rw [mul_right_comm (exp 1)]
  exact (S.upper _ _ hs).trans
    (mul_le_mul hh (b _) (S.pos _) (mul_nonneg (exp_pos _).le hs))

lemma linear (x s : ℝ) (hs : 0 ≤ s) :
    C (x+s) - C x ≤ exp 1 * K * s := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  induction n generalizing x s with
  | zero => exact one_step S b _ _ hs (by norm_num at hn; linarith)
  | succ n ih =>
    rcases le_or_gt s 1 with he|he
    · exact one_step S b _ _ hs he
    push_cast at hn
    have hl := ih (x+1) (s-1) (by linarith) (by linarith)
    rw [show x+1+(s-1) = x+s by ring] at hl
    linarith only [hl,one_step S b x 1 zero_le_one le_rfl]

theorem lipschitz : LipschitzWith (exp 1 * K).toNNReal C := by
  have hh {x y : ℝ} (h : x ≤ y) : dist (C x) (C y) ≤
      ((exp 1 * K).toNNReal : ℝ) * dist x y := by
    have hk := (S.pos x).trans (b x)
    rw [Real.toNNReal_of_nonneg (mul_nonneg (exp_pos _).le hk),
      dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (S.mono h)),
      dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [add_sub_cancel] using S.linear b x (y-x) (sub_nonneg.mpr h)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with h|h
  · exact hh h
  rw [dist_comm,dist_comm x]
  exact hh h

end Secants

end Linear

section ProfileLimit

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}

structure Strict (h : ℝ) (C H c k : ℝ → ℝ) : Prop where
  correction : Function.Periodic c h
  lipschitz : ∃ K, LipschitzWith K c
  periodic : Function.Periodic k h
  decay : Antitone (fun x ↦ exp (-x) * k x)
  right : ∀ x, ContinuousWithinAt k (Ici x) x
  left : ∀ x, ∃ v, Tendsto k (𝓝[<] x) (𝓝 v)
  size : ∀ x, h / (exp h - 1) ≤ k x ∧ k x ≤ h / (1-exp (-h))
  derivative : ∀ x, HasDerivWithinAt c (k x - 1) (Ici x) x
  cap : ∀ x, Tendsto (fun n : ℤ ↦ C (x+n*h) - (x+n*h)) atTop (𝓝 (c x))
  level : ∀ x, Tendsto (fun n : ℤ ↦ H (x+n*h)) atTop (𝓝 (k x))

theorem Data.outcome (A : Data p m h C H B) :
    Strict h C H (fun x ↦ limitAt h C x - x) (coefficient h C B) := by
  refine ⟨A.cap.periodic A.walk,?_,A.periodic,A.inherited.decay,A.right,?_,
    A.limits,A.derivative,?_,A.tail⟩
  · have hl := A.inherited.lipschitz (fun x ↦ (A.limits x).2)
    exact ⟨_,hl.sub LipschitzWith.id⟩
  · intro x
    have h₁ := (A.cap.monotone A.walk).tendsto_leftLim x
    have h₂ := (A.small.monotone A.walk).tendsto_leftLim x
    exact ⟨_,h₁.sub h₂⟩
  intro x
  apply ((A.cap.limit A.walk x).sub_const x).congr'
  filter_upwards with n
  rw [sample]
  ring

end ProfileLimit

end LatticeRead
end

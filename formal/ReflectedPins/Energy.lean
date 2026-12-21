import ReflectedPins.Segments

/-! A finite energy increment for simultaneous control of all rank levels. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def score (p : ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (τ : ℝ) (a l : ℕ) :=
  mean g a l + τ * ∑ i ∈ range p, (mean (f i) a l)^2

def flat (p : ℕ) (f : ℕ → ℕ → ℝ) (ζ : ℝ) (a k l : ℕ) :=
  ∀ i < p, ∀ j < k, |mean (f i) (a+j*l) l-mean (f i) a (k*l)| ≤ ζ

def wiggle (p : ℕ) (f : ℕ → ℕ → ℝ) (a k l : ℕ) :=
  ∑ i ∈ range p, ∑ j ∈ range k, (mean (f i) (a+j*l) l-mean (f i) a (k*l))^2

variable {p a k l : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {ζ τ : ℝ}

theorem variance (x : ℕ → ℝ) (a : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∑ j ∈ range k, (mean x (a+j*l) l)^2) =
      (mean x a (k*l))^2*k+
      ∑ j ∈ range k, (mean x (a+j*l) l-mean x a (k*l))^2 := by
  calc
    _ = ∑ j ∈ range k, ((2*mean x a (k*l)*mean x (a+j*l) l-(mean x a (k*l))^2)
        +(mean x (a+j*l) l-mean x a (k*l))^2) := by
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,mean_split _ _ hl hk,
        sum_const,card_range,nsmul_eq_mul]
      ring

theorem energy (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (p a : ℕ) (τ : ℝ)
    (hk : 0 < k) (hl : 0 < l) :
    (∑ j ∈ range k, score p f g τ (a+j*l) l) =
      score p f g τ a (k*l)*k+τ*wiggle p f a k l := by
  unfold score wiggle
  rw [sum_add_distrib,mean_split _ _ hl hk,←mul_sum,sum_comm]
  simp only [variance _ _ hk hl,sum_add_distrib,←sum_mul]
  ring

theorem wiggle_lt (hζ : 0 < ζ) (h : ¬flat p f ζ a k l) :
    ζ^2 < wiggle p f a k l := by
  unfold flat at h
  push Not at h
  obtain ⟨i,hi,j,hj,hw⟩ := h
  have hs := pow_lt_pow_left₀ hw hζ.le (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hs
  unfold wiggle
  exact hs.trans_le ((single_le_sum (f:=fun j => (mean (f i) (a+j*l) l-
    mean (f i) a (k*l))^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj)).trans
    (single_le_sum (f:=fun i => ∑ j ∈ range k, (mean (f i) (a+j*l) l-
      mean (f i) a (k*l))^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.mpr hi)))

theorem increment (g : ℕ → ℝ) (hζ : 0 < ζ) (hτ : 0 < τ) (hk : 0 < k)
    (hl : 0 < l) (h : ¬flat p f ζ a k l) :
    ∃ j < k, score p f g τ a (k*l)+τ*ζ^2/k < score p f g τ (a+j*l) l := by
  by_contra! he
  have hs := sum_le_sum (s:=range k) (fun j hj => he j (mem_range.mp hj))
  rw [energy _ _ _ _ _ hk hl,sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ),
    add_mul,div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hk))] at hs
  linarith only [hs,mul_lt_mul_of_pos_left (wiggle_lt hζ h) hτ]

end Shear

end ReflectedPins

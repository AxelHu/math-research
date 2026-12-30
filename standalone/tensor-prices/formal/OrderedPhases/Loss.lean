module

public import OrderedPhases.Tensor
public import OrderedPhases.Moments

@[expose] public section

/-!
# Logarithmic losses

One input is controlled by the sum of the defects of its repair words.
A terminal law gives the reverse bound for each transported word. All
estimates allow the same atom to occur repeatedly in a word.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D : Type*}

def loss (b : ℝ) := - Real.log b

def defect (q : X → Circle) (w : Word X) := chord (readWord q w)^2 / 2

def rows (w : Word X) := 2 * (w.length : ℝ)

theorem loss_nonneg {b : ℝ} (h : 0 < b) (hb : b ≤ 1) : 0 ≤ loss b :=
  neg_nonneg.mpr (Real.log_nonpos h.le hb)

theorem loss_lower {b : ℝ} (hb : 0 < b) : 1-b ≤ loss b := by
  unfold loss
  linarith [Real.log_le_sub_one_of_pos hb]

theorem loss_upper {τ b : ℝ} (ht : 0 < τ) (hb : τ ≤ b) (h : b ≤ 1) :
    τ * loss b ≤ 1-b := by
  have hp := ht.trans_le hb
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  calc
    _ ≤ b * loss b := mul_le_mul_of_nonneg_right hb (loss_nonneg hp h)
    _ ≤ b * (b⁻¹ - 1) := mul_le_mul_of_nonneg_left hl hp.le
    _ = _ := by rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one]

variable [Fintype X] [Fintype J] (L : J → X → D)
  (μ : Law X) (q : X → Circle)

theorem gap {W : X → Word X} (h : Repairs L W) :
    1 - value L μ q ≤ ∑ x, defect q (W x) := by
  let d (x : X) := readWord q (W x)
  have he (x : X) : q x * (q x * (d x)⁻¹)⁻¹ = d x := by simp [mul_comm]
  have hv : ‖mean μ d‖ ≤ value L μ q := by
    have hc := comparison L μ q (h.2 q)
    change ‖∑ x, (μ.mass x : ℂ) * ((q x * (q x * (d x)⁻¹)⁻¹ : Circle) : ℂ)‖ ≤ _ at hc
    simp only [he] at hc
    exact hc
  have ha := (Complex.re_le_norm _).trans hv
  have hb := chord_sum μ d
  have hf : ∑ x, μ.mass x * chord (d x)^2 ≤ ∑ x, chord (d x)^2 :=
    Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (mass_le μ x)
  unfold defect
  rw [← Finset.sum_div]
  change 1 - value L μ q ≤ (∑ x, chord (d x)^2) / 2
  linarith

theorem input_loss [Nonempty X] (hs : Separates L) {W : X → Word X} (h : Repairs L W)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ x, τ ≤ μ.mass x) :
    τ * loss (value L μ q) ≤ ∑ x, defect q (W x) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (loss_upper ht ((hm x).trans (atom_le L μ q hs x)) (value_le L μ q)).trans
    (gap L μ q h)

theorem terminal_loss {ν : ℝ} (hν : 0 < ν) (hm : ∀ x, ν ≤ μ.mass x)
    (h : 0 < ‖mean μ q‖) (w : Word X) :
    ν * defect q w ≤ rows w ^ 2 * loss ‖mean μ q‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (loss_lower h) (sq_nonneg (rows w)))
  unfold rows defect
  linarith [terminal μ q hν hm w]

end OrderedPhases.Power

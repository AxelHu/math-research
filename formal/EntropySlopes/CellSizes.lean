import EntropySlopes.CoverTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Size of a previous cover seen from a selected piece

The quantity compared with the line of slope s is the binary logarithm
of a projected cardinality. Its intercept includes the mass range w;
the errors depend on the loss exponent, with no additional log w term.
-/

noncomputable section

open Finset Real

namespace EntropySlopes

def scale (s C : ℝ) (n : ℕ) : ℝ := (2:ℝ)^(s*n) / C

theorem scale_pos (s : ℝ) {C : ℝ} (hC : 0 < C) (n : ℕ) : 0 < scale s C n := by
  unfold scale
  positivity

theorem log_power_two (k : ℕ) : Real.logb 2 ((2:ℝ)^k) = k := by
  rw [← Real.rpow_natCast]
  exact Real.logb_rpow (by norm_num) (by norm_num)

theorem log_range {w C : ℝ} (hw : 0 < w) (hC : 0 < C) (s : ℝ) (m : ℕ) :
    Real.logb 2 (w * scale s C m) = s*m + Real.logb 2 (w/C) := by
  rw [scale, show w * ((2:ℝ)^(s*m) / C) = 2^(s*m) * (w/C) by ring,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]

variable {α G : Type*} [AddCommGroup G] [DecidableEq G]
variable {μ : α → ℝ} {f g : α → G} {P F : Finset α} {w L : ℝ} {r : ℕ}

def logCount (P : Finset α) (g : α → G) := Real.logb 2 ((P.image g).card : ℝ)

theorem Piece.mass_pos (hp : Piece μ f L w r P) (hw : 0 < w) : 0 < mass μ P := by
  by_contra! h
  exact (not_lt_of_ge (hp.weight.trans
      (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))) hw

theorem Piece.nonempty (hp : Piece μ f L w r P) (hw : 0 < w) : P.Nonempty := by
  by_contra! h
  have hh := hp.mass_pos hw
  simp [h,mass] at hh

variable [Fintype α]

theorem Piece.relative (hp : Piece μ f L w r P) (hμ : ∀ x, 0 ≤ μ x)
    (hL : 0 ≤ L) (hf : Cap μ f L) :
    ((differences (P.image f)).card : ℝ) ≤ 2^(r+r) * (P.image f).card := by
  have hc := hf.mass hμ hL P
  refine hp.small.trans ?_
  calc
    _ ≤ 2^r * ((mass μ P*2^r)*L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.weight hL) (by positivity)
    _ = 2^(r+r) * (mass μ P * L) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem Piece.log_lower {m : ℕ} {s C : ℝ}
    (hp : Piece μ f L w r P) (hμ : ∀ x, 0 ≤ μ x)
    (hw : 0 < w) (hC : 0 < C) (hcap : Cap μ g (scale s C m)) :
    s*m + Real.logb 2 (w/C) - r ≤ logCount P g := by
  have hsc := scale_pos s hC m
  have hc : w * scale s C m ≤ 2^r * (P.image g).card := by
    apply (mul_le_mul_of_nonneg_right hp.weight hsc.le).trans
    rw [mul_comm (mass μ P), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcap.mass hμ hsc.le P) (by positivity)
  have hcard : 0 < ((P.image g).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((hp.nonempty hw).image g))
  have h := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr hc
  rw [log_range hw hC, Real.logb_mul (by positivity) hcard.ne', log_power_two] at h
  unfold logCount
  linarith

variable [DecidableEq α]

theorem Piece.log_upper {m d l : ℕ} {s C : ℝ}
    (hp : Piece μ f L w r P) (hμ : ∀ x, 0 ≤ μ x)
    (hw : 0 < w) (hC : 0 < C) (hL : 0 < L) (hf : Cap μ f L)
    (hcarry : Carries f g (2^d))
    (hF : ((F.image g).card : ℝ) ≤ 2^(r+r) * (w * scale s C m))
    (hhit : (1/2:ℝ)^(l+1) < mass μ (P ∩ F) / mass μ P) :
    logCount P g ≤ s*m + Real.logb 2 (w/C) + (d+4*r:ℕ) + (l+1:ℕ) := by
  have hsc := scale_pos s hC m
  have hm := hp.mass_pos hw
  have hl : w ≤ mass μ (P ∩ F) * 2^(l+1) * 2^r := by
    rw [one_div, inv_pow, inv_eq_one_div] at hhit
    have h := (div_lt_div_iff₀ (by positivity) hm).mp hhit
    rw [one_mul] at h
    exact hp.weight.trans (mul_le_mul_of_nonneg_right h.le (by positivity))
  have hu := hcarry.cover_transfer hμ hL.le hf P F
  rw [Nat.cast_pow, Nat.cast_ofNat] at hu
  have hx : ((P.image g).card : ℝ) ≤ 2^(d+4*r) * 2^(l+1) * (w * scale s C m) := by
    apply le_of_mul_le_mul_left _ (mul_pos hw hL)
    calc
      _ ≤ (mass μ (P ∩ F) * 2^(l+1) * 2^r * L) * (P.image g).card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hL.le) (by positivity)
      _ = (mass μ (P ∩ F) * L * (P.image g).card) * (2^(l+1)*2^r) := by ring
      _ ≤ (2^r * (w*L) * 2^d * (2^(r+r) * (w*scale s C m))) * (2^(l+1)*2^r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hu.trans
        exact mul_le_mul (mul_le_mul_of_nonneg_right hp.small (by positivity)) hF
          (by positivity) (by positivity)
      _ = _ := by
        rw [pow_add, pow_add _ d, Nat.mul_comm 4, pow_mul]
        ring
  have hcard : 0 < ((P.image g).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((hp.nonempty hw).image g))
  have h := (Real.logb_le_logb (b := 2) (by norm_num) hcard (by positivity)).mpr hx
  rw [Real.logb_mul (by positivity) (by positivity), log_range hw hC,
      Real.logb_mul (by positivity) (by positivity), log_power_two, log_power_two] at h
  unfold logCount
  linarith

end EntropySlopes

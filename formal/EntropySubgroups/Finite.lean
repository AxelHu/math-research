import EntropySubgroups.Circle.Comparison
import EntropySubgroups.Model.Character
import EntropySubgroups.Cover.Packing

/-!
# Fractional powers away from finite subgroups

The two parts of the error coefficient concern complementary regimes.
Large entropy doubling is treated by the entropy of the independent copy.
For bounded doubling a circle character supplies the comparison interval.
-/

noncomputable section
open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

/-- An explicit error coefficient in terms of doubling and subgroup separation. -/
def loss (K d : ℝ) :=
  min (exp (-(2*K))) (6 * exp (2*K + 4 - d / exp (6400*(1+K)) / 4))

theorem loss_nonneg (K d : ℝ) : 0 ≤ loss K d :=
  le_min (exp_pos _).le (by positivity)

theorem loss_le_one {K : ℝ} (hk : 0 ≤ K) (d : ℝ) : loss K d ≤ 1 :=
  (min_le_left _ _).trans (exp_le_one_iff.mpr (by linarith))

theorem loss_continuous : Continuous (fun p : ℝ × ℝ => loss p.1 p.2) := by
  unfold loss
  simp only [div_eq_mul_inv, ← exp_neg]
  fun_prop

theorem finite_packing {I B G : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)] [AddCommGroup G] {w : ∀ i, Ω i → ℝ}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (block : B → Finset I) (lam : B → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    {d : ℝ} (hsep : Separated (weight w) (Cover.Y X) d) :
    (∑ j, lam j * exp (-(2 * Cover.D w X (block j)))) ≤
      1 + loss (doubling (weight w) (Cover.Y X)) d * ((∑ j, lam j) - 1) := by
  classical
  let K := doubling (weight w) (Cover.Y X)
  let L := d / exp (6400*(1+K))
  have hk : 0 ≤ K := gain_nonneg _ _ _ _ (weight_pos hw) (weight_sum hs)
    (weight_pos hw) (weight_sum hs)
  have hf := Cover.first_packing hw hs X block lam hlam hpack
  have he : loss K d ≤ exp (-(2*K)) := min_le_left _ _
  rcases le_total (∑ j, lam j) 1 with hlt | hgt
  · exact hf.trans (add_le_add_right
      (mul_le_mul_of_nonpos_right he (sub_nonpos.mpr hlt)) _)
  rcases le_total (exp (-(2*K))) (6*exp (2*K+4-L/4)) with ha | ha
  · have heq : loss K d = exp (-(2*K)) := min_eq_left ha
    rw [heq]
    exact hf
  have hl : 1 ≤ L := by
    by_contra! hn
    have hz : 1 ≤ exp (2*K+4-L/4) := one_le_exp_iff.mpr (by linarith only [hk, hn])
    linarith only [ha, hz, show exp (-(2*K)) ≤ 1 from exp_le_one_iff.mpr (by linarith)]
  have hs' : Separated (weight w) (Cover.Y X) (exp (6400*(1+K))*L) := by
    rwa [show exp (6400*(1+K))*L = d from mul_div_cancel₀ _ (exp_pos _).ne']
  obtain ⟨χ, A, hp, hd, hm⟩ := Model.exists_concentrated_character _ _
    (weight_pos hw) (weight_sum hs) hl hs'
  have heq : loss K d = 6 * exp (2*K+4-L/4) := min_eq_right ha
  rw [heq]
  exact Circle.character_packing hw hs X block hlam hpack hgt
    (zero_le_one.trans hl) χ A hp hd hm

end EntropySubgroups

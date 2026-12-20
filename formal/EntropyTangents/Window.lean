import EntropyTangents.Martingale
import EntropyTangents.Characters
import EntropyTangents.Drift

/-! Residue-class decomposition for the full rectangular window, and
its L² bound in the finite suffix model. -/

noncomputable section

namespace EntropyTangents

open Finset
open scoped InnerProductSpace ComplexConjugate

variable {p q ℓ h d J : ℕ} {ζ : ℂ}

def spectrum (p q h d J : ℕ) (ζ : ℂ) (z : ℕ → ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ range d, ∑ j ∈ range J, z i j * (ζ ^ freq p q h i j)^r

namespace Window

variable (w : Window p q ℓ h d)
include w

theorem modulus_pos : 0 < p ^ depth q d :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) w.pmin) _

theorem center (hr : IsPrimitiveRoot ζ (p ^ depth q d))
    (z : ℕ → ℕ → ℂ) (J : ℕ) :
    ∑ r ∈ range (p ^ depth q d), spectrum p q h d J ζ z r = 0 := by
  unfold spectrum
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← mul_sum, root_mean hr (w.nonzero (mem_range.mp hi) j), mul_zero]

theorem split_rows (hr : IsPrimitiveRoot ζ (p ^ depth q d)) (hζ : ‖ζ‖ = 1)
    (z : ℕ → ℕ → ℂ) (J : ℕ) :
    (∑ r ∈ range (p ^ depth q d), ‖spectrum p q h d J ζ z r‖^2) =
    ∑ i ∈ range d, ∑ r ∈ range (p ^ depth q d),
      ‖∑ j ∈ range J, z i j * (ζ ^ freq p q h i j)^r‖^2 := by
  let s := range d ×ˢ range J
  let f (k : ℕ × ℕ) := freq p q h k.1 k.2
  let v (k : ℕ × ℕ) := z k.1 k.2
  have hg := gram w.modulus_pos hr hζ s f v
  apply Complex.ofReal_injective
  calc
    _ = ((∑ r ∈ range (p ^ depth q d),
        ‖∑ k ∈ s, v k * (ζ^(f k))^r‖^2 : ℝ) : ℂ) := by
      simp only [s, v, f, spectrum, sum_product]
    _ = _ := by
      rw [hg, Complex.ofReal_sum]
      unfold s
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [gram w.modulus_pos hr hζ (range J) (fun j => freq p q h i j) (z i)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [sum_filter, sum_product, sum_eq_single_of_mem i hi, sum_filter]
      · intro i' hi' hne
        refine sum_eq_zero fun j' _ => if_neg ?_
        exact fun he => hne (w.same_row (mem_range.mp hi') (mem_range.mp hi)
          (j := j') (j' := j) he)

theorem second_moment (hr : IsPrimitiveRoot ζ (p ^ depth q d))
    (hζ : ‖ζ‖ = 1) (z : ℕ → ℕ → ℂ) (J : ℕ) :
    (∑ r ∈ range (p ^ depth q d), ‖spectrum p q h d J ζ z r‖^2) =
    (p ^ depth q d : ℕ) * ∑ i ∈ range d, ∑ a ∈ range (p ^ depth q d),
      ‖∑ j ∈ range J with freq p q h i j % p ^ depth q d = a, z i j‖^2 := by
  rw [w.split_rows hr hζ z J, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact residue_parseval w.modulus_pos hr hζ (range J) (freq p q h i) (z i)

omit w in
private theorem coord_sum {Ω : Type*} [Fintype Ω] (s : Finset ℕ)
    (g : ℕ → EuclideanSpace ℂ Ω) (x : Ω) :
    (∑ j ∈ s, g j).ofLp x = ∑ j ∈ s, (g j).ofLp x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj, sum_insert hj, PiLp.add_apply, ih]

/-- The left side sums the squared pointwise spectra over all inverse
branches and all outcomes. The coordinates may absorb the square roots
of the word probabilities. -/
theorem block_bound {Ω : Type*} [Fintype Ω]
    (hr : IsPrimitiveRoot ζ (p ^ depth q d)) (hζ : ‖ζ‖ = 1)
    (z m : ℕ → ℕ → EuclideanSpace ℂ Ω) {D : ℝ}
    (ho : ∀ i ∈ range d, ∀ j ∈ range J, ∀ k ∈ range J, j ≠ k →
      ⟪z i j - m i j, z i k - m i k⟫_ℂ = 0)
    (hv : ∀ i ∈ range d, ∀ j ∈ range J, ‖z i j - m i j‖^2 ≤ 1)
    (hd : ∀ i ∈ range d, ∑ j ∈ range J, ‖m i j‖^2 ≤ 4*D) :
    (∑ x : Ω, ∑ r ∈ range (p ^ depth q d),
      ‖spectrum p q h d J ζ (fun i j => (z i j).ofLp x) r‖^2) ≤
    (p ^ depth q d : ℕ) * ((d:ℝ) *
      (2*(J:ℝ) + 8*((J / d + 1 : ℕ) : ℝ)*D)) := by
  simp_rw [w.second_moment hr hζ]
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hrw (i : ℕ) (hi : i ∈ range d) :=
    w.row_moment (mem_range.mp hi) (z i) (m i) (ho i hi) (hv i hi) (hd i hi)
  have ht := sum_le_sum hrw
  rw [sum_const, card_range, nsmul_eq_mul] at ht
  refine Eq.trans_le ?_ ht
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun x _ => by rw [coord_sum]

end Window

end EntropyTangents

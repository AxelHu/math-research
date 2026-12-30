module
public import CommutingLifts.FusionCharactersHeights

/-!
# The graph heights recover the interlacing chain and the actual corrections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Heights

variable {n : ℕ} {α β ν : Row} (p : Heights n α β ν)

def value (i a : ℕ) := mass (p.l i) (p.l (i+1)) a
def cell (a i : ℕ) := p.l (i+1) a - p.l i a

theorem cell_sum (a k : ℕ) : (∑ i ∈ range k, p.cell a i) = p.l k a := by
  induction k with
  | zero => simp [p.start]
  | succ k ih =>
    rw [sum_range_succ, ih, cell]
    omega

theorem content (a : ℕ) : (∑ i ∈ range n, p.cell a i) = ν a := by
  rw [cell_sum, p.finish n le_rfl]

theorem actual_corr (a i : ℕ) :
    corr (p.l i) (p.l (i+1)) (a+1) =
      max ((∑ j ∈ range (i+1), p.cell (a+1) j) - ∑ j ∈ range i, p.cell a j) 0 := by
  rw [cell_sum, cell_sum]
  rfl

theorem interlace (i a : ℕ) (hi : i < n) :
    p.value i (a+1) ≥ p.value i a ∧ p.value i a ≥ p.value (i+1) (a+1) := by
  have h := fits_nonneg (p.vertical i hi a)
  have b := corr_pos (p.l i) (p.l (i+1)) a
  have b' := corr_pos (p.l i) (p.l (i+1)) (a+1)
  constructor
  · unfold value
    rw [mass_succ]
    omega
  · by_cases hj : i+1 < n
    · have h' := fits_nonneg (p.cross i hj a)
      have b'' := corr_pos (p.l (i+1)) (p.l (i+2)) (a+1)
      unfold value
      rw [show i+1+1 = i+2 by rfl]
      omega
    · rw [show i+1 = n by omega]
      have he : p.value n (a+1) = 0 := by
        simp [value, mass, p.finish n le_rfl, p.finish (n+1) (by omega)]
      rw [he]
      change 0 ≤ mass (p.mix.l i) (p.mix.l (i+1)) a
      rw [mass_add _ (p.mix.u i)]
      have ba := (p.mix.steps i hi).1.pos_mass a
      have bb := (p.mix.steps i hi).2.pos_mass a
      omega

theorem rooted (i a : ℕ) (hi : i < n) :
    Fits (p.value i a - corr (p.l i) (p.l (i+1)) a) (p.x i a) := by
  induction a with
  | zero =>
    simp [Fits, value, corr, before, mass, (p.parity i hi).1]
  | succ a ih =>
    have v := p.vertical i hi a
    have b := corr_pos (p.l i) (p.l (i+1)) a
    unfold value at ih ⊢
    rw [mass_succ]
    unfold Fits at ih v ⊢
    omega

end Heights

end FusionCharacters

end
end CommutingLifts

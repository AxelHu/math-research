import CutOverlaps.GroupGainTable
import CutOverlaps.GroupGainStep
import CutOverlaps.GroupGainTriangle

/-! Keep one old visible label, use two independent copies of the hidden
draw under that label. This diagonal choice makes the two terms of the
coupled bound average to exactly twice the fair-bit information gain. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain

universe u
variable {X B : Type u} {A : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  (μ : Measure X) [IsProbabilityMeasure μ] (P : Measure A) [IsProbabilityMeasure P]
  (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

def entry (L : ℕ) (Z : A → Bool → B → ℝ) (s : A × Bool) (b : B) : ℤ :=
  bin L (Z s.1 s.2 b)

theorem average_triangle (x : X → ℤ) (v : A → B → ℤ) :
    cost (μ.prod μ) (gap x x) + (∫ t, cost Q (v t) ∂P) ≤
      2 * ∫ t, joined μ Q x (v t) ∂P := by
  have h : ∀ t, cost (μ.prod μ) (gap x x) + cost Q (v t) ≤ 2 * joined μ Q x (v t) :=
    fun t => (triangle μ μ Q x x (v t)).trans_eq (two_mul _).symm
  have r := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  simpa only [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ,one_smul,integral_const_mul] using r

theorem average_step (Z : A → Bool → B → ℝ)
    (inc : ∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (x : X → ℤ) :
    c * ((1-δ)*L - cost (μ.prod μ) (gap x x)) ≤
      2 * ((∫ s, joined μ Q x (entry L Z s) ∂(P.prod coin)) - cost μ x) + 1 := by
  let J (a : A) (i : Bool) := joined μ Q x (entry L Z (a,i))
  have h (a : A) : c * ((1-δ)*L - cost (μ.prod μ) (gap x x)) ≤
      2 * ((∫ i, J a i ∂coin) - cost μ x) + 1 := by
    have b := coupled_increment μ μ Q (L := L) (δ := δ) (c := c)
      (a := Z a false) (b := Z a true) (inc a) hd hc x x
    convert b using 1
    rw [coin_mean]
    change 2 * ((J a false + J a true) / 2 - cost μ x) + 1 =
      (J a false - cost μ x) + (J a true - cost μ x) + 1
    ring
  have r := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  rw [integral_prod _ Integrable.of_finite]
  simpa only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] using r

end CutOverlaps.GroupGain

import AnalyticOverlaps.SlotGuards

/-! The conditional law on a coarse cell. Even a cell of very small
probability gets a lower entropy bound from a single missing atom. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {A C Y : Type*} [Fintype A] {p : A → ℝ}

/-- Entropy in bits of the fine label under the law conditioned on the
coarse cell of x. Only realized labels are used. -/
def classEntropy (p : A → ℝ) (b : A → Y) (c : A → C) (x : A) : ℝ :=
  (∑ y ∈ cell c x, p y * surprise p b c y) / (mass p c x * log 2)

lemma class_law (hp : ∀ a, 0 < p a) (c : A → C) (x : A) :
    mass (fun y => p y / mass p c y) c x = 1 := by
  calc
    _ = ∑ y ∈ cell c x, p y / mass p c x := by
      refine sum_congr rfl fun y hy => ?_
      dsimp only
      rw [mass_same (mem_cell.mp hy)]
    _ = 1 := by
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ (mass_pos hp c x).ne'

theorem average_classEntropy (hp : ∀ a, 0 < p a) (b : A → Y) (c : A → C) :
    ∑ x, p x * classEntropy p b c x = entropy p b c := by
  let u := fun y => p y * surprise p b c y
  let w := fun y => p y / mass p c y
  have hw (x : A) : mass w c x = 1 := class_law hp c x
  calc
    _ = (∑ x, w x * mass u c x) * (log 2)⁻¹ := by
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      change p x * (mass u c x / (mass p c x * log 2)) =
        p x / mass p c x * mass u c x * (log 2)⁻¹
      rw [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [exchange_mass]
      simp only [hw, mul_one, entropy, div_eq_mul_inv, u]

theorem nontrivial_class (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    {μ₀ : ℝ} (hμ : 0 ≤ μ₀) (hmin : ∀ a, μ₀ ≤ p a)
    {b : A → Y} {c : A → C} {x : A} (hx : Ambiguous b c x) :
    μ₀ ≤ classEntropy p b c x := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [classEntropy, le_div_iff₀ (mul_pos (mass_pos hp c x) h2)]
  calc
    _ ≤ μ₀ * mass p c x := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hμ (mass_pos hp c x).le) h2'
    _ ≤ _ := by
      rw [mass, mul_sum]
      refine sum_le_sum fun y hy => ?_
      rw [mul_comm μ₀]
      apply mul_le_mul_of_nonneg_left _ (hp y).le
      have ha := hx.transfer (mem_cell.mp hy)
      simpa only [hit, if_pos ha, one_mul] using ambiguity_price hp hp1 hmin b c y

/-- The lower bound in the paper for an actual nontrivial coarse word
class, with no separation condition inside the fine classes. -/
theorem word_class_price {Λ : Type*} [Fintype Λ] [Nonempty Λ] {n : ℕ}
    {w : Λ → ℝ} (hw : ∀ a, 0 < w a) (hw1 : ∑ a, w a = 1)
    {b : Row Λ n → Y} {c : Row Λ n → C} {x : Row Λ n} (hx : Ambiguous b c x) :
    (leastMass w)^n ≤ classEntropy (wordLaw w n) b c x := by
  have hμ := leastMass_pos hw
  exact nontrivial_class (wordLaw_pos hw n) (wordLaw_total hw1 n) (pow_pos hμ n).le
    (wordLaw_min hμ.le (leastMass_le w) n) hx

end AnalyticOverlaps.Slot

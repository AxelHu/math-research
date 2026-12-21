import KleinCorrelations.Averaging
import KleinCorrelations.Result

/-! # Closed form at the law proportional to the circuit multiplicities -/

noncomputable section

open Real

namespace KleinCorrelations

variable {X : Type*} [Fintype X]

def total (m : X → ℕ) : ℕ := ∑ x, m x

def law (m : X → ℕ) (x : X) : ℝ := (m x : ℝ) / total m

theorem total_pos {m : X → ℕ} (h : ∃ x, 0 < m x) : 0 < total m := by
  obtain ⟨x, hx⟩ := h
  exact hx.trans_le (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x))

theorem law_sum {m : X → ℕ} (h : ∃ x, 0 < m x) : ∑ x, law m x = 1 := by
  have ht : (total m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (total_pos h).ne'
  unfold law
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_self ht

lemma occurrence_bound {m : X → ℕ} (h : ∃ x, 0 < m x) (d : X → ℝ)
    (hd : d ∈ admissible m) : penalty (π / total m) ≤ cost (law m) d := by
  let Y := Σ x, Fin (m x)
  have hcard : Fintype.card Y = total m := by simp [Y, Fintype.card_sigma, total]
  have ht := total_pos h
  have ht' : 0 < (total m : ℝ) := by exact_mod_cast ht
  letI : Nonempty Y := Fintype.card_pos_iff.mp (hcard.symm ▸ ht)
  have hb : (∑ p : Y, d p.1) = π := by
    rw [Fintype.sum_sigma]
    simpa [budget] using hd.2
  have hi := equal_angle (fun p : Y => d p.1) (fun p => hd.1 p.1) hb
  rw [hcard, Fintype.sum_sigma] at hi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
  unfold cost law
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, le_div_iff₀ ht', mul_comm]
  exact hi

theorem least_proportional {m : X → ℕ} (h : ∃ x, 0 < m x) :
    IsLeast (cost (law m) '' admissible m) (penalty (π / total m)) := by
  have ht : (1 : ℝ) ≤ total m := by exact_mod_cast total_pos h
  have ht' : 0 < (total m : ℝ) := by linarith
  let a : ℝ := π / total m
  have ha : a ∈ Set.Icc (0 : ℝ) π :=
    ⟨div_nonneg pi_pos.le ht'.le, div_le_self pi_pos.le ht⟩
  refine ⟨⟨fun _ => a, ⟨fun _ => ha, ?_⟩, ?_⟩, ?_⟩
  · unfold budget
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_div_cancel₀ _ ht'.ne'
  · unfold cost
    rw [← Finset.sum_mul, law_sum h, one_mul]
  · rintro y ⟨d, hd, rfl⟩
    exact occurrence_bound h d hd

universe u
variable {J Q : Type*} [DecidableEq X] [Fintype J] [DecidableEq J]
    [Nonempty J] [DecidableEq Q]

/-- The length formula for any odd primitive line with an exact word. -/
theorem proportional_value (L : J → X → Q) (b r : X → ℤ) (line : KernelLine L r)
    (w : List X) (word : ExactWord L r w) (odd : Odd (∑ x, r x * b x)) :
    Optimal.{u} L b (law (fun x => (r x).natAbs))
      (sin (π / (2 * (total (fun x => (r x).natAbs) : ℝ))) ^ 2) := by
  let m := fun x => (r x).natAbs
  have hμ : ∀ x, 0 ≤ law m x := fun x =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨v, hv, hopt⟩ := exact_value.{u} L b r (law m) hμ line w word odd
  have he := hv.unique (least_proportional line.nonzero)
  rw [he, penalty, div_div, mul_comm _ (2 : ℝ)] at hopt
  exact hopt

end KleinCorrelations

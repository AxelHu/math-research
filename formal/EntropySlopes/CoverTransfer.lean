import EntropySlopes.Grid

/-!
# The coarse size of a piece with a small difference set

One choice of a coarse cell for a point on the right and the difference
of the two fine labels leaves at most C choices on the left. Counting
in both orders removes any lower-mass assumption on the occupied cells.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [AddCommGroup G] [DecidableEq G]
variable {f g : α → G} {P : Finset α} {C : ℕ}

theorem Carries.fiber_bound (hc : Carries f g C) (P : Finset α) (y : G) :
    (P.image g).card * ((P.filter fun x => g x = y).image f).card ≤
      (differences (P.image f)).card * C := by
  obtain ⟨R,hr,hm⟩ := hc y
  let D := differences (P.image f)
  let A := (P.filter fun x => g x = y).image f
  have h (u : G) (hu : u ∈ P.image g) :
      A.card ≤ (D.filter fun z => u ∈ R z).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    apply card_le_card_of_injOn (fun z => f a - z)
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      obtain ⟨hb',hby⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_differences.mpr
        ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb',rfl⟩,hm a b hby⟩
    · intro i _ j _ he
      exact sub_right_inj.mp he
  have hsum := sum_le_sum h
  simp only [sum_const, smul_eq_mul, card_filter] at hsum
  rw [sum_comm] at hsum
  apply hsum.trans
  calc
    _ ≤ ∑ _ ∈ D, C := by
      apply sum_le_sum
      intro z _
      rw [← card_filter]
      exact (card_le_card (show (P.image g).filter (fun u => u ∈ R z) ⊆ R z from
        fun _ h => (mem_filter.mp h).2)).trans (hr z)
    _ = _ := by simp [D]

variable [Fintype α] {μ : α → ℝ} {L : ℝ}

omit [AddCommGroup G] in
theorem Cap.mass (hf : Cap μ f L) (hμ : ∀ x, 0 ≤ μ x) (hL : 0 ≤ L)
    (P : Finset α) : mass μ P * L ≤ (P.image f).card := by
  have h := Graph.mass_to_count (hf.restrict hμ hL P) (P.image f)
  rw [← mass_preimage, filter_true_of_mem (fun x hx => mem_image_of_mem f hx)] at h
  exact h

variable [DecidableEq α]

theorem Carries.cover_transfer (hc : Carries f g C)
    (hμ : ∀ x, 0 ≤ μ x) (hL : 0 ≤ L) (hf : Cap μ f L) (P F : Finset α) :
    mass μ (P ∩ F) * L * (P.image g).card ≤
      (differences (P.image f)).card * (C : ℝ) * (F.image g).card := by
  have hi : P ∩ F ⊆ P.filter (fun a => g a ∈ F.image g) := by
    intro x hx
    obtain ⟨hp,hF⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hp,mem_image_of_mem g hF⟩
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mass_mono hμ hi) hL) (by positivity)).trans
  rw [mass_preimage, mass, sum_mul, sum_mul]
  calc
    _ ≤ ∑ _ ∈ F.image g, (differences (P.image f)).card * (C : ℝ) := by
      apply sum_le_sum
      intro y _
      apply (mul_le_mul_of_nonneg_right
        (hf.mass hμ hL (P.filter fun x => g x = y)) (by positivity : 0 ≤ ((P.image g).card : ℝ))).trans
      rw [mul_comm]
      exact_mod_cast hc.fiber_bound P y
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end EntropySlopes

import WeightedSpectrum.AffinePath

/-! Nonnegative paths produce integral numerators even when the order
of the positive and negative steps is unknown. For a balanced path,
the endpoint belongs to a grid depending only on the number of pairs. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Letter Finset
open scoped Classical

namespace System
variable (S : System)

theorem walk_formula {w : Word} {k : ℕ} (p : Walk w k) :
    ∃ u : ℕ, ∀ x : ℝ,
      S.act w x = ((S.a : ℝ)^k * x + u) / (S.b : ℝ)^(highs w) := by
  have ha := S.a_real.ne'
  have hb := S.b_real.ne'
  induction p with
  | nil => exact ⟨0, fun x => by simp⟩
  | @rise w k _ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨S.a^k * j + S.b * u, fun x => ?_⟩
    rw [act_append, hu]
    simp only [act_cons, act_nil, letter, highs_append, highs, zero_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
    ring
  | @fall w k _ i ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨S.a^k * i + u, fun x => ?_⟩
    rw [act_append, hu]
    simp only [act_cons, act_nil, letter, highs_append, highs, add_zero, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
    ring

theorem dyck_formula {w : Word} (p : Dyck w) (hw : S.Valid w) :
    ∃ u : ℕ, u < 2 * S.b ^ highs w ∧
      ∀ x : ℝ, S.act w x = (x + u) / (S.b : ℝ)^highs w := by
  obtain ⟨u, hu⟩ := S.walk_formula p
  simp only [pow_zero, one_mul] at hu
  refine ⟨u, ?_, hu⟩
  have he := (S.act_range hw (show (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 from
    ⟨by norm_num, le_rfl⟩)).2
  rw [hu] at he
  have h := (div_le_iff₀ (pow_pos S.b_real _)).mp he
  have ht : (u : ℝ) < 2 * (S.b : ℝ)^highs w := by linarith only [h]
  exact_mod_cast ht

/-- The empty path has exactly one possible endpoint. -/
def multiplicity (m : ℕ) : ℕ :=
  if m = 0 then 1 else 2 * S.b ^ m

def grid (m : ℕ) : Finset ℝ :=
  (Finset.range (S.multiplicity m)).image fun u : ℕ => (u : ℝ) / (S.b : ℝ)^m

theorem grid_card (m : ℕ) : (S.grid m).card ≤ S.multiplicity m :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem dyck_grid {w : Word} (p : Dyck w) (hw : S.Valid w) :
    S.act w 0 ∈ S.grid (highs w) := by
  by_cases hm : highs w = 0
  · have hc := p.counts
    have hl := counts_length w
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, grid, multiplicity]
  obtain ⟨u, hu, he⟩ := S.dyck_formula p hw
  exact mem_image.mpr ⟨u, mem_range.mpr (by simpa [multiplicity, hm] using hu),
    by simp [he]⟩

end System
end WeightedSpectrum.Affine

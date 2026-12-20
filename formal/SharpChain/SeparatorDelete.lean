import SharpChain.SeparatorChain
import SharpChain.Optimal

/-! Row bounds at a finite optimizer, using only its one-point deletions. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V S : Finset α}
    {w : α → ℝ} {x : α} {M : ℝ}

theorem chainConflict_erase (S : Finset α) (w : α → ℝ) (x : α) :
    chainConflict (S.erase x) w x = chainConflict S w x := by
  by_cases hx : x ∈ S
  · rw [← sum_miss, ← sum_miss]
    have he := Finset.add_sum_erase S (miss w x) hx
    simpa [miss] using he
  rw [Finset.erase_eq_of_notMem hx]

theorem crossMass_erase (hx : x ∈ S) (w : α → ℝ) :
    crossMass S S w = crossMass (S.erase x) (S.erase x) w +
      2 * w x * chainConflict S w x := by
  have split (T : Finset α) :
      crossMass S T w = w x * chainConflict T w x + crossMass (S.erase x) T w := by
    rw [crossMass_conflict, crossMass_conflict]
    exact (Finset.add_sum_erase S (fun y => w y * chainConflict T w y) hx).symm
  rw [split S, crossMass_comm (S.erase x) S, split (S.erase x), chainConflict_erase]
  ring

omit [PartialOrder α] in
theorem outside_erase {T : Finset α} (hx : x ∈ S) (hs : T ⊆ S.erase x)
    (w : α → ℝ) :
    ∑ y ∈ S \ T, w y = w x + ∑ y ∈ S.erase x \ T, w y := by
  have hn : x ∉ T := fun h => (Finset.notMem_erase x S) (hs h)
  have he : S \ T = insert x (S.erase x \ T) := by
    ext y
    by_cases hy : y = x
    · subst y
      simp [hx, hn]
    · simp [hy]
  rw [he, Finset.sum_insert (by simp)]

private theorem strict_row {a b p m : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hp : 0 ≤ p) (he : p + 2*a*b = M) (hm : M ≤ a + m)
    (hc : m^2 ≤ M*p) : b < 1 := by
  by_contra! hb
  have hi : p ≤ M - 2*a := by nlinarith only [he, ha, hb]
  have hv : (M-a)^2 ≤ m^2 := by
    have h1 : 0 ≤ M-a := by linarith only [hp, hi, ha]
    exact pow_le_pow_left₀ h1 (by linarith only [hm]) _
  have hh := mul_le_mul_of_nonneg_left hi hM.le
  nlinarith only [hh, hv, hc, sq_pos_of_pos ha]

/-- Having the normalized coefficient M on each one-point deletion
is sufficient. The competitor chain need not be optimal there. -/
def DeletionBound (S : Finset α) (w : α → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ S, 0 < w x → ∃ T ⊆ S.erase x, LinearSet T ∧
    (∑ y ∈ S.erase x \ T, w y)^2 ≤ M * crossMass (S.erase x) (S.erase x) w

theorem Heaviest.row_lt_one (hK : Heaviest K V w)
    (hM : 0 < M) (hm : ∑ y ∈ V, w y = M) (hp : crossMass (K ∪ V) (K ∪ V) w = M)
    (hw : ∀ y ∈ K ∪ V, 0 ≤ w y) (hd : DeletionBound (K ∪ V) w M)
    (hx : x ∈ K ∪ V) (ha : 0 < w x) :
    chainConflict (K ∪ V) w x < 1 := by
  obtain ⟨T, hs, hc, hb⟩ := hd _ hx ha
  have hu := hK.least_outside (hs.trans (Finset.erase_subset _ _)) hc
  rw [hm, outside_erase hx hs] at hu
  have hw' : ∀ y ∈ (K ∪ V).erase x, 0 ≤ w y :=
    fun y hy => hw y (Finset.mem_erase.mp hy).2
  exact strict_row hM ha (crossMass_nonneg hw' hw') ((crossMass_erase hx w).symm.trans hp) hu hb

end SharpChain

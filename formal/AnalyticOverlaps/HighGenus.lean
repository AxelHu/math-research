import AnalyticOverlaps.Region
import AnalyticOverlaps.ThreeFibers

/-! A family containing the regular pairs from the given region has a
component of genus at least two at every sufficiently late iterate. -/

noncomputable section
namespace AnalyticOverlaps.Sheets

open Function Finset
variable {X : Type*} {D : BranchData X} (B : Region D) {n : ℕ}
variable {J : Type*} [Fintype J] (Z : Sheets D n J)

/-- Every distinct regular pair in the region is represented. -/
def Visible : Prop :=
  ∀ y, D.Regular n y → ∀ x ∈ B.inside n y, ∀ u ∈ B.inside n y,
    x ≠ u → 0 < ∑ i, Z.branches i x u

theorem degree_lower (hsurj : Surjective D.f) (h : Z.Visible B) :
    2^n ≤ Z.degree+1 := by
  classical
  obtain ⟨y, hy, hr⟩ := B.regular_exists n
  have hc := B.count hsurj n hy hr
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (pow_pos (by decide : (0 : ℕ) < 2) n) hc)
  have hx' := (B.mem_inside.mp hx).1
  have hsub : (B.inside n y).erase x ⊆ D.fiber n (D.f^[n] x) := by
    intro u hu
    rw [D.mem_fiber, hx']
    exact (B.mem_inside.mp (mem_erase.mp hu).2).1
  have he : ((B.inside n y).erase x).card ≤ Z.degree := by
    rw [← Z.row x]
    calc
      _ = ∑ _ ∈ (B.inside n y).erase x, (1 : ℕ) := by simp
      _ ≤ ∑ u ∈ (B.inside n y).erase x,
          (∑ i, Z.branches i x u) * first D n x u := by
            apply sum_le_sum
            intro u hu
            obtain ⟨hne, hum⟩ := mem_erase.mp hu
            have hu' := (B.mem_inside.mp hum).1
            have hf : first D n x u = 1 := by simp [first, hr x hx', hr u hu']
            rw [hf, mul_one]
            exact h y hr x hx u hum hne.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [card_erase_of_mem hx] at he
  omega

/-- No transitivity of the off-diagonal relation, simplicity of critical
points, or bound on the number of components is required. -/
theorem eventual_high_genus (B : Region D) (hsurj : Surjective D.f)
    {c : X} (hc : 1 < D.e c) (hinj : Injective (fun j : ℕ => D.f^[j] c)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {J : Type*} [Fintype J] (Z : Sheets D n J),
      Z.Visible B → ∃ i, 2 ≤ Z.genus i := by
  obtain ⟨M, C, h⟩ := large_degree D hsurj hc hinj
  refine ⟨M+C+2, ?_⟩
  intro n hn J inst Z hv
  apply h n (by omega) Z
  have hk := Z.degree_lower B hsurj hv
  have hs : n < 2^n := Nat.lt_two_pow_self
  omega

end AnalyticOverlaps.Sheets

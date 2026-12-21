import EntropySlopes.Layers

/-!
# Summed endpoint energy with an arbitrary finite horizon

The same estimates will subsequently be applied to the law of the
fine cube of a point in a bounded region. The constants do not depend
on the size of the population or on the final resolution.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {d B N : ℕ} {μ : α → ℝ} {s δ C : ℝ}

theorem HasNoiseData.energy_sum (ha : HasNoiseData d B) {X : α → Fin d → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hC : 0 < C)
    (hcap : ∀ i ≤ N, Cap μ (dyad X i) (scale s C i))
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    δ * (∑ i ∈ range (N+1), cellEnergy μ (dyad X i) (scale s C i) univ) ≤
      1332 * mass μ univ ^ 3 * (budget d (B + 9000))^2 := by
  have hm := mass_nonneg hμ univ
  have hr : 0 ≤ 888 * mass μ univ * (budget d (B+9000))^2 := by positivity
  have hu (i : ℕ) (hi : i ∈ range (N+1)) :
      cellEnergy μ (dyad X i) (scale s C i) univ ≤ mass μ univ ^ 3 :=
    cellEnergy_le hμ (scale_pos s hC i).le (hcap i (Nat.le_of_lt_succ (mem_range.mp hi))) _
  have hn (i : ℕ) (_ : i ∈ range (N+1)) :
      0 ≤ cellEnergy μ (dyad X i) (scale s C i) univ :=
    mul_nonneg (energy_nonneg _ _) (scale_pos s hC i).le
  have hw (p : ℝ) (hp : 0 < p) (U : Finset ℕ) (hU : U ⊆ range (N+1))
      (hE : ∀ i ∈ U, p^3 ≤ cellEnergy μ (dyad X i) (scale s C i) univ) :=
    large_levels hμ hp hC hcap (fun _ _ h => dyad_carries X h)
      (ha.profile X) hδ hd hg U (fun i hi => Nat.le_of_lt_succ (mem_range.mp (hU hi))) hE
  exact (sum_of_weak_third hm hr hu hn hw).trans_eq (by ring)

end EntropySlopes

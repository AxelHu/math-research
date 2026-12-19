import CoordinateLaws.OrderCount
import CoordinateLaws.OrderStrict

/-! The complete finite certificate for a nonconstant marginal. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem loss_zero {c : ι → ℕ} (hc : ∀ i, 0 < c i) : loss c 0 = 0 := by
  obtain ⟨d, hd, hs, he⟩ := threshold_zero hc
  have hmax : Maximizes 0 c d := by
    refine ⟨⟨hs, hd⟩, ?_⟩
    intro e h
    exact ((extract hc le_rfl).1 e h.2 h.1).trans_eq he.symm
  rw [loss_at_max hmax, gap, he, sub_self]

theorem loss_one {c : ι → ℕ} (hc : ∀ i, 0 < c i) : loss c 1 = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hmax : Maximizes 1 c c := by
    refine ⟨⟨fun _ => le_rfl, mass_pos (hc i)⟩, ?_⟩
    intro e h
    exact ((extract hc zero_le_one).1 e h.2 h.1).trans_eq (threshold_one hc).symm
  rw [loss_at_max hmax, gap, threshold_one hc, sub_self]

theorem some_loss_pos {c : ι → ℕ} (hc : ∀ i, 0 < c i) (hu : Unequal c) :
    ∃ q ∈ vertices c, 0 < loss c q := by
  have hne : (vertices c).Nonempty := ⟨0, mem_vertices.mpr (critical_zero c)⟩
  let x := (vertices c).max' hne
  have hx : 0 ≤ x := le_max' _ _ (mem_vertices.mpr (critical_zero c))
  have hn : ¬Critical c (x + 1) := by
    intro h
    have hle : x + 1 ≤ x := le_max' _ _ (mem_vertices.mpr h)
    linarith
  have hq : 0 ≤ x + 1 := by positivity
  obtain ⟨t, ht, hlt⟩ := strictly_dominated hq hc hu hn
  exact ⟨t, ht, (loss_nonneg hq hc).trans_lt hlt⟩

theorem every_worst_order {c : ι → ℕ} (hc : ∀ i, 0 < c i) (hu : Unequal c)
    {q : ℝ} (hq : 0 ≤ q) (hmax : ∀ t : ℝ, 0 ≤ t → loss c t ≤ loss c q) :
    q ∈ vertices c ∧ 0 < q ∧ q ≠ 1 ∧ 0 < loss c q ∧
      ∃ d e, Maximizes q c d ∧ Maximizes q c e ∧
        meanLog d < meanLog e ∧ q = crossing d e := by
  obtain ⟨t, ht, hpos⟩ := some_loss_pos hc hu
  have hp := hpos.trans_le (hmax t (mem_vertices.mp ht).1)
  have h₀ : 0 < q := hq.lt_of_ne fun h => by
    rw [← h, loss_zero hc] at hp
    exact lt_irrefl _ hp
  have h₁ : q ≠ 1 := fun h => by
    rw [h, loss_one hc] at hp
    exact lt_irrefl _ hp
  have hv : Critical c q := by
    by_contra hn
    obtain ⟨s, hs, hlt⟩ := strictly_dominated hq hc hu hn
    exact (not_lt_of_ge (hmax s (mem_vertices.mp hs).1)) hlt
  refine ⟨mem_vertices.mpr hv, h₀, h₁, hp, ?_⟩
  rcases hv.2 with he | ⟨d, e, hd, he, hlt⟩
  · exact False.elim (h₀.ne' he)
  refine ⟨d, e, hd, he, hlt, le_antisymm ?_ ?_⟩
  · exact (left_iff hlt).mp (raw_max hq hd (mem_of_max hq he))
  · exact (right_iff hlt).mp (raw_max hq he (mem_of_max hq hd))

end CoordinateLaws.Optimal

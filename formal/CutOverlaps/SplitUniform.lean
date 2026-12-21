import CutOverlaps.SplitAverage

/-! One deterministic profile per list controls an
arbitrary mixture of laws, at the expense of the entropy
of the list label. -/

noncomputable section
open Finset Filter
namespace CutOverlaps.Dictionary
open Split

universe u v

variable {E G L : Type*} [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {g : Gauge E} {B ε : ℝ}

theorem mixtures (a : Grids g G L) (big : 1 ≤ B) (fee : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {I : Type u} {D : Type v} [Fintype I],
      ∀ v : D → I → E, (Fintype.card I:ℝ) ≤ B*n →
      ∃ b : D → Mask n, ∀ p : Law E, g.valid p → ∀ σ : Fin p.size → D,
        Supported v p σ → ∀ A : Finset ℤ,
        p.information ≤ labelCost p σ + (ε*n + C*(2*g.tail p A +
          ∑ i, p.weight i * ∑ h ∈ A, (b (σ i)).weight h)) := by
  obtain ⟨s⟩ := Scale.choose g big fee
  refine ⟨s.factor,s.factor_pos,?_⟩
  filter_upwards [s.eventual] with n large
  intro I D fintype v size
  obtain ⟨u⟩ := s.panel v size large
  exact ⟨u.mask,fun _ ok _ fit A => u.labeled a s.factor_pos.le ok fit A⟩

end CutOverlaps.Dictionary

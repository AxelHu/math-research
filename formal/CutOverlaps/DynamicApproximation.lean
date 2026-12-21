import CutOverlaps.DynamicResult

/-! The lower tier may be supplied only along an approximating
sequence. The price error may vary with direction and word under
one common upper bound. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K] [Nonempty A] [Fintype A]
    {s : A → RatioMark K} {c : A → Space K}
variable [MeasurableSpace A] (p : Process A)

theorem twoPrices.of_approximation {β B q : ℝ} (gap : β < B) (pos : 0 < q)
    (tables : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ H : ℝ, 0 ≤ H ∧ ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧
        ∃ (d : ℕ) (γ : ℝ) (b g : Axis K → Word A a → ℝ),
          0 ≤ γ ∧ β-η ≤ γ ∧ twoTails p γ B q ε b ∧
          (∀ v y, g v y ≤ bits (wordProb p y) + H - b v y) ∧ fits s c d g) :
    twoPrices p s c β := by
  refine ⟨B,q,gap,pos,?_⟩
  intro t tier ε pe
  have e : ∃ η : ℝ, 0 < η ∧ ∀ γ : ℝ, 0 ≤ γ → β-η ≤ γ → t ≤ γ := by
    rcases tier.2 with h|⟨_,z⟩
    · exact ⟨β-t,sub_pos.mpr h,fun _ _ close => by linarith only [close]⟩
    exact ⟨1,zero_lt_one,fun _ nn _ => z.le.trans nn⟩
  obtain ⟨η,live,valid⟩ := e
  obtain ⟨H,nn,provide⟩ := tables η live ε pe
  refine ⟨H,nn,?_⟩
  intro N
  obtain ⟨a,large,d,γ,b,g,low,reach,⟨nb,bad,good⟩,cost,fit⟩ := provide N
  refine ⟨a,large,d,b,⟨nb,?_,good⟩,?_⟩
  · intro v
    refine (measureReal_mono ?_).trans (bad v)
    intro x hx
    exact lt_of_lt_of_le (show b v (block 0 a x) < t*a from hx)
      (mul_le_mul_of_nonneg_right (valid γ low reach) (Nat.cast_nonneg _))
  intro v z
  exact (sum_le_sum (fun y _ => tolerance_anti (cost v y))).trans (fit v z)

end CutOverlaps.Dictionary.Past.Dynamic

import CutOverlaps.OffDiscs

/-! Pool all pairwise estimates without choosing a different
word for each pair. Increasing the radius exponent only decreases
the maximum allowed diameter of an obstacle. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Components

universe v

theorem Avoid.Scale.narrower {A X : Type*} [MeasurableSpace A] [MetricSpace X]
    {p : Process A} {f : A → Action X} {d η : ℝ} {C₀ C R : ℕ}
    (h : Avoid.Scale.{v} p f d η C₀ R) (larger : C₀ ≤ C) :
    Avoid.Scale.{v} p f d η C R := by
  intro N hn T _ size E thin m long
  refine h N hn T size E ?_ m long
  intro j x hx y hy
  exact (thin j x hx y hy).trans (mul_le_mul_of_nonneg_left
    (tolerance_anti (Nat.cast_le.mpr (Nat.mul_le_mul_right _ larger))) (by norm_num))

namespace Geometric
open Avoid

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {B q C T N b : ℕ} {L : ℝ}

theorem DiscEstimates.pool (h : DiscEstimates r B q C T N b L) :
    ∃ centers : Discs A b q B N → 𝕜, ∀ x ∈ I,
      (∀ i, 2*tolerance ((C*N:ℕ):ℝ) < dist x (centers i)) →
      ∀ u v : Word A b, Relevant r B N u v → PointEstimate r C T N L u v x := by
  have chooseOne (u v : Word A b) :
      ∃ c : Fin (q*2^(B*N)) → 𝕜, ∀ x ∈ I,
        (∀ i, 2*tolerance ((C*N:ℕ):ℝ) < dist x (c i)) →
        Relevant r B N u v → PointEstimate r C T N L u v x := by
    by_cases rel : Relevant r B N u v
    · obtain ⟨S,count,estimate⟩ := h u v rel
      obtain ⟨c,all⟩ := pad_centers S count rel.2
      refine ⟨c,fun x hx far _ => estimate x hx ?_⟩
      intro y hy
      obtain ⟨i,rfl⟩ := all _ hy
      exact (le_mul_of_one_le_left (tolerance_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans_lt
        (far i)
    exact ⟨fun _ => 0,fun _ _ _ hr => False.elim (rel hr)⟩
  choose c success using chooseOne
  exact ⟨fun i => c i.1 i.2.1 i.2.2,fun x hx far u v =>
    success u v x hx (fun i => far (u,v,i))⟩

end Geometric
end CutOverlaps

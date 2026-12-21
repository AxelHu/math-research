import PinnedFourier.RecordsSegment

/-! The analytic input for a projected fibre: two witnesses in each
pair of live children, with the derivative controls on their segment.
This suffices for the spread field in `Step.Chart`. -/

open Finset
noncomputable section
namespace PinnedFourier.Records.Grid

variable {α V : Type*} {T : Tree α V ℤ} {vec : V → Vec} (G : Grid T vec)
    [DecidableEq α]

def Segments (v : V) (f : Octet Vec → ℝ) (d u μ C η : ℝ)
    (S : Finset α) : ℕ → α → Prop
  | 0, _ => True
  | k+1, a => (∀ b ∈ T.live S k a, ∀ c ∈ T.live S k a,
      ∃ (x y : Octet Vec) (D r : ℝ), Segment f x y (vec v) d u μ C η D r ∧
        ∀ i, |(r • (latticePoint (G.pos a b) - latticePoint (G.pos a c))
          - (y.1-x.1)) i| ≤ r) ∧
      ∀ b ∈ T.kids a, Segments v f d u μ C η S k b

theorem spread_of_segments {v : V} {f : Octet Vec → ℝ} {d u μ C η : ℝ}
    {S : Finset α} {k : ℕ} {a : α} (hv : IsUnitVec (vec v))
    (h : G.Segments v f d u μ C η S k a) :
    G.Spread v (8 + (2+28*C)/μ) S k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hp,hkids⟩ := h
    refine ⟨?_,fun b hb => ih (hkids b hb)⟩
    intro b hb c hc
    obtain ⟨x,y,D,r,hs,he⟩ := hp b hb c hc
    exact hs.centres hv he

theorem tube_of_segments (ht : T.Separated) {v : V} {f : Octet Vec → ℝ} {d u μ C η H : ℝ}
    {S : Finset α} {k : ℕ} {a : α} (hv : IsUnitVec (vec v))
    (h : G.Segments v f d u μ C η S k a)
    (hh : 0 ≤ H) (hs : S ⊆ T.leaves k a) (hl : ∀ x ∈ S, T.score v k a x ≤ H) :
    (S.card : ℝ) ≤ T.count k a * widthBound (8 + (2+28*C)/μ)^k * H :=
  T.tube ht (widthBound_nonneg _) hh hs (G.narrow (G.spread_of_segments hv h)) hl

end PinnedFourier.Records.Grid

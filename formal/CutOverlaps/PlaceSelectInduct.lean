import CutOverlaps.PlaceSelectJoin
import CutOverlaps.PlaceSelectLeaf
import CutOverlaps.PlaceNarrow

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {G D : Finset Mat} {S : Set ℂ}

/-- At a branch the absolute value is already fixed. Four charts and
one further choice among linearly many norm bins suffice. The new
alphabet lies inside the previous positive semigroup. -/
theorem solve (p : ∀ X ∈ G, Signed X) (s : Places.Narrow S)
    (d : ∀ X ∈ D, Signed X) (f : Frame D) (keep : Retains G D) : Solves G D S := by
  induction s generalizing D with
  | finite h => exact solve_finite p d f h
  | @cut S v kind _ ih =>
    by_cases h : Limited v D
    · exact bounded p (keep v kind h) (fun R => ih R d f keep)
    obtain ⟨q,cover,proceed⟩ := reduce_place v D d f h
    apply join_choices p q cover
    intro t
    obtain ⟨E,m,send⟩ := proceed t
    exact (q t).stage p m send (ih (q t).limit m.signed m.frame (keep.trans m.retain))

theorem start (p : ∀ X ∈ G, Signed X) (f : DensePair G) (s : Places.Narrow S) :
    ∃ d : ℕ, ∃ H : Finset Mat, (∀ h ∈ H, h ∈ words G) ∧
      ∀ r : Sample G, (∀ X ∈ words G, ∀ Y ∈ words G, ∀ i j, (Y⁻¹*X) i j ∈ S) →
        r.Wins H d := by
  obtain ⟨D,sub,e,fr⟩ := f.frame p
  have q : ∀ X ∈ D, Signed X := fun X h => Signed.word p (e X h)
  obtain ⟨d,H,h,g⟩ := solve p s q fr (Retains.of_subset sub)
  have inc : words D ≤ words G := Submonoid.closure_le.mpr (fun X hx => e X hx)
  exact ⟨d,H,fun X hx => inc (pos_word (h X hx)),fun r good =>
    g r (fun _ _ i hi j hj _ => good _ (r.short i hi).word _ (r.short j hj).word)⟩

end CutOverlaps.PlaceSelect

import CutOverlaps.GrowthSpread

/-! A two-domain comparison for every pair of actual products
of equal length. The same bound holds for null differences. -/

noncomputable section
open Set Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Growth
open Components Geometric

variable {A : Type*} [Nonempty A] [Finite A] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] [CompactSpace J]

theorem comparison (r : RegularSystem g I J) (live : I.Nonempty) (letters : Quotients g J) :
    ∃ k m : ℕ, ∀ (n : ℕ) (u v : Path A),
      difference r.outer n u v ≤
        (2:ℝ)^((k+1)*((m+1)^n+(m+1)^n)) * difference r.inner n u v := by
  obtain ⟨c,R,k,pos,inside,cost⟩ := disk r live
  obtain ⟨m,⟨P⟩⟩ := letters.common r.compact (live.mono r.sub)
  have forward (a) : MapsTo (g a) J J := fun _ hx => r.sub (r.forward a hx)
  refine ⟨k,m,fun n u v => ?_⟩
  have nn : 0 ≤ difference r.inner n u v := dist_nonneg
  have low (x : ℂ) (hx : x ∈ ball c R) :
      dist (composeMaps g n u x) (composeMaps g n v x) ≤ difference r.inner n u v :=
    (r.close _ _ _ nn).mp le_rfl x (inside hx)
  rw [difference,Action.sup_le (mul_nonneg (by positivity) nn)]
  intro z
  rw [Subtype.dist_eq,r.outer_value,r.outer_value]
  exact (word P forward n u).spread (word P forward n v) pos
    (inside.trans r.sub) z.property (cost _ z.property) nn low

end CutOverlaps.Growth

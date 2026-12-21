import CutOverlaps.DifferenceFrame

/-! One holomorphic neighborhood and one analytic bound for
all prefix contrasts. The suffix image only has to lie in
the inner compact set, never in a larger domain. -/

noncomputable section
open Set Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ}
    {r : RegularSystem g I J} (d : Distortion.Data g I)

def difference (g : A → ℂ → ℂ) (n : ℕ) (x y : Path A) (u : ℂ) :=
  composeMaps g n y u - composeMaps g n x u

theorem tube (r : RegularSystem g I J) (compact : IsCompact I) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ (m k : ℕ) (v x y : Path A),
      Tube (pull (I := I) g m v) (difference g k x y) R M := by
  obtain ⟨R,pos,wide⟩ := compact.exists_cthickening_subset_open isOpen_interior r.inside
  have forward (a : A) : MapsTo (g a) I I := fun _ h => r.forward a (r.sub h)
  have forward' (a : A) : MapsTo (g a) J J := fun _ h => r.sub (r.forward a h)
  refine ⟨R,diam J+1,pos,add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one,?_⟩
  intro m k v x y
  have inside (w : I) : ball (pull g m v w) R ⊆ J := by
    intro z hz
    exact interior_subset (wide (mem_cthickening_of_dist_le _ _ R I
      (compose_invariant forward m v w.property) (mem_ball.mp hz).le))
  constructor
  · intro w z hz
    have mem := inside w hz
    exact ((r.word_diff k y mem).sub (r.word_diff k x mem)).differentiableWithinAt
  intro w z hz
  rw [difference,←dist_eq_norm]
  have mem := inside w hz
  exact (dist_le_diam_of_mem r.compact.isBounded (compose_invariant forward' k y mem)
    (compose_invariant forward' k x mem)).trans (le_add_of_nonneg_right zero_le_one)

end CutOverlaps.Interpolate

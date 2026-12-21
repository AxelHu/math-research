import CutOverlaps.RegularSystem
import CutOverlaps.RealPlane

/-! Return to the original compositions on the compact set.
The exact product partition is equality of these functions
there and the metric records their actual uniform distance. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X : Type*}

def composeMaps (g : A → X → X) : ℕ → Path A → X → X
  | 0, _ => id
  | n+1, w => composeMaps g n w ∘ g (w n)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}

namespace RegularSystem

variable (r : RegularSystem g I J)

theorem value (n : ℕ) (w : Path A) (x : I) :
    (((multiply r.inner n w).map x):𝕜) = composeMaps g n w x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [multiply,Action.product_apply,ih]
    rfl

theorem same (n : ℕ) (w v : Path A) :
    multiply r.inner n w = multiply r.inner n v ↔
      EqOn (composeMaps g n w) (composeMaps g n v) I := by
  constructor
  · intro eq x hx
    rw [←r.value n w ⟨x,hx⟩,←r.value n v ⟨x,hx⟩,eq]
  intro eq
  apply Action.map_injective
  ext x
  rw [r.value,r.value]
  exact eq x.property

theorem close [CompactSpace I] (n : ℕ) (w v : Path A) {δ : ℝ} (nn : 0 ≤ δ) :
    dist (multiply r.inner n w) (multiply r.inner n v) ≤ δ ↔
      ∀ x ∈ I, dist (composeMaps g n w x) (composeMaps g n v x) ≤ δ := by
  rw [Action.sup_le nn]
  constructor
  · intro h x hx
    rw [←r.value n w ⟨x,hx⟩,←r.value n v ⟨x,hx⟩]
    exact h ⟨x,hx⟩
  intro h x
  have bound := h x x.property
  rw [←r.value n w x,←r.value n v x] at bound
  exact bound

theorem exact_label [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (n : ℕ) (w v : Path A) :
    w ∈ (productLabel r.inner n).atPoint v ↔
      EqOn (composeMaps g n w) (composeMaps g n v) I :=
  (product_eq _ _ _ _).trans (r.same n w v)

end RegularSystem
end CutOverlaps.Components

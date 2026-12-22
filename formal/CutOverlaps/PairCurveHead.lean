import CutOverlaps.PairCurveMetric

/-! The visible leading word controls the diameter even when
the real points occupy several components. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

variable (L : Bool → Word A l) (origin : (0:𝕜) ∈ Z)

include d in
theorem first_image (w : Groups A b (n+1)) (hx : x ∈ Z) :
    ∃ y ∈ Z, product f (spell L (n+1) w) x = product f (w.1 0).1.1 y := by
  let v := Fin.append (L (w.1 0).2) (Fin.append (w.2 0) (w.1 0).1.2)
  let t := spell L n (GroupGain.tail w)
  refine ⟨product f v (product f t x),forward d v (forward d t hx),?_⟩
  change product f (Fin.append (Fin.append (w.1 0).1.1 v) t) x = _
  rw [product_append,product_append]
  rfl

include d in
theorem tight (u v : Groups A b n) (same : u.1 = v.1)
    (hx : x ∈ Z) :
    dist (product f (spell L n u) x) (product f (spell L n v) x) ≤ radius d b := by
  cases n with
  | zero =>
    change dist x x ≤ radius d b
    rw [dist_self]
    exact radius_nn d _
  | succ n =>
    obtain ⟨a,ha,e⟩ := first_image d L u hx
    obtain ⟨c,hc,g⟩ := first_image d L v hx
    rw [e,g,same]
    exact cylinder_bound d _ ha hc

def pivot (f : A → 𝕜 → 𝕜) (x : 𝕜) : (n : ℕ) → (Fin n → Mark A b) → 𝕜
  | 0, _ => x
  | _+1, r => product f (r 0).1.1 x

include d in
theorem pivot_mem (r : Fin n → Mark A b) (hx : x ∈ Z) :
    pivot f x n r ∈ Z := by
  cases n with
  | zero => exact hx
  | succ n => exact forward d _ hx

include d in
theorem pivot_close (w : Groups A b n) (hx : x ∈ Z) :
    dist (product f (spell L n w) x) (pivot f x n w.1) ≤ radius d b := by
  cases n with
  | zero =>
    change dist x x ≤ radius d b
    rw [dist_self]
    exact radius_nn d _
  | succ n =>
    obtain ⟨a,ha,e⟩ := first_image d L w hx
    rw [e,pivot]
    exact cylinder_bound d _ ha hx

end CutOverlaps.Curve

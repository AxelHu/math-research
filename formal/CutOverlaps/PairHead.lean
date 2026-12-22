import CutOverlaps.PairChoice

/-! A nonempty concatenation starts with the first revealed
outer word. That word both localizes the image and supplies a
known input approximation for the preceding group. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Packets
open TestGeometry GroupGain Swap

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {l b n : ℕ}
    (s : Interval f) (d : Distortion.Data f segment) (L : Bool → Word A l)
    {x y : ℝ}

theorem cylinder_bound (u : Word A b) (hx : x ∈ segment) (hy : y ∈ segment) :
    dist (product f u x) (product f u y) ≤ d.ρ ^ b := by
  have unit : dist x y ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  exact (contracts d u hx hy).trans (mul_le_of_le_one_right (pow_nonneg d.small.1.le _) unit)

include s in
theorem first_image (w : Groups A b (n+1)) (hx : x ∈ segment) :
    ∃ y ∈ segment, product f (spell L (n+1) w) x = product f (w.1 0).1.1 y := by
  let v := Fin.append (L (w.1 0).2) (Fin.append (w.2 0) (w.1 0).1.2)
  let t := spell L n (GroupGain.tail w)
  refine ⟨product f v (product f t x),forward s v (forward s t hx),?_⟩
  change product f (Fin.append (Fin.append (w.1 0).1.1 v) t) x = _
  rw [product_append,product_append]
  rfl

include s in
theorem tight (u v : Groups A b n) (same : u.1 = v.1)
    (hx : x ∈ segment) :
    dist (product f (spell L n u) x) (product f (spell L n v) x) ≤ d.ρ ^ b := by
  cases n with
  | zero =>
    change dist x x ≤ d.ρ ^ b
    rw [dist_self]
    exact pow_nonneg d.small.1.le _
  | succ n =>
    obtain ⟨a,ha,e⟩ := first_image s L u hx
    obtain ⟨c,hc,g⟩ := first_image s L v hx
    rw [e,g,same]
    exact cylinder_bound d _ ha hc

def pivot (f : A → ℝ → ℝ) (x : ℝ) : (n : ℕ) → (Fin n → Mark A b) → ℝ
  | 0, _ => x
  | _+1, r => product f (r 0).1.1 0

include s in
theorem pivot_mem (r : Fin n → Mark A b) (hx : x ∈ segment) :
    pivot f x n r ∈ segment := by
  cases n with
  | zero => exact hx
  | succ n => exact forward s _ origin

include s in
theorem pivot_close (w : Groups A b n) (hx : x ∈ segment) :
    dist (product f (spell L n w) x) (pivot f x n w.1) ≤ d.ρ ^ b := by
  cases n with
  | zero =>
    change dist x x ≤ d.ρ ^ b
    rw [dist_self]
    exact pow_nonneg d.small.1.le _
  | succ n =>
    obtain ⟨a,ha,e⟩ := first_image s L w hx
    rw [e,pivot]
    exact cylinder_bound d _ ha origin

end CutOverlaps.Line.Packets

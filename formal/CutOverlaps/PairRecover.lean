import CutOverlaps.PairError

/-! A correction depending only on the visible data and the
starting point restores the true derivative to exponential accuracy.
No source measure or limiting argument enters this estimate. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Packets
open TestGeometry GroupGain Swap

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {l b n : ℕ}
    (s : Interval f) (d : Distortion.Data f segment) (L : Bool → Word A l)
    {x : ℝ}

include s in
theorem recovery (b n : ℕ) (hx : x ∈ segment) :
    ∃ correction : (Fin n → Mark A b) → ℝ, ∀ w : Groups A b n,
      |observation f (spell L n w) x -
        (GroupGain.selected (term f L b) n w + correction w.1)| ≤ n * cost d b := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro w
    have empty : product f (spell L 0 w) = id := rfl
    simp [observation,empty,GroupGain.selected,reading,Angles.radial]
  | succ n ih =>
    obtain ⟨offset,back⟩ := ih
    let correction (a : Fin (n+1) → Mark A b) : ℝ :=
      observation f (a 0).1.2 (pivot f x n (Fin.tail a)) + offset (Fin.tail a)
    refine ⟨correction,?_⟩
    intro w
    let r := GroupGain.tail w
    let a := w.1 0
    let v := w.2 0
    let t := spell L n r
    have expanded : observation f (spell L (n+1) w) x =
        observation f (single L a v) (product f t x) + observation f t x :=
      append s (single L a v) t hx
    have first := single_error s d L a v (forward s t hx)
      (pivot_mem s r.1 hx) (pivot_close s d L r hx)
    rw [expanded,sum_step]
    exact join_error first (back r)

variable [MeasurableSpace A]
    (r : Components.Realized f segment Unit)

include s in
theorem coded_recovery (b n : ℕ) (y : Path A) :
    ∃ correction : (Fin n → Mark A b) → ℝ, ∀ w : Groups A b n,
      |(Angles.modulus ℝ).vector r.observation y (spell L n w) () -
        (GroupGain.selected (term f L b) n w + correction w.1)| ≤ n * cost d b :=
  recovery s d L b n (r.coded y)

end CutOverlaps.Line.Packets

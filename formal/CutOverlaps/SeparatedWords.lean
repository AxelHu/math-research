import CutOverlaps.LimitPoint

/-! Two constant-letter words suffice. Their fixed points are distinct
for a suitable pair of letters, as soon as there is no common fixed point. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Components

variable {A X : Type*} [MetricSpace X] {f : A → Action X}

def Moving (f : A → Action X) := ¬ ∃ x, ∀ a, (f a).map x = x

theorem repeat_fixed {x : X} {a : A} (hx : (f a).map x = x) (n : ℕ) :
    (multiply f n (fun _ => a)).map x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [multiply,Action.product_apply,hx,ih]

variable [Nonempty A]

def Separated (f : A → Action X) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ u v : Word A n, ∀ x y, δ < dist ((point f n u).map x) ((point f n v).map y)

variable [CompactSpace X] [Fintype A]

theorem separated (h : Shrinking f) (x₀ : X) (moves : Moving f) :
    ∃ a : ℕ, 0 < a ∧ ∃ δ : ℝ, 0 < δ ∧ Separated f a δ := by
  let z (b : A) := h.limitPoint x₀ (fun _ => b)
  have fixed (b : A) : (f b).map (z b) = z b := h.step x₀ (fun _ => b)
  let b := Classical.arbitrary A
  have ne : ∃ c, z b ≠ z c := by
    by_contra! eq
    exact moves ⟨z b,fun c => by rw [eq c]; exact fixed c⟩
  obtain ⟨c,diff⟩ := ne
  let δ := dist (z b) (z c) / 4
  have pos : 0 < δ := div_pos (dist_pos.mpr diff) (by norm_num)
  obtain ⟨a,large,shrink⟩ := ((eventually_gt_atTop 0).and (h.uniform pos)).exists
  refine ⟨a,large,δ,pos,block 0 a (fun _ => b),block 0 a (fun _ => c),?_⟩
  intro x y
  rw [point_eq,point_eq]
  have left := shrink (fun _ => b) (z b) x
  have right := shrink (fun _ => c) y (z c)
  rw [repeat_fixed (fixed b)] at left
  rw [repeat_fixed (fixed c)] at right
  have middle := dist_triangle (z b) ((multiply f a (fun _ => b)).map x) (z c)
  have tail := dist_triangle ((multiply f a (fun _ => b)).map x)
    ((multiply f a (fun _ => c)).map y) (z c)
  unfold δ at *
  linarith only [left,right,middle,tail,pos]

end CutOverlaps.Avoid

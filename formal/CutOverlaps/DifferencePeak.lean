import CutOverlaps.DifferenceSize

/-! Pick a maximizing node only after both spellings are
given. The interpolation coefficient and nodes are fixed first. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ} [CompactSpace I]
    {r : RegularSystem g I J} (d : Distortion.Data g I)
    {q n m : ℕ} {x y : Path A} {s : Fin q → I} {C B : ℝ}

theorem peak (z : I) (pq : 0 < q) (pc : 0 < C)
    (le : 2*C ≤ B) (large : (C+1)*d.maximum^2 ≤ B)
    (len : m ≤ n) (same : block (n-m) m y = block (n-m) m x)
    (fit : ∀ E : ℝ, 0 ≤ E →
      (∀ i, ‖difference g (n-m) x y (pull g m (shift (n-m:ℕ) x) (s i))‖ ≤ E) →
      Control (pull (I := I) g m (shift (n-m:ℕ) x)) (difference g (n-m) x y)
        (unit g z m (shift (n-m:ℕ) x)) (C*(E+(unit g z m (shift (n-m:ℕ) x))^q)))
    (residual : 2*C*(unit g z m (shift (n-m:ℕ) x))^q ≤ gap r n x y) :
    ∃ i, Located r n x y (s i) B := by
  let height (i : Fin q) := ‖difference g n x y (s i)‖
  obtain ⟨i,_,high⟩ := Finset.exists_max_image Finset.univ height
    (show (Finset.univ : Finset (Fin q)).Nonempty from ⟨⟨0,pq⟩,Finset.mem_univ _⟩)
  have eq (u : I) := factor g len same u
  have ready := fit (height i) (norm_nonneg _) (by
    intro j
    rw [←eq]
    exact high j (Finset.mem_univ _))
  refine ⟨i,located (bounds d z _ (shift (n-m:ℕ) x)).1 pc le large eq ?_ ready residual⟩
  exact fun u v => (scale d z u v m (shift (n-m:ℕ) x)).1

end CutOverlaps.Interpolate

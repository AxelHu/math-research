import CutOverlaps.PairChart
import CutOverlaps.PairRemainder
import CutOverlaps.LinePeriodic

/-! The converse holds quantitatively for words of possibly
different lengths, without matching their letter counts. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry Swap

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} (q : Chart f)
    (s : Interval f) (d : Distortion.Data f segment)
    (h : Regular q.h) {m n : ℕ} {x y : ℝ}

include s h in
theorem Chart.reading_difference (u : Word A m)
    (hx : x ∈ segment) (hy : y ∈ segment) :
    reading (product f u) x - reading (product f u) y =
      (reading q.h x - reading q.h y) -
        (reading q.h (product f u x) - reading q.h (product f u y)) := by
  have e := q.word_twist s h u hx hy
  unfold twist at e
  rw [h.add (regular s u) hx (forward s u hx),
    h.add (regular s u) hy (forward s u hy)] at e
  linarith only [e]

include s h in
theorem Chart.oscillation :
    ∃ K : ℝ, 0 < K ∧ ∀ {m n : ℕ} (u : Word A m) (v : Word A n),
      ∀ x ∈ segment, ∀ y ∈ segment,
      let F := fun z => reading (product f u) z - reading (product f v) z
      dist (F x) (F y) ≤ K * (d.ρ ^ m + d.ρ ^ n) * dist x y := by
  obtain ⟨K,pos,bound⟩ := bounded h.analytic
  refine ⟨K,pos,?_⟩
  intro m n u v x hx y hy
  have one {a : ℕ} (w : Word A a) :
      dist (reading q.h (product f w x)) (reading q.h (product f w y)) ≤
      K * (d.ρ ^ a * dist x y) :=
    (bound _ (forward s w hx) _ (forward s w hy)).trans
      (mul_le_mul_of_nonneg_left (contracts d w hx hy) pos.le)
  dsimp only
  rw [Real.dist_eq,sub_sub_sub_comm,q.reading_difference s h u hx hy,
    q.reading_difference s h v hx hy,sub_sub_sub_cancel_left]
  refine (abs_sub _ _).trans ?_
  have a := one u
  have b := one v
  rw [Real.dist_eq] at a b
  linarith only [a,b]

include q s in
theorem Chart.vanishing [Fintype A] (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m n : ℕ} (u : Word A m) (v : Word A n),
      ∀ x ∈ segment, ∀ y ∈ segment,
      let F := fun z => reading (product f u) z - reading (product f v) z
      dist (F x) (F y) ≤ K * (d.ρ ^ m + d.ρ ^ n) * dist x y := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨r,a,k,_⟩ := q.analytic_replacement s moves i
  exact r.oscillation s d ⟨a,k⟩

end CutOverlaps.Line

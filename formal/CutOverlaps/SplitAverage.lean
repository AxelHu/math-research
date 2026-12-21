import CutOverlaps.SplitPanel

/-! Return to the original unconditioned entropy and
mask. The label is charged at its actual entropy or at
the mean price of a specified code. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Panel
open Split

variable {E D G L I : Type*} [AddCommMonoid E] [Fintype I] [Fintype G]
    [PseudoMetricSpace E] {g : Gauge E} {v : D → I → E}
    {n : ℕ} {ε C : ℝ} (u : Panel g v n ε C)
    {p : Law E} {σ : Fin p.size → D}

def paid (t : D) (A : Finset ℤ) := ∑ h ∈ A, (u.mask t).weight h

def mean (p : Law E) (σ : Fin p.size → D) (A : Finset ℤ) :=
  ∑ i, p.weight i*u.paid (σ i) A

theorem labeled (a : Grids g G L) (posC : 0 ≤ C) (ok : g.valid p)
    (fit : Supported v p σ) (A : Finset ℤ) :
    p.information ≤ labelCost p σ + (ε*n + C*(2*g.tail p A + u.mean p σ A)) := by
  refine (reveal p σ).trans (add_le_add le_rfl ?_)
  have step (t : Tags σ) :
      (child p σ t).information ≤ ε*n + C*(g.tail (child p σ t) A + u.paid t.val A) :=
    u.bound _ _ (a.valid σ ok t) (fit.fiber t) A
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (step t) (pos p σ t).le).trans ?_
  simp_rw [mul_add (mass p σ _),mul_left_comm (mass p σ _) C]
  rw [sum_add_distrib,←sum_mul,total,one_mul,←mul_sum]
  simp_rw [mul_add (mass p σ _)]
  rw [sum_add_distrib,by_tag p σ (fun t => u.paid t A)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (a.tail σ ok A) le_rfl) posC)

theorem priced (a : Grids g G L) (posC : 0 ≤ C) (ok : g.valid p)
    (fit : Supported v p σ) (A : Finset ℤ) (q : D → ℝ)
    (positive : ∀ t : Tags σ, 0 < q t.val)
    (kraft : ∑ t : Tags σ, q t.val ≤ 1) :
    p.information ≤ (∑ i, p.weight i * bits (q (σ i))) +
      (ε*n + C*(2*g.tail p A + u.mean p σ A)) :=
  (u.labeled a posC ok fit A).trans (add_le_add (code p σ q positive kraft) le_rfl)

end CutOverlaps.Dictionary.Panel

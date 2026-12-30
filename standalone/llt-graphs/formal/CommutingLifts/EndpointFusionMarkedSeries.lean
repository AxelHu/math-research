module
public import CommutingLifts.EndpointFusionRatios

/-!
# The Hilbert matrix as a divided-difference kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Series

open Differences
variable {K : Type*} [Field K]

def node (t : K) (r i : ℕ) : K := t^i + t^(r+1-i)

def link (t : K) (r c d i : ℕ) : K := t^(d-1) * (1-t^(c-i)) * (1-t^(r-d-i))

/-- The Hilbert polynomial of the choices of marks after i prior marks,
including the determinant shift. -/
def marks (t : K) (r c d i j : ℕ) : K :=
  t^((j-i)*(d-i-1)) * gaussian t (r-2*i) (j-i) *
    gaussian t (r-i-j) (c-j) * gaussian t (r-i-j) (d-i)

theorem diff (t : K) (r : ℕ) {i j : ℕ} (le : i ≤ j) (hr : i+j < r) :
    node t r i - node t r (j+1) =
      t^i * (1-t^(j+1-i)) * (1-t^(r-i-j)) := by
  have h₁ : t^(j+1) = t^i * t^(j+1-i) := by
    rw [← pow_add, show i+(j+1-i) = j+1 by omega]
  have h₂ : t^(r+1-(j+1)) = t^i * t^(r-i-j) := by
    rw [← pow_add, show i+(r-i-j) = r+1-(j+1) by omega]
  have h₃ : t^(r+1-i) = t^(j+1) * t^(r-i-j) := by
    rw [← pow_add, show j+1+(r-i-j) = r+1-i by omega]
  rw [node, node, h₂, h₃, h₁]
  ring

theorem distinct {t : K} (ht : Generic t) {r c d : ℕ} (hc : c ≤ d) :
    Set.InjOn (node t r) ↑(range (min c (r-d)+1)) := by
  have sep : ∀ i j, i < j → j ≤ min c (r-d) → node t r i ≠ node t r j := by
    intro i j h h'
    obtain _ | j := j
    · omega
    apply sub_ne_zero.mp
    rw [diff _ _ (by omega) (by omega)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht.1) (ht.2 _ (by omega))) (ht.2 _ (by omega))
  intro i hi j hj e
  simp only [mem_coe, mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (sep _ _ h (by omega) e).elim
  · exact h
  · exact (sep _ _ h (by omega) e.symm).elim

theorem markedStep {t : K} (ht : Generic t) {r c d i j : ℕ}
    (hc : c ≤ d) (le : i ≤ j) (hj : j < min c (r-d)) :
    marks t r c d i (j+1) * (node t r i - node t r (j+1)) =
      marks t r c d i j * link t r c d j := by
  have a := adjacent t (show j-i < r-2*i by omega)
  rw [show r-2*i-(j-i) = r-i-j by omega, show j-i+1 = j+1-i by omega] at a
  have b := topStep t (show 0 < c-j by omega) (show c-j ≤ r-i-j by omega)
  have e := lowerStep t (show d-i < r-i-j by omega)
  rw [show r-i-j-(d-i) = r-d-j by omega] at e
  have aux : t^((j+1-i)*(d-i-1)) * t^i = t^((j-i)*(d-i-1)) * t^(d-1) := by
    rw [← pow_add, ← pow_add, show j+1-i = j-i+1 by omega, add_mul, one_mul,
      add_assoc, show d-i-1+i = d-1 by omega]
  apply mul_right_cancel₀ (ht.2 _ (by omega : 0 < r-i-j))
  rw [diff t r le (by omega), marks, marks, link,
    show r-i-(j+1) = r-i-j-1 by omega, show c-(j+1) = c-j-1 by omega]
  -- Collect three successive Gaussian ratios with no division.
  calc
    _ = (t^((j+1-i)*(d-i-1)) * t^i) *
        (gaussian t (r-2*i) (j+1-i) * (1-t^(j+1-i))) *
        (gaussian t (r-i-j-1) (c-j-1) * (1-t^(r-i-j))) *
        (gaussian t (r-i-j-1) (d-i) * (1-t^(r-i-j))) := by ring
    _ = _ := by rw [aux, a, b, e]; ring

end Series

end EndpointFusion

end
end CommutingLifts

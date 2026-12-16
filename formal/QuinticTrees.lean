import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite arithmetic of the transverse-pole and angular-differential
bounds for rational trees, and the polynomial identities underlying
the two characteristic-zero nets. The intersection theory supplying
the local hypotheses and the exhaustive finite searches are separate.
-/

namespace QuinticTrees

section Bounds

variable {ι : Type*} (s : Finset ι)

/-- Signed pole demand on one active component. `H` is the total
horizontal intersection and `z` its contributions at the nodes. -/
theorem demand (m H a r : ℤ) (neighbor z : ι → ℤ)
    (h : -a*r = H + ∑ i ∈ s, (neighbor i - m))
    (hh : ∑ i ∈ s, z i ≤ H) :
    a*r ≤ ∑ i ∈ s, (m - neighbor i - z i) := by
  simp only [Finset.sum_sub_distrib] at *
  linarith

/-- Intersection with a cluster, in signed local form. The unmarked
side contributes the upper bounds `cap`; its vertical orders sum to
`B`. On the marked side we still subtract the horizontal zeros. -/
theorem capacity (B H : ℤ) (m neighbor z cap : ι → ℤ)
    (h : H + (∑ i ∈ s, (m i - neighbor i)) - B = 0)
    (hh : 0 ≤ H) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hcap : B ≤ ∑ i ∈ s, cap i) :
    ∑ i ∈ s, (m i - neighbor i - z i) ≤ ∑ i ∈ s, cap i := by
  rw [Finset.sum_sub_distrib]
  linarith [Finset.sum_nonneg hz]

/-- The leading coefficient is nonzero in characteristic 11. -/
theorem angularUnit (p e u : ℤ) (hp : 0 < p) (he : 1 ≤ e)
    (hub : p + e ≤ u) (hu : u ≤ 10) : ¬ 11 ∣ -(p+e) := by omega

/-- Sum the angular inequalities before forgetting the vertical orders
of the pullback of the differential. -/
theorem angular (w v e p : ι → ℤ) (H : ℤ)
    (h : ∀ i ∈ s, v i - w i ≤ e i - p i)
    (hh : 0 ≤ H)
    (ht : (s.card : ℤ) - 2 = H + ∑ i ∈ s, (w i - v i)) :
    ∑ i ∈ s, (p i - e i) ≤ (s.card : ℤ) - 2 := by
  have hs := Finset.sum_le_sum h
  simp only [Finset.sum_sub_distrib] at *
  linarith

theorem angularCost (e p : ι → ℤ)
    (ha : ∑ i ∈ s, (p i - e i) ≤ (s.card : ℤ) - 2) :
    ∑ i ∈ s, p i ≤ 2*((s.card : ℤ)-1) + ∑ i ∈ s, (e i - 1) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at *
  linarith

/-- A terminal cluster with at most one exceptional spoke. -/
theorem terminal (e p : ι → ℤ) (c : ι) (hc : c ∈ s)
    (hk : 2 ≤ s.card)
    (hp : ∀ i ∈ s, i ≠ c → 2 ≤ p i - e i)
    (hc' : -1 ≤ p c - e c)
    (ha : ∑ i ∈ s, (p i - e i) ≤ (s.card : ℤ) - 2) : False := by
  classical
  have hlo : ∑ _i ∈ s.erase c, (2:ℤ) ≤ ∑ i ∈ s.erase c, (p i - e i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hi
    exact hp i hm hn
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hc,
      Finset.sum_erase_eq_sub hc] at hlo
  omega

/-- The one possible connecting block cannot have a nonpositive
pole here, since the two clusters together have index at most ten. -/
theorem connector (p q i j : ℤ) (h : 6 ≤ p+q)
    (hj : q+1 ≤ j) (hi : 4 ≤ i) (ht : i+j ≤ 10) : 0 < p := by omega

/-- Pole sums on the common line of two stars. -/
theorem commonLine (p q : ℤ) (h : 6 ≤ p+q) (hp : p ≤ 4)
    (hq : q ≤ 4) : 0 < p ∧ 0 < q := by omega

/-- The global estimate with arbitrary local excesses, allowing
unmarked images and nontrivial covers. -/
theorem budget (k R P excess : ι → ℤ) (N a demand : ℤ)
    (ht : ∑ i ∈ s, (k i - 1) = a-1)
    (hr : ∑ i ∈ s, R i ≤ 2*(N-a))
    (hd : demand ≤ ∑ i ∈ s, P i)
    (hl : ∀ i ∈ s, P i ≤ 2*(k i-1) + R i + excess i) :
    demand ≤ 2*N-2 + ∑ i ∈ s, excess i := by
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht] at hs
  linarith

theorem ordinary (N E : ℤ) (hn : 5 ≤ N) (he : E ≤ 6)
    (h : 3*N ≤ 2*N-2+E) : False := by omega

theorem residual (N : ℤ) (hn : 2 ≤ N)
    (h : 3*(N-1) ≤ 2*N-2) : False := by omega

/-- Five conics in a pencil: the pairwise bound alone forces a
five-way cluster. -/
theorem pencil (k : ι → ℤ) (N : ℤ) (hn : 1 ≤ N) (hu : N ≤ 5)
    (hk : ∀ i ∈ s, 1 ≤ k i ∧ k i ≤ N)
    (ht : ∑ i ∈ s, (k i-1) = N-1)
    (hd : 4*N ≤ ∑ i ∈ s, k i * (k i-1)) :
    N = 5 ∧ ∃ i ∈ s, k i = 5 := by
  by_contra h
  have h₀ : ∑ i ∈ s, k i * (k i-1) ≤ ∑ i ∈ s, 4 * (k i-1) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb⟩ := hk i hi
    have hm : k i ≤ 4 := by
      by_contra ht'
      exact h ⟨by omega, i, hi, by omega⟩
    exact mul_le_mul_of_nonneg_right hm (by omega)
  rw [← Finset.mul_sum, ht] at h₀
  linarith

end Bounds

section Nets
variable {R : Type*} [CommRing R]

def f (u : R) := 5*u^2-5*u+1
def h (r : R) := r^4-r^3+r^2-r+1
def A (r q T : R) := q + (r^2-r)*T

theorem roots (x y : R) :
    x^5+y^5 = (x+y)*(5*(x*y)^2-5*(x*y)*(x+y)^2+(x+y)^4) := by ring

theorem surface (r q T : R) :
    r*(5*(r^2*q+h r*T)^2-5*(r^2*q+h r*T)*r^2+r^4) + f q =
    h r * (f (A r q T) + r*f (A r q T + T)) := by
  unfold f h A
  ring

theorem netEquation (r q T : R) :
    f (A r q T) + r*f (A r q T + T) =
    (r+1)*f q + 5*r^3*(2*q-1)*T + 5*r*h r*T^2 := by
  unfold f h A
  ring

theorem rootExchange (r p q : R)
    (hs : r*(5*p^2-5*p*r^2+r^4)+f q=0) :
    5*r*(p-r^2*q)*(r^2-p-r^2*q) = h r*(r+1)*f q := by
  unfold h f at *
  linear_combination -hs

theorem secondNet (r p q T : R)
    (hs : r*(5*p^2-5*p*r^2+r^4)+f q=0)
    (ht : 5*r*(p-r^2*q)*T=(r+1)*f q)
    (hr : IsRegular r) :
    5*q*(p-r^2*q)+(r^2-1)*f q = 5*(p-r^2*q)*A r q T ∧
    5*p^2-5*p*r^2+r^4-f q = -5*(p-r^2*q)*T := by
  constructor
  · unfold A
    linear_combination -(r-1)*ht
  · apply hr.left
    linear_combination hs+ht

def g (a : R) := 5*a^2-4
def Z (a b : R) := (a-1)*(g b)^2+(a-b)*g a*(g a+g b)

theorem translate (q : R) : g (2-4*q) = 16*f q := by
  unfold f g
  ring

theorem squares (r q T a b : R)
    (ha : a = 2 - 4*A r q T) (hb : b = a-4*T)
    (hr : g a = -r*g b) :
    (g b)^2 * (1-4*q) = Z a b ∧
    (g b)^2 * (r^2-4*(r^2*q+h r*T)) = Z b a := by
  unfold Z
  rw [hr]
  rw [hb] at *
  rw [ha] at *
  unfold A h
  constructor <;> ring

theorem negativeNet (r p V X : R) (hs : V^2*(r^2-4*p)=X) :
    V^2*(r^2-4*(r^2-p)) = -(X+(r*V)^2)-(r*V)^2 := by
  linear_combination -hs

end Nets

end QuinticTrees

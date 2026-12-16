import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
Order and path lemmas in the two-scale argument in degree thirteen.
The input integer orders are in any common normalization. The tree
is used through uniqueness of the initial edge of a rising path.
This file does not formalize the surface theory or exhaustive search.
-/
namespace ThirteenDirections

theorem two_roots (k h : ℤ)
    (hk : 2*k ≥ 4*h+k ∨ 2*k ≥ 8*h) : 4*h ≤ k := by omega

theorem three_roots (k h : ℤ) (hl : 0 ≤ h)
    (hk : 3*k ≥ 4*h+2*k ∨ 3*k ≥ 6*h+k ∨ 3*k ≥ 10*h) :
    3*h ≤ k := by omega

theorem second_order (k h : ℤ) (hl : 1 ≤ h)
    (hk : 3*k ≥ 4*h+k ∨ 3*k ≥ 6*h) : 2*h ≤ k ∧ h ≤ k-1 := by omega

theorem ramification {I : Type*} (s : Finset I) (k l : I → ℤ) (m d : ℤ)
    (hl : ∀ i ∈ s, 1 ≤ l i)
    (hk : ∀ i ∈ s, 3*l i ≤ k i)
    (hd : ∑ i ∈ s, l i = d) (hm : m ≤ d)
    (hRH : ∑ i ∈ s, (k i - 1) ≤ 2*m-2) : False := by
  have h : ∑ i ∈ s, 2*l i ≤ ∑ i ∈ s, (k i - 1) :=
    Finset.sum_le_sum fun i hi ↦ by linarith [hl i hi, hk i hi]
  rw [← Finset.mul_sum, hd] at h
  omega

theorem ramification_sum (a b m cost : ℤ)
    (ha : b ≤ a) (hd : m ≤ a + b)
    (hb : 3*a+b ≤ cost) (hRH : cost ≤ 2*m-2) : False := by omega

/-- Endpoints of the annulus in both cases. -/
theorem endpoints (D L r h : ℤ) (hh : h = L-3*r)
    (hc : (L = D ∧ 7*r > 2*D ∧ 3*r < D) ∨
          (D < L ∧ 6*L < 7*D ∧ 3*r = D)) :
    0 < h ∧ 7*h < L ∧ 2*h < r ∧ 6*L < 7*D := by omega

/-- The error monomials in E are negligible at every intermediate
radius, not just at the two endpoints. Here i,j,k are the exponents
of Z,T,U, respectively. -/
theorem negligible (i j k D L r w e : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (ht : i+j+k ≤ 2)
    (hw : 0 ≤ w) (hu : w ≤ L-3*r) (hsmall : 7*(L-3*r) < L)
    (hd : 6*L < 7*D)
    (hv : (6-i-5*j-k)*L < 7*e)
    (he : 0 < e) (h0 : j+k = 1 → 4*D < 7*e)
    (hz : i = 2 → 6*D < 7*e) :
    2*r + 2*w < e + i*w + j*(r+3*w) + k*(r-w) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
    rcases hk' with rfl|rfl|rfl <;> norm_num at * <;> omega

/-- A positive inward reach on a balanced vertex forces some way out. -/
theorem rising {I : Type*} (s : Finset I) (d : I → ℤ)
    (hs : ∑ i ∈ s, d i = 0) (u : I) (hu : u ∈ s) (hd : d u < 0) :
    ∃ i ∈ s, 0 < d i := by
  by_contra! h
  have ht : ∑ i ∈ s, d i < ∑ _i ∈ s, (0:ℤ) :=
    Finset.sum_lt_sum h ⟨u,hu,hd⟩
  simp [hs] at ht

variable {V : Type*} (R : V → V → Prop)

/-- A path along directed edges, allowing length zero. -/
inductive Path : V → V → Prop
  | same (x : V) : Path x x
  | step {x y z : V} : R x y → Path y z → Path x z

/-- Every admissible rising path can be continued to the bridge.
The predicate good records the nonzero residue branch, and
remaining is its remaining discrete distance to the final level. -/
theorem reaches (good : V → Prop) (remaining : V → ℕ) (bridge : V)
    (stop : ∀ x, good x → remaining x = 0 → x = bridge)
    (more : ∀ x, good x → 0 < remaining x →
      ∃ y, R x y ∧ good y ∧ remaining y < remaining x)
    (x : V) (hx : good x) : Path R x bridge := by
  by_cases h : remaining x = 0
  · rw [stop x hx h]
    exact .same _
  obtain ⟨y,hxy,hy,hlt⟩ := more x hx (Nat.pos_of_ne_zero h)
  exact .step hxy (reaches good remaining bridge stop more y hy)
termination_by remaining x

theorem incompatible (good : V → Prop) (remaining : V → ℕ)
    (center bridge u v : V)
    (stop : ∀ x, good x → remaining x = 0 → x = bridge)
    (more : ∀ x, good x → 0 < remaining x →
      ∃ y, R x y ∧ good y ∧ remaining y < remaining x)
    (tree : ∀ a b, R center a → R center b →
      Path R a bridge → Path R b bridge → a = b)
    (hu : R center u) (hv : R center v)
    (hgu : good u) (hgv : good v) (hne : u ≠ v) : False :=
  hne (tree u v hu hv (reaches R good remaining bridge stop more u hgu)
                      (reaches R good remaining bridge stop more v hgv))

end ThirteenDirections

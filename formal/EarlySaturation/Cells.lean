import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cyclic counting of the three residue classes in one or several K₄ cells. -/
namespace EarlySaturation

/-- Coefficients of the three residue classes, with addition of indices modulo three. -/
structure Counts where
  zero : ℤ
  one : ℤ
  two : ℤ
  deriving DecidableEq

namespace Counts

def conv (u v : Counts) : Counts :=
  ⟨u.zero * v.zero + u.one * v.two + u.two * v.one,
   u.zero * v.one + u.one * v.zero + u.two * v.two,
   u.zero * v.two + u.one * v.one + u.two * v.zero⟩

def first (u : Counts) : ℤ := u.zero - u.one

def second (u : Counts) : ℤ := u.zero - u.two

/-- Squared modulus after substituting a primitive cube root. -/
def energy (u : Counts) : ℤ :=
  u.first ^ 2 - u.first * u.second + u.second ^ 2

theorem nonneg (u : Counts) : 0 ≤ u.energy := by
  unfold energy
  nlinarith [sq_nonneg (u.first - u.second)]

theorem energy_conv (u v : Counts) : (u.conv v).energy = u.energy * v.energy := by
  unfold energy first second conv
  ring

theorem two_bounds (u : Counts) (h : u.energy ≤ 1) :
    -1 ≤ u.first ∧ u.first ≤ 1 ∧ -1 ≤ u.second ∧ u.second ≤ 1 := by
  unfold energy at h
  have h₁ : 3 * u.first ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (u.first - 2 * u.second)]
  have h₂ : 3 * u.second ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (u.second - 2 * u.first)]
  have small (n : ℤ) (hn : 3 * n ^ 2 ≤ 4) : -1 ≤ n ∧ n ≤ 1 := by
    constructor
    · by_contra he
      have h' : n ≤ -2 := by omega
      nlinarith
    · by_contra he
      have h' : 2 ≤ n := by omega
      nlinarith
  exact ⟨(small _ h₁).1, (small _ h₁).2, small _ h₂⟩

end Counts

abbrev Cell := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- Contribution of the edge on the first two coordinates, transported
to the output by a shift in the unit cube. -/
def edge (a b c d : Fin 3) : ℤ :=
  if 0 < a.val ∧ 0 < b.val ∧ c.val < 2 ∧ d.val < 2 then 1 else 0

/-- The three perfect matchings of K₄ determine the class counts. -/
def localCounts (z : Cell) : Counts :=
  let (a, b, c, d) := z
  ⟨edge a b c d + edge c d a b,
   edge a c b d + edge b d a c,
   edge a d b c + edge b c a d⟩

def color (z : Cell) : ℕ :=
  let (a, b, c, d) := z
  (a.val + 3 * b.val + 23 * c.val + 53 * d.val) % 67

private def inverseTable : List Cell := [
   (2, 1, 1, 2), (0, 2, 1, 2), (1, 2, 1, 2), (0, 0, 0, 0),
   (1, 1, 0, 0), (2, 1, 0, 0), (0, 0, 0, 0), (1, 2, 0, 0),
   (2, 2, 0, 0), (0, 0, 1, 1), (0, 0, 0, 0), (2, 0, 1, 1),
   (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 1, 1),
   (0, 0, 0, 0), (2, 2, 1, 1), (0, 0, 2, 2), (1, 0, 2, 2),
   (0, 0, 0, 0), (0, 1, 2, 2), (1, 1, 2, 2), (0, 0, 0, 0),
   (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 0),
   (2, 1, 1, 0), (0, 2, 1, 0), (1, 2, 1, 0), (2, 2, 1, 0),
   (0, 0, 2, 1), (1, 0, 2, 1), (2, 0, 2, 1), (0, 1, 2, 1),
   (0, 0, 0, 0), (2, 1, 2, 1), (0, 2, 2, 1), (1, 2, 2, 1),
   (1, 0, 0, 2), (2, 0, 0, 2), (0, 1, 0, 2), (1, 1, 0, 2),
   (2, 1, 0, 2), (0, 2, 0, 2), (1, 2, 0, 2), (1, 0, 2, 0),
   (2, 0, 2, 0), (0, 1, 2, 0), (1, 1, 2, 0), (2, 1, 2, 0),
   (0, 2, 2, 0), (1, 2, 2, 0), (1, 0, 0, 1), (2, 0, 0, 1),
   (0, 1, 0, 1), (0, 0, 0, 0), (2, 1, 0, 1), (0, 2, 0, 1),
   (1, 2, 0, 1), (2, 2, 0, 1), (0, 0, 1, 2), (1, 0, 1, 2),
   (2, 0, 1, 2), (0, 1, 1, 2), (0, 0, 0, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem local_certificate :
    ∀ z : Cell, (localCounts z).energy ≤ 1 ∧
      ((localCounts z).energy ≠ 0 → inverseTable[color z]? = some z) := by
  have h : ∀ a b c d : Fin 3,
      (localCounts (a, b, c, d)).energy ≤ 1 ∧
      ((localCounts (a, b, c, d)).energy ≠ 0 →
        inverseTable[color (a, b, c, d)]? = some (a, b, c, d)) := by
    decide +kernel
  rintro ⟨a, b, c, d⟩
  exact h a b c d

theorem color_separates (z w : Cell)
    (hz : (localCounts z).energy ≠ 0) (hw : (localCounts w).energy ≠ 0)
    (h : color z = color w) : z = w := by
  have p := (local_certificate z).2 hz
  rw [h] at p
  exact Option.some.inj (p.symm.trans ((local_certificate w).2 hw))

/-- Counts for an arbitrary list of local output configurations. -/
def total : List Cell → Counts
  | [] => ⟨1, 0, 0⟩
  | z :: zs => (localCounts z).conv (total zs)

theorem total_energy (zs : List Cell) : (total zs).energy ≤ 1 := by
  induction zs with
  | nil => decide
  | cons z zs ih =>
    rw [total, Counts.energy_conv]
    exact mul_le_one₀ (local_certificate z).1 (Counts.nonneg _) ih

theorem pulse_coefficients (zs : List Cell) :
    -1 ≤ (total zs).first ∧ (total zs).first ≤ 1 ∧
    -1 ≤ (total zs).second ∧ (total zs).second ≤ 1 :=
  (total zs).two_bounds (total_energy zs)

theorem tensor_color_separates (xs ys : List Cell)
    (hx : (total xs).energy ≠ 0) (hy : (total ys).energy ≠ 0)
    (h : xs.map color = ys.map color) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [total, Counts.energy_conv, mul_ne_zero_iff] at hx hy
      rw [color_separates x y hx.1 hy.1 h.1, ih ys hx.2 hy.2 h.2]

end EarlySaturation

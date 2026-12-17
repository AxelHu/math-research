import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Conditioning on signed ratios and extracting the independent sparse
translations. All identities are for finite words of arbitrary length.
-/

noncomputable section
namespace MultiplicativeConvolutions

structure Letter where
  r : ℝ
  b : ℝ

namespace Letter

def act (f : Letter) (x : ℝ) := f.b + f.r * x

def seq (f g : Letter) : Letter := ⟨f.r * g.r, f.b + f.r * g.b⟩

theorem act_seq (f g : Letter) (x : ℝ) :
    (f.seq g).act x = f.act (g.act x) := by
  simp only [act, seq]
  ring

theorem pair_ratio (f g : Letter) : (f.seq g).r = (g.seq f).r :=
  mul_comm _ _

theorem distinct_exchange (f g : Letter) {x y : ℝ} (hx : f.act x = x)
    (hy : g.act y = y) (hf : f.r ≠ 1) (hg : g.r ≠ 1) (hne : x ≠ y) :
    (f.seq g).b ≠ (g.seq f).b := by
  have hfx : f.b = x - f.r*x := eq_sub_of_add_eq hx
  have hgy : g.b = y - g.r*y := eq_sub_of_add_eq hy
  have h : (f.seq g).b - (g.seq f).b = (1-f.r)*(1-g.r)*(x-y) := by
    simp only [seq, hfx, hgy]
    ring
  exact sub_ne_zero.mp (h.symm ▸
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hf.symm) (sub_ne_zero.mpr hg.symm))
      (sub_ne_zero.mpr hne))

theorem spare_difference (f g rest : Letter) (z : ℝ) :
    ((g.seq f).seq rest).act z - ((f.seq g).seq rest).act z =
    (g.seq f).b - (f.seq g).b := by
  simp only [act, seq]
  ring

/-- The averaged test is unchanged when a pair of equal-probability
letters is replaced by its canonical representative plus a fresh bit. -/
theorem fresh_coin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p A : ι → ℝ) {a b : ι} (hab : a ≠ b) (h : p a = p b) :
    (∑ i, p i * (if i = a ∨ i = b then (A a + A b)/2 else A i)) =
       ∑ i, p i * A i := by
  have hw (i : ι) :
      p i * (if i = a ∨ i = b then (A a + A b)/2 else A i) =
      p i * A i + (if a = i then p a * (A b-A a)/2 else 0) -
          (if b = i then p a * (A b-A a)/2 else 0) := by
    by_cases ha : i = a
    · subst i
      simp only [true_or, if_true, if_neg hab.symm, h]
      ring
    by_cases hb : i = b
    · subst i
      simp only [or_true, if_true, if_neg hab, h]
      ring
    simp [ha, hb, Ne.symm ha, Ne.symm hb]
  simp_rw [hw]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

def code : List Letter → ℝ → ℝ
  | [], z => z
  | f::fs, z => f.act (code fs z)

def ratio : List Letter → ℝ
  | [] => 1
  | f::fs => f.r * ratio fs

theorem append_act (u v : List Letter) (z : ℝ) :
    code (u ++ v) z = code u (code v z) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [code, ih]

theorem subtract_tail (u : List Letter) (z w : ℝ) :
    code u z - code u w = ratio u * (z-w) := by
  induction u with
  | nil => simp [code, ratio]
  | cons a u ih =>
    simp only [code, act, ratio]
    rw [mul_assoc, ← ih]
    ring

/-- The same ratio on the exchanged interval removes the suffix exactly. -/
theorem middle_swap (x u v y : List Letter) (huv : ratio u = ratio v) (z : ℝ) :
    code (x ++ (u ++ y)) z - code (x ++ (v ++ y)) z =
             ratio x * (code u 0 - code v 0) := by
  simp only [append_act]
  rw [subtract_tail]
  congr 1
  have he := subtract_tail u (code y z) 0
  rw [huv, ← subtract_tail] at he
  rw [sub_eq_iff_eq_add.mp he]; ring

/-- The second component is the selected spare translation per block. -/
def perturbed : List (Letter × ℝ) → ℝ → ℝ
  | [], z => z
  | (f, d)::xs, z => f.act (perturbed xs z) + d

def sparse : List (Letter × ℝ) → ℝ
  | [] => 0
  | (f, d)::xs => d + f.r * sparse xs

theorem split_code (x : List (Letter × ℝ)) (z : ℝ) :
    perturbed x z = code (x.map Prod.fst) z + sparse x := by
  induction x with
  | nil => simp [perturbed, code, sparse]
  | cons a x ih =>
    rcases a with ⟨f, d⟩
    simp only [perturbed, List.map_cons, code, sparse, ih, act]
    ring

end Letter
end MultiplicativeConvolutions

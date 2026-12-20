import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Finite sampling laws

Only finite probability spaces are needed in the random estimator.
`avg` is real expectation and `cavg` is complex expectation.
-/

namespace SpectralSampling
noncomputable section

structure Law (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace Law

variable {α β : Type*} [Fintype α] [Fintype β] (p : Law α)

def avg (f : α → ℝ) : ℝ := ∑ x, p.weight x * f x

def cavg (f : α → ℂ) : ℂ := ∑ x, (p.weight x : ℂ) * f x

theorem avg_const (r : ℝ) : p.avg (fun _ => r) = r := by
  rw [avg, ← Finset.sum_mul, p.total, one_mul]

theorem cavg_const (z : ℂ) : p.cavg (fun _ => z) = z := by
  rw [cavg, ← Finset.sum_mul, ← Complex.ofReal_sum, p.total]
  simp

theorem avg_add (f g : α → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : α → ℝ) :
    p.avg (fun x => a * f x) = a * p.avg f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem avg_sum (f : β → α → ℝ) :
    p.avg (fun x => ∑ y, f y x) = ∑ y, p.avg (f y) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_le {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.avg f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (h x)

theorem cavg_mul (z : ℂ) (f : α → ℂ) :
    p.cavg (fun x => z * f x) = z * p.cavg f := by
  simp only [cavg, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem cavg_sub (f g : α → ℂ) :
    p.cavg (fun x => f x - g x) = p.cavg f - p.cavg g := by
  simp only [cavg, mul_sub, Finset.sum_sub_distrib]

theorem cavg_sum (f : β → α → ℂ) :
    p.cavg (fun x => ∑ y, f y x) = ∑ y, p.cavg (f y) := by
  simp only [cavg, Finset.mul_sum]
  exact Finset.sum_comm

theorem cavg_re (f : α → ℂ) : (p.cavg f).re = p.avg (fun x => (f x).re) := by
  simp only [avg, cavg, Complex.re_sum, Complex.re_ofReal_mul]

theorem cavg_conj (f : α → ℂ) :
    p.cavg (fun x => starRingEnd ℂ (f x)) = starRingEnd ℂ (p.cavg f) := by
  simp [cavg, map_sum]

/-- Draw a first letter with law p and a second with a law depending on it. -/
def draw (q : α → Law β) : Law (α × β) where
  weight x := p.weight x.1 * (q x.1).weight x.2
  nonneg x := mul_nonneg (p.nonneg x.1) ((q x.1).nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]

theorem draw_avg (q : α → Law β) (f : α × β → ℝ) :
    (p.draw q).avg f = p.avg (fun x => (q x).avg (fun y => f (x, y))) := by
  simp only [avg, draw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem draw_cavg (q : α → Law β) (f : α × β → ℂ) :
    (p.draw q).cavg f = p.cavg (fun x => (q x).cavg (fun y => f (x, y))) := by
  simp only [cavg, draw, Fintype.sum_prod_type, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]

end Law
end
end SpectralSampling

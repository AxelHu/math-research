import PinnedProfiles.Covers

/-! Binary costs and the best residue class of microlevels in each spatial step. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


def two (x : ℝ) := (2:ℝ)^x

theorem two_pos (x : ℝ) : 0 < two x := Real.rpow_pos_of_pos (by norm_num) _

theorem two_mono {x y : ℝ} (h : x ≤ y) : two x ≤ two y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_one {x : ℝ} (h : 0 ≤ x) : 1 ≤ two x :=
  Real.one_le_rpow (by norm_num) h

theorem two_add (x y : ℝ) : two (x+y) = two x * two y :=
  Real.rpow_add (by norm_num) _ _

theorem two_mul (x y : ℝ) : two (x*y) = (two x)^y :=
  Real.rpow_mul (by norm_num) _ _

theorem two_nat (n : ℕ) : two n = (2:ℝ)^n := Real.rpow_natCast _ n

theorem product_two {I : Type*} (S : Finset I) (w : I → ℝ) :
    (∏ i ∈ S, two (w i)) = two (∑ i ∈ S, w i) := by
  induction S using Finset.induction_on with
  | empty => simp [two]
  | @insert a S ha ih => rw [prod_insert ha,sum_insert ha,ih,two_add]

/-- Given c rows of m tested depths, one residue collects its fair share
of the total usable rank. The values may be zero at arbitrary radial failures. -/
theorem select_offset (c m : ℕ) (hm : 0 < m) (w : ℕ → ℕ → ℝ) :
    ∃ h < m, (∑ o ∈ range c, ∑ t ∈ range m, w o t) ≤
      (m:ℝ) * (∑ o ∈ range c, w o h) := by
  obtain ⟨h,hh,hmax⟩ := exists_max_image (range m)
    (fun t => ∑ o ∈ range c, w o t) (nonempty_range_iff.mpr hm.ne')
  refine ⟨h,mem_range.mp hh,?_⟩
  rw [sum_comm]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

/-- Number of dyadic subdivisions in one spatial macro step.
Here c = C₀−5, counting offsets o=0,...,C₀−6. -/
def width (c m : ℕ) : ℕ := (c+5)*m

def credit (c m : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ o ∈ range c, ∑ t ∈ range m, w o t

def overhead (c m : ℕ) (d κ : ℝ) := ((c:ℝ)+2)*κ + 2*d*m

def logCap (c m : ℕ) (d κ : ℝ) (w : ℕ → ℕ → ℝ) :=
  d * width c m + overhead c m d κ - credit c m w

theorem credit_bound {c m : ℕ} {d : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ o < c, ∀ t < m, w o t ≤ d) :
    credit c m w ≤ (c:ℝ) * (m*d) := by
  unfold credit
  have ht := sum_le_sum (s := range c) (fun o ho => sum_le_sum (s := range m)
    fun t ht => hw o (mem_range.mp ho) t (mem_range.mp ht))
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

theorem logCap_nonneg {c m : ℕ} {d κ : ℝ} {w : ℕ → ℕ → ℝ} (hd : 0 ≤ d)
    (hk : 0 ≤ κ) (hw : ∀ o < c, ∀ t < m, w o t ≤ d) :
    0 ≤ logCap c m d κ w := by
  have hm : 0 ≤ d*m := by positivity
  have hh : 0 ≤ ((c:ℝ)+2)*κ := by positivity
  unfold logCap width overhead
  push_cast
  linarith only [credit_bound hw,hm,hh]

end PinnedProfiles

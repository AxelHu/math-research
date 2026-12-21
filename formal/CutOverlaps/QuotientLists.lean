import CutOverlaps.QuotientMass

/-! A light word needs only one representative. All the other
points of the cylinder are charged to its same ball whenever
they lie on the same compatibility list. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (u : Axis K) {a d : ℕ}

def qualified (d : ℕ) (t : ℝ) (w : Word A a) :=
  d ≤ Natural.L s a (extend w) ∧
    ∃ x : Path A, block 0 a x = w ∧
      localMass p.law (sight r norm u.val) (diameter K * period d) x ≤ tolerance t

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem admitted (z : Space K) (y : Path A)
    (long : d ≤ Natural.L s a (extend (block 0 a y)))
    (ok : compatible s c d u.val z (block 0 a y)) :
    (2:ℝ)^d * dist (sight r norm u.val y) z ≤ 2*extent K+4 := by
  let C := Natural.B s c a y
  have n := ok.resolve_left (not_lt.mpr long)
  rw [Natural.same_translation (read_extend _)] at n
  unfold Natural.L at long
  rw [multiply_depends s _ (read_extend _)] at long
  have err : (2:ℝ)^d * dist (Natural.code r norm y) C ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Natural.error r norm y a) (by positivity)).trans
    rw [period,tolerance_nat,div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) long
  have tail : dist (sight r norm u.val y) (project u.val C) ≤
      2 * dist (Natural.code r norm y) C :=
    view_dist (⟨u.val,Or.inr u.property⟩ : Mode K) _ _
  have pos : 0 ≤ (2:ℝ)^d := by positivity
  change (2:ℝ)^d * dist (project u.val C) z ≤ _ at n
  exact (mul_le_mul_of_nonneg_left (dist_triangle _ (project u.val C) _) pos).trans
    (by linarith only [err,n,mul_le_mul_of_nonneg_left tail pos])

open Finset
theorem list_mass (d : ℕ) (z : Space K) (a : ℕ) (t : ℝ) :
    (∑ w ∈ (univ.filter (compatible s c d u.val z)).filter
      (qualified (a := a) p r norm u d t), wordProb p w) ≤ tolerance t := by
  rw [mass_words]
  let S := {y : Path A | compatible s c d u.val z (block 0 a y) ∧
    qualified p r norm u d t (block 0 a y)}
  simp only [mem_filter,mem_univ,true_and]
  change p.law.real S ≤ _
  have near (y : Path A) (hy : y ∈ S) :
      (2:ℝ)^d * dist (sight r norm u.val y) z ≤ 2*extent K+4 :=
    admitted r norm u z y hy.2.1 hy.1
  rcases S.eq_empty_or_nonempty with empty|live
  · rw [empty,measureReal_empty]
    exact (tolerance_pos _).le
  obtain ⟨y,hy⟩ := live
  obtain ⟨w,hw,cost⟩ := hy.2.2
  have win : w ∈ S := by
    unfold S
    rw [Set.mem_setOf_eq,hw]
    exact hy
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans cost
  intro x hx
  change dist (sight r norm u.val x) (sight r norm u.val w) < diameter K * period d
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^d by positivity)
  have e := dist_triangle (sight r norm u.val x) z (sight r norm u.val w)
  rw [dist_comm z] at e
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one,diameter]
  linarith only [near x hx,near w win,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^d)]

end CutOverlaps.Dictionary.Past.Quotient

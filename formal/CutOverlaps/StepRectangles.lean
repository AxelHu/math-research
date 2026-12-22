import CutOverlaps.StepPlaneInput

/-! Sliding averages on a rectangular mesh. Interchanging the
coordinates handles the second half of each dyadic refinement. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

abbrev GridPoint := ℤ × ℤ

def smooth (d e : ℕ) (f : GridPoint → ℝ) (z : GridPoint) :=
  average e (fun b => average d (fun a => f (a,b)) z.1) z.2

theorem smooth_swap (d e : ℕ) (f : GridPoint → ℝ) (z : GridPoint) :
    smooth d e f z = smooth e d (f ∘ Prod.swap) z.swap := by
  unfold smooth average
  simp only [Function.comp_apply,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

variable {d e : ℕ} {f : GridPoint → ℝ}

theorem smooth_mem (hd : 0 < d) (he : 0 < e) (hf : ∀ z, f z ∈ Icc 0 1) (z : GridPoint) :
    smooth d e f z ∈ Icc 0 1 :=
  average_mem he (fun b => average_mem hd (fun a => hf (a,b)) _) _

def gap (z w : GridPoint) : ℝ := |(z.1:ℝ)-w.1| + |(z.2:ℝ)-w.2|

theorem smooth_bound (hd : 0 < d) (de : d ≤ e) (hf : ∀ z, f z ∈ Icc 0 1)
    (z w : GridPoint) :
    |smooth d e f z - smooth d e f w| * d ≤ gap z w := by
  have he := hd.trans_le de
  let v : GridPoint := (w.1,z.2)
  have h : |smooth d e f z - smooth d e f v| * d ≤ |(z.1:ℝ)-w.1| := by
    rw [smooth_swap,smooth_swap d e f v]
    exact average_dist hd (fun a => average_mem he (fun b => hf (a,b)) _) _ _
  have k : |smooth d e f v - smooth d e f w| * d ≤ |(z.2:ℝ)-w.2| :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr de) (abs_nonneg _)).trans
      (average_dist he (fun b => average_mem hd (fun a => hf (a,b)) _) _ _)
  have tri := mul_le_mul_of_nonneg_right
    (abs_sub_le (smooth d e f z) (smooth d e f v) (smooth d e f w)) (Nat.cast_nonneg (α := ℝ) d)
  rw [add_mul] at tri
  exact tri.trans (add_le_add h k)

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

def box (x : X → GridPoint) (d e : ℕ) (z : GridPoint) :=
  window (fun y => (x y).1) d z.1 ∩ window (fun y => (x y).2) e z.2

def mass (d e : ℕ) (z : GridPoint) := μ.real (box x d e z)

theorem mass_add (d e : ℕ) (z : GridPoint) :
    mass μ x (d+d) e z = mass μ x d e z + mass μ x d e (z.1-d,z.2) := by
  have eq : box x (d+d) e z = box x d e z ∪ box x d e (z.1-d,z.2) := by
    ext y
    simp only [box,window,mem_setOf_eq,mem_inter_iff,mem_union,Nat.cast_add]
    omega
  have h : Disjoint (box x d e z) (box x d e (z.1-d,z.2)) :=
    Set.disjoint_left.mpr fun _ i j => i.1.1.not_ge j.1.2
  unfold mass
  rw [eq,measureReal_union h (Set.to_countable _).measurableSet]

theorem mass_live {i j d e : ℕ} {y : X} (hi : i < d) (hj : j < e)
    (h : 0 < μ.real ((label x).atPoint y)) :
    0 < mass μ x d e ((x y).1+i,(x y).2+j) := by
  refine h.trans_le (measureReal_mono ?_)
  intro t ht
  change x t = x y at ht
  simp only [box,window,mem_inter_iff,mem_setOf_eq,ht]
  omega

end CutOverlaps.Step.Plane

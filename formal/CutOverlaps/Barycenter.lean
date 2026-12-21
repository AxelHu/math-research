import CutOverlaps.PriceLedger

/-! Conditional centers for finite Euclidean observations. The terminal
center is averaged on the coarse cells using the actual reference law. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger
open Transfer

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] (Q : Measure F) [IsProbabilityMeasure Q]
    (C : Cells F) (f : F → Space K)

def center (x : F) :=
  let p := Kernel.sample Q (C.atPoint x)
  ∑ i, p.weight i • f (p.value i)

theorem center_stable {x y : F} (hy : y ∈ C.atPoint x) :
    center Q C f y = center Q C f x := by
  unfold center
  rw [C.stable hy]

theorem center_dist (x : F) (z : Space K) :
    dist z (center Q C f x) ≤ avg Q C (fun y => dist z (f y)) x := by
  let p := Kernel.sample Q (C.atPoint x)
  have e : z-center Q C f x = ∑ i, p.weight i • (z-f (p.value i)) := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib,←sum_smul,p.one,one_smul]
    rfl
  rw [dist_eq_norm,e]
  refine (norm_sum_le _ _).trans_eq ?_
  change _ = ∑ i, p.weight i * dist z (f (p.value i))
  exact sum_congr rfl fun i _ => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p.positive i),dist_eq_norm]

def scatter (x : F) := avg Q C (fun y => dist (f x) (f y)) x

theorem avg_triangle {x : F} (z : Space K) :
    avg Q C (fun y => dist (f y) z) x ≤ scatter Q C f x + dist (f x) z := by
  have h (y : F) : dist (f y) z ≤ dist (f x) (f y) + dist (f x) z :=
    dist_triangle_left _ _ _
  unfold scatter
  conv_rhs => rhs; rw [←avg_fixed Q C x (dist (f x) z)]
  rw [←avg_add,sample_eq,sample_eq]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun _ => h _

theorem centered {x : F} (live : 0 < Q.real (C.atPoint x)) :
    avg Q C (fun y => dist (f y) (center Q C f y)) x ≤ 2*scatter Q C f x := by
  have e : avg Q C (fun y => dist (f y) (center Q C f y)) x =
      avg Q C (fun y => dist (f y) (center Q C f x)) x :=
    avg_equal Q live fun _ hy => by rw [center_stable Q C f hy]
  rw [e]
  have a : dist (f x) (center Q C f x) ≤ scatter Q C f x := center_dist Q C f _ _
  exact (avg_triangle Q C f _).trans (by linarith only [a])

theorem average_move {B : Cells F} (h : B.refines C)
    {x : F} (live : 0 < Q.real (C.atPoint x)) :
    avg Q C (fun y => dist (center Q B f y) (center Q C f y)) x ≤
      2*scatter Q C f x := by
  have e : avg Q C (fun y => dist (center Q B f y) (center Q C f y)) x ≤
      avg Q C (avg Q B fun z => dist (center Q C f x) (f z)) x := by
    refine avg_mono Q live fun y hy => ?_
    rw [center_stable Q C f hy,dist_comm]
    exact center_dist Q B f _ _
  rw [tower Q h live] at e
  refine e.trans (le_trans ?_ (centered Q C f live))
  exact avg_mono Q live fun y hy => by rw [center_stable Q C f hy,dist_comm]

theorem average_error {B : Cells F} (h : B.refines C)
    {x : F} (live : 0 < Q.real (C.atPoint x)) :
    avg Q C (fun y => dist (f y) (center Q B f y)) x ≤ 4*scatter Q C f x := by
  have e := add_le_add (centered Q C f live) (average_move Q C f h live)
  rw [←avg_add] at e
  refine le_trans (avg_mono Q live ?_) (e.trans (by linarith only))
  exact fun _ _ => dist_triangle_right _ _ _

end CutOverlaps.Dictionary.Ledger

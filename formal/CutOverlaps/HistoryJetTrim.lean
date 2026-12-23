import CutOverlaps.HistoryJetOrder

/-! Separate the low degree detected by the independent marker
fields from the larger approximation degree chosen after the jet
order. Only the low degree is charged for identification. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}

def restrict (h : d ≤ D) (p : Coeff s D) : Coeff s d :=
  fun z => p (z.1, Fin.castLE (Nat.succ_le_succ h) z.2)

def trim (d : ℕ) (p : Coeff s D) : Coeff s D :=
  fun z => if z.2.val ≤ d then p z else 0

def High (d : ℕ) (p : Coeff s D) (ε : ℝ) : Prop :=
  ∀ z, d < z.2.val → |p z| ≤ ε

theorem trim_sum (h : d ≤ D) (p : Coeff s D) (i : Fin s) (x : ℝ) :
    (∑ j : Fin (D+1), trim d p (i,j) * x^j.val) =
    ∑ j : Fin (d+1), restrict h p (i,j) * x^j.val := by
  let e := Fin.castLE (Nat.succ_le_succ h)
  let S := Finset.univ.image e
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (@Fin.val (D+1)) eq)
  have outside (j : Fin (D+1)) (_ : j ∈ Finset.univ) (hj : j ∉ S) :
      trim d p (i,j) * x^j.val = 0 := by
    have lt : ¬ j.val ≤ d := fun le => hj
      (Finset.mem_image.mpr ⟨⟨j.val,Nat.lt_succ_of_le le⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp only [trim,if_neg lt,zero_mul]
  rw [←Finset.sum_subset (Finset.subset_univ S) outside,Finset.sum_image inj.injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trim,if_pos (show (e j).val ≤ d from Nat.le_of_lt_succ j.isLt)]
  rfl

theorem trim_product (h : d ≤ D) (p : Coeff s D) (l : List (Fin s)) (x : ℝ) :
    markerProduct C (@Fin.val (D+1)) l (x,trim d p) =
    markerProduct C (@Fin.val (d+1)) l (x,restrict h p) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [markerProduct,ih,trim_sum h]

theorem trim_norm (d : ℕ) (p : Coeff s D) : ‖trim d p‖ ≤ ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (fun z => ?_)
  unfold trim
  split
  · exact norm_le_pi_norm p z
  rw [norm_zero]
  exact norm_nonneg _

theorem restrict_norm (h : d ≤ D) (p : Coeff s D) : ‖restrict h p‖ ≤ ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (fun z => ?_)
  exact norm_le_pi_norm p _

theorem remove (p : Coeff s D) (nn : 0 ≤ ε) (small : High d p ε) :
    ‖p - trim d p‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg nn).mpr (fun z => ?_)
  rw [Pi.sub_apply,trim]
  split
  · rw [sub_self,norm_zero]; exact nn
  next h =>
    rw [sub_zero,Real.norm_eq_abs]
    exact small z (not_le.mp h)

end CutOverlaps.History.Recovery

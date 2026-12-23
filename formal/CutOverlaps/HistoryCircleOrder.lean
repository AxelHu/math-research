import CutOverlaps.HistoryDirectMarkers
import CutOverlaps.HistoryJetOrder

/-! A truncated tuple retains the low-degree column of every
marker. Both products use the same reverse temporal order. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

open Recovery (order order_next)

abbrev Coeff (s d : ℕ) := Fin s × Fin (d+1) → ℂ

abbrev flow (C : Fin s → MarkerChart I) (d k : ℕ) :=
  markerProduct C (@Fin.val (d+1)) (order s k)

abbrev move (C : Fin s → MarkerChart I) (d : ℕ) (i : Fin s) :=
  markerProduct C (@Fin.val (d+1)) [i]

theorem flow_step (hk : k < s) (p : Coeff s d) (x : ℂ) :
    flow C d (k+1) (x,p) = move C d ⟨k,hk⟩ (flow C d k (x,p),p) := by
  unfold flow
  rw [order_next hk]
  rfl

def column (p : Coeff s d) (i : Fin s) (j : Fin (d+1)) := p (i,j)

def applyStep (c : MarkerChart I) (p : Fin (d+1) → ℂ) (x : ℂ) :=
  c.L (c.C x + ∑ j, p j * (c.C x)^j.val)

theorem move_eq (C : Fin s → MarkerChart I) (i : Fin s) (p : Coeff s d) (x : ℂ) :
    move C d i (x,p) = applyStep (C i) (column p i) x := rfl

def restrict (h : d ≤ D) (p : Coeff s D) : Coeff s d :=
  fun z => p (z.1, Fin.castLE (Nat.succ_le_succ h) z.2)

def trim (d : ℕ) (p : Coeff s D) : Coeff s D :=
  fun z => if z.2.val ≤ d then p z else 0

def High (d : ℕ) (p : Coeff s D) (ε : ℝ) : Prop :=
  ∀ z, d < z.2.val → ‖p z‖ ≤ ε

theorem trim_sum (h : d ≤ D) (p : Coeff s D) (i : Fin s) (x : ℂ) :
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

theorem trim_product (h : d ≤ D) (p : Coeff s D) (l : List (Fin s)) (x : ℂ) :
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
    rw [sub_zero]
    exact small z (not_le.mp h)

variable {p q : Coeff s D}

def Detects (C : Fin s → MarkerChart I) (d n : ℕ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ I, ∀ p q : Coeff s d, ‖p‖ < L → ‖q‖ < L →
    ∀ ε : ℝ, (∀ j ≤ n,
      ‖iteratedDeriv j (fun t => flow C d s (t,q)) x -
       iteratedDeriv j (fun t => flow C d s (t,p)) x‖ ≤ ε) →
      ‖q - p‖ ≤ ε / L

theorem full_norm (hd : d ≤ D) (pos : 0 ≤ h) (a : High d p h) (b : High d q h) :
    ‖q-p‖ ≤ 2*h + ‖restrict hd q - restrict hd p‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro z
  by_cases lo : z.2.val ≤ d
  · let j : Fin (d+1) := ⟨z.2.val,Nat.lt_succ_of_le lo⟩
    have e : (q-p) z = (restrict hd q - restrict hd p) (z.1,j) := rfl
    rw [e]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by positivity))
  rw [Pi.sub_apply]
  refine (norm_sub_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [two_mul]
  exact add_le_add (b _ (not_le.mp lo)) (a _ (not_le.mp lo))


end CutOverlaps.History.Circle

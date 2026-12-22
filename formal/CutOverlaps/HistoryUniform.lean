import HolomorphicOverlaps.PlaneEstimate
import CutOverlaps.ReturnCounts

/-! The sample space for resampling is the set of all assignments to the
selected slots. The reference law remains uniform, even though witnesses
for the first return will be chosen only on the successful assignments. -/
noncomputable section
open Set HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}

abbrev Rows (U : Type) (k : ℕ) := Fin k → U

def equal (_w : Rows U k) : ℝ := (Fintype.card (Rows U k) : ℝ)⁻¹

def visible (a : U) (j : ℕ) (w : Rows U k) : Rows U k :=
  fun i => if i.val < j then w i else a

omit [Fintype U] [DecidableEq U] in
theorem visible_zero (a : U) (w : Rows U k) : visible a 0 w = fun _ => a := by
  funext i
  simp [visible]

omit [DecidableEq U] in
theorem equal_nonneg (w : Rows U k) : 0 ≤ equal w := by
  unfold equal
  positivity

omit [DecidableEq U] in
theorem equal_total [Nonempty U] : (∑ w : Rows U k, equal w) = 1 := by
  have hp : (0:ℝ) < Fintype.card (Rows U k) := by exact_mod_cast Fintype.card_pos
  simp only [equal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hp.ne'

def permute (j : Fin k) (u v : U) : Equiv.Perm (Rows U k) :=
  Equiv.piCongrRight fun i => if i = j then Equiv.swap u v else Equiv.refl U

omit [Fintype U] in
theorem permute_at (j : Fin k) (u v : U) (w : Rows U k) :
    permute j u v w j = Equiv.swap u v (w j) := by
  simp [permute]

omit [Fintype U] in
theorem visible_permute (a : U) (j : Fin k) (u v : U) (w : Rows U k) :
    visible a j.val (permute j u v w) = visible a j.val w := by
  funext i
  by_cases h : i.val < j.val
  · have hn : i ≠ j := Fin.ne_of_lt h
    simp [visible,h,permute,hn]
  simp [visible,h]

theorem slice_const (a : U) (j : Fin k) (u v : U) (x : Rows U k) :
    joint equal (fun w => w j) (visible a j.val) u x =
    joint equal (fun w => w j) (visible a j.val) v x := by
  simp only [joint, aggregate_apply, Prod.mk.injEq]
  apply Fintype.sum_equiv (permute j u v)
  intro w
  have h : Equiv.swap u v (w j) = v ↔ w j = u := by
    rw [← (Equiv.swap u v).injective.eq_iff (a := w j) (b := u), Equiv.swap_apply_left]
  simp only [visible_permute, permute_at, h, equal]

theorem slice_weight (a : U) (j : Fin k) (u : U) (x : Rows U k) :
    joint equal (fun w => w j) (visible a j.val) u x =
    (Fintype.card U : ℝ)⁻¹ * aggregate (visible a j.val) equal x := by
  letI : Nonempty U := ⟨a⟩
  have hp : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [← joint_marginal equal (fun w : Rows U k => w j) (visible a j.val)]
  unfold marginal
  have h : ∀ v : U, joint equal (fun w => w j) (visible a j.val) v x =
      joint equal (fun w => w j) (visible a j.val) u x := fun v => slice_const a j v u x
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hp.ne']

def reveal (a : U) (j : Fin k) :
    Reveal (equal (k := k)) (visible a j.val) (visible a (j.val+1)) U where
  symbol w := w j
  law _ := (Fintype.card U : ℝ)⁻¹
  positive u := by
    letI : Nonempty U := ⟨u⟩
    positivity
  independent := slice_weight a j
  refines := by
    intro w v h
    refine ⟨by simpa [visible] using congrFun h j, ?_⟩
    funext i
    by_cases hi : i.val < j.val
    · simpa [visible,hi, Nat.lt_succ_of_lt hi] using congrFun h i
    simp [visible,hi]

end CutOverlaps.History

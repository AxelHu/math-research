import CutOverlaps.HiddenTilt

/-! A score read at the fine physical cell must be a function of
the fine label, even when the projected grid cuts that cell. Use a
fixed representative before projecting. This changes entropy by a
constant depending on the ambient dimension only. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]

def center (k : ℕ) (z : K → ℤ) : Space K :=
  if h : ∃ x, (Natural.grid K).cell k x = z then h.choose else 0

def snap (k : ℕ) (x : Space K) := center k ((Natural.grid K).cell k x)

theorem same_snap (k : ℕ) (x : Space K) :
    (Natural.grid K).cell k (snap k x) = (Natural.grid K).cell k x := by
  have h : ∃ y, (Natural.grid K).cell k y = (Natural.grid K).cell k x := ⟨x,rfl⟩
  rw [snap,center,dif_pos h]
  exact h.choose_spec

def Mode (K : Type*) [Fintype K] := {u : Space K // u = 0 ∨ ‖u‖ = 1}

def view (u : Mode K) (x : Space K) := project u.val x

theorem view_dist (u : Mode K) (x y : Space K) :
    dist (view u x) (view u y) ≤ 2 * dist x y := by
  have b : ‖u.val‖ ≤ 1 := by
    rcases u.property with hu|hu
    · simp [hu]
    exact hu.le
  rw [view,view,project,project,dist_eq_norm,dist_eq_norm,sub_sub_sub_comm,
    ←sub_smul,←inner_sub_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have a : ‖⟪u.val,x-y⟫‖ ≤ ‖x-y‖ := (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) b)
  linarith only [(mul_le_of_le_one_right (norm_nonneg ⟪u.val,x-y⟫) b).trans a]

theorem view_zero (u : Mode K) : view u 0 = 0 := by simp [view,project]

def resolution (K : Type*) [Fintype K] := ⌈2*extent K⌉₊
def blur (K : Type*) [Fintype K] := Natural.fee K (3*resolution K)

theorem view_near (u : Mode K) (k : ℕ) (x : Space K) :
    (2:ℝ)^k * dist (view u x) (view u (snap k x)) ≤ resolution K := by
  refine (mul_le_mul_of_nonneg_left (view_dist _ _ _) (by positivity)).trans ?_
  have b : (2:ℝ)^k * dist x (snap k x) ≤ extent K :=
    (Natural.grid K).small _ _ _ (same_snap _ _).symm
  exact (show (2:ℝ)^k * (2 * dist x (snap k x)) ≤ 2*extent K by
    linarith only [b]).trans (Nat.le_ceil _)

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (k : ℕ)

theorem H_close (X Y : F → Space K)
    (h : ∀ x, (2:ℝ)^k * dist (X x) (Y x) ≤ resolution K) :
    H P k X ≤ H P k Y + blur K := by
  let M := label (fun x => (Natural.grid K).cell k (X x))
  let D := label (fun x => (Natural.grid K).cell k (Y x))
  have e := Shared.signal P M (blank _) D
  rw [pair_unit] at e
  have upper : entropy P Set.univ M D ≤ blur K := by
    apply Natural.bounded_read P (fun _ => k) X (3*resolution K)
    · intro x z
      simp only [Prod.mk.injEq,true_and]
      rfl
    · exact fun _ _ _ => rfl
    intro x z hz
    have g : (2:ℝ)^k * dist (Y x) (Y z) ≤ extent K :=
      (Natural.grid K).small _ _ _ (show (Natural.grid K).cell k (Y z) =
        (Natural.grid K).cell k (Y x) from hz).symm
    have b : 2*extent K ≤ resolution K := Nat.le_ceil _
    have hx := h x
    have hz' := h z
    have pos : 0 ≤ (2:ℝ)^k := by positivity
    have a := mul_le_mul_of_nonneg_left
      (dist_triangle4 (X x) (Y x) (Y z) (X z)) pos
    rw [dist_comm (Y z) (X z)] at a
    push_cast
    have nn : 0 ≤ extent K := by unfold extent; positivity
    linarith only [g,hx,hz',a,b,nn]
  exact e.trans (by rw [add_comm]; exact add_le_add le_rfl upper)

end CutOverlaps.Dictionary.Packet

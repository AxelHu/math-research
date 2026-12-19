import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Tactic

/-! Quantize one equation at a time, after the preceding corrections.
Only the current inverse pivot is paid at each step. -/
noncomputable section
namespace MovingExceptions.Strips
open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def Rows (R : Fin n → E →L[ℝ] ℝ) : E →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => (R i).toLinearMap

@[simp] theorem rows_apply (R : Fin n → E →L[ℝ] ℝ) (x : E) (i : Fin n) :
    Rows R x i = R i x := rfl

def Separated (R : Fin n → E →L[ℝ] ℝ) (p : ℝ) : Prop :=
  ∀ i, ∃ v, ‖v‖ ≤ 1 ∧ (∀ j < i, R j v = 0) ∧ p ≤ |R i v|

variable {p : ℝ}

theorem Separated.init {R : Fin (n+1) → E →L[ℝ] ℝ} (h : Separated R p) :
    Separated (fun i : Fin n => R i.castSucc) p := by
  intro i
  obtain ⟨v,hv,hz,hl⟩ := h i.castSucc
  exact ⟨v,hv,fun j hj => hz j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj),hl⟩

theorem Separated.snoc {R : Fin n → E →L[ℝ] ℝ} (h : Separated R p)
    {f : E →L[ℝ] ℝ} {v : E} (hv : ‖v‖ ≤ 1) (hz : ∀ j, R j v = 0)
    (hl : p ≤ |f v|) : Separated (Fin.snoc R f) p := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    refine ⟨v,hv,?_,by simpa using hl⟩
    intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast k => simp [hz]
  | cast i =>
    obtain ⟨y,hy,hz',hy'⟩ := h i
    refine ⟨y,hy,?_,by simpa using hy'⟩
    intro j
    induction j using Fin.lastCases with
    | last => exact fun hlt => (not_lt_of_ge (Fin.le_last _) hlt).elim
    | cast k => simpa using hz' k

/-- Move to one prescribed level while preserving all preceding equations. -/
theorem correct {R : Fin (n+1) → E →L[ℝ] ℝ} (h : Separated R p)
    (hp : 0 < p) (x : E) (a : ℝ) :
    ∃ y, (∀ i : Fin n, R i.castSucc y = R i.castSucc x) ∧ R (Fin.last n) y = a ∧
      dist x y ≤ |a - R (Fin.last n) x| / p := by
  obtain ⟨v,hv,hz,hl⟩ := h (Fin.last n)
  let f := R (Fin.last n)
  have hfv : f v ≠ 0 := abs_pos.mp (hp.trans_le hl)
  let c := (a - f x) / f v
  refine ⟨x + c • v,?_,?_,?_⟩
  · intro i
    simp [hz i.castSucc (Fin.castSucc_lt_last i)]
  · change f (x + c • v) = a
    rw [map_add,map_smul,smul_eq_mul,show c * f v = a - f x from div_mul_cancel₀ _ hfv]
    ring
  · rw [add_comm x,dist_add_self_right,norm_smul,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) hv).trans
    unfold c
    rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp hl

theorem Separated.onto {R : Fin n → E →L[ℝ] ℝ} (h : Separated R p)
    (hp : 0 < p) : Function.Surjective (Rows R) := by
  induction n with
  | zero => exact fun y => ⟨0,funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro y
    obtain ⟨x,hx⟩ := ih h.init (fun i => y i.castSucc)
    obtain ⟨z,hz,hl,_⟩ := correct h hp x (y (Fin.last n))
    refine ⟨z,funext ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact hl
    | cast j => exact (hz j).trans (congrFun hx j)

theorem Separated.dim [FiniteDimensional ℝ E] {R : Fin n → E →L[ℝ] ℝ}
    (h : Separated R p) (hp : 0 < p) :
    finrank ℝ (Rows R).ker = finrank ℝ E - n := by
  have hd := (Rows R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (h.onto hp),finrank_top,finrank_pi,
    Fintype.card_fin] at hd
  omega

end MovingExceptions.Strips

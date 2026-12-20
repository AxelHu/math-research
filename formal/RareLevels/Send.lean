import RareLevels.Rows

/-! Each grouped assignment used in the bound is an actual assignment
of the raw rows. In particular the common row can be sent only once. -/

noncomputable section
namespace RareLevels.Two.Rows
open Finset

variable {I : Type*} {R : Rows I}

theorem rare_size (h : R.Valid) (c j : Bool) (i : Option I) :
    size R.s R.t R.f R.g R.both R.free c j i = R.rare c j i := by
  cases i with
  | none => rfl
  | some i =>
    have h₁ := h.height i
    have h₂ := h.left
    have h₃ := h.right
    cases c <;> cases j <;> simp [size,s,t,f,g,both,rare] <;> field_simp

theorem allocation (h : R.Valid) (x : Bool → Option I → Bool) (z : Option I → Option Bool)
    (i : Option I) :
    R.firstChoice x z i + ∑ j, ratio R.s R.t j i * R.rareChoice x z j i =
    R.first i * (R.l i + R.r i + R.m i) := by
  cases i with
  | none => simp [firstChoice,first,ratio]
  | some i =>
    have h₁ := h.left
    have h₂ := h.right
    have h₃ : (if x true (some i) then 0 else R.l (some i)) +
        (if x true (some i) then R.l (some i) else 0) = R.l (some i) := by
      split <;> simp
    have h₄ : (if x false (some i) then 0 else R.r (some i)) +
        (if x false (some i) then R.r (some i) else 0) = R.r (some i) := by
      split <;> simp
    have h₅ : (if z (some i) = none then R.m (some i) else 0) +
        (if z (some i) = some true then R.m (some i) else 0) +
        (if z (some i) = some false then R.m (some i) else 0) = R.m (some i) := by
      cases z (some i) with
      | none => simp
      | some j => cases j <;> simp
    simp only [firstChoice,first,Fintype.sum_bool,ratio,s,t,rareChoice,
      Bool.false_eq_true,if_false,if_true]
    rw [← mul_assoc,div_mul_cancel₀ _ h₁.ne',
      ← mul_assoc (R.h i/R.G),div_mul_cancel₀ _ h₂.ne']
    linarith only [congrArg (fun a => R.h i*a) h₃,
      congrArg (fun a => R.h i*a) h₄,congrArg (fun a => R.h i*a) h₅]

variable [Fintype I]

theorem raw_feasible {q : ℝ} (h : R.Valid) (hs : R.safe q) :
    feasible q R.axis R.s R.t R.f R.g R.both R.free := by
  classical
  intro c S
  let x (j : Bool) (i : Option I) := decide (i ∈ S j)
  let z (i : Option I) : Option Bool := if i ∈ S c then some c else none
  let d := size R.s R.t R.f R.g R.both R.free c
  have h₁ (j : Bool) (i : Option I) :
      R.rareChoice x z j i = if i ∈ S j then d j i else 0 := by
    unfold d
    rw [rare_size h]
    cases c <;> cases j <;> by_cases hs' : i ∈ S true <;> by_cases ht' : i ∈ S false <;>
      simp [rareChoice,x,z,rare,hs',ht']
  have h₂ (j : Bool) : ∑ i, R.rareChoice x z j i = ∑ i ∈ S j, d j i := by
    simp_rw [h₁]
    simp
  have h₃ : R.main + ∑ i, R.firstChoice x z i =
      R.axis - ∑ j, ∑ i ∈ S j, ratio R.s R.t j i * d j i := by
    have h₄ := sum_congr (rfl : (univ : Finset (Option I)) = univ) fun i _ => allocation h x z i
    rw [sum_add_distrib,sum_comm] at h₄
    have h₅ (j : Bool) : ∑ i, ratio R.s R.t j i * R.rareChoice x z j i =
        ∑ i ∈ S j, ratio R.s R.t j i*d j i := by
      simp_rw [h₁]
      simp [mul_ite]
    simp_rw [h₅] at h₄
    rw [Fintype.sum_option (fun i => R.first i*(R.l i+R.r i+R.m i))] at h₄
    simp only [first,zero_mul,zero_add,mul_add] at h₄
    unfold axis f g both
    linarith only [h₄]
  have h₄ : 0 ≤ R.main + ∑ i, R.firstChoice x z i := by
    refine add_nonneg h.axis (sum_nonneg fun i _ => ?_)
    have h₅ : 0 ≤ R.first i := by cases i; exact le_rfl; exact (h.height _).le
    exact mul_nonneg h₅ (add_nonneg
      (add_nonneg (by split; exact le_rfl; exact h.L i) (by split; exact le_rfl; exact h.R' i))
      (by split; exact h.M i; exact le_rfl))
  rw [h₃] at h₄
  have h₅ := hs x z
  rw [h₃] at h₅
  simp_rw [h₂] at h₅
  exact ⟨sub_nonneg.mp h₄,h₅⟩

end RareLevels.Two.Rows

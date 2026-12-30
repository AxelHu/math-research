module

public import PriceLine.Crossing

/-!
# Double counting the two descriptions along a path

Sites are numbered 0 through n. Edge j is the cut after site j,
so it crosses the first j+1 sites. In the reversed order the cut has
n-j predecessors.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Real

variable {n : ℕ}

/-- Sum of lengths strictly before the specified site. -/
def before (l : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j : Fin n, if j.val < i.val then l j else 0

def after (l : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j : Fin n, if i.val ≤ j.val then l j else 0

theorem before_after (l : Fin n → ℝ) (i : Fin (n+1)) :
    before l i + after l i = ∑ j, l j := by
  rw [before,after,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j.val i.val with h | h
  · simp [h,h.not_ge]
  simp [h,h.not_gt]

theorem before_step (l : Fin n → ℝ) (i : Fin n) :
    before l i.succ = before l i.castSucc + l i := by
  have he (j : Fin n) :
      (if j.val < i.succ.val then l j else 0) =
      (if j.val < i.castSucc.val then l j else 0) + (if j = i then l j else 0) := by
    by_cases h : j = i
    · subst j
      simp
    have hn : j.val ≠ i.val := fun he => h (Fin.ext he)
    have hi : j.val < i.succ.val ↔ j.val < i.castSucc.val := by simp; omega
    simp only [hi,ite_eq_right h,add_zero]
  simp only [before,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem after_step (l : Fin n → ℝ) (i : Fin n) :
    after l i.castSucc = l i + after l i.succ := by
  linarith only [before_after l i.succ,before_after l i.castSucc,before_step l i]

variable {C : Type*} [Group C] {A : Fin (n+1) → Type*} [∀ i, Group (A i)]
variable (l : ∀ i, C →* A i)

/-- The cost of one digit sent in each direction, at the indicated
distances from the endpoints. -/
def reports (a b : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, (a i * width l i + b i * width (backward l) i.rev)

theorem reports_mono {a b a' b' : Fin (n+1) → ℝ} (ha : ∀ i, a i ≤ a' i)
    (hb : ∀ i, b i ≤ b' i) : reports l a b ≤ reports l a' b' :=
  sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_right (ha i) (width_nonneg _ _))
    (mul_le_mul_of_nonneg_right (hb i) (width_nonneg _ _))

theorem reports_eq_traffic (e : Fin n → ℝ) :
    reports l (before e) (after e) = ∑ j, e j * traffic l (j.val+1) := by
  have he (i : Fin (n+1)) (j : Fin n) :
      (if j.val < i.val then e j else 0) * width l i +
        (if i.val ≤ j.val then e j else 0) * width (backward l) i.rev =
      e j * ((if j.val+1 ≤ i.val then width l i else 0) +
        (if n+1-(j.val+1) ≤ i.rev.val then width (backward l) i.rev else 0)) := by
    have h₁ : j.val+1 ≤ i.val ↔ j.val < i.val := Iff.rfl
    have h₂ : n+1-(j.val+1) ≤ i.rev.val ↔ i.val ≤ j.val := by rw [Fin.val_rev]; omega
    simp only [h₁,h₂,mul_add,ite_mul,mul_ite,mul_zero,zero_mul]
  unfold reports before after
  simp only [sum_mul,← sum_add_distrib,he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,sum_add_distrib,traffic,tailWidth,tailWidth]
  congr 2
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)

def cutSum (e : Fin n → ℝ) : ℝ := ∑ j, e j * log (cutSize l (j.val+1))

theorem Separates.report_price [Finite C] [∀ i, Finite (A i)]
    {l : ∀ i, C →* A i} (h : Separates l) (e : Fin n → ℝ) :
    reports l (before e) (after e) = (∑ j, e j) * log (Nat.card C) - cutSum l e := by
  rw [reports_eq_traffic,sum_mul,cutSum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h.traffic_eq (by omega),mul_sub]

end PhasePrices.Line

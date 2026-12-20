import TangentChains.RawCone
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Eliminate the last vector. The remaining triangular array
and the extra scalar have n(n-1)/2 + 1 coordinates. -/

noncomputable section
namespace TangentChains.Marked

abbrev Aux (n : ℕ) := ((i : Fin n) → Fin i.val → ℝ) × ℝ

theorem aux_dimension (n : ℕ) : Module.finrank ℝ (Aux n) = n * (n-1) / 2 + 1 := by
  unfold Aux
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self]
  simp only [Module.finrank_pi,Fintype.card_fin]
  rw [← Finset.sum_range_id,← Fin.sum_univ_eq_sum_range (fun j => j)]

variable {m : ℕ}

def early (a : Aux (m+1)) (i : Fin m) (j : Fin (m+1)) : ℝ :=
  if h : j.val < i.succ.val then a.1 i.succ ⟨j.val,h⟩ else 0

def completeRows (p : Space (m+1)) (a : Aux (m+1)) : Rows (m+1) :=
  (Fin.lastCases (motive := fun _ => Vec (m+1))
    (fun j => p.2.2 j - p.2.1 * center j - ∑ i, early a i j) (early a),a.2)

theorem complete_position (p : Space (m+1)) (a : Aux (m+1)) :
    p.2.2 = rawPosition p.2.1 (completeRows p a) := by
  ext j
  rw [rawPosition,Fin.sum_univ_castSucc]
  simp only [completeRows,Fin.lastCases_castSucc,Fin.lastCases_last]
  ring

theorem complete_triangular (p : Space (m+1)) (a : Aux (m+1))
    (i j : Fin (m+1)) (h : i < j) : (completeRows p a).1 i j = 0 := by
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last j) h).elim
  | cast i =>
    simp only [completeRows,Fin.lastCases_castSucc,early,dif_neg
      (show ¬j.val < i.succ.val from not_lt.mpr h)]

def compressRows (x : Rows (m+1)) : Aux (m+1) :=
  (Fin.cases (motive := fun i => Fin i.val → ℝ) (fun _ => 0)
    (fun i j => x.1 i.castSucc ⟨j.val,by omega⟩),x.2)

theorem complete_compress {p : Space (m+1)} {x : Rows (m+1)}
    (h : Raw (Fin.last m) p x) : completeRows p (compressRows x) = x := by
  have he (i : Fin m) (j : Fin (m+1)) : early (compressRows x) i j = x.1 i.castSucc j := by
    unfold early
    split
    · simp only [compressRows,Fin.cases_succ]
    · rename_i hj
      exact ((h.2.2.1 i.castSucc).2 j (le_of_not_gt hj)).symm
  refine Prod.ext ?_ rfl
  ext i j
  cases i using Fin.lastCases with
  | last =>
    simp only [completeRows,Fin.lastCases_last,he]
    have hp := congrFun h.2.1 j
    rw [rawPosition,Fin.sum_univ_castSucc] at hp
    linarith only [hp]
  | cast i =>
    simp only [completeRows,Fin.lastCases_castSucc,he]

def SOC (p : Space (m+1)) (a : Aux (m+1)) : Prop :=
  let x := completeRows p a
  let d := rawDefect p.2.1 x
  0 ≤ p.2.1 ∧ (∀ i : Fin m, sq (x.1 i.castSucc) ≤ p.2.1^2) ∧
    sq (x.1 (Fin.last m)) + x.2^2 ≤ p.2.1^2 ∧ 0 ≤ p.1 + d ∧
    (2*p.2.1)^2 + (p.1-d)^2 ≤ (p.1+d)^2

theorem soc_iff (p : Space (m+1)) :
    p ∈ lifted (Fin.last m) ↔ ∃ a : Aux (m+1), SOC p a := by
  rw [raw_iff]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨compressRows x,?_⟩
    unfold SOC
    rw [complete_compress h]
    exact ⟨h.1,fun i => (h.2.2.1 i.castSucc).1,h.2.2.2.1,(rotated_iff _ _ _).mp h.2.2.2.2⟩
  rintro ⟨a,hs,he,hl,hd⟩
  refine ⟨completeRows p a,hs,complete_position p a,?_,hl,(rotated_iff _ _ _).mpr hd⟩
  intro i
  refine ⟨?_,complete_triangular p a i⟩
  cases i using Fin.lastCases with
  | last => exact (le_add_of_nonneg_right (sq_nonneg _)).trans hl
  | cast i => exact he i

end TangentChains.Marked

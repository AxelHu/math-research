import CutOverlaps.EliminationKernel

/-! Independence from a coordinate can be checked by its
degree. A common factor in the elimination step depends
only on the shared coordinate. -/

noncomputable section
open MvPolynomial Set Topology
namespace CutOverlaps.Elimination

variable {p q h : Poly} {j : Fin 3} {u v : Fin 3 → ℂ} {U : Set ℂ}

theorem below (hp : p ≠ 0) (div : h ∣ p) (i : Fin 3) :
    degreeOf i h ≤ degreeOf i p := by
  obtain ⟨a,rfl⟩ := div
  obtain ⟨live,nonzero⟩ := mul_ne_zero_iff.mp hp
  rw [degreeOf_mul_eq live nonzero]
  exact Nat.le_add_right _ _

theorem variable_free (zero : degreeOf j p ≤ 0) : j ∉ p.vars := by
  intro yes
  obtain ⟨d,hd,mem⟩ := (mem_vars _).mp yes
  exact (Finsupp.mem_support_iff.mp mem) (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp zero d hd))

theorem independent (zero : degreeOf j p ≤ 0) (agree : ∀ i, i ≠ j → u i = v i) :
    eval u p = eval v p := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  exact agree i (by rintro rfl; exact variable_free zero hi)

theorem single (coord : ∀ i, i ≠ j → degreeOf i p ≤ 0) (agree : u j = v j) :
    eval u p = eval v p := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  by_cases same : i = j
  · subst i; exact agree
  exact False.elim (variable_free (coord i same) hi)

theorem continuous (p : Poly) {w : ℂ → Fin 3 → ℂ}
    (cont : ∀ i, ContinuousOn (fun z => w z i) U) :
    ContinuousOn (fun z => eval (w z) p) U := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (continuousOn_const (c := a) (s := U))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (cont i)

end CutOverlaps.Elimination

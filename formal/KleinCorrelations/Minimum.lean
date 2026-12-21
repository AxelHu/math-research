import KleinCorrelations.Angle

/-! # Exact angular budgets and attained weighted minima -/

noncomputable section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace KleinCorrelations

variable {X : Type*} [Fintype X]

lemma compact_admissible (m : X → ℕ) : IsCompact (admissible m) := by
  have hc : Continuous (budget m) := by
    unfold budget
    exact continuous_finset_sum _ (fun x _ => continuous_const.mul (continuous_apply x))
  exact (isCompact_pi_infinite (fun _ : X => isCompact_Icc (a := (0 : ℝ)) (b := π))).inter_right
    (isClosed_eq hc continuous_const)

lemma nonempty_admissible {m : X → ℕ} (hm : ∃ x, 0 < m x) :
    (admissible m).Nonempty := by
  obtain ⟨x, hx⟩ := hm
  have h1 : (1 : ℝ) ≤ m x := by exact_mod_cast hx
  have h : π ≤ budget m (fun _ => π) := by
    refine (le_mul_of_one_le_left Real.pi_pos.le h1).trans ?_
    exact Finset.single_le_sum (f := fun y => (m y : ℝ) * π)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (Finset.mem_univ x)
  obtain ⟨d, hd, _⟩ := shrink _ _ h (fun _ => ⟨Real.pi_pos.le, le_rfl⟩)
  exact ⟨d, hd⟩

theorem exists_minimum (μ : X → ℝ) {m : X → ℕ} (hm : ∃ x, 0 < m x) :
    ∃ d ∈ admissible m, IsMinOn (cost μ) (admissible m) d := by
  have hc : Continuous (cost μ) := by
    unfold cost penalty
    exact continuous_finset_sum _ (fun x _ =>
      continuous_const.mul ((Real.continuous_sin.comp ((continuous_apply x).div_const 2)).pow 2))
  exact (compact_admissible m).exists_isMinOn (nonempty_admissible hm) hc.continuousOn

variable [DecidableEq X]

/-- Convert multiplicities into a sum along the ordered list. -/
lemma sum_count {R : Type*} [Ring R] (w : List X) (d : X → R) :
    ∑ x, (w.count x : R) * d x = (w.map d).sum := by
  induction w with
  | nil => simp
  | cons y w ih =>
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [ite_mul, add_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real signed-observable loss. No commutation or involution
hypothesis is needed at the level of this definition. -/
def opLoss (μ : X → ℝ) (U : X → Module.End ℝ E) (v : E) : ℝ :=
  ∑ x, μ x * ((1 - ⟪v, U x v⟫) / 2)

/-- The abstract lower bound. The signed product condition is supplied
by the word and game modules when the operators arise from a game. -/
theorem angular_lower (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (U : X → Module.End ℝ E) (hU : ∀ x, Preserves (U x))
    (v : E) (hv : ‖v‖ = 1) (w : List X) (hend : (w.map U).prod v = -v)
    (m : X → ℕ) (hm : ∀ x, w.count x = m x) :
    ∃ d ∈ admissible m, cost μ d ≤ opLoss μ U v := by
  let d := fun x => angle v (U x v)
  have hb : π ≤ budget m d := by
    unfold budget
    simp_rw [← hm]
    rw [sum_count]
    exact antipodal U hU v hv w hend
  obtain ⟨e, he, hle⟩ := shrink m d hb (fun x => ⟨angle_nonneg _ _, angle_le_pi _ _⟩)
  refine ⟨e, he, Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)⟩
  rw [← penalty_angle v hv (hU x)]
  exact hle x

end KleinCorrelations

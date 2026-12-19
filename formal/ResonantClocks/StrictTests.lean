import ResonantClocks.FreeRows

/-! The strict-map test can ignore every subspace charged at least
its codimension. This part does not use submodularity, positivity of
the costs or semicontinuity. It only needs the attained formulas. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

def testMinimum (S : Set (Submodule ℝ Y)) (P : Y →ₗ[ℝ] Z)
    (h : Submodule ℝ Y → ℝ) (d : ℝ) : Prop :=
  (∃ V ∈ S, (finrank ℝ (V.map P) : ℝ) + h V = d) ∧
    ∀ V ∈ S, d ≤ (finrank ℝ (V.map P) : ℝ) + h V

theorem rank_cost_lower_bound (P : Y →ₗ[ℝ] Z) (V : Submodule ℝ Y)
    (hv : (finrank ℝ Y : ℝ) - finrank ℝ V ≤ h V) :
    (finrank ℝ P.range : ℝ) ≤ finrank ℝ (V.map P) + h V := by
  have he := free_row_count (h := h) P (U := V) rfl
  have hi : (finrank ℝ ↥(V ⊓ P.ker) : ℝ) ≤ finrank ℝ P.ker :=
    Nat.cast_le.mpr (Submodule.finrank_mono inf_le_right)
  linarith only [hv,he,hi]

/-- A necessary and sufficient strictness test, including the full
dimension condition. There is no need to test a tie at full cost. -/
theorem strict_tests (S : Set (Submodule ℝ Y)) (hS : ⊤ ∈ S) (ht : h ⊤ = 0)
    (P : Y →ₗ[ℝ] Z) {d : ℝ} (e : (Y →ₗ[ℝ] ℝ) → ℝ)
    (ha : testMinimum S P h d)
    (hb : ∀ L, testMinimum S (P.prod L) h (e L)) :
    (d = finrank ℝ P.range ∧
      ∀ L : Y →ₗ[ℝ] ℝ, ¬ P.ker ≤ L.ker → d < e L) ↔
    ∀ V ∈ S, h V < (finrank ℝ Y : ℝ) - finrank ℝ V →
      (finrank ℝ P.range : ℝ) < finrank ℝ (V.map P) + h V := by
  constructor
  · rintro ⟨rfl',hs⟩ V hv hc
    subst d
    refine lt_of_le_of_ne (ha.2 V hv) ?_
    intro he
    have hn := mt (full_cost (h := h) P he.symm).mp hc.ne
    obtain ⟨v,hv',hvx⟩ := Set.not_subset.mp (show ¬ (P.ker : Set Y) ⊆ V from hn)
    obtain ⟨L,hl,hL⟩ := Submodule.exists_le_ker_of_notMem hvx
    have hj := (joint_rank P L V).2.mpr (inf_le_left.trans hL)
    have hle := (hb L).2 V hv
    rw [hj,← he] at hle
    exact (hs L (fun hle' => hl (hle' hv'))).not_ge hle
  · intro hcheap
    have hall (V) (hv : V ∈ S) :
        (finrank ℝ P.range : ℝ) ≤ finrank ℝ (V.map P) + h V := by
      rcases lt_or_ge (h V) ((finrank ℝ Y : ℝ) - finrank ℝ V) with hlt | hge
      · exact (hcheap V hv hlt).le
      exact rank_cost_lower_bound P V hge
    have hd : d = finrank ℝ P.range := by
      obtain ⟨V,hv,he⟩ := ha.1
      have hu := ha.2 ⊤ hS
      rw [Submodule.map_top,ht,add_zero] at hu
      exact le_antisymm hu ((hall V hv).trans_eq he)
    refine ⟨hd,?_⟩
    intro L hL
    obtain ⟨V,hv,he⟩ := (hb L).1
    rw [hd,← he]
    have hlo := hall V hv
    have hr := (joint_rank P L V).1
    rcases hlo.eq_or_lt with hEq | hg
    · have hn : P.ker ≤ V := by
        apply (full_cost (h := h) P hEq.symm).mpr
        have hl := free_row_count (h := h) P hEq.symm
        have hm : (finrank ℝ ↥(V ⊓ P.ker) : ℝ) ≤ finrank ℝ P.ker :=
          Nat.cast_le.mpr (Submodule.finrank_mono inf_le_right)
        have hge : (finrank ℝ Y : ℝ) - finrank ℝ V ≤ h V :=
          le_of_not_gt (fun hlt => (hcheap V hv hlt).ne hEq)
        linarith only [hl,hm,hge]
      have hi : finrank ℝ (V.map P) < finrank ℝ (V.map (P.prod L)) := by
        refine lt_of_le_of_ne hr ?_
        intro heq
        exact hL ((le_inf hn le_rfl).trans ((joint_rank P L V).2.mp heq.symm))
      rw [hEq]
      exact add_lt_add_left (Nat.cast_lt.mpr hi) _
    exact hg.trans_le (add_le_add_left (Nat.cast_le.mpr hr) _)

end ResonantClocks.LabelTests

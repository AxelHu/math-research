import TwoLines.Lift

/-!
# Separation on the entire closed square
-/

namespace TwoLines

noncomputable section

variable {N : ℕ} [NeZero N] {i j : Letter N}

theorem T_separation (hne : i ≠ j) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    68 * eps N ≤ ‖T i w - T j v‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (p i : ℂ) (T i w) (p j : ℂ)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (T i w) (T j v) (p j : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      norm_sub_rev (p i : ℂ) (T i w)] at h₁
  linarith [T_sub_p_le i hw, T_sub_p_le j hv, p_separation hne]

theorem H_f_separation (hne : i ≠ j) {z u : ℂ} (hz : z ∈ box) (hu : u ∈ box) :
    68 * eps N ≤ ‖H (f i z) - H (f j u)‖ := by
  rw [H_f i hz, H_f j hu]
  exact T_separation hne (H_norm_box hz).le (H_norm_box hu).le

theorem H_f_ne (hne : i ≠ j) {z u : ℂ} (hz : z ∈ box) (hu : u ∈ box) :
    H (f i z) ≠ H (f j u) := by
  intro h
  have he := H_f_separation hne hz hu
  rw [h, sub_self, norm_zero] at he
  linarith [eps_pos N]

theorem f_separation (hne : i ≠ j) {z u : ℂ} (hz : z ∈ box) (hu : u ∈ box) :
    17/4 * eps N ≤ ‖f i z - f j u‖ := by
  have h := (H_f_separation hne hz hu).trans
    (H_lipschitz (f_mem_box i hz) (f_mem_box j hu))
  linarith

theorem f_disjoint (hne : i ≠ j) : Disjoint (f i '' box) (f j '' box) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, he⟩
  exact H_f_ne hne hz hu (congrArg H he.symm)

theorem strong_separation (N : ℕ) [NeZero N] :
    Pairwise (fun i j : Letter N => Disjoint (f i '' box) (f j '' box)) :=
  fun _ _ hne => f_disjoint hne

end
end TwoLines

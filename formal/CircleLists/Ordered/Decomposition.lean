import CircleLists.Ordered.Cumulative

/-! Exact two-sided resolvent expansion with all equal-scale operators entering simultaneously. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z I : Type*} [Fintype Z] [Fintype I]

namespace Scales

variable (d : I → ℕ) {F G : I → Matrix Z Z ℂ} [DecidableEq Z]

theorem telescoping (h : ∀ i, (G i).IsHermitian) (n : ℕ) :
    1 - stage d G n =
      ∑ k ∈ range n, ∑ i ∈ univ.filter (fun i => d i = k),
        stage d G (k+1) * (G i * G i) * stage d G k := by
  induction n with
  | zero => rw [initial,sub_self,sum_range_zero]
  | succ n ih =>
    rw [sum_range_succ,←ih,←stage_step d h n]
    abel

theorem decomposition (h : ∀ i, (F i).IsHermitian) {n : ℕ}
    (hn : ∀ i, d i < n) (r : ℝ) :
    1 - damp r F =
      ∑ k ∈ range n, ∑ i ∈ univ.filter (fun i => d i = k),
        stage d (normal r F) (k+1) * ((r⁻¹)^2 • (F i * F i)) * stage d (normal r F) k := by
  have he := telescoping d (normal_hermitian h r) n
  have hh : stage d (normal r F) n = damp r F := by
    rw [stage,all_scales d _ hn]
    rfl
  rw [hh] at he
  apply he.trans
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  rw [show normal r F i * normal r F i = (r⁻¹)^2 • (F i * F i) from square_smul _ _]

theorem prefix_form (F : I → Matrix Z Z ℂ) (r : ℝ) (k : ℕ) :
    stage d (normal r F) k = (1+(r⁻¹)^2 • before d F k)⁻¹ := by
  rw [stage,resolvent]
  have he : before d (normal r F) k = (r⁻¹)^2 • before d F k := by
    unfold before normal
    erw [Finset.smul_sum]
    exact sum_congr rfl (fun i _ => square_smul _ _)
  rw [he]

end Scales

end CircleLists.Ordered

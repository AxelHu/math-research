import PairedEntropy.Subset

/-! Conditional alphabets are determined by one tree at a time. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] (ν μ : Law Ω)

theorem increase_capacity {f : Ω → I} {g : Ω → K} {D : ℝ} (hd : 0 ≤ D)
    (hr : Refines f g) (hf : branching f g D) :
    increase ν f g ≤ D := by
  rw [conditional_entropy ν hr,← ν.ev_const D]
  apply ν.ev_mono
  intro x hx
  have hs : ∀ y, 0 < (ν.fibre f (f x)).w y → g y ∈ children f g x :=
    fun y hy => mem_reached.mpr ⟨y,(ν.in_fibre f hx hy).1,rfl⟩
  exact (entropy_capacity _ _ _ hs).trans
    ((log_le_log (size_pos _) (size_small (one_le_exp_iff.mpr hd) (hf x))).trans_eq (log_exp _))

theorem increase_selected (hac : ν.Dominated μ)
    {f : Ω → I} {g : Ω → K} {D : ℝ} (hd : 0 ≤ D)
    (hr : Refines f g) (hf : branching f g D) (good : Ω → Prop) :
    increase ν f g ≤ log 2 + ν.ev (fun x => log (size (selected μ f g good x))) +
      D * ν.mass (fun x => ¬good x) := by
  let A x := selected μ f g good x
  let B y := mark (¬good y)
  have he : ν.ev (ν.conditional f B) = ν.mass (fun x => ¬good x) :=
    (ν.ev_conditional f B).trans (ν.ev_indicator _)
  rw [conditional_entropy ν hr,← he,← Law.ev_scale,← ν.ev_const (log 2),← Law.ev_add,← Law.ev_add]
  apply ν.ev_mono
  intro x hx
  let Q := ν.fibre f (f x)
  have hs : ∀ y, 0 < Q.w y → g y ∈ children f g x :=
    fun y hy => mem_reached.mpr ⟨y,(ν.in_fibre f hx hy).1,rfl⟩
  have hh : Q.mass (fun y => g y ∉ A x) ≤ ν.conditional f B x := by
    rw [← Law.ev_indicator]
    apply Q.ev_mono
    intro y hy
    obtain ⟨hxy,hp⟩ := ν.in_fibre f hx hy
    by_cases hg : good y
    · have hmem : g y ∈ A x := selected_mem μ hxy hg (hac y hp)
      simp [B,mark,hg,hmem]
    · unfold B mark
      rw [if_pos hg]
      split <;> norm_num
  exact (subset_entropy Q g (A x) _ hd hs (hf x)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hd))

end PairedEntropy

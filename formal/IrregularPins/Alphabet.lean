import IrregularPins.Codes
import PairedEntropy.Witness

/-! One membership bit per tree. Use the same sampled path to compare the two support sizes. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω F I X J : Type*} [Fintype Ω] [Fintype F] [Fintype I]
  [Fintype X] [Fintype J] (Q : Law Ω)

def letters (f : Ω → F) (g : Ω → I) (S : Ω → Prop) (x : Ω) :=
  log (size (selected Q f g S x))

omit [Fintype F] in
theorem letters_nonneg (f : Ω → F) (g : Ω → I) (S : Ω → Prop) (x : Ω) :
    0 ≤ letters Q f g S x := log_nonneg (one_size _)

omit [Fintype F] in
theorem letters_cap {f : Ω → F} {g : Ω → I} (S : Ω → Prop) (x : Ω)
    {D : ℝ} (hd : 0 ≤ D) (hb : branching f g D) : letters Q f g S x ≤ D :=
  (log_le_log (size_pos _) (selected_small Q hd hb S x)).trans_eq (log_exp D)

theorem givenH_subset {f : Ω → F} {g : Ω → I} (S : Ω → Prop)
    {D : ℝ} (hd : 0 ≤ D) (hb : branching f g D) :
    givenH Q f g ≤ log 2 + Q.ev (letters Q f g S) + D * Q.mass (fun y => ¬S y) := by
  let A x := selected Q f g S x
  let B y := mark (¬S y)
  have he : Q.ev (Q.conditional f B) = Q.mass (fun y => ¬S y) :=
    (Q.ev_conditional f B).trans (Q.ev_indicator _)
  rw [givenH_fibre,← he,← Law.ev_scale,← Q.ev_const (log 2),← Law.ev_add,← Law.ev_add]
  apply Q.ev_mono
  intro x hx
  let ν := Q.fibre f (f x)
  have hs : ∀ y, 0 < ν.w y → g y ∈ children f g x :=
    fun y hy => mem_reached.mpr ⟨y,(Q.in_fibre f hx hy).1,rfl⟩
  have hh : ν.mass (fun y => g y ∉ A x) ≤ Q.conditional f B x := by
    rw [← Law.ev_indicator]
    apply ν.ev_mono
    intro y hy
    obtain ⟨hxy,hp⟩ := Q.in_fibre f hx hy
    by_cases hg : S y
    · have hmem : g y ∈ A x := selected_mem Q hxy hg hp
      simp [B,mark,hg,hmem]
    · unfold B mark
      rw [if_pos hg]
      exact mark_le_one _
  exact (subset_entropy ν g (A x) _ hd hs (hb x)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hd))

def omissions (S T bad : Ω → Prop) :=
  Q.mass (fun x => ¬S x) + Q.mass (fun x => ¬T x) + 2*Q.mass bad

theorem weighted_pair {f : Ω → F} {g : Ω → I} {u : Ω → X} {v : Ω → J}
    (S T bad : Ω → Prop) {D w M : ℝ} (hd : 0 ≤ D) (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : 0 ≤ M)
    (hf : branching f g D) (hu : branching u v D)
    (ht : ∀ x, 0 < Q.w x → ¬bad x → letters Q f g S x + w * letters Q u v T x ≤ M) :
    givenH Q f g + w * givenH Q u v ≤ M + 2*log 2 + D * omissions Q S T bad := by
  have hh : Q.ev (letters Q f g S) + w*Q.ev (letters Q u v T) ≤ M + 2*D*Q.mass bad := by
    rw [← Law.ev_scale,← Law.ev_add,← Law.ev_indicator,← Law.ev_scale,← Q.ev_const M,← Law.ev_add]
    apply Q.ev_mono
    intro x hx
    by_cases h : bad x
    · rw [mark,if_pos h]
      linarith only [letters_cap Q S x hd hf,letters_cap Q T x hd hu,hm,
        mul_le_of_le_one_left (letters_nonneg Q u v T x) hw']
    · simpa [mark,h] using ht x hx h
  have he : 0 ≤ log 2 + D * Q.mass (fun x => ¬T x) :=
    add_nonneg (log_nonneg (by norm_num)) (mul_nonneg hd (Q.mass_nonneg _))
  unfold omissions
  linarith only [hh,givenH_subset Q S hd hf,mul_le_mul_of_nonneg_left
    (givenH_subset Q T hd hu) hw,mul_le_of_le_one_left he hw']

end IrregularPins

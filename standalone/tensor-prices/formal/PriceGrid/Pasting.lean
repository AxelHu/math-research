module

public import PriceGrid.Slices
public import PriceGrid.Rectangles

/-!
# Pasting opposite sweeps

Even though the syndrome constraint uses a nonlinear permutation, every
physical threshold gives a disjoint union of rectangles. The key point is
that the whole row of a check on either side can be recovered from just
that side's boundary. Pasting three assignments therefore copies, at each
check, a row that is already valid.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (s : Z → Prop) (C : AddSubgroup ((j : J) → A j))

/-- Readout is additive before the nonlinear check permutation. -/
theorem readRow_paste (x y z : Frame g C) (t : Z) :
    readRow g C (x - y + z) t =
      readRow g C x t - readRow g C y t + readRow g C z t := by
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,readRow]
  split <;> rfl

variable (w : J → ℝ) [Fintype J] (P : ∀ j, Port (A j)) (h : Z → AddChar C ℂ)
variable [Fintype Z] (hw : Function.Injective w) {height : Z → ℝ}
variable (hg : Ordered g w height) (hs : High g s w)

include hw hg hs in
theorem solution_rectangles :
    Rectangular (view g (fun z => ¬s z) C P h) (view g s C P h) where
  joint := by
    intro x y hl hr
    apply Subtype.ext
    apply readRow_injective
    funext z
    by_cases hz : s z
    · exact rows_of_seen g s C w P h hw hg hs (seen_of_view _ _ _ _ _ _ hr) z hz
    exact rows_of_seen g _ C (-w) P h (injective_neg _ hw)
      (reverse_ordered _ _ hg) (reverse_high _ _ _ hs) (seen_of_view _ _ _ _ _ _ hl) z hz
  paste := by
    intro x y z hl hr
    let p := x.val - y.val + z.val
    have hh (t : Z) : readRow g C p t =
        if s t then readRow g C x.val t else readRow g C z.val t := by
      rw [readRow_paste]
      split
      next ht =>
        have he := rows_of_seen g s C w P h hw hg hs
          (seen_of_view _ _ _ _ _ _ hr) t ht
        rw [he, sub_add_cancel]
      next ht =>
        have he := rows_of_seen g _ C (-w) P h (injective_neg _ hw)
          (reverse_ordered _ _ hg) (reverse_high _ _ _ hs)
          (seen_of_view _ _ _ _ _ _ hl) t ht
        rw [he, sub_self, zero_add]
    have hp : checks g C P p = h := by
      funext t
      unfold checks
      rw [hh]
      split
      · exact congrFun x.property t
      · exact congrFun z.property t
    refine ⟨⟨p,hp⟩, ?_, ?_⟩
    · funext j t
      have ht := hh t.val.val
      rw [ite_eq_right t.property] at ht
      simpa only [readRow_outer, view, restrict] using congrFun ht j
    · funext j t
      have ht := hh t.val.val
      rw [ite_eq_left t.property] at ht
      simpa only [readRow_outer, view, restrict] using congrFun ht j

variable [Fintype O] [∀ j, Fintype (A j)]

include hw hg hs in
theorem solution_reads :
    Rectangular.Reads (view g (fun z => ¬s z) C P h) (view g s C P h)
      (seen g s C (-w) P h) (seen g s C w P h) where
  full := by
    intro v
    obtain ⟨x,hx⟩ := (seen_pair g s C w P h hw hg).surjective (v,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  same := seen_iff g s C w P h hw hg hs
  free := by
    intro x t
    have hb := seen_pair g s C (-w) P h (injective_neg _ hw) (reverse_ordered _ _ hg)
    obtain ⟨y,hy⟩ := hb.surjective (t,seen g (fun z => ¬s z) C (-w) P h x)
    have he := seen_iff g _ C (-w) P h (injective_neg _ hw)
      (reverse_ordered _ _ hg) (reverse_high _ _ _ hs)
    refine ⟨y, ⟨(he _ _).mp (congrArg Prod.snd hy), congrArg Prod.fst hy⟩, ?_⟩
    rintro z ⟨hr,ht⟩
    exact hb.injective ((Prod.ext ht ((he z x).mpr hr)).trans hy.symm)

/-- The actual cut classes, independent of the scan weights. -/
abbrev Classes := Rectangular.States (view g (fun z => ¬s z) C P h) (view g s C P h)

include hw hg hs in
theorem classes_card :
    Nat.card (Classes g s C P h) * Nat.card (Slice g s (Digit C (-w))) =
      Nat.card (Slice g s (Digit C w)) :=
  (solution_rectangles g s C w P h hw hg hs).count (solution_reads g s C w P h hw hg hs)

include hw hg hs in
theorem classes_log :
    Real.log (Nat.card (Classes g s C P h)) =
    ∑ o : O, cut C (fun j => s (g j o)) := by
  have hc := classes_card g s C w P h hw hg hs
  have hn : 0 < Nat.card (Classes g s C P h) := by
    have he : 0 < Nat.card (Slice g s (Digit C w)) := Nat.card_pos
    rw [← hc] at he
    exact Nat.pos_of_mul_pos_right he
  rw [← boundary_cut_of_high C w P g s hw hs,
    ← log_slice g s C w, ← log_slice g s C (-w), ← hc, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    add_sub_cancel_right]

end PhasePrices.Grid

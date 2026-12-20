import BoundedRemainder.Stability

/-! Averaging back to the initial points of orbit squares. The two
tests differ by replacing information c by its complement. -/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω : Type*} {s t : Finset Ω} {w a c : Ω → ℝ} {ε : ℝ}

def score (s : Finset Ω) (w c : Ω → ℝ) := ∑ x ∈ s, w x * c x
def nearOne (s : Finset Ω) (a : Ω → ℝ) := s.filter fun x => 7/8 < a x
def complement (c : Ω → ℝ) := fun x => 1 - c x

theorem score_add_complement (s : Finset Ω) (w c : Ω → ℝ) :
    score s w c + score s w (complement c) = mass s w := by
  rw [score, score, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold complement; ring

theorem score_close (ht : t ⊆ s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (h : score s w (fun x => |a x - c x|) ≤ ε) :
    score t w a ≤ score t w c + ε := by
  have hh : score t w (fun x => |a x - c x|) ≤ ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg ht fun x hx _ =>
      mul_nonneg (hw x hx) (abs_nonneg _)) h
  refine le_trans ?_ (add_le_add_right hh _)
  rw [score, score, score, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (a x-c x)]) (hw x (ht hx))

theorem close_complement (s : Finset Ω) (w a c : Ω → ℝ) :
    score s w (fun x => |complement a x - complement c x|) =
      score s w (fun x => |a x-c x|) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [complement, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]

theorem chosen_score (hw : ∀ x ∈ s, 0 ≤ w x)
    (h : score s w (fun x => |a x - c x|) ≤ ε) :
    (7/8) * mass (nearOne s a) w ≤ score (nearOne s a) w c + ε := by
  refine le_trans ?_ (score_close (t := nearOne s a) (filter_subset _ _) hw h)
  rw [mul_comm, mass, sum_mul]
  exact sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (hw x (mem_filter.mp hx).1)

theorem chosen_mass (hw : ∀ x ∈ s, 0 ≤ w x) (ha : ∀ x ∈ s, a x ≤ 1)
    (h : score s w (fun x => |a x - c x|) ≤ ε)
    (ht : t ⊆ s) (he : score t w (complement c) ≤ ε) :
    mass t w ≤ mass (nearOne s a) w + 16 * ε := by
  classical
  let good := nearOne s a
  let bad := t \ good
  have hgap : mass bad w ≤ 8 * score t w (complement a) := by
    have h₁ : mass bad w ≤ 8 * score bad w (complement a) := by
      rw [score, mul_sum]
      refine sum_le_sum fun x hx => ?_
      have hxs := ht (mem_sdiff.mp hx).1
      have ax : a x ≤ 7/8 := le_of_not_gt fun hh =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxs, hh⟩)
      unfold complement
      nlinarith [hw x hxs]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun x hx _ =>
      mul_nonneg (hw x (ht hx)) (sub_nonneg.mpr (ha x (ht hx)))
  have hdiff := score_close ht hw (a := complement a) (c := complement c)
    ((close_complement s w a c).trans_le h)
  have htot : mass t w ≤ mass bad w + mass good w := by
    have hh := sum_le_sum_of_subset_of_nonneg (show t ⊆ bad ∪ good from by
      intro x hx
      by_cases hmem : x ∈ good
      · exact mem_union_right _ hmem
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hmem⟩))
      (f := w) (fun x hx _ => hw x (by
        rcases mem_union.mp hx with hb|hg
        · exact ht (mem_sdiff.mp hb).1
        · exact (mem_filter.mp hg).1))
    rw [sum_union (sdiff_disjoint)] at hh
    exact hh
  change mass t w ≤ mass good w + 16*ε
  linarith

/-- Near Haar the cost remaining after removing the chosen cells is
at least the remaining real coefficient, up to the indicated error. -/
theorem haar_end (hw : ∀ x ∈ s, 0 ≤ w x) (ha : ∀ x ∈ s, a x ≤ 1)
    (h : score s w (fun x => |a x - c x|) ≤ ε)
    (ht : t ⊆ s) (he : score t w (complement c) ≤ ε)
    {D A B : ℝ} (hm : D ≤ mass t w + ε) (htight : D ≤ A + ε)
    (hcos : B ≤ 3/4 * mass (nearOne s a) w)
    (hrest : A - B ≤ D - score (nearOne s a) w c + ε) :
    D ≤ 41 * ε := by
  have hc := chosen_score hw h
  have hmass := chosen_mass hw ha h ht he
  linarith

/-- On the other side the high values of the complementary information
would force a low deficit on squares with cosine mean at least one half. -/
theorem atom_end (hw : ∀ x ∈ s, 0 ≤ w x) (ha : ∀ x ∈ s, 0 ≤ a x)
    (h : score s w (fun x => |a x - c x|) ≤ ε)
    (ht : t ⊆ s) (he : score t w c ≤ ε)
    {E A : ℝ} (hm : E ≤ mass t w + ε) (hε : 0 ≤ ε)
    (hcos : 1/2 * mass (nearOne s (complement a)) w ≤ A)
    (hlocal : A ≤ score (nearOne s (complement a)) w c + ε) :
    E ≤ 23 * ε := by
  have h' := (close_complement s w a c).trans_le h
  have hc := chosen_score hw h'
  have he' : score t w (complement (complement c)) ≤ ε := by
    have heq : complement (complement c) = c := by
      funext x
      simp only [complement, sub_sub_cancel]
    rwa [heq]
  have hmass := chosen_mass hw
    (fun x hx => show complement a x ≤ 1 from sub_le_self _ (ha x hx))
    h' ht he'
  linarith [score_add_complement (nearOne s (complement a)) w c]

end BoundedRemainder

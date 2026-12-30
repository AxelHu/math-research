import PrimeObstruction.Bracket
import PrimeObstruction.First

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

variable [LinearOrder ι] {u : List ι} {s t : Signed ι} {a b : ℤ}

lemma Starts.add (h : Starts (part s) u a) (k : Starts (part t) u b) :
    Starts (part (s++t)) u (a+b) where
  below := by
    intro z hz
    rw [part_sum s t h.below hz.le, h.below z hz, k.below z hz, zero_add]
  earlier := by
    intro z he hl
    rw [part_sum s t h.below he.le, h.earlier _ he hl, k.earlier _ he hl, zero_add]
  value := by rw [part_sum s t h.below le_rfl, h.value, k.value]

lemma Starts.neg (h : Starts (part s) u a) :
    Starts (part (reverse s)) u (-a) := by
  have e (z : List ι) (hz : z.length ≤ u.length) :
      part (reverse s) (delta z) = -part s (delta z) := by
    have hv : ∀ y : List ι, y.length < u.length → part [] (delta y) = part s (delta y) :=
      fun y hy => by rw [part_empty, h.below _ hy]
    simpa only [List.nil_append, part_empty, zero_sub] using part_difference hv hz
  constructor
  · intro z hz; rw [e _ hz.le, h.below _ hz, neg_zero]
  · intro z he hl; rw [e _ he.le, h.earlier _ he hl, neg_zero]
  · rw [e _ le_rfl, h.value]

theorem scale (h : Leading u) (a : ℤ) : ∃ w : Signed ι, Starts (part w) u a := by
  obtain ⟨s,hs⟩ := leading_word h
  have hp (n : ℕ) : ∃ w : Signed ι, Starts (part w) u (n : ℤ) := by
    induction n with
    | zero =>
      refine ⟨[], fun z _ => part_empty _, fun z _ _ => part_empty _, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨t++s, by simpa using ht.add hs⟩
  rcases le_total 0 a with ha | ha
  · simpa [Int.toNat_of_nonneg ha] using hp a.toNat
  · obtain ⟨w,hw⟩ := hp (-a).toNat
    exact ⟨_, by simpa [Int.toNat_of_nonneg (neg_nonneg.mpr ha)] using hw.neg⟩

lemma increment (w : Signed ι) (hw : Starts (part s) u a)
    (z : List ι) (hz : z.length ≤ u.length) :
    series (w++s) (delta z) = series w (delta z) + part s (delta z) := by
  have e := part_sum_right w s hw.below hz
  unfold part at e ⊢
  linear_combination e

theorem repair {F : Coeff ι} {c : ℕ} (hF : Character c F) (w : Signed ι)
    (hn : u ≠ []) (hd : u.length ≤ c)
    (hl : ∀ L, L.length < u.length → F L = series w L)
    (hm : ∀ z : List ι, z.length = u.length → z < u → F (delta z) = series w (delta z))
    (hu : F (delta u) ≠ series w (delta u)) :
    ∃ t : Signed ι,
      (∀ z : List ι, z.length < u.length → F (delta z) = series t (delta z)) ∧
      (∀ z : List ι, z.length = u.length → z ≤ u → F (delta z) = series t (delta z)) := by
  have h := first hF (series_character _ _) hn hd hl hm hu
  obtain ⟨s,hs⟩ := scale h (F (delta u) - series w (delta u))
  refine ⟨w++s, ?_, ?_⟩
  · intro z hz
    rw [increment w hs z hz.le, hs.below z hz, add_zero]
    exact hl _ (by simpa)
  · intro z he hle
    rw [increment w hs z he.le]
    rcases hle.eq_or_lt with e | lt
    · rw [e, hs.value]; ring
    · rw [hs.earlier z he lt, add_zero, hm _ he lt]

end PrimeObstruction.Series.Word

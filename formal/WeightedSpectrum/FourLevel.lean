import WeightedSpectrum.FourWords
import WeightedSpectrum.AffineFunctionals

/-! Word laws and their exact product marginals. The numerical
functionals are shared with the larger affine example. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

def level : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => alphabet.biUnion fun e => (level n).image (List.cons e)

@[simp] theorem level_iff {w : Word} {n : ℕ} :
    w ∈ level n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    rw [level, mem_singleton]
    constructor
    · rintro rfl
      rfl
    · exact fun h => List.length_eq_zero_iff.mp h
  | succ n ih =>
    cases w with
    | nil => simp [level]
    | cons e w => simp [level, mem_biUnion, mem_image, ih]

theorem level_step (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ level (n+1), f w = ∑ e ∈ alphabet, ∑ w ∈ level n, f (e :: w) := by
  rw [level, sum_biUnion]
  · refine sum_congr rfl fun _ _ => sum_image ?_
    exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro e _ e' _ he
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨_, _, rfl⟩ := mem_image.mp hw
    obtain ⟨_, _, heq⟩ := mem_image.mp hw'
    exact he (List.cons.inj heq).1.symm

theorem level_weight (p : Law) (n : ℕ) :
    ∑ w ∈ level n, weight p.prob w = 1 := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [level_step]
    simp only [weight_cons, ← mul_sum, ih, mul_one, p.total]

namespace System
variable (S : System)

def products (n : ℕ) : Finset Label := (level n).image S.output

def reference (p : Law) (n : ℕ) (g : Label) : ℝ :=
  ∑ w ∈ level n with S.output w = g, weight p.prob w

theorem reference_total (p : Law) (n : ℕ) :
    ∑ g ∈ S.products n, S.reference p n g = 1 := by
  refine (sum_fiberwise_of_maps_to
    (show ∀ w ∈ level n, S.output w ∈ S.products n from
      fun _ hw => mem_image_of_mem _ hw) (weight p.prob)).trans ?_
  exact level_weight p n

theorem reference_nonneg (p : Law) (n : ℕ) (g : Label) :
    0 ≤ S.reference p n g :=
  sum_nonneg fun _ _ => (weight_pos p.pos _).le

theorem reference_ge (p : Law) {n : ℕ} {g : Label} {w : Word}
    (hw : w.length = n) (he : S.output w = g) :
    weight p.prob w ≤ S.reference p n g :=
  single_le_sum (f := weight p.prob)
    (fun _ _ => (weight_pos p.pos _).le) (mem_filter.mpr ⟨level_iff.mpr hw, he⟩)

theorem reference_pos (p : Law) {n : ℕ} {g : Label} (hg : g ∈ S.products n) :
    0 < S.reference p n g := by
  obtain ⟨w,hw,he⟩ := mem_image.mp hg
  exact (weight_pos p.pos w).trans_le (S.reference_ge p (level_iff.mp hw) he)

theorem product_contraction {n : ℕ} (hn : 0 < n) {g : Label} (hg : g ∈ S.products n) :
    0 < g.1 ∧ g.1 < 1 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hg
  have h := S.word_contraction w
  rw [level_iff.mp hw] at h
  have hr : 0 ≤ S.rate := by linarith [S.rate_bounds.1]
  exact ⟨weight_pos S.factor_pos w, h.trans_lt (pow_lt_one₀ hr S.rate_bounds.2 hn.ne')⟩

theorem append_label {u v : Word} {z g : Label}
    (hu : S.output u = z) (hv : S.output v = g) :
    S.output (u ++ v) = (z.1*g.1, z.2 + z.1*g.2) := by
  subst z g
  simp only [output, weight_append, act_append]
  rw [S.act_affine u (S.act v 0)]

end System
end WeightedSpectrum.Four

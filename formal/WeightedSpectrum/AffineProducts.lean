import WeightedSpectrum.AffineWeights

/-! All spellings of a given length and the reference mass obtained by
merging their exact affine maps. Labels are pairs (slope, translation).
Equality is also tested on the invariant interval. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset
open scoped Classical

abbrev Label := ℝ × ℝ

namespace System
variable (S : System)

def level : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => S.alphabet.biUnion fun e => (level n).image (List.cons e)

@[simp] theorem level_iff {w : Word} {n : ℕ} :
    w ∈ S.level n ↔ S.Valid w ∧ w.length = n := by
  induction n generalizing w with
  | zero =>
    rw [level, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨S.valid_nil, rfl⟩
    · exact fun h => List.length_eq_zero_iff.mp h.2
  | succ n ih =>
    cases w with
    | nil => simp [level]
    | cons e w => simp [level, mem_biUnion, mem_image, ih, and_assoc]

theorem level_step (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ S.level (n+1), f w = ∑ e ∈ S.alphabet, ∑ w ∈ S.level n, f (e :: w) := by
  rw [level, sum_biUnion]
  · refine sum_congr rfl fun _ _ => sum_image ?_
    exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro e _ e' _ he
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨_, _, rfl⟩ := mem_image.mp hw
    obtain ⟨_, _, heq⟩ := mem_image.mp hw'
    exact he (List.cons.inj heq).1.symm

theorem level_weight (α : ℝ) (n : ℕ) :
    ∑ w ∈ S.level n, S.weight α (1-α) w = 1 := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [level_step]
    simp only [weight_cons, ← mul_sum, ih, mul_one, sum_mass]
    ring

def output (w : Word) : Label := (S.ratio (highs w) (lows w), S.act w 0)

theorem output_eq_iff {w u : Word} :
    S.output w = S.output u ↔ Set.EqOn (S.act w) (S.act u) (Set.Icc (0 : ℝ) 2) := by
  constructor
  · intro h x _
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [S.act_affine w x, S.act_affine u x, h1, h2]
  · intro h
    have hz := h (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 from ⟨le_rfl, by norm_num⟩)
    have he := h (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 from ⟨zero_le_one, by norm_num⟩)
    rw [S.act_affine w 1, S.act_affine u 1, hz, mul_one, mul_one] at he
    exact Prod.ext (add_left_cancel he) hz

def products (n : ℕ) : Finset Label := (S.level n).image S.output

def reference (α : ℝ) (n : ℕ) (g : Label) : ℝ :=
  ∑ w ∈ S.level n with S.output w = g, S.weight α (1-α) w

theorem reference_total (α : ℝ) (n : ℕ) :
    ∑ g ∈ S.products n, S.reference α n g = 1 := by
  refine (sum_fiberwise_of_maps_to
    (show ∀ w ∈ S.level n, S.output w ∈ S.products n from
      fun _ hw => mem_image_of_mem _ hw) (S.weight α (1-α))).trans ?_
  exact S.level_weight α n

theorem reference_nonneg {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) (n : ℕ) (g : Label) :
    0 ≤ S.reference α n g :=
  sum_nonneg fun _ _ => S.weight_nonneg hα (sub_nonneg.mpr hβ) _

theorem reference_ge {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) {n : ℕ}
    {g : Label} {w : Word} (hw : w ∈ S.level n) (he : S.output w = g) :
    S.weight α (1-α) w ≤ S.reference α n g :=
  single_le_sum (f := S.weight α (1-α))
    (fun _ _ => S.weight_nonneg hα (sub_nonneg.mpr hβ) _) (mem_filter.mpr ⟨hw, he⟩)

theorem reference_pos {α : ℝ} (hα : 0 < α) (hβ : α < 1) {n : ℕ}
    {g : Label} (hg : g ∈ S.products n) : 0 < S.reference α n g := by
  obtain ⟨w, hw, he⟩ := mem_image.mp hg
  have hb := S.b_real
  have hd := S.d_real
  have hpos := sub_pos.mpr hβ
  apply lt_of_lt_of_le _ (S.reference_ge hα.le hβ.le hw he)
  unfold weight
  positivity

theorem weight_append (u v : ℝ) (w z : Word) :
    S.weight u v (w ++ z) = S.weight u v w * S.weight u v z := by
  simp only [weight, highs_append, lows_append, pow_add]
  ring

end System
end WeightedSpectrum.Affine

import TerminalDensity.Shift
import Mathlib.MeasureTheory.Measure.Support

/-! The positive part of the half-line and its essential support.
The first occurrence is truncated at the current horizon. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

def used (f : ℝ → ℝ) : Set ℝ :=
  (volume.restrict {x : ℝ | 0 < x ∧ 0 < f x}).support

theorem closed_used (f : ℝ → ℝ) : IsClosed (used f) :=
  Measure.isClosed_support

namespace Profile
variable {f : ℝ → ℝ} (hf : Profile f)
include hf

theorem pos_set : MeasurableSet {x : ℝ | 0 < x ∧ 0 < f x} :=
  measurableSet_Ioi.inter (measurableSet_lt measurable_const hf.meas)

theorem used_of_ae {C : Set ℝ} (hc : IsClosed C)
    (h : ∀ᵐ x : ℝ, 0 < x → 0 < f x → x ∈ C) : used f ⊆ C := by
  apply Measure.support_subset_of_isClosed hc
  change ∀ᵐ x ∂volume.restrict {x : ℝ | 0 < x ∧ 0 < f x}, x ∈ C
  apply (ae_restrict_iff' hf.pos_set).mpr
  filter_upwards [h] with x hx
  exact fun hpos => hx hpos.1 hpos.2

theorem used_ae : ∀ᵐ x : ℝ, 0 < x → 0 < f x → x ∈ used f := by
  have h : ∀ᵐ x ∂volume.restrict {x : ℝ | 0 < x ∧ 0 < f x}, x ∈ used f :=
    Measure.support_mem_ae
  filter_upwards [(ae_restrict_iff' hf.pos_set).mp h] with x hx
  exact fun hp hp' => hx ⟨hp, hp'⟩

theorem used_nn {x : ℝ} (hx : x ∈ used f) : 0 ≤ x := by
  have h := hf.used_of_ae (C := Ici 0) isClosed_Ici
    (Eventually.of_forall (fun _ hp _ => hp.le))
  exact h hx

theorem no_mass {l r : ℝ} (hl : 0 ≤ l) (he : EmptyOn (used f) l r) :
    ∀ᵐ x : ℝ, x ∈ Ioo l r → f x = 0 := by
  filter_upwards [hf.used_ae] with x hx
  intro hx'
  exact le_antisymm (le_of_not_gt (fun hp =>
    he x hx' (hx (hl.trans_lt hx'.1) hp))) (hf.nn x)

end Profile

def runner (f : ℝ → ℝ) (b : ℝ) : Set ℝ := insert b (used f ∩ Icc 0 b)

theorem compact_runner (f : ℝ → ℝ) (b : ℝ) : IsCompact (runner f b) :=
  IsCompact.insert (isCompact_Icc.inter_left (closed_used f)) b

theorem least_runner (f : ℝ → ℝ) (b : ℝ) :
    ∃ t, IsLeast (runner f b) t :=
  (compact_runner f b).exists_isLeast ⟨b, Or.inl rfl⟩

def start (f : ℝ → ℝ) (b : ℝ) : ℝ := (least_runner f b).choose

theorem start_min (f : ℝ → ℝ) (b : ℝ) : IsLeast (runner f b) (start f b) :=
  (least_runner f b).choose_spec

theorem start_le (f : ℝ → ℝ) (b : ℝ) : start f b ≤ b :=
  (start_min f b).2 (Or.inl rfl)

theorem start_nn (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ start f b := by
  rcases (start_min f b).1 with h | h
  · exact hb.trans_eq (Eq.symm h)
  · exact h.2.1

theorem start_used {f : ℝ → ℝ} {b : ℝ} (h : start f b < b) :
    start f b ∈ used f :=
  ((start_min f b).1.resolve_left h.ne).1

theorem Profile.start_bound {f : ℝ → ℝ} (hf : Profile f) (b : ℝ) :
    ∀ᵐ x : ℝ, 0 < x → 0 < f x → start f b ≤ x := by
  filter_upwards [hf.used_ae] with x hx
  intro hp hp'
  rcases le_total b x with h | h
  · exact (start_le f b).trans h
  · exact (start_min f b).2 (Or.inr ⟨hx hp hp', hp.le, h⟩)

end TerminalDensity

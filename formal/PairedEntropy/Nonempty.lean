import PairedEntropy.Witness
import PairedEntropy.Tangent

/-! The actual spatial and angular alphabets are nonempty at all charged paths. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K]

omit [Fintype I] in
theorem size_exact {S : Finset I} (h : S.Nonempty) : size S = (S.card:ℝ) :=
  max_eq_right (by exact_mod_cast card_pos.mpr h)

theorem has_heavy (μ : Law Ω) (f : ℕ → Ω → I) {J : ℕ} {D p : ℝ}
    (hf : Fanout f J D) (hp : 0 ≤ p) (hD : D*p < 1)
    {i : ℕ} (hi : i < J) {x : Ω} (hx : 0 < μ.w x) :
    (selected μ (f i) (f (i+1)) (fun y => ¬light μ f p i y) x).Nonempty := by
  let E y := f i y = f i x ∧ light μ f p i y
  have hs : μ.mass E < μ.massAt (f i) x :=
    (light_cell μ f hf hp hi (f i x)).trans_lt
      (mul_lt_of_lt_one_left (μ.massAt_pos _ hx) hD)
  by_contra hn
  apply hs.not_ge
  rw [Law.massAt,← Law.ev_indicator,← Law.ev_indicator]
  apply μ.ev_mono
  intro y hy
  by_cases he : f i y = f i x
  · have hl : light μ f p i y := by
      by_contra ha
      exact hn ⟨_,selected_mem μ he ha hy⟩
    simp [E,mark,he,hl]
  · simp [E,mark,he]

theorem has_stable (ν : Law Ω) (u v : Ω → K) {unstable : Ω → Prop}
    {x : Ω} (hx : 0 < ν.w x) (hs : ¬unstable x) :
    (selected ν u v (fun y => ¬unstable y) x).Nonempty :=
  ⟨v x,selected_mem ν rfl hs hx⟩

end PairedEntropy

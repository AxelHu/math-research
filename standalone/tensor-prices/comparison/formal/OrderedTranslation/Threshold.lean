module

public import OrderedTranslation.FramePort
public import OrderedTranslation.Nonvanishing

@[expose] public section

/-!
# Exact cutoff for simultaneous deep separation at a frame

The derived subgroup of N lies in the third lower central subgroup.
This accounts for the maximum with 2 in zero-based indexing.
-/

namespace OrderedPhases.Translation

variable {X I : Type*} [AddGroup X] [Fintype I] {p : ℕ} [Fact p.Prime]
  {x₀ : X} {x : I → X} {a : Dual X p} {v : I → Dual X p}

theorem frame_cutoff (fr : Frame x₀ x a v) (hp : 2 < p) (r : ℕ) :
    lowerCentralSeries _ r ⊓ ⁅N (ZMod p),N (ZMod p)⁆ ≤
      port ⁅universal X p,universal X p⁆ a (excluded p x₀ x) ↔
      Fintype.card I * (p-1) ≤ max r 2 := by
  rw [frame_derived_port fr]
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨g,hn,hg,he⟩ := derived_nonzero hp (le_max_right r 2)
    have hr : g ∈ lowerCentralSeries _ r :=
      lowerCentralSeries_antitone (le_max_left _ _) hg
    exact he ((trunc_one _ _).mpr
      (lowerCentralSeries_antitone (Nat.succ_le_of_lt hlt) (h ⟨hr,hn⟩).1))
  intro h g hg
  have ht : g ∈ lowerCentralSeries _ (max r 2) := by
    rcases le_total r 2 with hr|hr
    · rw [max_eq_right hr]
      exact derived_third p hg.2
    rw [max_eq_left hr]
    exact hg.1
  exact ⟨lowerCentralSeries_antitone h ht,hg.2⟩

end OrderedPhases.Translation

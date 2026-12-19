import AnalyticSpectrum.Uncross.Dimension

/-! Compression of a weighted chain. Among the points dominating a given
point for all objectives, minimize rank minus nullity. Every selected
representative is then irreducible, even when ties occur in either rank. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open Finset

variable {X : Type*} [Lattice X] {D : Dimension X} {J : Type*}

structure Profile (D : Dimension X) where
  rank : X → ℕ
  nullity : X → ℕ
  split : ∀ x, rank x + nullity x = D.dim x
  rank_mono : Monotone rank
  nullity_mono : Monotone nullity

namespace Profile

variable (P : Profile D)

/-- Precisely the two one-sided inequalities needed at ties. -/
structure Compatible (P : Profile D) (f : X → ℝ) : Prop where
  rank_tie : ∀ {x y}, x ≤ y → P.rank x = P.rank y → f y ≤ f x
  nullity_tie : ∀ {x y}, x ≤ y → P.nullity x = P.nullity y → f x ≤ f y

def priority (x : X) : ℤ := (P.rank x : ℤ) - P.nullity x

def Reduced (s : Finset X) (g : J → X → ℝ) (x : X) : Prop :=
  ∀ y ∈ s, (∀ i, g i y ≤ g i x) → P.priority x ≤ P.priority y

theorem representative (s : Finset X) (g : J → X → ℝ) (x : X) :
    ∃ y, x ∈ s → y ∈ s ∧ (∀ i, g i y ≤ g i x) ∧ P.Reduced s g y := by
  classical
  by_cases hx : x ∈ s
  · let t := s.filter (fun z => ∀ i, g i z ≤ g i x)
    have hxt : x ∈ t := mem_filter.mpr ⟨hx, fun _ => le_rfl⟩
    obtain ⟨y, hy, hmin⟩ := exists_min_image t P.priority ⟨x, hxt⟩
    obtain ⟨hys, hyx⟩ := mem_filter.mp hy
    refine ⟨y, fun _ => ⟨hys, hyx, ?_⟩⟩
    intro z hz hzy
    exact hmin z (mem_filter.mpr ⟨hz, fun i => (hzy i).trans (hyx i)⟩)
  · exact ⟨x, fun h => (hx h).elim⟩

theorem reduced_step {s : Finset X} {g : J → X → ℝ}
    (hg : ∀ i, P.Compatible (g i)) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hrx : P.Reduced s g x) (hry : P.Reduced s g y) (h : x < y) :
    P.rank x < P.rank y ∧ P.nullity x < P.nullity y := by
  have hdim := D.strict h
  rw [← P.split, ← P.split] at hdim
  constructor
  · apply lt_of_le_of_ne (P.rank_mono h.le)
    intro he
    have hbad := hrx y hy (fun i => (hg i).rank_tie h.le he)
    unfold priority at hbad
    omega
  · apply lt_of_le_of_ne (P.nullity_mono h.le)
    intro he
    have hbad := hry x hx (fun i => (hg i).nullity_tie h.le he)
    unfold priority at hbad
    omega

end Profile

/-- A chain is finite as soon as the ambient rank is bounded.
No assumption of a finite ambient lattice is needed. -/
theorem Ordered.finite [OrderTop X] {s : Set X} (hs : Ordered s) (D : Dimension X) :
    s.Finite := by
  have hi : Set.InjOn D.dim s := by
    intro x hx y hy he
    rcases hs x hx y hy with h | h
    · exact h.eq_of_not_lt fun hlt => (D.strict hlt).ne he
    · exact (h.eq_of_not_lt fun hlt => (D.strict hlt).ne he.symm).symm
  have hb : D.dim '' s ⊆ Set.Iic (D.dim ⊤) := by
    rintro _ ⟨x, _, rfl⟩
    exact D.strict.monotone le_top
  exact (Set.finite_Iic _ |>.subset hb).of_finite_image hi

theorem Ordered.card_le [OrderTop X] {s : Finset X} (hs : Ordered (s : Set X))
    {r : X → ℕ} (hmono : Monotone r) (hr : StrictMonoOn r (s : Set X)) :
    s.card ≤ r ⊤ + 1 := by
  have hi : Set.InjOn r (s : Set X) := by
    intro x hx y hy he
    rcases hs x hx y hy with h | h
    · exact h.eq_of_not_lt fun hlt => (hr hx hy hlt).ne he
    · exact (h.eq_of_not_lt fun hlt => (hr hy hx hlt).ne he.symm).symm
  have hmap : Set.MapsTo r (s : Set X) ↑(Finset.range (r ⊤ + 1)) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (hmono le_top))
  simpa only [card_range] using Finset.card_le_card_of_injOn r hmap hi

end AnalyticSpectrum.Uncross

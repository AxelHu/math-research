import SharpChain.SeparatorMass
import Mathlib.Order.Lattice

/-! Lattice geometry of the rank between two outside levels. -/

namespace SharpChain

universe u
variable {α : Type u} [Lattice α] {r : α → ℕ} {i : ℕ}
  {a b x y z : α} {A B : Finset α}

private theorem rank_eq_of_le (hr : StrictMono r) (hab : a ≤ b) (h : r a = r b) :
    a = b := by
  by_contra hn
  exact (hr (lt_of_le_of_ne hab hn)).ne h

private theorem rank_sup_gt (hr : StrictMono r) (ha : r a = i) (hb : r b = i)
    (hn : a ≠ b) : i < r (a ⊔ b) := by
  have ht : a < a ⊔ b := by
    refine lt_of_le_of_ne le_sup_left fun he => hn ?_
    exact (rank_eq_of_le hr (le_sup_right.trans he.ge) (hb.trans ha.symm)).symm
  exact ha ▸ hr ht

private theorem rank_inf_lt (hr : StrictMono r) (ha : r a = i) (hb : r b = i)
    (hn : a ≠ b) : r (a ⊓ b) < i := by
  have ht : a ⊓ b < a := by
    refine lt_of_le_of_ne inf_le_left fun he => hn ?_
    exact rank_eq_of_le hr (he.ge.trans inf_le_right) (ha.trans hb.symm)
  exact ha ▸ hr ht

theorem middle_forced (hr : StrictMono r) (ha : r a = i) (hb : r b = i)
    (hxy : r x = i+2) (hyy : r y = i+2) (hne : a ≠ b) (hne' : x ≠ y)
    (hax : a ≤ x) (hay : a ≤ y) (hbx : b ≤ x) (hby : b ≤ y) :
    r (a ⊔ b) = i+1 ∧ a ⊔ b = x ⊓ y := by
  have hle : a ⊔ b ≤ x ⊓ y := le_inf (sup_le hax hbx) (sup_le hay hby)
  have h1 := rank_sup_gt hr ha hb hne
  have h2 := rank_inf_lt hr hxy hyy hne'
  have h3 := hr.monotone hle
  exact ⟨by omega, rank_eq_of_le hr hle (by omega)⟩

theorem lower_join_middle (hr : StrictMono r) (ha : r a = i) (hb : r b = i)
    (hn : a ≠ b) (haz : a ≤ z) (hbz : b ≤ z) (hz : r z = i+1) :
    a ⊔ b = z := by
  have hle := sup_le haz hbz
  have h1 := rank_sup_gt hr ha hb hn
  have h2 := hr.monotone hle
  exact rank_eq_of_le hr hle (by omega)

theorem upper_meet_middle (hr : StrictMono r) (ha : r a = i+2) (hb : r b = i+2)
    (hn : a ≠ b) (hza : z ≤ a) (hzb : z ≤ b) (hz : r z = i+1) :
    a ⊓ b = z := by
  have hle := le_inf hza hzb
  have h1 := rank_inf_lt hr ha hb hn
  have h2 := hr.monotone hle
  exact (rank_eq_of_le hr hle (by omega)).symm

theorem lower_comparable (hr : StrictMono r) (hrA : ∀ t ∈ A, r t = i)
    (hc : ∀ t ∈ A, t ≤ z) (hz : r z = i+1)
    (h : TwoAt A (comparableAt x)) : comparableAt x z := by
  obtain ⟨a, ha, b, hb, hn, hax, hbx⟩ := h
  rcases hax with hax|hxa
  · rcases hbx with hbx|hxb
    · left
      rw [← lower_join_middle hr (hrA _ ha) (hrA _ hb) hn (hc _ ha) (hc _ hb) hz]
      exact sup_le hax hbx
    · exact Or.inr (hxb.trans (hc _ hb))
  · exact Or.inr (hxa.trans (hc _ ha))

theorem upper_comparable (hr : StrictMono r) (hrB : ∀ t ∈ B, r t = i+2)
    (hc : ∀ t ∈ B, z ≤ t) (hz : r z = i+1)
    (h : TwoAt B (comparableAt x)) : comparableAt x z := by
  obtain ⟨a, ha, b, hb, hn, hax, hbx⟩ := h
  rcases hax with hax|hxa
  · exact Or.inl ((hc _ ha).trans hax)
  · rcases hbx with hbx|hxb
    · exact Or.inl ((hc _ hb).trans hbx)
    · right
      rw [← upper_meet_middle hr (hrB _ ha) (hrB _ hb) hn (hc _ ha) (hc _ hb) hz]
      exact le_inf hxa hxb

theorem lower_before_upper (hr : StrictMono r) (ha : r a = i) (hb : r b = i+2)
    (h : comparableAt a b) : a ≤ b := by
  rcases h with h|h
  · have := hr.monotone h
    omega
  · exact h

end SharpChain

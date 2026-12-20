import DependentOverlaps.Reveal.Event

/-!
Extension to an arbitrary nonnegative table, including conditioning
values of zero probability. Those values satisfy no hypotheses.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

def positivePart {ω : Type*} (p : ω → ℝ) (s : Finset ω) : Finset ω :=
  s.filter fun x => 0 < p x

theorem mem_positivePart {ω : Type*} {p : ω → ℝ} {s : Finset ω} {x : ω} :
    x ∈ positivePart p s ↔ x ∈ s ∧ 0 < p x := mem_filter

theorem sum_positivePart {ω : Type*} {p : ω → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset ω) :
    (∑ x ∈ positivePart p s, p x) = ∑ x ∈ s, p x := by
  refine sum_subset (filter_subset _ _) fun x hx h => ?_
  exact le_antisymm (not_lt.mp (fun h' => h (mem_positivePart.mpr ⟨hx,h'⟩))) (hp x)

variable {ι α : Type*} {p : (ι → α) → ℝ}

theorem fiber_part (p : (ι → α) → ℝ) (s : Finset (ι → α)) (t : Finset ι) (x : ι → α) :
    fiber (positivePart p s) t x = positivePart p (fiber s t x) := by
  ext y
  simp only [mem_fiber, mem_positivePart]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem mass_part (hp : ∀ x, 0 ≤ p x) (s : Finset (ι → α)) (t : Finset ι) (x : ι → α) :
    mass p (positivePart p s) t x = mass p s t x := by
  rw [mass, fiber_part, sum_positivePart hp, mass]

variable [DecidableEq α]

theorem slice_part (hp : ∀ x, 0 ≤ p x) (s : Finset (ι → α)) (t : Finset ι) (x : ι → α)
    (i : ι) (b : α) : slice p (positivePart p s) t x i b = slice p s t x i b := by
  have he : (fiber (positivePart p s) t x).filter (fun y => y i = b) =
      positivePart p ((fiber s t x).filter (fun y => y i = b)) := by
    ext y
    simp only [mem_filter, mem_positivePart, mem_fiber]
    exact ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩
  rw [slice, he, sum_positivePart hp, slice]

variable [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

/-- Full-table version. The one-site conditional lower bound is required
only when the denominator is strictly positive. -/
theorem random_reveal_table {e : Finset (ι → α)} {q : α → ℝ} {δ r : ℝ} {L : ℕ}
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hq₀ : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hminor : ∀ i x, 0 < mass p univ {i} x → ∀ b,
      δ * q b ≤ slice p univ {i} x i b / mass p univ {i} x)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card)
    (hL : 2 * Real.log (Fintype.card α) + rate δ r ≤ (L : ℝ) * rate δ r) :
    (∑ x ∈ e, p x) ≤ Real.exp (-(rate δ r * Fintype.card ι / (2 : ℝ)^(L+1))) := by
  have hpos : ∀ x ∈ positivePart p univ, 0 < p x := fun _ h => (mem_positivePart.mp h).2
  have he : positivePart p e ⊆ positivePart p univ :=
    fun x hx => mem_positivePart.mpr ⟨mem_univ x,(mem_positivePart.mp hx).2⟩
  have hm : Minorizes p (positivePart p univ) q δ := by
    intro i x hx b
    have h := mass_pos hpos {i} hx
    rw [mass_part hp] at h ⊢
    rw [slice_part hp]
    exact (le_div_iff₀ h).mp (hminor i x h b)
  rw [← sum_positivePart hp e]
  refine random_reveal hpos ((sum_positivePart hp univ).trans h1) he hq hd hd' hr hr' hm ?_ hL
  intro t x
  rw [fiber_part]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg fun _ _ => hq₀ _)).trans (hs t x)

end DependentOverlaps.Reveal

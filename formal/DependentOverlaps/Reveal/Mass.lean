import DependentOverlaps.Reveal.Cylinders

/-!
Finite disintegration on a cylinder partition. All identities are written
as sums, so zero-mass conditioning values require no arbitrary conditional law.
-/

noncomputable section
namespace DependentOverlaps.Reveal

open Finset

variable {ι α : Type*} {s e : Finset (ι → α)} {p q : (ι → α) → ℝ}
variable {t u : Finset ι} {x y : ι → α}

def mass (p : (ι → α) → ℝ) (s : Finset (ι → α)) (t : Finset ι) (x : ι → α) : ℝ :=
  ∑ y ∈ fiber s t x, p y

theorem mass_eq (p : (ι → α) → ℝ) (s : Finset (ι → α)) (h : Agrees t x y) :
    mass p s t x = mass p s t y := by
  unfold mass
  rw [fiber_eq s h]

theorem mass_empty (p : (ι → α) → ℝ) (hx : x ∈ s) : mass p s ∅ x = p x := by
  classical
  rw [mass, fiber_empty hx, sum_singleton]

theorem mass_nonneg (hp : ∀ x ∈ s, 0 ≤ p x) (t : Finset ι) (x : ι → α) :
    0 ≤ mass p s t x :=
  sum_nonneg fun y hy => hp y (mem_fiber.mp hy).1

theorem le_mass (hp : ∀ x ∈ s, 0 ≤ p x) (t : Finset ι) (hx : x ∈ s) :
    p x ≤ mass p s t x :=
  single_le_sum (fun y hy => hp y (mem_fiber.mp hy).1) (self_fiber t hx)

theorem mass_pos (hp : ∀ x ∈ s, 0 < p x) (t : Finset ι) (hx : x ∈ s) :
    0 < mass p s t x :=
  lt_of_lt_of_le (hp x hx) (le_mass (fun y hy => (hp y hy).le) t hx)

theorem mass_swap (s e : Finset (ι → α)) (t : Finset ι) (p q : (ι → α) → ℝ) :
    (∑ x ∈ s, q x * mass p e t x) = ∑ y ∈ e, p y * mass q s t y := by
  simp only [mass, mul_sum]
  rw [fiber_swap s e t (fun x y => q x * p y)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem normalized_mass (hp : ∀ x ∈ s, 0 < p x) (t : Finset ι) (hx : x ∈ s) :
    mass (fun y => p y / mass p s t y) s t x = 1 := by
  calc
    _ = ∑ y ∈ fiber s t x, p y * (mass p s t x)⁻¹ := by
      refine sum_congr rfl fun y hy => ?_
      change p y / mass p s t y = _
      rw [mass_eq p s (mem_fiber.mp hy).2, div_eq_mul_inv]
    _ = 1 := by rw [← sum_mul, ← mass, mul_inv_cancel₀ (mass_pos hp t hx).ne']

theorem normalized_mass_le (hp : ∀ x ∈ s, 0 < p x) (t : Finset ι) (x : ι → α) :
    mass (fun y => p y / mass p s t y) s t x ≤ 1 := by
  by_cases h : (fiber s t x).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨hys,ha⟩ := mem_fiber.mp hy
    rw [mass_eq _ s ha.symm, normalized_mass hp t hys]
  rw [mass, not_nonempty_iff_eq_empty.mp h, sum_empty]
  exact zero_le_one

theorem mass_transfer_le (hq : ∀ x ∈ s, 0 < q x) (hp : ∀ x ∈ e, 0 ≤ p x)
    (t : Finset ι) :
    (∑ x ∈ s, (q x / mass q s t x) * mass p e t x) ≤ ∑ y ∈ e, p y := by
  rw [mass_swap]
  exact sum_le_sum fun y hy =>
    mul_le_of_le_one_right (hp y hy) (normalized_mass_le hq t y)

theorem mass_transfer (hq : ∀ x ∈ s, 0 < q x) (p : (ι → α) → ℝ)
    (he : e ⊆ s) (t : Finset ι) :
    (∑ x ∈ s, (q x / mass q s t x) * mass p e t x) = ∑ y ∈ e, p y := by
  rw [mass_swap]
  refine sum_congr rfl fun y hy => ?_
  rw [normalized_mass hq t (he hy), mul_one]

theorem subfiber (s : Finset (ι → α)) (hu : u ⊆ t) (h : Agrees t x y) :
    fiber (fiber s t y) u x = fiber s u x := by
  ext z
  simp only [mem_fiber]
  exact ⟨fun hz => ⟨hz.1.1,hz.2⟩, fun hz => ⟨⟨hz.1, (hz.2.mono hu).trans h⟩,hz.2⟩⟩

theorem mass_subfiber (p : (ι → α) → ℝ) (s : Finset (ι → α)) (hu : u ⊆ t)
    (h : Agrees t x y) : mass p (fiber s t y) u x = mass p s u x := by
  rw [mass, subfiber s hu h, mass]

/-- Any lower bound on the mass ratio for one set of hidden coordinates
persists when additional coordinates are hidden. -/
theorem mass_mono_condition (hp : ∀ x ∈ s, 0 < p x) (q : (ι → α) → ℝ)
    {d : ℝ} (hu : u ⊆ t) (h : ∀ x ∈ s, d * mass p s u x ≤ mass q s u x)
    (y : ι → α) : d * mass p s t y ≤ mass q s t y := by
  have hpos : ∀ x ∈ fiber s t y, 0 < p x := fun x hx => hp x (mem_fiber.mp hx).1
  change d * (∑ x ∈ fiber s t y, p x) ≤ ∑ x ∈ fiber s t y, q x
  rw [← mass_transfer hpos p (Subset.refl _) u, ← mass_transfer hpos q (Subset.refl _) u,
    mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hs,ha⟩ := mem_fiber.mp hx
  rw [mul_left_comm, mass_subfiber p s hu ha, mass_subfiber q s hu ha]
  exact mul_le_mul_of_nonneg_left (h x hs) (div_nonneg (hp x hs).le (mass_pos hp u hs).le)

end DependentOverlaps.Reveal

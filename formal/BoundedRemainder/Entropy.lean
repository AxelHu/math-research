import EntropyTangents.Labels

/-!
Mass-weighted entropy on an arbitrary finite sample. The weight
function can have any total mass. Theorems that assume strict
positivity use the sample restricted to the support.
-/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def cell (s : Finset Ω) (f : Ω → α) (a : α) := s.filter fun x => f x = a

def mass (s : Finset Ω) (w : Ω → ℝ) := ∑ x ∈ s, w x

def join (f : Ω → α) (g : Ω → β) (x : Ω) := (f x, g x)

def entropy (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) : ℝ :=
  ∑ x ∈ s, w x * (Real.log (mass s w) - Real.log (mass (cell s f (f x)) w))

def info (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) :=
  entropy s w f + entropy s w g - entropy s w (join f g)

variable {s t : Finset Ω} {w : Ω → ℝ} {f : Ω → α} {g : Ω → β}

theorem mass_nonneg (hw : ∀ x ∈ s, 0 < w x) : 0 ≤ mass s w :=
  sum_nonneg fun x hx => (hw x hx).le

theorem mass_pos (hw : ∀ x ∈ s, 0 < w x) (hne : s.Nonempty) : 0 < mass s w :=
  sum_pos hw hne

theorem mass_mono (hw : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) :
    mass t w ≤ mass s w :=
  sum_le_sum_of_subset_of_nonneg ht fun x hx _ => (hw x hx).le

theorem cell_sub (s : Finset Ω) (f : Ω → α) (a : α) : cell s f a ⊆ s :=
  filter_subset _ _

theorem cell_pos (hw : ∀ x ∈ s, 0 < w x) {a : α} (ha : a ∈ s.image f) :
    0 < mass (cell s f a) w := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact mass_pos (fun y hy => hw y (cell_sub _ _ _ hy))
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

theorem sum_by_cells (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (K : Finset α)
    (hk : ∀ x ∈ s, f x ∈ K) (F : α → ℝ) :
    (∑ x ∈ s, w x * F (f x)) = ∑ a ∈ K, mass (cell s f a) w * F a := by
  rw [← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl fun a _ => ?_
  rw [mass, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem mass_by_cells (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (K : Finset α)
    (hk : ∀ x ∈ s, f x ∈ K) :
    (∑ a ∈ K, mass (cell s f a) w) = mass s w :=
  sum_fiberwise_of_maps_to hk w

theorem entropy_congr (w : Ω → ℝ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    entropy s w f = entropy s w g := by
  refine sum_congr rfl fun x hx => ?_
  have he : cell s f (f x) = cell s g (g x) := by
    exact filter_congr fun y hy => h y hy x hx
  rw [he]

theorem entropy_comm (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) :
    entropy s w (join f g) = entropy s w (join g f) :=
  entropy_congr w fun _ _ _ _ => by simp [join, and_comm]

theorem entropy_mono (hw : ∀ x ∈ s, 0 < w x)
    (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) :
    entropy s w f ≤ entropy s w g := by
  refine sum_le_sum fun x hx => ?_
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (hw x hx).le
  refine Real.log_le_log (cell_pos hw (mem_image_of_mem g hx)) (mass_mono
    (fun y hy => hw y (cell_sub _ _ _ hy)) ?_)
  intro y hy
  obtain ⟨hys, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hys, h y hys x hx he⟩

theorem entropy_nonneg (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) :
    0 ≤ entropy s w f := by
  refine sum_nonneg fun x hx => mul_nonneg (hw x hx).le (sub_nonneg.mpr ?_)
  exact Real.log_le_log (cell_pos hw (mem_image_of_mem f hx)) (mass_mono hw (cell_sub _ _ _))

/-- The entropy chain identity. K may contain unused labels. -/
theorem chain (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) (K : Finset α)
    (hk : ∀ x ∈ s, f x ∈ K) :
    entropy s w (join f g) = entropy s w f + ∑ a ∈ K, entropy (cell s f a) w g := by
  rw [← sub_eq_iff_eq_add', entropy, entropy, ← sum_sub_distrib,
    ← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun x hx => ?_
  have he := (mem_filter.mp hx).2
  have hc : cell s (join f g) (join f g x) = cell (cell s f a) g (g x) := by
    ext y
    simp only [cell, mem_filter, join, Prod.mk.injEq, he, and_assoc]
  rw [hc, he]
  ring

end BoundedRemainder

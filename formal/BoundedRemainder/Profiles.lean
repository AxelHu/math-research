import BoundedRemainder.Reverse
import BoundedRemainder.Hellinger

/-!
The conditional entropy profile is a function on the sample. Its
weighted squared change under refinement is controlled by the loss
of conditional entropy, with no lower bound on individual cell masses.
-/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {s t : Finset Ω} {w : Ω → ℝ} {f : Ω → α} {K : Finset α}

def row (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (i : α) :=
  mass (cell s f i) w / mass s w

def surprise (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (x : Ω) :=
  Real.log (mass s w) - Real.log (mass (cell s f (f x)) w)

def meanEnt (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) :=
  entropy s w f / mass s w

def profile (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (B : Ω → β) (x : Ω) :=
  meanEnt (cell s B (B x)) w f

def conditionalCost (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (B : Ω → β) (x : Ω) :=
  surprise (cell s B (B x)) w f x

theorem row_nonneg (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (i : α) :
    0 ≤ row s w f i :=
  div_nonneg (mass_nonneg fun x hx => hw x (cell_sub _ _ _ hx)) (mass_nonneg hw)

theorem row_sum (hw : ∀ x ∈ s, 0 < w x) (hs : s.Nonempty)
    (hk : ∀ x ∈ s, f x ∈ K) : ∑ i ∈ K, row s w f i = 1 := by
  simp only [row, div_eq_mul_inv, ← sum_mul, mass_by_cells s w f K hk,
    mul_inv_cancel₀ (mass_pos hw hs).ne']

theorem subcell (f : Ω → α) (i : α) (ht : t ⊆ s) :
    cell t f i ⊆ cell s f i :=
  filter_subset_filter _ ht

theorem row_cost (hw : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) (ht' : t.Nonempty)
    (hk : ∀ x ∈ t, f x ∈ K) :
    mass t w * (∑ i ∈ K, row t w f i * Real.log (row s w f i)) =
       -∑ x ∈ t, w x * surprise s w f x := by
  have htpos := mass_pos (fun x hx => hw x (ht hx)) ht'
  have hspos := mass_pos hw (ht'.mono ht)
  unfold surprise
  rw [sum_by_cells t w f K hk
    (fun i => Real.log (mass s w) - Real.log (mass (cell s f i) w)),
    mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold row
  rw [← mul_assoc, mul_div_cancel₀ _ htpos.ne']
  rcases (mass_nonneg (s := cell t f i) (fun x hx => hw x (ht (cell_sub _ _ _ hx)))).eq_or_lt
    with hi|hi
  · simp [← hi]
  have hpos := hi.trans_le (mass_mono (fun x hx => hw x (cell_sub _ _ _ hx)) (subcell f i ht))
  rw [Real.log_div hpos.ne' hspos.ne']
  ring

theorem row_entropy (hw : ∀ x ∈ s, 0 < w x) (hs : s.Nonempty)
    (hk : ∀ x ∈ s, f x ∈ K) : H K (row s w f) = meanEnt s w f := by
  rw [meanEnt, eq_div_iff (mass_pos hw hs).ne', mul_comm, H, mul_neg,
    row_cost hw (Subset.refl s) hs hk, neg_neg]
  rfl

theorem row_moment (hw : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) (ht' : t.Nonempty)
    (hk : ∀ x ∈ s, f x ∈ K) :
    mass t w * (meanEnt s w f - meanEnt t w f)^2 ≤
      4 * K.card * ∑ x ∈ t, w x * (surprise s w f x - surprise t w f x) := by
  have htpos := mass_pos (fun x hx => hw x (ht hx)) ht'
  have hs := ht'.mono ht
  have hspos := mass_pos hw hs
  have tw := fun x hx => hw x (ht hx)
  have tk := fun x hx => hk x (ht hx)
  have hac : ∀ i ∈ K, 0 < row t w f i → 0 < row s w f i := by
    intro i _ h
    have hi : 0 < mass (cell t f i) w := (div_pos_iff_of_pos_right htpos).mp h
    exact div_pos (hi.trans_le (mass_mono (fun x hx => hw x (cell_sub _ _ _ hx))
      (subcell f i ht))) hspos
  have hkl : mass t w * KL K (row t w f) (row s w f) =
      ∑ x ∈ t, w x * (surprise s w f x - surprise t w f x) := by
    simp only [KL, mul_sub, sum_sub_distrib]
    rw [row_cost tw (Subset.refl t) ht' tk, row_cost hw ht ht' tk]
    ring
  have h := entropy_kl (fun i _ => row_nonneg tw f i) (fun i _ => row_nonneg hw f i)
    hac (row_sum tw ht' tk) (row_sum hw hs hk)
  rw [row_entropy tw ht' tk, row_entropy hw hs hk] at h
  rw [← hkl]
  linarith [mul_le_mul_of_nonneg_left h htpos.le]

theorem cond_cost (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (B : Ω → β) :
    cond s w f B = ∑ x ∈ s, w x * conditionalCost s w f B x := by
  rw [cond, entropy, entropy, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : cell s (join B f) (join B f x) = cell (cell s B (B x)) f (f x) := by
    ext y
    simp only [cell, mem_filter, join, Prod.mk.injEq, and_assoc]
  unfold conditionalCost surprise
  rw [he]
  ring

theorem profile_moment (hw : ∀ x ∈ s, 0 < w x)
    (hk : ∀ x ∈ s, f x ∈ K) (B : Ω → β) (A : Ω → γ)
    (href : ∀ x ∈ s, ∀ y ∈ s, A x = A y → B x = B y) :
    ∑ x ∈ s, w x * (profile s w f B x - profile s w f A x)^2 ≤
      4 * K.card * (cond s w f B - cond s w f A) := by
  let F (x : Ω) := w x * (conditionalCost s w f B x - conditionalCost s w f A x)
  have he : cond s w f B - cond s w f A = ∑ x ∈ s, F x := by
    simp only [cond_cost, F, mul_sub, sum_sub_distrib]
  have ha : ∀ x ∈ s, A x ∈ s.image A := fun x hx => mem_image_of_mem _ hx
  rw [he, ← sum_fiberwise_of_maps_to ha, ← sum_fiberwise_of_maps_to ha F, mul_sum]
  refine sum_le_sum fun a h => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp h
  let t := cell s A (A y)
  let u := cell s B (B y)
  have hA (x) (hx : x ∈ t) : A x = A y := (mem_filter.mp hx).2
  have hB (x) (hx : x ∈ t) : B x = B y :=
    href x (cell_sub _ _ _ hx) y hy (hA x hx)
  have ht : t ⊆ u := fun {x} hx => mem_filter.mpr ⟨cell_sub _ _ _ hx, hB x hx⟩
  have ht' : t.Nonempty := ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
  have hh := row_moment (s := u) (t := t) (fun x hx => hw x (cell_sub _ _ _ hx))
    ht ht' (fun x hx => hk x (cell_sub _ _ _ hx))
  rw [mass, sum_mul] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · refine sum_congr rfl fun x hx => ?_
    unfold profile
    rw [hA x hx, hB x hx]
  · apply congrArg (4 * (K.card:ℝ) * ·)
    refine sum_congr rfl fun x hx => ?_
    unfold F conditionalCost
    rw [hA x hx, hB x hx]

end BoundedRemainder

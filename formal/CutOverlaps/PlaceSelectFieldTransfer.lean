import CutOverlaps.PlaceNarrow
import Mathlib.Data.Set.Finite.Powerset

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Places

def usable (v : AbsoluteValue ℂ ℝ) : Prop :=
  IsNonarchimedean v ∨ ∃ ι : ℂ →+* ℂ, ∀ z, v z = ‖ι z‖

/-- A bound on f can be imposed by a finite succession of bounds
on the original variable. This property is stable under sums. -/
def Controlled (f : ℂ → ℂ) : Prop :=
  ∀ (v : AbsoluteValue ℂ ℝ), usable v → ∀ S : Set ℂ,
    (∀ R : ℝ, Narrow (S ∩ {x | v (f x) ≤ R})) → Narrow S

variable {f g : ℂ → ℂ} {S T : Set ℂ}

theorem Controlled.hom (σ : ℂ →+* ℂ) : Controlled σ := by
  intro v kind A cut
  apply Narrow.cut (v.comp σ.injective) _ cut
  rcases kind with h|⟨ι,h⟩
  · left
    intro x y
    change v (σ (x+y)) ≤ _
    rw [map_add]
    exact h (σ x) (σ y)
  exact .inr ⟨ι.comp σ,fun x => h _⟩

theorem below (h : Narrow S) (sub : T ⊆ S) : Narrow T := by
  induction h generalizing T with
  | finite h => exact .finite (h.subset sub)
  | cut v k _ ih => exact .cut v k fun r => ih r (inter_subset_inter_left _ sub)

theorem Controlled.const (z : ℂ) : Controlled (fun _ => z) := by
  intro v _ A run
  exact below (run (v z)) (fun _ ha => ⟨ha,le_refl (v z)⟩)

theorem Controlled.scale (h : Controlled f) (c : ℂ) :
    Controlled (fun x => c * f x) := by
  intro v kind A run
  refine h v kind A fun R => below (run (v c * R)) ?_
  exact fun x hx => ⟨hx.1,(map_mul v _ _).trans_le (mul_le_mul_of_nonneg_left hx.2
    (v.nonneg _))⟩

theorem Controlled.add (p : Controlled f) (q : Controlled g) :
    Controlled (fun x => f x + g x) := by
  intro v kind A run
  refine p v kind A fun R => q v kind _ fun L => below (run (R+L)) ?_
  exact fun x hx => ⟨hx.1.1,(v.add_le _ _).trans (add_le_add hx.1.2 hx.2)⟩

theorem Controlled.sum {ι : Type*} (I : Finset ι) (k : ι → ℂ → ℂ)
    (h : ∀ i, Controlled (k i)) : Controlled (fun x => ∑ i ∈ I, k i x) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i I n ih =>
    simp only [Finset.sum_insert n]
    exact (h i).add ih

end CutOverlaps.PlaceSelect.FieldTools

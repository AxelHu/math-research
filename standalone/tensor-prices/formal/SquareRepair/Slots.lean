module
public import SquareRepair.Affinity

/-!
# Independent slots seen through an injection

We split a dependent product law into independent selected slots
and a background without requiring a common alphabet size.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

open scoped Classical

variable {I M : Type*} {X : I → Type*}

abbrev Outside (σ : M → I) := {i : I // i ∉ Set.range σ}

def separate (σ : M → I) (h : Function.Injective σ) (X : I → Type*) :
    ((i : I) → X i) ≃ ((m : M) → X (σ m)) × ((i : Outside σ) → X i.val) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range σ) X).trans
    (Equiv.prodCongr (Equiv.piCongrLeft (fun i : Set.range σ => X i.val)
      (Equiv.ofInjective σ h)).symm (Equiv.refl _))

lemma separate_apply (σ : M → I) (h : Function.Injective σ) (x : (i : I) → X i) :
    separate σ h X x = (fun m => x (σ m), fun i : Outside σ => x i.val) := rfl

variable [Fintype I] [Fintype M] [DecidableEq I]

lemma separate_prod {H : Type*} [CommMonoid H] (σ : M → I) (h : Function.Injective σ)
    (f : I → H) :
    (∏ i, f i) = (∏ m, f (σ m)) * ∏ i : Outside σ, f i.val := by
  let : Fintype (Set.range σ) := Subtype.fintype (· ∈ Set.range σ)
  let e := Equiv.ofInjective σ h
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range σ) f]
  congr 1
  exact (Fintype.prod_equiv (κ := {i // i ∈ Set.range σ}) e (fun m => f (σ m)) (fun i => f i.val) (fun _ => rfl)).symm

lemma separate_sum {H : Type*} [AddCommMonoid H] (σ : M → I) (h : Function.Injective σ)
    (f : I → H) :
    (∑ i, f i) = (∑ m, f (σ m)) + ∑ i : Outside σ, f i.val := by
  let : Fintype (Set.range σ) := Subtype.fintype (· ∈ Set.range σ)
  let e := Equiv.ofInjective σ h
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range σ) f]
  congr 1
  exact (Fintype.sum_equiv (κ := {i // i ∈ Set.range σ}) e (fun m => f (σ m)) (fun i => f i.val) (fun _ => rfl)).symm

variable [∀ i, Fintype (X i)]

def massAt (P : (i : I) → X i → ℝ) (x : (i : I) → X i) :=
  ∏ i, P i (x i)

omit [∀ i, Fintype (X i)] [DecidableEq I] in
lemma massAt_pos (P : (i : I) → X i → ℝ) (h : ∀ i y, 0 ≤ P i y)
    (x : (i : I) → X i) : 0 ≤ massAt P x := prod_nonneg fun i _ => h i _

lemma massAt_total (P : (i : I) → X i → ℝ) (h : ∀ i, ∑ y, P i y = 1) :
    ∑ x, massAt P x = 1 := by
  unfold massAt
  rw [← Fintype.prod_sum P]
  simp [h]

variable [DecidableEq M]

lemma sum_independent (σ : M → I) (h : Function.Injective σ)
    (P : (i : I) → X i → ℝ)
    (F : ((m : M) → X (σ m)) → ((i : Outside σ) → X i.val) → ℝ) :
    (∑ x, massAt P x * F (fun m => x (σ m)) (fun i => x i.val)) =
      ∑ y : (i : Outside σ) → X i.val, (∏ i : Outside σ, P i (y i)) *
        ∑ z : (m : M) → X (σ m), (∏ m, P (σ m) (z m)) * F z y := by
  let e := separate σ h X
  let G := fun z : ((m : M) → X (σ m)) × ((i : Outside σ) → X i.val) =>
    (∏ m, P (σ m) (z.1 m)) * (∏ i : Outside σ, P i (z.2 i)) * F z.1 z.2
  have he : (∑ x, massAt P x * F (fun m => x (σ m)) (fun i => x i.val)) =
      ∑ z, G z := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [massAt, separate_prod σ h]
    rfl
  rw [he, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold G
  ring

/-- Restriction of the output law to the witnessed slots. -/
lemma sum_selected {D : Type*} (σ : M → I) (h : Function.Injective σ)
    (P : (i : I) → X i → ℝ) (hP : ∀ i, ∑ a, P i a = 1)
    (u : (m : M) → X (σ m) → D) (F : (M → D) → ℝ) :
    (∑ x, massAt P x * F (fun m => u m (x (σ m)))) =
      ∑ z : (m : M) → X (σ m), (∏ m, P (σ m) (z m)) * F (fun m => u m (z m)) := by
  have he := sum_independent σ h P (fun z _ => F fun m => u m (z m))
  have hb := massAt_total (X := fun i : Outside σ => X i.val) (fun i => P i.val)
    (fun i => hP i.val)
  rw [he, ← sum_mul]
  simp only [massAt] at hb
  rw [hb, one_mul]

/-- A sum of contributions decomposes into active variables and a
background independent of them. -/
lemma sum_with_background {V : Type*} [AddCommMonoid V]
    (σ : M → I) (h : Function.Injective σ)
    (P : (i : I) → X i → ℝ) (f : (i : I) → X i → V) (d : V) (F : V → ℝ) :
    (∑ x, massAt P x * F (d + ∑ i, f i (x i))) =
      ∑ y : (i : Outside σ) → X i.val, (∏ i : Outside σ, P i (y i)) *
        ∑ z : (m : M) → X (σ m), (∏ m, P (σ m) (z m)) *
          F ((d + ∑ i : Outside σ, f i (y i)) + ∑ m, f (σ m) (z m)) := by
  rw [← sum_independent σ h P (fun z y => F
    ((d + ∑ i : Outside σ, f i (y i)) + ∑ m, f (σ m) (z m)))]
  refine sum_congr rfl fun x _ => ?_
  rw [separate_sum σ h (fun i => f i (x i)), add_assoc, add_comm (∑ m, f (σ m) (x (σ m)))]

end
end PhasePrices.SquareRepair

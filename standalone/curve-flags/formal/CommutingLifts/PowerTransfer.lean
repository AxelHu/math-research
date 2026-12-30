module
public import CommutingLifts.PowerSums
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Filtered transfer through an additive map with character correction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Finset

namespace PowerSums

universe u v

variable {Q B : Type*} [CommRing Q] [CommRing B]
variable {α : Type u} [Fintype α] {ι : Type v}
variable (ρ : Q →+ B) (v₀ : Q) (x : α → Q) (p σ : ℕ → B)

lemma intertwine (h : ∀ j > 0, ∀ z : Q,
    ρ (power x j * z) = (p j - σ j) * ρ z)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (s : Finset ι) :
    ρ ((∏ i ∈ s, power x (d i)) * v₀) =
      (∏ i ∈ s, (p (d i) - σ (d i))) * ρ v₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' := h (d i) (hd i)
    rw [prod_insert hi, prod_insert hi, mul_assoc, h', ih, mul_assoc]

variable (G : ℕ → AddSubgroup B)

def LowCost (σ : ℕ → B) : Prop :=
  ∀ j > 0, ∀ k, ∀ z ∈ G k, σ j * z ∈ G (j + k)

lemma cheap_prod (cheap : LowCost G σ) (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) (s : Finset ι) {k : ℕ} {z : B} (hz : z ∈ G k) :
    (∏ i ∈ s, σ (d i)) * z ∈ G ((∑ i ∈ s, d i) + k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, mul_assoc, add_assoc]
    exact cheap (d i) (hd i) _ _ ih

variable [Fintype ι]

lemma change_generators (cheap : LowCost G σ) (z : B)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (good : ∀ t : Finset ι, (∏ i ∈ t, p (d i)) * z ∈ G (∑ i ∈ t, d i)) :
    (∏ i, (p (d i) + σ (d i))) * z ∈ G (∑ i, d i) := by
  classical
  rw [prod_add, sum_mul]
  apply AddSubgroup.sum_mem
  intro t ht
  have h := cheap_prod σ G cheap d hd (univ \ t) (good t)
  rw [sum_sdiff (mem_powerset.mp ht), ← mul_assoc, mul_comm _ (∏ i ∈ t, p (d i))] at h
  exact h

/-- The full transfer step. Only the additive map and its intertwining
formula are used. In particular, it need not preserve products or units.
G k can be the image of the perverse step k + rank in the cutoff ring.
The starting vector may already contain other fixed insertions. -/
theorem transfer
    (inter : ∀ j > 0, ∀ z : Q, ρ (power x j * z) = (p j - σ j) * ρ z)
    (cheap : LowCost G σ)
    (short : ∀ (κ : Type u) [Fintype κ] (e : κ → ℕ),
      Fintype.card κ ≤ Fintype.card α → (∀ j, 0 < e j) →
      (∏ j, p (e j)) * ρ v₀ ∈ G (∑ j, e j))
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    (∏ i, p (d i)) * ρ v₀ ∈ G (∑ i, d i) := by
  classical
  have lift : ∀ (κ : Type v) [Fintype κ] (e : κ → ℕ), (∀ i, 0 < e i) →
      ρ ((∏ i, power x (e i)) * v₀) ∈ G (∑ i, e i) := by
    intro κ _ e he
    let H := AddSubgroup.comap (ρ.comp (AddMonoidHom.mulRight v₀)) (G (∑ i, e i))
    change (∏ i, power x (e i)) ∈ H
    apply compress x e he
    intro τ _ f ht hf hsum
    change ρ ((∏ i, power x (f i)) * v₀) ∈ G (∑ i, e i)
    rw [← hsum, intertwine ρ v₀ x p σ inter f hf]
    simp only [sub_eq_add_neg]
    have neg : LowCost G (fun i => -σ i) := by
      intro j hj k z hz
      rw [neg_mul]
      exact (G _).neg_mem (cheap j hj k z hz)
    apply change_generators p (fun i => -σ i) G neg _ f hf
    intro t
    have h := short t (fun i => f i.val)
      (by rw [Fintype.card_coe]; exact (card_le_univ _).trans ht) (fun i => hf i.val)
    rw [prod_coe_sort t (fun i => p (f i)), sum_coe_sort t f] at h
    exact h
  let p' := fun j => p j - σ j
  have h : (∏ i, (p' (d i) + σ (d i))) * ρ v₀ ∈ G (∑ i, d i) := by
    apply change_generators p' σ G cheap _ d hd
    intro t
    have h := lift t (fun i => d i.val) (fun i => hd i.val)
    rw [prod_coe_sort t (fun i => power x (d i)), sum_coe_sort t d,
      intertwine ρ v₀ x p σ inter d hd] at h
    exact h
  simpa only [p', sub_add_cancel] using h

end PowerSums

end Shift

end
end CommutingLifts

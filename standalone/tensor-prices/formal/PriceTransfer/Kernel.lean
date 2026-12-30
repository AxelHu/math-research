module
public import PriceTransfer.Canonical

@[expose] public section

/-!
# Building the label data from the kernel

A pair of information sets needs to be checked only on the zero
fibre. Minimum-weight representatives are chosen internally.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {W R T G : Type*} [AddCommGroup W] [Fintype W] [DecidableEq (Dual W)]
    [AddCommGroup R] [Fintype R] [AddCommGroup T] [Fintype T]
    [AddCommGroup G] [DecidableEq G] {I : Type} [LinearOrder I] [Fintype I]

omit [DecidableEq (Dual W)] in
lemma information_coset (π : (I → Dual W) →+ G) (A : Finset I)
    (ha : ∀ x, π x = 0 → (∀ i ∈ A, x i = 0) → x = 0) (v : G) :
    Information (univ.filter (fun x => π x = v)) A := by
  intro x hx y hy he
  exact sub_eq_zero.mp (ha (x - y)
    (by rw [map_sub, (mem_filter.mp hx).2, (mem_filter.mp hy).2, sub_self])
    (fun i hi => sub_eq_zero.mpr (he i hi)))

def Code.ofKernel {p : Dual ((I → W) × R) → G} {q : Dual ((I → W) × T) → G}
    (π : (I → Dual W) →+ G) (hπ : Function.Surjective π)
    (hp : ∀ χ ψ, p (puncturedDual (χ, ψ)) = π χ)
    (hq : ∀ χ ψ, q (puncturedDual (χ, ψ)) = π χ)
    (A B : Finset I) (hab : Disjoint A B) (he : A.card = B.card)
    (ha : ∀ x, π x = 0 → (∀ i ∈ A, x i = 0) → x = 0)
    (hb : ∀ x, π x = 0 → (∀ i ∈ B, x i = 0) → x = 0) :
    Code p q := by
  have hr (v : G) : ∃ x, π x = v ∧ ∀ y, π y = v → weight x ≤ weight y := by
    obtain ⟨x,hx⟩ := hπ v
    obtain ⟨y,hy,hmin⟩ := exists_min_image (univ.filter (fun t => π t = v)) weight
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact ⟨y, (mem_filter.mp hy).2, fun z hz => hmin z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  exact ⟨π, hp, hq, fun v => (hr v).choose,
    fun v => (hr v).choose_spec.1, fun v => (hr v).choose_spec.2,
    A, B, hab, he, information_coset π A ha, information_coset π B hb⟩

end
end PhasePrices.Transfer

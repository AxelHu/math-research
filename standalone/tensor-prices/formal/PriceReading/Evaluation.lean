module

public import PriceReading.Helly
public import Mathlib.Algebra.Polynomial.Roots

/-! Word hulls of evaluation codes via the polynomial root bound. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

open Polynomial
variable {F I W : Type*} [Field F] [Fintype I] {a : I → F}
  {P : W → F[X]} {pos : I → Set Plane} {d : ℕ}


def active (a : I → F) (P : W → F[X]) (w : W) (i : I) : Prop :=
  eval (a i) (P w) ≠ 0

theorem some_nonzero (ha : Function.Injective a)
    {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree < Fintype.card I) :
    ∃ i, eval (a i) f ≠ 0 := by
  classical
  have h : f.roots.toFinset.card < (Finset.univ.image a).card := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans_lt ((card_roots' _).trans_lt hd)
  obtain ⟨x,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i,fun he => hn (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr he))⟩

/-- More than twice the degree suffices when the chords intersect. -/
theorem evaluation_chords (s : Finset W) (ha : Function.Injective a)
    (h : ∀ w ∈ s, P w ≠ 0 ∧ (P w).natDegree ≤ d)
    (hd : 2 * d < Fintype.card I)
    (meet : ∀ i j, ∃ x, x ∈ convexHull ℝ (pos i) ∧ x ∈ convexHull ℝ (pos j)) :
    ∃ x, ∀ w ∈ s, x ∈ hull pos (active a P) w := by
  apply crossing_center s _ meet
  intro u hu v hv
  obtain ⟨h₀,h₁⟩ := h u hu
  obtain ⟨h₂,h₃⟩ := h v hv
  have hdeg : (P u * P v).natDegree < Fintype.card I := by
    rw [natDegree_mul h₀ h₂]
    omega
  obtain ⟨i,hi⟩ := some_nonzero ha (mul_ne_zero h₀ h₂) hdeg
  rw [eval_mul] at hi
  exact ⟨i,mul_ne_zero_iff.mp hi⟩

/-- More than three times the degree needs no restriction on placement. -/
theorem evaluation_arbitrary (s : Finset W) (ha : Function.Injective a)
    (h : ∀ w ∈ s, P w ≠ 0 ∧ (P w).natDegree ≤ d)
    (hd : 3 * d < Fintype.card I) (hne : ∀ i, (pos i).Nonempty) :
    ∃ x, ∀ w ∈ s, x ∈ hull pos (active a P) w := by
  apply unrestricted_center s _ hne
  intro u hu v hv w hw
  obtain ⟨h₀,h₁⟩ := h u hu
  obtain ⟨h₂,h₃⟩ := h v hv
  obtain ⟨h₄,h₅⟩ := h w hw
  have hdeg : (P u * (P v * P w)).natDegree < Fintype.card I := by
    rw [natDegree_mul h₀ (mul_ne_zero h₂ h₄), natDegree_mul h₂ h₄]
    omega
  obtain ⟨i,hi⟩ := some_nonzero ha (mul_ne_zero h₀ (mul_ne_zero h₂ h₄)) hdeg
  rw [eval_mul, eval_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hi
  exact ⟨i,hi⟩

end Reading
end PhasePrices

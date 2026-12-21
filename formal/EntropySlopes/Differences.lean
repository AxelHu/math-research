import EntropySlopes.FourSteps
import Mathlib.Tactic.Abel

/-!
# Encoding a path by its four consecutive sums

For fixed ends this encoding is injective. The alternating sum separates
the contributions made for different differences, even if the choices
of the two ends are unrelated.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- All differences of elements of a finite set. -/
def differences (D : Finset G) : Finset G :=
  (D ×ˢ D).image fun u => u.1 - u.2

theorem mem_differences {D : Finset G} {t : G} :
    t ∈ differences D ↔ ∃ x ∈ D, ∃ z ∈ D, x - z = t := by
  simp [differences, Prod.exists, and_assoc]

theorem card_le_differences (D : Finset G) : D.card ≤ (differences D).card := by
  rcases D.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  apply card_le_card_of_injOn (fun x : G => x - z)
  · intro x hx
    exact mem_differences.mpr ⟨x,hx,z,hz,rfl⟩
  intro x _ y _ hxy
  exact sub_left_inj.mp hxy

namespace Graph

def neighbours (U S : Finset G) (x : G) := U.filter fun y => x + y ∈ S

def alt (a : G × G × G × G) := a.1 - a.2.1 + a.2.2.1 - a.2.2.2

def four (S : Finset G) := S ×ˢ S ×ˢ S ×ˢ S

def encode (x z : G) (a : Σ _ : G, G × G) : G × G × G × G :=
  (x + a.2.1, a.1 + a.2.1, a.1 + a.2.2, z + a.2.2)

omit [DecidableEq G] in
theorem encode_injective (x z : G) : Function.Injective (encode x z) := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simp only [encode, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨rfl, h₁, _, rfl⟩ := h
  have : a = u := add_right_cancel h₁
  rw [this]

theorem encode_count (U S : Finset G) (x z : G) (H : Finset G) :
    (triples (neighbours U S) x z H).card ≤
      ((four S).filter fun a => alt a = x - z).card := by
  apply card_le_card_of_injOn (encode x z) _ (encode_injective x z).injOn
  rintro ⟨a,b,c⟩ ha
  simp only [mem_coe, triples, mem_sigma, mem_product, mem_inter, neighbours,
    mem_filter] at ha
  obtain ⟨_, ⟨⟨_,hb⟩,_,hab⟩, ⟨_,hc⟩,_,hac⟩ := ha
  simp only [mem_coe, mem_filter, four, encode, mem_product, alt]
  exact ⟨⟨hb,hab,hac,hc⟩, by abel⟩

variable {p : G → ℝ} {U S : Finset G} {η L : ℝ}

theorem difference_bound (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hL : 0 < L) (hpL : ∀ x, p x * L ≤ 1)
    (hη : 0 < η) (hS : S.card * η ≤ L)
    (hedge : η ≤ ∑ x ∈ U, p x * mass p (neighbours U S x)) :
    ∃ D ⊆ U, η / 4 ≤ mass p D ∧ (differences D).card * η^11 ≤ 2^18 * L := by
  obtain ⟨D, hD, hm, hpaths⟩ := many_middles hp hU
    (N := neighbours U S) (fun _ _ => filter_subset _ _) hη hedge
  refine ⟨D,hD,hm,?_⟩
  have h (t : G) (ht : t ∈ differences D) :
      η^7 * L^3 / 2^18 ≤ ((four S).filter fun a => alt a = t).card := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_differences.mp ht
    obtain ⟨H,_,hw,hH⟩ := hpaths x hx z hz
    exact (triple_count hL hpL hη hw hH).trans (Nat.cast_le.mpr (encode_count U S x z H))
  have hc : (differences D).card * (η^7 * L^3 / 2^18) ≤ (S.card : ℝ)^4 := by
    have hsum := sum_le_sum h
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter] at hsum
    apply hsum.trans
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq
    simp only [four, card_product, Nat.cast_mul]
    ring
  have hh := pow_le_pow_left₀ (by positivity) hS 4
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^3)
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ η^4 by positivity), hh]

end Graph
end EntropySlopes

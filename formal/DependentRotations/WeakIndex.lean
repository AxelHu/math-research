import DependentRotations.WeakCounts
import Mathlib.GroupTheory.Index

/-!
# Polynomially many inverse labels for a virtually abelian group

A finite-index abelian subgroup need not be normal.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter MeasureTheory

variable {I α : Type*} [Group I] [Fintype α]

theorem virtually_abelian_count (v : α → I) (H : Subgroup I)
    [H.FiniteIndex] [IsMulCommutative H] (m : ℕ) :
    ∃ s : Finset I, s.card ≤ Nat.card (I ⧸ H) * (m+1) ^ Nat.card ((I ⧸ H) × α) ∧
      ∀ w : List α, w.length = m → (wordValue v w)⁻¹ ∈ s := by
  letI : Fintype (I ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let r : (I ⧸ H) → I := Quotient.out
  let t (i : I ⧸ H) (a : α) : I ⧸ H := QuotientGroup.mk (v a * r i)
  have hr (i : I ⧸ H) : QuotientGroup.mk (s := H) (r i) = i := Quotient.out_eq _
  let δ (p : (I ⧸ H) × α) : H :=
    ⟨(r (t p.1 p.2))⁻¹ * (v p.2 * r p.1), QuotientGroup.eq.mp (hr _)⟩
  have h (i : I ⧸ H) (a : α) : v a * r i = r (t i a) * H.subtype (δ (i,a)) := by
    change v a * r i = r (t i a) * ((r (t i a))⁻¹ * (v a * r i))
    rw [mul_inv_cancel_left]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact count_inverse_words v r t H.subtype δ h (QuotientGroup.mk 1) m

private theorem polynomial_dominates {a m : ℕ} (ha : a ≤ m) (hm : 2 ≤ m) (b : ℕ) :
    a * (m+1)^b ≤ m^(2*b+1) := by
  have h : m+1 ≤ m^2 := by nlinarith
  rw [pow_succ, pow_mul, mul_comm a]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h b) ha

variable {G K : Type*} [Group K] [Group G] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ}

theorem CosetData.polynomial_of_finite_index (c : CosetData K I μ d) (a : α → K)
    (H : Subgroup I) [H.FiniteIndex] [IsMulCommutative H] : c.PolynomialLabels a := by
  let k := 2 * Nat.card ((I ⧸ H) × α) + 1
  refine ⟨(k:ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.card (I ⧸ H)), eventually_ge_atTop 2]
    with m hm h₂
  obtain ⟨s,hcard,hs⟩ := virtually_abelian_count (c.label ∘ a) H m
  refine ⟨s,?_,?_⟩
  · have hu : s.card ≤ m^k := hcard.trans (polynomial_dominates hm h₂ _)
    rw [Real.rpow_natCast]
    exact_mod_cast hu
  · intro w
    simpa only [wordValue, map_inv, map_list_prod, List.map_map] using
      hs (List.ofFn w) List.length_ofFn

end DependentRotations.Mixing

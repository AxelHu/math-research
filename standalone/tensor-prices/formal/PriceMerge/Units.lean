module

public import PriceMerge.Directed

/-!
# Reduction to atom estimates at multiplicity one

For a positively homogeneous cost it suffices to prove the two directed
estimates separately at signs +1 and -1. This reduction never equates
the costs of the two signs.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

variable {A : ℕ → Prop} {d L : ℕ → ℝ} {q : Cost} {m : ℕ}

def Homogeneous (A : ℕ → Prop) (q : Cost) : Prop :=
  ∀ {m} {z : Vec m}, Supported A z → ∀ n : ℕ, q m (n • z) = n * q m z

theorem Homogeneous.zero (h : Homogeneous A q) (m : ℕ) : q m 0 = 0 := by
  simpa using h (supported_zero (m := m) A) 0

theorem supported_atom (S : Sites m) (ha : A S.card) (s : ℤ) :
    Supported A (atom S s) := by
  intro T hn
  by_cases he : T = S
  · exact he.symm ▸ ha
  exact (hn (by simp [atom,he])).elim

theorem Homogeneous.orientation (h : Homogeneous A q) (S : Sites m) (ha : A S.card)
    (t : ℤ) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ q m (atom S t) = |(t : ℝ)| * q m (atom S s) := by
  have hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (t.natAbs : ℤ) * s = t := by
    rcases le_total 0 t with ht | ht
    · exact ⟨1,Or.inl rfl,by rw [mul_one,Int.natAbs_of_nonneg ht]⟩
    exact ⟨-1,Or.inr rfl,by rw [Int.natCast_natAbs,abs_of_nonpos ht,mul_neg_one,neg_neg]⟩
  obtain ⟨s,hs,he⟩ := hs
  have hz : t.natAbs • atom S s = atom S t := by
    funext T
    by_cases ht : T = S
    · subst T
      simp only [Pi.smul_apply,atom,ite_true,nsmul_eq_mul,he]
    simp [atom,ht]
  have hc : (t.natAbs : ℝ) = |(t : ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine ⟨s,hs,?_⟩
  rw [← hz,h (supported_atom S ha s),hc]

/-- An interface using the one-copy estimates on either orientation.
All multisets and all integer coefficients are then handled internally. -/
theorem System.of_unit
    (positive : ∀ r, A r → 0 < r) (even : ∀ r, A r → Even r)
    (hd : ∀ r, 0 ≤ d r) (hL : ∀ r, 0 ≤ L r)
    (nonneg : ∀ {n} {z : Vec n}, Supported A z → 0 ≤ q n z)
    (hom : Homogeneous A q)
    (subadd : ∀ {n} {z w : Vec n}, Supported A z → Supported A w →
      q n (z+w) ≤ q n z + q n w)
    (single : ∀ {n} (S : Sites n), A S.card → ∀ s : ℤ,
      s = 1 ∨ s = -1 → q n (atom S s) ≤ d S.card)
    (full : ∀ n, A n → ∀ s : ℤ, s = 1 ∨ s = -1 → d n ≤ L n * q n (atom univ s))
    (merge_le : ∀ {n} {z : Vec (n+1)}, 1 < n+1 → Supported A z →
      ∀ a, q n (merge a z) ≤ q (n+1) z) :
    System A d L q where
  positive := positive
  even := even
  d_nonneg := hd
  L_nonneg := hL
  nonneg := nonneg
  zero := hom.zero
  subadd := subadd
  single S ha t := by
    obtain ⟨s,hs,he⟩ := hom.orientation S ha t
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right (single S ha s hs) (abs_nonneg _)
  full n ha t := by
    have hu : A (univ : Sites n).card := by simpa only [card_univ,Fintype.card_fin] using ha
    obtain ⟨s,hs,he⟩ := hom.orientation univ hu t
    rw [he,mul_comm |(t : ℝ)|,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (full n ha s hs) (abs_nonneg _)
  merge_le := merge_le

end PhasePrices.Merge

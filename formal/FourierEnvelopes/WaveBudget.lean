import FourierEnvelopes.Circle
import FourierEnvelopes.Bins
import FourierEnvelopes.Tuples

/-!
# The two Fourier bounds for a lifted Hermite term

The estimates hold on every finite frequency set with constants
independent of that set, the alphabet, and the choice of weights.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable {n : ℕ} {S : Set ℤ} {R : Finset ℚ} {k : A → ℤ}
variable {v : J → A → ℂ} {K M : ℝ}

set_option maxHeartbeats 500000 in
theorem wave_budget (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : 2 * Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hK : 0 ≤ K) {j : J} (hj : Weak (v j) K)
    (hM : 0 < M) (hbound : multiplicity J R ≤ M) (L : Finset ℤ) :
    (∑ l : ↥L, ‖fourierCoeff (wave k v) l‖^2) ≤ M ∧
      Weak (fun l : ↥L => fourierCoeff (wave k v) l) (M^2*K) := by
  let X := univ.filter (fun x : J → A => Reduced (k ∘ x) ∧ ∑ i, k (x i) ∈ L)
  let a (x : ↥X) := ∏ i, v i (x.val i)
  let f (x : ↥X) : ↥L := ⟨∑ i, k (x.val i), (mem_filter.mp x.property).2.2⟩
  have he (l : ↥L) : fourierCoeff (wave k v) l = bin f a l := by
    rw [wave_coeff, bin]
    symm
    refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2.1, ?_⟩
      exact congrArg Subtype.val (mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      obtain ⟨_, hr, hs⟩ := mem_filter.mp hy
      have hyX : y ∈ X := mem_filter.mpr ⟨mem_univ _, hr, hs.symm ▸ l.property⟩
      exact ⟨⟨y, hyX⟩, mem_filter.mpr ⟨mem_univ _, Subtype.ext hs⟩, rfl⟩
  have hf : ∀ l, (#{x | f x = l} : ℝ) ≤ M := by
    intro l
    apply le_trans _ hbound
    apply Nat.cast_le.mpr
    apply le_trans _ (representation_bound (J := J) hR h₀ hsize hk hk' hn hi l)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2.1,
      congrArg Subtype.val (mem_filter.mp hx).2⟩
  have ha : Weak a K := (tuple_weak hK hv hj).pull Subtype.val Subtype.val_injective
    (fun _ => rfl)
  have he' : ∑ x, ‖a x‖^2 ≤ 1 := by
    have heq : (∑ x ∈ X, ‖∏ i, v i (x i)‖^2) = ∑ x, ‖a x‖^2 :=
      sum_subtype X (fun _ => Iff.rfl) (fun x => ‖∏ i, v i (x i)‖^2)
    rw [← heq]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun _ _ _ => sq_nonneg _)).trans (tuple_energy hv)
  simp_rw [he]
  exact ⟨(bin_energy f a hf).trans (mul_le_of_le_one_right hM.le he'), ha.bin hM hf⟩

end
end FourierEnvelopes

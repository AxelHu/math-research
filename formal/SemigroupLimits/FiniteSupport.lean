import SemigroupLimits.Polynomial

/-!
# Finite Fourier inversion and the exact split at an integer cutoff
-/

namespace SemigroupLimits

noncomputable section
open Finset Set

variable {S : Set ℤ} {h : Wave}

theorem term_coeff (k j : ℤ) (v : ℂ) :
    fourierCoeff (term k v) j = if k = j then v else 0 := by
  rw [coeff_eq, term, mul_smul_comm, fourier_mul, avg_smul, avg_fourier]
  by_cases h : k = j
  · simp [h]
  · have hn : -j + k ≠ 0 := by omega
    rw [if_neg hn, if_neg h, mul_zero]

theorem Modes.spanning (hh : Modes S h) :
    ∃ s : Finset ℤ, (∀ k ∈ s, k ∈ S) ∧
      ∀ t : Finset ℤ, s ⊆ t → h = ∑ k ∈ t, term k (fourierCoeff h k) := by
  induction hh with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro t _
    symm
    apply sum_eq_zero
    intro j _
    rw [coeff_eq, mul_zero, avg_zero]
    ext x
    exact zero_mul (fourier j x)
  | @mode j hj z =>
    refine ⟨{j}, by simpa, ?_⟩
    intro t ht
    change term j z = ∑ k ∈ t, term k (fourierCoeff (term j z) k)
    rw [sum_eq_single_of_mem j (Finset.singleton_subset_iff.mp ht)]
    · rw [term_coeff, if_pos rfl]
    · intro b _ hb
      rw [term_coeff, if_neg hb.symm]
      ext x
      exact zero_mul (fourier b x)
  | @add f g _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁, hf⟩ := ih₁
    obtain ⟨s₂, hs₂, hg⟩ := ih₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro k hk
      exact (Finset.mem_union.mp hk).elim (hs₁ k) (hs₂ k)
    · intro t ht
      obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp ht
      calc
        _ = _ := congrArg₂ (· + ·) (hf t h₁) (hg t h₂)
        _ = _ := by
          dsimp only
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          rw [coeff_eq, coeff_eq, coeff_eq, mul_add, avg_add, term, term, term]
          ext x
          exact (add_mul _ _ (fourier j x)).symm

theorem Modes.as_poly (hh : Modes S h) :
    ∃ s : Finset ℤ, (∀ k ∈ s, k ∈ S) ∧
      h = poly (fun k : ↥s => k.val) (fun k => fourierCoeff h k.val) := by
  obtain ⟨s, hs, ht⟩ := hh.spanning
  refine ⟨s, hs, (ht s (Finset.Subset.refl _)).trans ?_⟩
  exact Finset.sum_subtype s (fun _ => Iff.rfl) (fun k => term k (fourierCoeff h k))

theorem Modes.split (hh : Modes S h) (T : Set ℤ) :
    ∃ f g, h = f + g ∧ Modes (S ∩ T) f ∧ Modes (S \ T) g := by
  induction hh with
  | zero => exact ⟨0, 0, by simp, .zero, .zero⟩
  | @mode j hj z =>
    by_cases h : j ∈ T
    · exact ⟨_, 0, (add_zero _).symm, .mode (show j ∈ S ∩ T from ⟨hj,h⟩) z, .zero⟩
    · exact ⟨0, _, (zero_add _).symm, .zero, .mode (show j ∈ S \ T from ⟨hj,h⟩) z⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u,v,h₁,hu,hv⟩ := ih₁
    obtain ⟨x,y,h₂,hx,hy⟩ := ih₂
    exact ⟨u+x, v+y, by rw [h₁,h₂]; ac_rfl, .add hu hx, .add hv hy⟩

theorem Modes.cut (hh : Modes S h) (B : ℤ) :
    ∃ U L D, h = U+L+D ∧ Modes (S ∩ Ioi B) U ∧ Modes (S ∩ Iio (-B)) L ∧
      Modes (Set.Icc (-B) B) D := by
  obtain ⟨U,V,h₁,hU,hV⟩ := hh.split (Ioi B)
  obtain ⟨L,D,h₂,hL,hD⟩ := hV.split (Iio (-B))
  refine ⟨U,L,D,by rw [h₁,h₂,add_assoc], hU, hL.mono (fun _ h => ⟨h.1.1,h.2⟩), ?_⟩
  apply hD.mono
  intro i hi
  exact ⟨le_of_not_gt hi.2, le_of_not_gt hi.1.2⟩

end
end SemigroupLimits

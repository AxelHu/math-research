module

public import FourAnalysis.Parseval
public import FourAnalysis.Layer

@[expose] public section

/-!
# Extracting a graph with large additive energy
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X] {f : X → ℂ} {ε : ℝ}

open scoped Classical

theorem maximize (hf : Bounded f) :
    ∃ ξ : X → AddChar X ℂ, U3Power f ≤ 𝔼 a, ‖amp (a, ξ a) f f‖ ^ 2 := by
  have hex (a : X) := exists_max_image univ
    (fun ψ : AddChar X ℂ => ‖amp (a, ψ) f f‖ ^ 2) univ_nonempty
  choose ξ _ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [cube_energy]
  refine expect_le_expect (fun a _ => ?_)
  calc
    _ ≤ ∑ ψ : AddChar X ℂ, ‖amp (a, ξ a) f f‖ ^ 2 * ‖amp (a, ψ) f f‖ ^ 2 := by
      refine sum_le_sum (fun ψ hψ => ?_)
      rw [sq (‖amp (a, ψ) f f‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hξ a ψ hψ) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      simp only [amp_freq, parseval]
      exact mean_norm_sq_le_one (hf.diff a)

private lemma high_mass {w : X → ℝ} (he : 0 < ε) (hw : 2 * ε ≤ 𝔼 a, w a) :
    ε * Fintype.card X ≤ ∑ a with ε ≤ w a, w a := by
  have hle : ∑ a, w a ≤ ∑ a, (if ε ≤ w a then w a else 0) + ∑ _a : X, ε := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun a _ => ?_)
    split
    · linarith
    · linarith
  rw [← sum_filter, sum_const, card_univ, nsmul_eq_mul] at hle
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)] at hw
  linarith

theorem large_graph (hf : Bounded f) (he : 0 < ε) (hu : 2 * ε ≤ U3Power f) :
    ∃ A : Finset (Space X), ε * Fintype.card X ≤ A.card ∧ A.card ≤ Fintype.card X ∧
      Set.InjOn Prod.fst (A : Set (Space X)) ∧ (∀ u ∈ A, ε ≤ ‖amp u f f‖ ^ 2) ∧
      ε ^ 4 * (Fintype.card X : ℝ) ^ 3 ≤ energy A := by
  obtain ⟨ξ, hξ⟩ := maximize hf
  let g : X ↪ Space X := ⟨fun a => (a, ξ a), fun _ _ h => congrArg Prod.fst h⟩
  let T := univ.filter (fun a : X => ε ≤ ‖amp (g a) f f‖ ^ 2)
  let A := T.map g
  have hm : ε * Fintype.card X ≤ mass A f := by
    rw [mass, show A = T.map g by rfl, sum_map]
    exact high_mass he (hu.trans hξ)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · refine hm.trans ?_
    simpa [mass] using sum_le_card_nsmul A (fun u => ‖amp u f f‖ ^ 2) 1
      (fun u _ => pow_le_one₀ (norm_nonneg _) (amp_le_one u hf hf))
  · rw [show A = T.map g by rfl, card_map]
    exact card_le_univ _
  · intro v hv w hw heq
    obtain ⟨a, -, rfl⟩ := mem_map.mp hv
    obtain ⟨b, -, rfl⟩ := mem_map.mp hw
    exact congrArg g heq
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp ha).2
  · have hE : 0 ≤ energy A := sum_nonneg (fun _ _ => sq_nonneg _)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card X : ℝ))
    calc
      _ = (ε * Fintype.card X) ^ 4 := by ring
      _ ≤ mass A f ^ 4 := pow_le_pow_left₀ (by positivity) hm _
      _ ≤ _ := (mass_four A hf).trans (mul_le_mul_of_nonneg_left (mass_all hf) hE)

/-- Reduction to a large portion of an isotropic layer, retaining the
projection injectivity needed for the subsequent counting bounds. -/
theorem large_layer {b c : ℕ} (hb : BSG (Space X) b) (hm : Marton (Space X) c)
    (hb' : 0 < b) (hf : Bounded f) (he : 0 < ε) (hε : ε ≤ 1/2)
    (hu : 2 * ε ≤ U3Power f) :
    ∃ (H : AddSubgroup (Space X)) (T : Finset (centre H)) (g : X → ℂ), Bounded g ∧
      ε ^ layerCost (cosetCost b c) * Fintype.card X ≤ T.card ∧
      Set.InjOn (fun r => (inclusion H r).1) (T : Set (centre H)) ∧
      ∀ r ∈ T, ε ≤ ‖amp (inclusion H r) f g‖ ^ 2 := by
  obtain ⟨A, hl, ha, hi, hw, hen⟩ := large_graph hf he hu
  obtain ⟨H, u, hH, hs⟩ := energy_coset hb hm hb' A _ Fintype.card_pos he hε hl ha hen
  exact ⟨H, commuting_slice he hf hw hi hH hs⟩

end
end FourAnalysis.Inversion

module

public import PriceFiber.Collect

/-! Separating simultaneous eigenvectors over the Witt coefficient ring. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p]
variable {G C : Type*} [AddCommGroup G]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p


abbrev Tags (C K : Type*) := C → K → K

theorem separate (U : C → K → G →+ G) (w : Tags C K → Table O G)
    (s : Finset (Tags C K)) (i : Tags C K) (hi : i ∈ s)
    (he : ∀ t c b, push O (U c b) (w t) = χ (t c b) • w t)
    (hz : ∑ t ∈ s, w t = 0) : w i = 0 := by
  classical
  by_cases h : ∃ j ∈ s, i ≠ j
  · obtain ⟨j,hj,hij⟩ := h
    have hne : ∃ c b, i c b ≠ j c b := by
      by_contra! hc
      exact hij (funext fun c => funext (hc c))
    obtain ⟨c,b,hc⟩ := hne
    let a := fun t : Tags C K => χ (t c b) - χ (j c b)
    have hai : a i ≠ 0 := by
      intro e
      apply hc
      simpa only [WittVector.teichmuller_coeff_zero] using
        congrArg (fun z : O => z.coeff 0) (sub_eq_zero.mp e)
    let v := fun t => a t • w t
    have ev (t : Tags C K) (d : C) (z : K) :
        push O (U d z) (v t) = χ (t d z) • v t := by
      dsimp only [v]
      rw [push_scale,he,smul_comm]
    have hv : ∑ t ∈ s.erase j, v t = 0 := by
      have hj0 : v j = 0 := by simp [v,a]
      conv => lhs; rw [← add_zero (∑ t ∈ s.erase j, v t),← hj0,sum_erase_add _ _ hj]
      simp only [v,a,sub_smul,← he,sum_sub_distrib,← map_sum,
        ← Finset.smul_sum,hz,map_zero,smul_zero,sub_zero]
    have ht := separate U v (s.erase j) i (mem_erase.mpr ⟨hij,hi⟩) ev hv
    by_contra ha
    exact hai (tensor_smul_zero _ ha ht)
  · push Not at h
    have hs : s = {i} := by
      ext t
      exact ⟨fun ht => mem_singleton.mpr (h t ht).symm,by
        intro h'
        rwa [mem_singleton.mp h']⟩
    simpa [hs] using hz
termination_by s.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hj

end PhasePrices.Fiber

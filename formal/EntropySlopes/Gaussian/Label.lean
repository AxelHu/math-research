import EntropySlopes.Gaussian.Marginal

/-!
# Entropy of one labelled observation

The coarse entropy is binary while the channel entropy is in nats.
Labels may be relabelled by any injective map.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss Lattice

namespace Uniform

variable {α Γ : Type*} {D : Finset α}

theorem marginal_cost [DecidableEq Γ] (hD : D.Nonempty) (j : Bool) (g : α → Γ) :
    Lattice.cost (law D) (observe D j g) = labelEntropy D g * log 2 := by
  unfold Lattice.cost
  simp_rw [marginal_mass hD, observe]
  rw [marginal hD j (fun i => -log (multiplicity D g (g i)/D.card))]
  unfold labelEntropy
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := g) (t := D.image g)
    (fun i hi => mem_image_of_mem g hi)]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ _i ∈ D.filter (fun i => g i = y), -log (multiplicity D g y/D.card) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,← log_inv,inv_div,Real.logb, mul_assoc,
        div_mul_cancel₀ _ (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne']
      rfl

theorem marginal_injective (hD : D.Nonempty) (j : Bool) (g : α → ℝ)
    (hi : Function.Injective g) :
    entropy (law D) (observe D j g) = log D.card := by
  classical
  have hh (a : Bool → ↥D) : atom (law D) (observe D j g) a = (D.card : ℝ)⁻¹ := by
    have hm := marginal_mass hD j g (g (a j))
    have he : (D.filter fun x => g x = g (a j)) = {(a j).val} := by
      ext x
      simp only [mem_filter,mem_singleton,hi.eq_iff]
      exact and_iff_right_of_imp (fun h => h.symm ▸ (a j).property)
    rw [multiplicity,he,card_singleton,Nat.cast_one,one_div] at hm
    simpa only [Lattice.mass,sum_filter,atom,observe] using hm
  simp only [entropy,hh,log_inv,neg_neg,← sum_mul,law_sum hD,one_mul]

theorem relabel {Ω Δ : Type*} [Fintype Ω] [DecidableEq Γ] [DecidableEq Δ]
    (w : Ω → ℝ) (K : Ω → Γ) (g : Γ → Δ) (hi : Function.Injective g) :
    Lattice.cost w (fun i => g (K i)) = Lattice.cost w K := by
  simp only [Lattice.cost,Lattice.mass,hi.eq_iff]

theorem entropy_card {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (Y : Ω → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    entropy w Y ≤ log (univ.image Y).card := by
  simpa only [Lattice.cost,Lattice.mass,sum_filter,entropy,atom] using
    Lattice.cost_card hw hs Y

end Uniform
end EntropySlopes.Gaussian

import PeakFlat.ActualMultifrequencyRenewal
import PeakFlat.LabeledPhaseTransfer
import PeakFlat.PrimitiveMixingOperator
import PeakFlat.RankOneProductLower

/-! Identify the true unweighted labeled transfer with the previously
constructed timed stochastic kernel and its quantitative projection. -/
noncomputable section
namespace PeakFlat.TimedUnweightedTransfer
open Finset PeakFlat.LabeledPhaseTransfer PeakFlat.TransitMarkovKernel
  PeakFlat.ActualMultifrequencyRenewal PeakFlat.PrimitiveMarkovBlocks
  PeakFlat.PrimitiveMixingOperator PeakFlat.RankOneProductLower PeakFlat.PositiveMarkovPowers
variable {I K : Type*} [Fintype I] [Fintype K]

def unweighted (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K) (hp : ∀ j,0≤p j) (hm : ∑ j,p j=1) :
    (State K d→ℂ)→L[ℂ](State K d→ℂ) :=
  PeakFlat.LabeledPhaseTransfer.step (prob d p) (next d R) (fun _ _=>1) (labeled_nonnegative d p hp)
    (labeled_row d p hm) zero_le_one (fun _ _=>by simp)

theorem unweighted_eq_kernel (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K) (hp : ∀ j,0≤p j)
    (hm : ∑ j,p j=1) (v : State K d→ℂ) :
    unweighted p d R hp hm v=PeakFlat.MarkovMinorization.step (kernel d R p) v := by
  funext s
  change (∑ e,(prob d p s e:ℂ)*1*v (next d R s e)) = _
  cases s with
  | inl k =>
      simp only [Fintype.sum_sum_type,prob,next,Complex.ofReal_zero,zero_mul,mul_one,Finset.sum_const_zero,
        add_zero,step_kernel_base]
  | inr k =>
      simp only [Fintype.sum_sum_type,prob,next,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,
        mul_one,Finset.sum_const_zero,zero_add,Fintype.sum_unique,step_kernel_transit]

theorem unweighted_products_eq_kernel_power (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (hp : ∀ j,0≤p j) (hm : ∑ j,p j=1) (t n : ℕ) (v : State K d→ℂ) :
    products (fun _=>unweighted p d R hp hm) t n v=iterate (kernel d R p) n v := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [products,ContinuousLinearMap.comp_apply,iterate,Function.comp_apply,ih,
      unweighted_eq_kernel]

set_option maxHeartbeats 2000000 in
theorem unweighted_products_near_projection
    (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K) (hp : ∀ j,0≤p j)
    (hm : ∑ j,p j=1) (D : ℕ) (hD : ∀ i j,0<power (kernel d R p) D i j)
    [Nonempty (State K d)] (π : State K d→ℝ)
    (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧ ∀ t n,
      ‖products (fun _=>unweighted p d R hp hm) t n-projection π hπ hπ₁‖≤2*(1-δ)^(n/D) := by
  obtain ⟨δ,hδ,hδ₁,H⟩ := primitive_power_rank_one (kernel d R p) π
    (kernel_nonneg d R p hp) (kernel_row_mass d R p hm) hπ hπ₁ hπP D hD
  refine ⟨δ,hδ,hδ₁,fun t n=>?_⟩
  refine ContinuousLinearMap.opNorm_le_bound
    (products (fun _=>unweighted p d R hp hm) t n-projection π hπ hπ₁)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg (sub_nonneg.mpr hδ₁) _)) ?_
  intro v
  rw [ContinuousLinearMap.sub_apply,unweighted_products_eq_kernel_power]
  exact H n v

#print axioms unweighted_products_near_projection
end PeakFlat.TimedUnweightedTransfer

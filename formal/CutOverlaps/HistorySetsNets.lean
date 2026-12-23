import DistinctPressure.PressureGrid
import CutOverlaps.HistorySetsAttractor

/-! External nets with a uniform power cost. Converting them to
internal covers costs at most a factor of two in the radius. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


namespace Cap
variable {s : ℝ} {U V : Set ℂ}

def Nets (K : Set ℂ) (s : ℝ) : Prop :=
  ∃ B : ℝ, ∀ r : ℝ, 0 < r → r < 1 → ∃ T : Finset ℂ,
    (∀ x ∈ K, ∃ y ∈ T, dist x y ≤ r) ∧ T.card * r^s ≤ B

namespace Nets

theorem empty (s : ℝ) : Nets ∅ s := by
  exact ⟨0,fun _ _ _ => ⟨∅,by simp,by simp⟩⟩

theorem mono (h : Nets V s) (sub : U ⊆ V) : Nets U s := by
  obtain ⟨B,all⟩ := h
  refine ⟨B,fun r hr small => ?_⟩
  obtain ⟨T,cov,cost⟩ := all r hr small
  exact ⟨T,fun _ hx => cov _ (sub hx),cost⟩

theorem union (h : Nets U s) (g : Nets V s) : Nets (U ∪ V) s := by
  obtain ⟨B,all⟩ := h
  obtain ⟨D,other⟩ := g
  refine ⟨B+D,fun r hr small => ?_⟩
  obtain ⟨T,cov,cost⟩ := all r hr small
  obtain ⟨Y,cov',cost'⟩ := other r hr small
  refine ⟨T ∪ Y,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨x,hx,le⟩ := cov _ hz
      exact ⟨x,Finset.mem_union_left _ hx,le⟩
    obtain ⟨x,hx,le⟩ := cov' _ hz
    exact ⟨x,Finset.mem_union_right _ hx,le⟩
  have card : ((T ∪ Y).card:ℝ) ≤ T.card + (Y.card:ℝ) := by
    exact_mod_cast Finset.card_union_le T Y
  exact (mul_le_mul_of_nonneg_right card (Real.rpow_nonneg hr.le s)).trans
    ((add_mul _ _ _).trans_le (add_le_add cost cost'))

theorem uniform (h : Nets K s) : Uniform K s := by
  obtain ⟨B,all⟩ := h
  refine ⟨B*2^s,?_⟩
  intro r hr small
  let δ : ℝ≥0 := r / 2
  have eq : (δ:ℝ) = (r:ℝ)/2 := by simp [δ]
  have pos : 0 < (δ:ℝ) := by rw [eq]; positivity
  obtain ⟨T,cov,cost⟩ := all δ pos (by linarith)
  have cover : IsCover δ K (T : Set ℂ) := by
    intro x hx
    obtain ⟨y,hy,near⟩ := cov x hx
    refine ⟨y,hy,?_⟩
    change edist x y ≤ (δ:ℝ≥0∞)
    rw [edist_dist,←ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal near
  have card := cover.externalCoveringNumber_le_encard
  rw [Set.encard_coe_eq_coe_finsetCard] at card
  have twice : (2:ℝ≥0)*δ = r := by
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,eq]
    ring
  have bound := coveringNumber_two_mul_le_externalCoveringNumber δ K
  rw [twice] at bound
  refine ⟨T.card,bound.trans card,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost (by positivity : (0:ℝ) ≤ 2^s))
  rw [mul_assoc,←Real.mul_rpow pos.le (by norm_num : (0:ℝ) ≤ 2),eq,div_mul_cancel₀ _ two_ne_zero]

end Nets

end Cap

end CutOverlaps.History.Sets

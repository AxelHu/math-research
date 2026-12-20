import TangentChains.SectionSelection

/-! Lift a convex combination on a sublist back to the original
list. Positive elimination supplies a point where the combination
takes value one, avoiding separation from a finitely generated cone. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {h : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ} {s : Finset ι} {b : s → ℝ}

theorem lift_average (F : ι → E →ₗ[ℝ] ℝ) (hb : b ∈ stdSimplex ℝ s) :
    ∃ a ∈ stdSimplex ℝ ι, average F a = average (fun i : s => F i) b := by
  let a (i : ι) := ∑ j : s, if j.val = i then b j else 0
  have hn (i : ι) : 0 ≤ a i := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact hb.1 j
    exact le_rfl
  have hs : ∑ i, a i = 1 := by
    unfold a
    rw [Finset.sum_comm]
    simpa using hb.2
  refine ⟨a,⟨hn,hs⟩,?_⟩
  ext p
  rw [average_eval,average_eval]
  simp only [a,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [ite_mul]

theorem unit_point {z : ι → E} (hc : ConeHyp K) (hz : ∀ i, z i ∈ K)
    (he : Columns F z) {a : ι → ℝ} (ha : a ∈ stdSimplex ℝ ι) :
    ∃ p ∈ K, average F a p = 1 := by
  let p := ∑ j, (1 : ℝ) • z j
  have hp : p ∈ K := by
    suffices ∀ t : Finset ι, (∑ i ∈ t, z i) ∈ K by simpa [p] using this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hc.zero
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hc.add (hz i) ih
  have hv (i : ι) : F i p = 1 := he.eval (fun _ => 1) i
  exact ⟨p,hp,by simpa only [average_eval,hv,mul_one] using ha.2⟩

end TangentChains.Sections

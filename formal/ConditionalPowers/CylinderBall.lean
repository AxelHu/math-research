import ConditionalPowers.ConditionalTail
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Ball estimates from the actual address partition: only cells meeting
the good restricted preimage are charged. Each charged cell is entirely
contained in an enlarged source ball. -/
namespace ConditionalPowers.CylinderBall

open MeasureTheory Metric Set Filter
open scoped ENNReal

variable {Ω X I : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [Fintype I]

/-- A finite measurable address partition gives the conditional ball
bound once the probabilities of its cells meeting the good piece are
bounded by their original probabilities with one common factor. -/
theorem mass_bound_of_cells (μ ν : Measure Ω) (G : Ω → X) (hG : Measurable G)
    (cell : Ω → I) (hCell : ∀ i, MeasurableSet {x | cell x=i}) (P : Set Ω)
    (z : X) {r R : ℝ} (K : ℝ≥0∞)
    (hSmall : ∀ x ∈ P, ν {a | cell a=cell x} ≤ K*μ {a | cell a=cell x})
    (hNear : ∀ x a, cell x=cell a → G x ∈ ball z r → G a ∈ ball z R) :
    ((ν.restrict P).map G) (ball z r) ≤ K*(μ.map G) (ball z R) := by
  classical
  let E (i : I) := {a : Ω | cell a=i}
  let S : Finset I := Finset.univ.filter fun i =>
    ∃ x ∈ P, cell x=i ∧ G x ∈ ball z r
  have hc : G ⁻¹' (ball z r) ∩ P ⊆ ⋃ i ∈ S, E i := by
    intro x hx
    have hi : cell x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx.2,rfl,hx.1⟩
    exact mem_iUnion.mpr ⟨cell x,mem_iUnion.mpr ⟨hi,rfl⟩⟩
  have hbig : ⋃ i ∈ S, E i ⊆ G ⁻¹' (ball z R) := by
    intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨his,hai⟩ := mem_iUnion.mp hi
    obtain ⟨x,_hx,hxC,hxG⟩ := (Finset.mem_filter.mp his).2
    exact hNear x a (hxC.trans (show cell a=i from hai).symm) hxG
  have hde : (↑S : Set I).PairwiseDisjoint E := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hij ((show cell x = i from hx).symm.trans hx')
  have hCost (i : I) (hi : i ∈ S) : ν (E i) ≤ K*μ (E i) := by
    obtain ⟨x,hx,hxi,_⟩ := (Finset.mem_filter.mp hi).2
    simpa only [E,hxi] using hSmall x hx
  rw [Measure.map_apply hG measurableSet_ball,
    Measure.restrict_apply (measurableSet_ball.preimage hG),
    Measure.map_apply hG measurableSet_ball]
  calc
    _ ≤ ν (⋃ i ∈ S, E i) := measure_mono hc
    _ = ∑ i ∈ S, ν (E i) := measure_biUnion_finset hde fun i _ => hCell i
    _ ≤ ∑ i ∈ S, K*μ (E i) := Finset.sum_le_sum hCost
    _ = K*μ (⋃ i ∈ S, E i) := by rw [measure_biUnion_finset hde (fun i _ => hCell i),Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (measure_mono hbig) _

omit [MeasurableSpace Ω] [MeasurableSpace X] [BorelSpace X] [Fintype I] in
/-- If each cylinder image has diameter at most (D r), meeting a
radius-(r) ball forces that entire image into radius ((1+D)r). -/
theorem near_of_diameter (G : Ω → X) (cell : Ω → I) (z : X) (r D : ℝ)
    (h : ∀ x a, cell x = cell a → dist (G a) (G x) ≤ D*r) :
    ∀ x a, cell x=cell a → G x ∈ ball z r → G a ∈ ball z ((1+D)*r) := by
  intro x a hc hm
  have hm' := mem_ball.mp hm
  apply mem_ball.mpr
  nlinarith only [dist_triangle (G a) (G x) z,h x a hc,hm']

end ConditionalPowers.CylinderBall

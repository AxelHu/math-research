import ConditionalPowers.CylinderDisintegration
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Ball estimates from the actual address partition: only cells meeting
the good restricted preimage are charged. Each charged cell is entirely
contained in an enlarged source ball. -/
namespace ConditionalPowers.SupportedBall
open CylinderDisintegration ConditionalKernel

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

variable {Ω X I : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [Fintype I]

/-- A finite measurable address partition gives the conditional ball
bound once the probabilities of its cells meeting the good piece are
bounded by their original probabilities with one common factor. -/
theorem mass_bound (μ ν : Measure Ω) (G : Ω → X) (hG : Measurable G)
    (cell : Ω → I) (hCell : ∀ i, MeasurableSet {x | cell x=i}) (P W : Set Ω) (hW : ∀ᵐ a ∂μ, a∈W)
    (z : X) {r R : ℝ} (K : ℝ≥0∞)
    (hSmall : ∀ x ∈ P, ν {a | cell a=cell x} ≤ K*μ {a | cell a=cell x})
    (hNear : ∀ x ∈ P, ∀ a∈W, cell x=cell a → G x ∈ ball z r → G a ∈ ball z R) :
    ((ν.restrict P).map G) (ball z r) ≤ K*(μ.map G) (ball z R) := by
  classical
  let E (i : I) := {a : Ω | cell a=i}
  let S : Finset I := Finset.univ.filter fun i =>
    ∃ x ∈ P, cell x=i ∧ G x ∈ ball z r
  have hc : G ⁻¹' (ball z r) ∩ P ⊆ ⋃ i ∈ S, E i := by
    intro x hx
    have hi : cell x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx.2,rfl,hx.1⟩
    exact mem_iUnion.mpr ⟨cell x,mem_iUnion.mpr ⟨hi,rfl⟩⟩
  have hbig : (⋃ i ∈ S, E i) ≤ᵐ[μ] G ⁻¹' (ball z R) := by
    filter_upwards [hW] with a haw
    intro ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨his,hai⟩ := mem_iUnion.mp hi
    obtain ⟨x,hx,hxC,hxG⟩ := (Finset.mem_filter.mp his).2
    exact hNear x hx a haw (hxC.trans (show cell a=i from hai).symm) hxG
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
    _ ≤ _ := mul_le_mul_right (measure_mono_ae hbig) _


section
variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem ae_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Y) (hF : Measurable F) (G : Ω → X) (hG : Measurable G)
    (base : Measure Y) [SigmaFinite base] (density : Y → ℝ≥0∞)
    (hDensity : Measurable density) (hLaw : μ.map F = base.withDensity density)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (cell : ∀ n, Ω → ι n)
    (hCell : ∀ n i, MeasurableSet {x | cell n x=i})
    (g : ∀ n, ι n → Y → ℝ≥0∞) (hg : ∀ n i, Measurable (g n i))
    (hLawCell : ∀ n i, (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => μ {x | cell n x=i} * g n i y))
    (r : ℕ → ℝ) (D : ℝ) (W : Set Ω) (hW : MeasurableSet W) (hFull : ∀ᵐ x ∂μ,x∈W)
    (hDiam : ∀ n, ∀ x∈W, ∀ a∈W, cell n x = cell n a → dist (G a) (G x) ≤ D*r n)
    (threshold : ℕ → ℝ≥0∞)
    (hTail : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g n (cell n x) (F x) ≤ threshold n) :
    ∀ᵐ y ∂μ.map F, density y ≠ 0 ∧ density y ≠ ∞ ∧
      (∀ᵐ x ∂condDistrib id F μ y, ∃ m, x ∈ goodAddresses cell g threshold y m ∩ W) ∧
      ∀ m n, m ≤ n → ∀ z : X,
        (((condDistrib id F μ y).restrict (goodAddresses cell g threshold y m ∩ W)).map G)
          (ball z (r n)) ≤ (threshold n/density y)*(μ.map G) (ball z ((1+D)*r n)) := by
  let Bad (n : ℕ) := {p : Y × Ω | threshold n < g n (cell n p.2) p.1}
  have hBad n : MeasurableSet (Bad n) := by
    have he : Bad n = ⋃ i : ι n, {y : Y | threshold n < g n i y} ×ˢ
        {x : Ω | cell n x=i} := by
      ext p; simp only [Bad,mem_setOf_eq,mem_iUnion,mem_prod]
      exact ⟨fun h => ⟨cell n p.2,h,rfl⟩, fun ⟨i,hi,he⟩ => he.symm ▸ hi⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_lt measurable_const (hg n i)).prod (hCell n i)
  have hGood := ae_condDistrib_eventually_good μ hF Bad hBad <|
    hTail.mono fun _ hx => hx.mono fun _ hn => not_lt.mpr hn
  have hNz := condDistrib_density_formula μ hF MeasurableSet.univ base density density
    hDensity hDensity hLaw (by simpa only [Measure.restrict_univ] using hLaw)
  have hAll : ∀ᵐ y ∂μ.map F, ∀ n i, condDistrib id F μ y {x | cell n x=i} =
      (μ {x | cell n x=i} * g n i y) / density y := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro i
    exact (condDistrib_density_formula μ hF (hCell n i) base density _
      hDensity ((hg n i).const_mul _) hLaw (hLawCell n i)).mono fun _ h => h.2.2
  have hWF := ae_condDistrib_of_address μ hF (fun _ x=>x∈W) (measurable_snd hW) hFull
  filter_upwards [hGood,hAll,hNz,hWF] with y hGood hAll hNz hyW
  refine ⟨hNz.1,hNz.2.1,(hGood.and hyW).mono (fun x ⟨⟨m,h⟩,hw⟩ => ⟨m,(fun n hn => le_of_not_gt (h n hn)),hw⟩),?_⟩
  intro m n hn z
  apply mass_bound μ _ G hG (cell n) (hCell n) _ W hFull z _
  · intro x hx
    rw [hAll n (cell n x),mul_div_assoc,mul_comm]
    exact mul_le_mul_left (ENNReal.div_le_div_right (hx.1 n hn) _) _
  · intro x hx a ha hcell hball
    apply mem_ball.mpr
    nlinarith only [dist_triangle (G a) (G x) z,hDiam n x hx.2 a ha hcell,mem_ball.mp hball]

end
#print axioms ae_bounds
end ConditionalPowers.SupportedBall

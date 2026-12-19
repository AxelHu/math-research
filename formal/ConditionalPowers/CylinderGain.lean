import ConditionalPowers.FixedDescendant
import ConditionalPowers.EventualCylinderDensity
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal
namespace ConditionalPowers.CylinderGain
open OrdinaryStop TransferStops FirstGoodCylinders FixedDescendant RawCylinderBand BandDeletion
open PhysicalBandDensity SchwartzLowPass

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def time (j : ℕ) (u : ℝ) := (1-u)*((j:ℝ)*Real.log 2)

/-- Criterion (5.1) in unnormalized address-cylinder notation. For every
frequency a single u is chosen before the sum over all fine words. The real
form includes, in particular, each finite list of rational exponents. -/
def HasGain (μ : Measure (Addr A)) (F : Addr A→V) (d : ∀ i,A i→ℝ)
    (pad : ∀ i,A i) (φ : SchwartzMap V ℝ) (δ : ℝ) : Prop :=
  ∃ (c : ℝ) (C : ℝ≥0) (U : Finset ℝ) (N : ℕ→ℝ→I→ℕ),
  ∃ hN : ∀ j u i x,time j u ≤ elapsed (d i) x (N j u i),
    0<c ∧ (∀ u ∈ U, 0<u ∧ u<1/2 ∧ u≤δ) ∧ ∀ᶠ j : ℕ in atTop, ∃ u ∈ U,
      (∑ w : Words A (N j u), bandNorm (delta φ ((2:ℝ)^j)) (restrictedObs μ F
        (read d (fun _ => time j u) (N j u) (hN j u) pad) w)) ≤
          (C:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,MeasurableSingletonClass (A i)] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem delta_dilation (φ : SchwartzMap V ℝ) (a : ℝ) (x : V) :
    delta φ a x = LocalizedTail.dilated (delta φ 1) a x := by
  simp only [delta,LocalizedTail.dilated,kernel,one_pow,one_mul,mul_one,mul_pow,
    smul_smul,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem descendant (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D)
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (δ : ℝ) (hg : HasGain μ F d pad φ δ)
    (v : Rect A) : Regular ((μ.restrict (rectangle v)).map F) := by
  obtain ⟨c,C,U,N,hN,hc,hU,hg⟩ := hg
  apply EventualCylinderDensity.eventual φ hone _ c hc C
  filter_upwards [hg,late v D hD.le] with j hj hlate
  obtain ⟨u,hu,hj⟩ := hj
  let a : ℝ := 2^j
  have ha : 0<a := by dsimp [a]; positivity
  have hm : Measurable (delta φ a) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_kernel φ (2*a)).sub (continuous_kernel φ a)).measurable
  have hb (x : V) : ‖delta φ a x‖ ≤ ((2*a)^Module.finrank ℝ V+a^Module.finrank ℝ V)*
      SchwartzMap.seminorm ℝ 0 0 φ := by
    rw [delta,Complex.norm_real]
    exact (norm_sub_le _ _).trans ((add_le_add (kernel_bound φ _ (by positivity) _) (kernel_bound φ _ ha.le _)).trans_eq (by ring))
  have hrec := recognizes v d (fun _ => time j u) (N j u) (hN j u) pad D hD hd
    (hlate u (hU u hu).2.1.le)
  exact (selected_le μ F hF _ (measurable_read _ _ _ _ _) (rectangle v) hrec (delta φ a) hm _ hb).trans hj
end ConditionalPowers.CylinderGain

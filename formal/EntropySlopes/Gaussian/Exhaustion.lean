import EntropySlopes.Gaussian.Quantitative

/-!
# Removing the boundedness hypothesis on the observation

Restrict the measure and truncate the observation on the same event.
The artificial zero value outside that event never contributes to a cell.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

def window (X : Ω → Fin d → ℝ) (n : ℕ) : Set Ω := {x | ‖X x‖ ≤ n}

variable {X : Ω → Fin d → ℝ} (hm : Measurable X)

theorem window_measurable (hm : Measurable X) (n : ℕ) : MeasurableSet (window X n) :=
  measurableSet_le hm.norm measurable_const

def clipped (hm : Measurable X) (n : ℕ) : Observation Ω d where
  val := (window X n).indicator X
  measurable i := (measurable_pi_apply i).comp (hm.indicator (window_measurable hm n))
  bounded := by
    refine ⟨n,fun x i => ?_⟩
    by_cases hx : x ∈ window X n
    · rw [Set.indicator_of_mem hx,← Real.norm_eq_abs]
      exact (norm_le_pi_norm (X x) i).trans hx
    · rw [Set.indicator_of_notMem hx]
      simp

theorem clipped_eq {n : ℕ} {x : Ω} (hx : x ∈ window X n) :
    (clipped hm n).val x = X x :=
  Set.indicator_of_mem hx _

def DyadicBound (X : Ω → Fin d → ℝ) (μ : Measure Ω) (s C : ℝ) : Prop :=
  ∀ m z, μ.real {x | dyad X m x = z} ≤ C * (2:ℝ)^(-(s*m))

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem clipped_Frostman (hf : DyadicBound X μ s C) (n : ℕ) :
    (clipped hm n).Frostman (μ.restrict (window X n)) s C := by
  intro m z
  unfold Observation.frequency
  rw [measureReal_restrict_apply (measurableSet_eq_fun
    ((clipped hm n).measurable_dyad m) measurable_const)]
  apply le_trans _ (hf m z)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hh := hx.1
  change dyad (clipped hm n).val m x = z at hh
  change dyad X m x = z
  unfold dyad at *
  simpa only [clipped_eq hm hx.2] using hh

def box (S : Set Ω) := (S ×ˢ S) ×ˢ (S ×ˢ S)

omit [MeasurableSpace Ω] in
theorem boxes_mono (X : Ω → Fin d → ℝ) : Monotone (fun n => box (window X n)) := by
  intro m n h
  have hi : window X m ⊆ window X n := fun x hx =>
    (show ‖X x‖ ≤ (m:ℝ) from hx).trans (Nat.cast_le.mpr h)
  exact Set.prod_mono (Set.prod_mono hi hi) (Set.prod_mono hi hi)

omit [MeasurableSpace Ω] in
theorem boxes_cover (X : Ω → Fin d → ℝ) : (⋃ n, box (window X n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨⟨x,y⟩,z,w⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (max (max ‖X x‖ ‖X y‖) (max ‖X z‖ ‖X w‖))
  simp only [max_le_iff] at hn
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

def normDiff (X : Ω → Fin d → ℝ) (p : (Ω × Ω) × (Ω × Ω)) :=
  ‖X p.1.1 + X p.1.2 - (X p.2.1 + X p.2.2)‖

theorem box_radius (s : ℝ) (n : ℕ) :
    (∫⁻ p in box (window X n), ENNReal.ofReal (normDiff X p)^(-s)
      ∂(μ.prod μ).prod (μ.prod μ)) =
      (∫⁻ p, ENNReal.ofReal ((clipped hm n).radius p)^(-s)
        ∂((μ.restrict (window X n)).prod (μ.restrict (window X n))).prod
          ((μ.restrict (window X n)).prod (μ.restrict (window X n)))) := by
  rw [Measure.prod_restrict,Measure.prod_restrict]
  have h := window_measurable hm n
  refine setLIntegral_congr_fun ((h.prod h).prod (h.prod h)) ?_
  intro p hp
  simp only [normDiff, Observation.radius, clipped_eq hm hp.1.1, clipped_eq hm hp.1.2,
    clipped_eq hm hp.2.1, clipped_eq hm hp.2.2]

end EntropySlopes.Gaussian

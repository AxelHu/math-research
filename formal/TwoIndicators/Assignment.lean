import TwoIndicators.Measure

/-!
The actual disjoint assignment maximum on measurable subsets, including
possible uncovered points and assignments leaving part of a test unused.
-/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {T U E F : Set Ω} {h g p q x y z t : ℝ}

def assignments (μ : Measure Ω) (q h g : ℝ) (T U : Set Ω) : Set ℝ :=
  {v | ∃ E F : Set Ω, MeasurableSet E ∧ MeasurableSet F ∧ E ⊆ T ∧ F ⊆ U ∧
    Disjoint E F ∧ v = h^(q-1) * (μ.real E)^q + g^(q-1) * (μ.real F)^q}

def endpointCost (μ : Measure Ω) (q h g : ℝ) (T U : Set Ω) : ℝ :=
  max (h^(q-1) * (μ.real T)^q + g^(q-1) * (μ.real (U \ T))^q)
    (h^(q-1) * (μ.real (T \ U))^q + g^(q-1) * (μ.real U)^q)

theorem assigned_split (hpq : p.HolderConjugate q) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : t ∈ Icc (0:ℝ) 1) :
    h^(q-1) * (x+t*z)^q + g^(q-1) * (y+(1-t)*z)^q ≤
      max (h^(q-1) * (x+z)^q + g^(q-1) * y^q)
          (h^(q-1) * x^q + g^(q-1) * (y+z)^q) := by
  have h₁ := Real.rpow_nonneg hh p⁻¹
  have h₂ := Real.rpow_nonneg hg p⁻¹
  have htz := mul_nonneg ht.1 hz
  have huz := mul_nonneg (sub_nonneg.mpr ht.2) hz
  have ha := assignment_le hpq.symm.lt.le
    (mul_nonneg h₁ hx) (mul_nonneg h₂ hy) (mul_nonneg h₁ hz) (mul_nonneg h₂ hz) ht
  rwa [assignment,mul_left_comm t, mul_left_comm (1-t),← mul_add,← mul_add,
    scaled_mass hpq hh (add_nonneg hx htz),scaled_mass hpq hg (add_nonneg hy huz),
    cost_identity hpq hh hg hx hy hz] at ha

theorem endpoint_formula (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    endpointCost μ q h g T U =
      disjointCost q (h^p⁻¹ * μ.real (T \ U)) (g^p⁻¹ * μ.real (U \ T))
        (h^p⁻¹ * μ.real (T ∩ U)) (g^p⁻¹ * μ.real (T ∩ U)) := by
  rw [endpointCost,cost_identity hpq hh hg measureReal_nonneg measureReal_nonneg
    measureReal_nonneg,measureReal_diff_add_inter hU,inter_comm,measureReal_diff_add_inter hT]

theorem assignment_maximum (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    IsGreatest (assignments μ q h g T U) (endpointCost μ q h g T U) := by
  constructor
  · have h₁ : h^(q-1) * (μ.real T)^q + g^(q-1) * (μ.real (U \ T))^q ∈ assignments μ q h g T U :=
      ⟨T,U \ T,hT,hU.diff hT,Subset.rfl,diff_subset,
        Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha),rfl⟩
    have h₂ : h^(q-1) * (μ.real (T \ U))^q + g^(q-1) * (μ.real U)^q ∈ assignments μ q h g T U :=
      ⟨T \ U,U,hT.diff hU,hU,diff_subset,Subset.rfl,
        Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb),rfl⟩
    unfold endpointCost
    rcases le_total (h^(q-1) * (μ.real T)^q + g^(q-1) * (μ.real (U \ T))^q)
        (h^(q-1) * (μ.real (T \ U))^q + g^(q-1) * (μ.real U)^q) with hl|hr
    · rwa [max_eq_right hl]
    · rwa [max_eq_left hr]
  · rintro _ ⟨E,F,hE,_,hET,hFU,hd,rfl⟩
    obtain ⟨t,ht,h₁,h₂⟩ := split_masses μ hE hET hFU hd
    have h' := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h₁ hpq.symm.nonneg)
        (Real.rpow_nonneg hh (q-1)))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h₂ hpq.symm.nonneg)
        (Real.rpow_nonneg hg (q-1)))
    have hs := h'.trans (assigned_split hpq hh hg measureReal_nonneg measureReal_nonneg
      measureReal_nonneg ht)
    rw [measureReal_diff_add_inter hU,inter_comm,measureReal_diff_add_inter hT] at hs
    exact hs

theorem disjoint_supremum (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    sSup (assignments μ q h g T U) =
      disjointCost q (h^p⁻¹ * μ.real (T \ U)) (g^p⁻¹ * μ.real (U \ T))
        (h^p⁻¹ * μ.real (T ∩ U)) (g^p⁻¹ * μ.real (T ∩ U)) :=
  (assignment_maximum μ hpq hh hg hT hU).csSup_eq.trans (endpoint_formula μ hpq hh hg hT hU)

end TwoIndicators

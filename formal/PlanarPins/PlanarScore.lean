import PlanarPins.RadialBins

/-! Complete high-moment and incidence implication for a squared band energy. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


open Trace
attribute [local instance] Trace.Observation.measurable

def finalCost (t C D H K : ℝ) := (D+2)*binCost C (countCost t D H K)

variable {t R C D a A B H K Q n M E : ℝ}
  {X I J F : Type*} [Fintype X] [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} [IsProbabilityMeasure ν] {T : AngularField X I ν Q}
  {μ : Cloud X} {P : Channels X I J a A B}

/-- The observed data can depend arbitrarily on the pin. Only the
normalized squared energy Z is required to be integrable. The inequality
uses the spectral trace identity and local operator estimates. It does
not assume any interval lists or integrated trace bounds. -/
theorem planar_score (l : Line t)
    (L : Incidence T μ P n M E) (h : Rates t R C a A B Q n M E)
    (index : I → ℤ) (inj : Function.Injective index)
    (Z : F → ℝ) (hi : Integrable Z ν) (hz : ∀ p, 0 ≤ Z p)
    (analytic : ∀ p, ∃ O : Observation index t R D H K (T.score μ p), Z p ≤ ∑ i, O.piece i) :
    restoration t R * (∫ p, Z p ∂ν) ≤ finalCost t C D H K*R^(-9*xi t/25) := by
  obtain ⟨p₀,_⟩ := nonempty_of_measure_ne_zero (show ν Set.univ ≠ 0 by simp)
  obtain ⟨O₀,_⟩ := analytic p₀
  have hd := O₀.data.cost_pos H K
  have hp : 0 < D+2 := by linarith only [O₀.data.pos]
  have h₁ : R^(-xi t) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos h.cutoff.base (neg_nonpos.mpr l.x.le)
  have hh := L.negative (fun p => Z p/(D+2)) (hi.div_const _) h l hd
    (fun p => div_nonneg (hz p) hp.le)
  have ha : restoration t R * (∫ p, Z p/(D+2) ∂ν) ≤
      binCost C (countCost t D H K)*R^(-9*xi t/25) := by
    apply hh
    intro p
    obtain ⟨O,hO⟩ := analytic p
    obtain ⟨s,hs,hg⟩ := O.selection inj
    refine ⟨fun i => if i ∈ s then 1 else R^(-xi t),s,?_,hs,?_,?_⟩
    · rw [div_le_iff₀ hp,mul_comm,Finset.mul_sum]
      exact hO.trans (sum_le_sum fun i _ => hg i)
    · intro i
      dsimp only
      split
      · exact le_rfl
      · exact h₁
    · intro i hi'
      simp [hi']
  rw [integral_div,←mul_div_assoc,div_le_iff₀ hp] at ha
  unfold finalCost
  linarith only [ha]


/-- The residual can be signed. The analytic inequality may have a
rapidly decaying error outside the sum over radial intervals. -/
theorem planar_with_tail (l : Line t)
    (L : Incidence T μ P n M E) (h : Rates t R C a A B Q n M E)
    (index : I → ℤ) (inj : Function.Injective index)
    (Z Y : F → ℝ) (hi : Integrable Z ν) (hy : Integrable Y ν)
    (analytic : ∀ p, ∃ O : Observation index t R D H K (T.score μ p),
      0 ≤ ∑ i, O.piece i ∧ Z p ≤ (∑ i, O.piece i)+Y p) :
    restoration t R * (∫ p, Z p ∂ν) ≤ finalCost t C D H K*R^(-9*xi t/25) +
      restoration t R * (∫ p, Y p ∂ν) := by
  have hp := (hi.sub hy).pos_part
  have he := planar_score (D:=D) (H:=H) (K:=K) l L h index inj _ hp (fun _ => le_max_right _ _)
    (by
      intro p
      obtain ⟨O,hn,hb⟩ := analytic p
      exact ⟨O,max_le (sub_le_iff_le_add.mpr hb) hn⟩)
  have hh := integral_mono (hi.sub hy) hp (fun _ => le_max_left _ _)
  simp only [Pi.sub_apply] at hh he
  rw [integral_sub hi hy] at hh
  have hr : 0 ≤ restoration t R := by
    rw [restore_eq t (zero_lt_one.trans_le h.cutoff.base)]
    exact (rpow_pos_of_pos (zero_lt_one.trans_le h.cutoff.base) _).le
  linarith only [he,mul_le_mul_of_nonneg_left hh hr]

end PlanarPins

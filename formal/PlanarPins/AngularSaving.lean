import PlanarPins.Rates

/-! Frequency-list saving on the full parameter range before restoring physical weights. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


def listLoss (t : ℝ) : ℝ := -79*margin t/100
def listCut (t : ℝ) : ℝ := -19*margin t/100
def binCost (C D : ℝ) := C+(D+quadraticCost C)

variable {t R C D a A B H n M E : ℝ}
  {X I J F : Type*} [Fintype X] [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} [IsProbabilityMeasure ν] {T : AngularField X I ν H}
  {μ : Cloud X} {P : Channels X I J a A B}

/-- All exceptional contributions are controlled at each pin by one
common measurable envelope. -/
theorem Incidence.list (Z : F → ℝ) (hz : Integrable Z ν)
    (L : Incidence T μ P n M E) (h : Rates t R C a A B H n M E) (l : Line t)
    (hs : 0 ≤ D)
    (test : ∀ p, ∃ s : Finset I, s.card ≤ D*R^(3*margin t/5) ∧
      Z p ≤ ∑ i ∈ s, T.score μ p i) :
    (∫ p, Z p ∂ν) ≤ (D+quadraticCost C)*R^(listCut t) := by
  have hr := h.cutoff.base
  have hq := L.saving h l
  have hp := rpow_pos_of_pos (zero_lt_one.trans_le hr) (listLoss t)
  have hm (p : F) :
      Z p ≤ D*R^(3*margin t/5)*R^(listLoss t)+T.square μ p/R^(listLoss t) := by
    obtain ⟨s,hc,hz'⟩ := test p
    exact hz'.trans (T.list_bound μ p s hc hp)
  have h₁ := integrable_const (μ:=ν) (D*R^(3*margin t/5)*R^(listLoss t))
  have h₂ := (T.square_integrable μ).div_const (R^(listLoss t))
  have hh := integral_mono hz (h₁.add h₂) hm
  simp only [Pi.add_apply] at hh
  rw [integral_add h₁ h₂,integral_const,integral_div,probReal_univ,one_smul] at hh
  have hd := ((Scale.constant hr hs).shift (3*margin t/5)).shift (listLoss t)
  exact hh.trans ((hd.exponent (f:=listCut t) (by unfold listCut listLoss;linarith)).add
    ((hq.lower (listLoss t)).exponent (by unfold listCut listLoss;linarith only [l.m]))).bound

theorem Incidence.weighted (Z : F → ℝ) (hz : Integrable Z ν)
    (L : Incidence T μ P n M E) (h : Rates t R C a A B H n M E) (l : Line t)
    (hs : 0 ≤ D)
    (test : ∀ p, ∃ (w : I → ℝ) (s : Finset I),
      Z p ≤ ∑ i, w i*T.score μ p i ∧
        s.card ≤ D*R^(3*margin t/5) ∧ (∀ i, w i ≤ 1) ∧ (∀ i ∉ s, w i ≤ R^(-xi t))) :
    (∫ p, Z p ∂ν) ≤ binCost C D*R^(-xi t+12*eta t) := by
  have hr := h.cutoff.base
  have hq := L.saving h l
  have hp := rpow_pos_of_pos (zero_lt_one.trans_le hr) (listLoss t)
  have hi := T.integral_bound μ hp (rpow_pos_of_pos (zero_lt_one.trans_le hr) (-xi t)).le
    le_rfl Z hz test
  have hh := h.cutoff.shift (-xi t)
  have hd := ((Scale.constant hr hs).shift (3*margin t/5)).shift (listLoss t)
  rw [mul_comm (R^(-xi t))] at hi
  have hl : listCut t ≤ -xi t+12*eta t := by
    unfold listCut
    linarith only [l.m,l.x_le,l.y]
  apply hi.trans
  exact ((hh.exponent (f:=-xi t+12*eta t) (by linarith)).add
    (((hd.exponent (f:=listCut t) (by unfold listCut listLoss;linarith)).add
      ((hq.lower (listLoss t)).exponent (by unfold listCut listLoss;linarith only [l.m]))).exponent hl)).bound

end PlanarPins

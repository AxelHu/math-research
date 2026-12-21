import SliceWindows.ScalarTest

/-!
# The moving-window conclusion

For a fixed summable envelope a single full-measure set supports all
eventually allowed choices of lengths.  The specializations call the
actual epoch minima of the given schedule, including the monotone case.
-/

open Finset Filter Topology MeasureTheory

noncomputable section

namespace SliceWindows

def rate (x : Readout) (n l i : ℕ) : ℝ :=
  segment (x.post n) i l / l

def loss (t β y : ℝ) : ℝ :=
  if β = 1 then |y - (t-1)| else max (y - (t-β)) 0

def deviation (x : Readout) (t β : ℝ) (n l : ℕ) : ℝ :=
  (∑ i ∈ starts n l, loss t β (rate x n l i)) / n

def Settles (x : Readout) (t β : ℝ) (w : ℕ → ℕ) : Prop :=
  Tendsto (fun n => deviation x t β n (w n)) atTop (𝓝 0)

variable {x : Readout} {t β : ℝ} {b w : ℕ → ℕ}

theorem settle_upper (h : UniformCost b (futureUpper x (t-β)))
    (hne : β ≠ 1) (hw : Fits w b) : Settles x t β w := by
  have hnn (n l : ℕ) : 0 ≤ futureUpper x (t-β) n l := by
    unfold futureUpper upperCost
    exact sum_nonneg fun _ _ => le_max_right _ _
  apply (h.tendsto hnn hw).congr'
  filter_upwards [hw] with n hn
  have hpos : (0:ℝ) < w n := by exact_mod_cast (show 0 < w n from hn.1)
  simp only [deviation, futureUpper, upperCost, loss, hne, ↓reduceIte, rate,
    div_sub' hpos.ne', sum_div, ← max_div_div_right hpos.le]
  simp only [mul_comm (w n : ℝ), zero_div]

theorem settle_absolute (h : UniformCost b (futureAbs x (t-1)))
    (hw : Fits w b) : Settles x t 1 w := by
  have hnn (n l : ℕ) : 0 ≤ futureAbs x (t-1) n l := by
    unfold futureAbs absCost
    exact sum_nonneg fun _ _ => abs_nonneg _
  apply (h.tendsto hnn hw).congr'
  filter_upwards [hw] with n hn
  have hpos : (0:ℝ) < w n := by exact_mod_cast (show 0 < w n from hn.1)
  simp only [deviation, futureAbs, absCost, loss, ↓reduceIte, rate,
    div_sub' hpos.ne', sum_div, abs_div, abs_of_pos hpos, mul_comm (w n : ℝ)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Readout}

/-- Extra inputs used only for the absolute-deviation branch. -/
def FullBranch (μ : Measure Ω) (X : Ω → Readout) (t β : ℝ) : Prop :=
  β = 1 → 1 ≤ t ∧ (∀ᵐ z ∂μ, JointReadout (X z) t) ∧ ScalarInput μ X

/-- The conditional form of the positive direction of Theorem 1.1.
Each accuracy requires only expectations at individual starts and lengths. -/
theorem CostInput.adaptive (hc : CostInput μ X t β) (hb : Admissible b)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t)
    (hf : FullBranch μ X t β) :
    ∀ᵐ z ∂μ, ∀ w : ℕ → ℕ, Fits w b → Settles (X z) t β w := by
  by_cases he : β = 1
  · subst β
    obtain ⟨ht',hj,hs⟩ := hf rfl
    filter_upwards [hc.ae_absolute hb ht' hr hj hs] with z hz _ hw
    exact settle_absolute hz hw
  · filter_upwards [hc.ae_upper hb ht hβ hβ' hr] with z hz _ hw
    exact settle_upper hz he hw

theorem TestInput.adaptive (h : TestInput μ X t β) (hb : Admissible b)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t)
    (hf : FullBranch μ X t β) :
    ∀ᵐ z ∂μ, ∀ w : ℕ → ℕ, Fits w b → Settles (X z) t β w :=
  (h.toCost hβ).adaptive hb ht hβ hβ' hr hf

theorem TestInput.schedule (h : TestInput μ X t β) (hw : ∀ n ≥ 1, 1 ≤ w n ∧ w n ≤ n)
    (hb : Admissible (minima w)) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hr : ∀ᵐ z ∂μ, Ready (X z) t) (hf : FullBranch μ X t β) :
    ∀ᵐ z ∂μ, Settles (X z) t β w := by
  filter_upwards [h.adaptive hb ht hβ hβ' hr hf] with z hz
  exact hz w (fits_minima hw)

theorem TestInput.monotone_schedule (h : TestInput μ X t β)
    (hw : ∀ n ≥ 1, 1 ≤ w n ∧ w n ≤ n) (hm : Monotone w) (hg : AboveLogLog w)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hr : ∀ᵐ z ∂μ, Ready (X z) t) (hf : FullBranch μ X t β) :
    ∀ᵐ z ∂μ, Settles (X z) t β w :=
  h.schedule hw ((monotone_minima_iff hm).2 hg) ht hβ hβ' hr hf

end SliceWindows

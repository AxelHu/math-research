import CutOverlaps.StepPlaneRound
import CutOverlaps.StepPlaneScale

/-! Turn a detected planar translation into a bounded test on one
of two edges. A single offset and one choice of sign work for the
entire pair of continuation cylinders. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

open Phase GroupGain

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x : X → GridPoint}
    {d D L : ℕ} {a h b s η : ℝ}

theorem orient {γ : ℝ} {f : GridPoint → ℝ} (p : Probe d f)
    {r t : GridPoint} (h : 2*γ ≤ |response μ x f r - response μ x f t|) :
    ∃ g, Probe d g ∧ 2*γ ≤ response μ x g r - response μ x g t := by
  rcases le_abs.mp h with yes|no
  · exact ⟨f,p,yes⟩
  refine ⟨_,p.flip,?_⟩
  rw [response_flip,response_flip]
  linarith only [no]

def Distinguishes (μ : Measure X) (x : X → GridPoint) (L : ℕ)
    (γ s : ℝ) (z₀ z₁ : ℂ) : Prop :=
  ∃ g : GridPoint → ℝ, (∀ z, g z ∈ Icc 0 1) ∧
    ∀ v w : ℂ, dist v z₀ ≤ γ/8*s → dist w z₁ ≤ γ/8*s →
      γ ≤ response μ x g (planeBin L w) - response μ x g (planeBin L v)

theorem apply_edge (M : Settings a h η D) (hd : 0 < d) (pb : 0 < b)
    (scale : b / period L = d) (fine : 4 ≤ M.γ/4*d) (upper : s ≤ M.β*b)
    {z₀ z₁ : ℂ} {f : GridPoint → ℝ} (p : Probe d f)
    (seen : ∃ t, 2*M.γ ≤ |response μ x f (planeBin L (t+(z₁-z₀))) -
      response μ x f (planeBin L t)|) : Distinguishes μ x L M.γ s z₀ z₁ := by
  obtain ⟨t,vis⟩ := seen
  obtain ⟨g,q,lead⟩ := orient p vis
  let r := planeBin L (t-z₀)
  refine ⟨_,(q.shift r).1,?_⟩
  intro v w hv hw
  have left : 2*‖v+(t-z₀)-t‖ ≤ M.γ/4*b := by
    rw [show v+(t-z₀)-t = v-z₀ by ring,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hv (by norm_num)).trans (M.tail pb upper)
  have right : 2*‖w+(t-z₀)-(t+(z₁-z₀))‖ ≤ M.γ/4*b := by
    rw [show w+(t-z₀)-(t+(z₁-z₀)) = w-z₁ by ring,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hw (by norm_num)).trans (M.tail pb upper)
  have c := (q.response_probe μ x).estimate hd scale fine
  have u := (abs_le.mp (c _ _ _ left)).2
  have l := (abs_le.mp (c _ _ _ right)).1
  rw [response_shift,response_shift]
  unfold r
  linarith only [u,l,lead]

theorem choose_edge (M : Settings a h η D) (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (hd : 0 < d) (pb : 0 < b) (scale : b / period L = d)
    (fine : 4 ≤ η/4*d ∧ 4 ≤ M.γ/4*d)
    (lower : M.β*b ≤ 2^D*s) (upper : s ≤ M.β*b)
    {z₀ z₁ z₂ : ℂ} (area : a*s^2 ≤ |detPlane (z₁-z₀) (z₂-z₀)|)
    (h₁ : ‖z₁-z₀‖ ≤ h*s) (h₂ : ‖z₂-z₀‖ ≤ h*s)
    (read : η ≤ contrast μ x d) :
    Distinguishes μ x L M.γ s z₀ z₁ ∨ Distinguishes μ x L M.γ s z₀ z₂ := by
  have ps := pos_of_mul_pos_right ((mul_pos M.start pb).trans_le lower) (by positivity)
  obtain ⟨f,p,z,hz,seen⟩ := physical hd pb scale read
  let G := fun w => response μ x f (planeBin L w)
  have close (w : ℂ) (hw : ‖z-w‖ ≤ 2*h*s) : |G z-G w| ≤ η/2 :=
    (p.response_probe μ x).distance hd scale fine.1 _ _
      ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans (M.anchor ph pb upper))
  rcases edge (G := G) pa ph ps pb M.pos pe area h₁ h₂
      (M.moves pa ph ps lower) M.cost hz seen close with yes|yes
  · exact Or.inl (apply_edge M hd pb scale fine.2 upper p yes)
  exact Or.inr (apply_edge M hd pb scale fine.2 upper p yes)

end CutOverlaps.Step.Plane
